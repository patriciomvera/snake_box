import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2318008 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 8560118009301034107016) (lf 66526963769417) (lf 1153058409375531192)) (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 59930162520133) (lf 3211529)) (node (node (lf 119307817394327) (lf 125359358771296) (lf 119307817394327) (lf 119307817394327)) (lf 140200551833759) (lf 136904835899593) (lf 3342663)) (node (lf 93469629776035) (lf 7315497029) (lf 140203907735727) (lf 3424633))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (lf 792728653582860428) (lf 1810525) (lf 2089087)) (node (node (lf 82209907429036952849055752) (lf 123157785346106) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104465954168982) (lf 57731273252903) (lf 3277079)) (node (node (lf 88521223397525) (lf 138554572243056) (lf 88521223397525) (lf 88521223397525)) (lf 11953940561512599404548) (lf 130857723322538) (lf 3424599)) (node (lf 125905692565667) (lf 1712335) (lf 132507192107241) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 139649252048936) (lf 40134925950981) (lf 40134925950981)) (lf 12819226795) (lf 1826911) (lf 140754602934462)) (node (node (lf 29139004497941) (lf 13422420040) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 66527500755045) (lf 3506473)) (node (lf 10805829783) (lf 1035941177416278150) (lf 139104396091627) (lf 3375461)) (node (lf 56628540203047) (lf 114912724066449) (lf 974947) (lf 1695751))) (node (node (node (lf 110512261177481) (lf 12214255668) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 12986944728738600517712) (lf 1157564758855909600)) (node (node (lf 84022336846697872777953286) (lf 15436734566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228341815) (lf 66528037642281) (lf 3350935)) (node (lf 6509830169) (lf 8560262142083443769540) (lf 8855504637150434525356) (lf 3309935)) (node (lf 26940786663461) (lf 14832836757) (lf 2039929) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 15101272265) (lf 8389615675)) (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 13134568226422340206628) (lf 3211535)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 516129) (lf 136905372803241) (lf 3457353)) (node (lf 55528894275619) (lf 14832738501) (lf 9372026984762365821102) (lf 3539321))) (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 1062944631225090188) (lf 53332555702301) (lf 69826975227967)) (node (node (lf 10805715081) (lf 136351925076026) (lf 10805715081) (lf 10805715081)) (lf 136901614297257) (lf 108203214755541699262988326) (lf 3473689)) (node (node (lf 8117288054694580748428) (lf 139654889193596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 13490495621) (lf 62129722712109) (lf 3178845)) (node (lf 125905692565637) (lf 1712209) (lf 141303419347177) (lf 11274616839))) (node (node (node (lf 40134926082057) (lf 11543273516) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 53332690001951) (lf 141304359002353)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 1024059) (lf 62129454243913) (lf 3211569)) (node (lf 12819095707) (lf 40136939708425) (lf 139104127639725) (lf 3539301)) (node (lf 96218610196643) (lf 132506252353737) (lf 811059) (lf 1106006))) (node (node (node (lf 7379454317793297612932) (lf 647220) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030849709) (lf 12986944727638820388896) (lf 3195139)) (node (node (lf 86871620378758) (lf 16644694136) (lf 86871620378758) (lf 86871620378758)) (lf 8523341879) (lf 136904835916005) (lf 3473729)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 69826572574823) (lf 3441009)) (node (lf 10920940892388331913224) (lf 65427317907479) (lf 1693419988264484952) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 13892812828) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 14564270233) (lf 2072701)) (node (node (lf 927837191354318982) (lf 136351656640566) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437512784544503578646) (lf 130307766132901) (lf 3326223)) (node (node (lf 7969822190145161560200) (lf 136354743648356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 565315) (lf 8855486620552901755048) (lf 3195211)) (node (lf 29139809902597) (lf 14832738445) (lf 62129856913457) (lf 3416479))) (node (node (node (lf 1122439) (lf 13892911144) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 15101305037) (lf 14093884496544902398014)) (node (node (lf 14027071633) (lf 647235) (lf 14027071633) (lf 14027071633)) (lf 136351858475176) (lf 130857454854342) (lf 3178789)) (node (lf 2214846487) (lf 15369543813) (lf 62129722662989) (lf 3318163)) (node (lf 1026915284316102788) (lf 53331750395921) (lf 141303419314353) (lf 1105972))) (node (node (node (lf 84122371432581) (lf 11543429164) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688745) (lf 105785658223678075989245982) (lf 141304358904033)) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 368669) (lf 57731273269289) (lf 3522869)) (node (lf 2214846489) (lf 48933703852041) (lf 139104396091597) (lf 3457383)) (node (lf 127005875314855) (lf 8855446076609906966728) (lf 8121147479) (lf 16107233392))) (node (node (node (lf 95118293082253) (lf 15301640244) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 9445746397715736690848) (lf 3285391)) (node (node (lf 13745439023113) (lf 17047347326) (lf 13745439023113) (lf 13745439023113)) (lf 69823216672815) (lf 132506789404873) (lf 3178821)) (node (lf 123705863905425) (lf 1695949) (lf 69826438324271) (lf 3539313)) (node (lf 128104447402121) (lf 103367511432038939215052822) (lf 141303956185273) (lf 10201251864)))) (node (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 136904298930329) (lf 140754468831452)) (node (node (lf 5435957257) (lf 109963645616186) (lf 5435957257) (lf 5435957257)) (lf 105015777091735) (lf 127558718357668) (lf 3227925)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 55530505183301) (lf 109412288176133265261609002) (lf 3178833)) (node (lf 55528894275589) (lf 663631) (lf 13577312605488510992432) (lf 3408255))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 16980353229) (lf 141304358756543)) (node (node (lf 3422740499) (lf 15301640259) (lf 3422740499) (lf 3422740499)) (lf 12752216234) (lf 1071984270166769830) (lf 3375401)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 68726792429645) (lf 3473761)) (node (lf 30239724216359) (lf 62128917192721) (lf 9445818464107209818288) (lf 12483354682))) (node (node (node (lf 110511187370117) (lf 131952938975276) (lf 110511187370117) (lf 110511187370117)) (lf 62125695672361) (lf 1843297) (lf 141303956250849)) (node (node (lf 47830836387863) (lf 15033172047) (lf 47830836387863) (lf 47830836387863)) (lf 8389042221) (lf 66527500738633) (lf 3473719)) (node (lf 53328528777233) (lf 99135754527527676485861384) (lf 139104127590573) (lf 3178861)) (node (lf 6715398561535624495238) (lf 1777813) (lf 8523800631) (lf 16912539772))) (node (node (node (lf 918828892453732493) (lf 16912449588) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959857203) (lf 6778806307) (lf 3482023)) (node (node (lf 10330573015638421454856) (lf 16107044950) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 140200551866551) (lf 128108608430249) (lf 3162439)) (node (lf 2617548835) (lf 1679437) (lf 110621361574202983892762670) (lf 3539315)) (node (lf 8560118009301034123428) (lf 53332287348761) (lf 140754200363192) (lf 131951596797976))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 53332287234073) (lf 8523849851)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 59930162520101) (lf 3227913)) (node (node (lf 88520954912905) (lf 126458870415456) (lf 88520954912905) (lf 88520954912905)) (lf 1144019321196232862) (lf 136904835899561) (lf 3375433)) (node (lf 1351717) (lf 7315628109) (lf 140203773485287) (lf 3449251))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907620) (lf 68725987057755) (lf 69827243663455)) (node (node (lf 9731940489) (lf 125356808634426) (lf 9731940489) (lf 9731940489)) (lf 101167352037526) (lf 61029808136231) (lf 3375385)) (node (node (lf 121506840682651) (lf 139654083887216) (lf 121506840682651) (lf 121506840682651)) (lf 13758963909) (lf 1941613) (lf 3473751)) (node (lf 95119098552453) (lf 1695943) (lf 141303419363565) (lf 10201653272))) (node (node (node (lf 22541666230281) (lf 11543150636) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 53332690034775) (lf 1153061708313116862)) (node (node (lf 29138736029701) (lf 13893173320) (lf 29138736029701) (lf 29138736029701)) (lf 483381) (lf 57731273498697) (lf 3522857)) (node (lf 12819112095) (lf 126457663250566) (lf 132507057873069) (lf 3391845)) (node (lf 88858040197222780681601030) (lf 132506252353741) (lf 974899) (lf 1105999))) (node (node (node (lf 110512261243017) (lf 12482723892) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 12986944728738600517664) (lf 1157563659344281824)) (node (node (lf 84023517438318590189256710) (lf 16107044943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341883) (lf 62129453998121) (lf 3375425)) (node (lf 6509830161) (lf 7969930299079227113608) (lf 1957999) (lf 3342703)) (node (lf 10920940892388331929636) (lf 120960776175764) (lf 1693419988264484952) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 16711950553) (lf 8523833451)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 34638307581975) (lf 13134550210374361710628) (lf 3244303)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228259873) (lf 132506789159081) (lf 3490121)) (node (lf 29140078370853) (lf 15906480325) (lf 9372026984762097385646) (lf 3187075))) (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 1062946280693858444) (lf 68725987057693) (lf 69826438225983)) (node (node (lf 11879456905) (lf 138550948364346) (lf 11879456905) (lf 11879456905)) (lf 136901614297241) (lf 108203214782563847118569510) (lf 3490073)) (node (lf 990879889489084564) (lf 125907571875973) (lf 68726792478821) (lf 3195229)) (node (lf 774711505958748292) (lf 53331750395977) (lf 141303419347153) (lf 11543085063))) (node (node (node (lf 79790579942186610048679940) (lf 109962706092076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 69825498701855) (lf 141304359002337)) (node (node (lf 10537345173) (lf 126457259802696) (lf 10537345173) (lf 10537345173)) (lf 434221) (lf 62129454243881) (lf 3326257)) (node (lf 12819095703) (lf 44535120453641) (lf 139104396091621) (lf 3359079)) (node (lf 100616656707747) (lf 123709085524113) (lf 1666398940256026674) (lf 15033171975))) (node (node (node (lf 15944059559941) (lf 1695796) (lf 15944059559941) (lf 15944059559941)) (lf 132503030849705) (lf 9445746397716005191888) (lf 3227907)) (node (node (lf 100066162565254) (lf 16912449615) (lf 100066162565254) (lf 100066162565254)) (lf 8523341871) (lf 128108608659657) (lf 3506497)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 62129856897071) (lf 3457393)) (node (lf 101716168335525) (lf 12618104422856315822150) (lf 1693419988264484952) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 10469687324) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430763) (lf 16711884953) (lf 8389501021)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 11437512780695877238806) (lf 129757943210180) (lf 3457297)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 581699) (lf 9150666052578913616040) (lf 3244363)) (node (lf 55528894308389) (lf 15906480269) (lf 62129856716849) (lf 3441021))) (node (node (node (lf 1237127) (lf 11274993704) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 16980386013) (lf 14093884496544365527102)) (node (node (lf 14027202705) (lf 1695811) (lf 14027202705) (lf 14027202705)) (lf 136351858475160) (lf 130857454854310) (lf 3227943)) (node (lf 4228128799) (lf 1026932878649892996) (lf 62129722662957) (lf 3375457)) (node (lf 1368103) (lf 62128917192777) (lf 9445818464107210014928) (lf 12214255623))) (node (node (node (lf 92918464454789) (lf 123156845821996) (lf 92918464454789) (lf 92918464454789)) (lf 7583703087) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 1024045) (lf 66528037642341) (lf 3359031)) (node (lf 53328528793625) (lf 99135754527527676485877828) (lf 139104396091565) (lf 3506535)) (node (lf 127005338427555) (lf 8855446076609906966672) (lf 8121147447) (lf 16643981319))) (node (node (node (lf 95118293049477) (lf 15435874356) (lf 95118293049477) (lf 95118293049477)) (lf 132503030800529) (lf 9445746396616225063072) (lf 3350935)) (node (node (lf 18143619768329) (lf 15033172054) (lf 18143619768329) (lf 18143619768329)) (lf 69823216672799) (lf 132506789404841) (lf 3195205)) (node (lf 1008894837821505680) (lf 1925325) (lf 69826438291503) (lf 3359091)) (node (lf 101716705222821) (lf 1777753) (lf 141303956054201) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 130303739125925) (lf 136903761928345) (lf 17181941996)) (node (node (lf 3288604689) (lf 12482895930) (lf 3288604689) (lf 3288604689)) (lf 105015642742935) (lf 129757741613220) (lf 3277077)) (node (node (lf 2214830101) (lf 138553901154406) (lf 2214830101) (lf 2214830101)) (lf 42336097181701) (lf 16040960235) (lf 3244369)) (node (lf 88255274414894044026257412) (lf 647239) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 22541129293829) (lf 131952670539816) (lf 22541129293829) (lf 22541129293829)) (lf 12819243183) (lf 14832738461) (lf 140203773386943)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 12752216218) (lf 130857387475110) (lf 3408169)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 68726792429613) (lf 3490145)) (node (lf 56628003282983) (lf 101553310987325458780586000) (lf 9445818464106941382832) (lf 13422362631))) (node (node (node (lf 110512261111941) (lf 136350985551916) (lf 110512261111941) (lf 110512261111941)) (lf 7583703085) (lf 53332690051153) (lf 1157564759124410608)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 8389042205) (lf 66527500738601) (lf 3506487)) (node (lf 6509830173) (lf 128107132035271) (lf 130307497500845) (lf 3211631)) (node (lf 8486285992611741450374) (lf 1810629) (lf 7986798679) (lf 17046683655))) (node (node (node (lf 253969) (lf 17046683700) (lf 253969) (lf 253969)) (lf 3557187619) (lf 7181492323) (lf 3547567)) (node (node (lf 10330573015638421438472) (lf 16643981398) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 140200551866543) (lf 136905372803301) (lf 3211591)) (node (lf 11208532131) (lf 5436448837) (lf 132507192090855) (lf 3252619)) (node (lf 8560081976655523119240) (lf 66526426882121) (lf 140754200232120) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469408796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218878664867) (lf 66526963769369) (lf 8389615723)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 3557072917) (lf 59930162274341) (lf 3326217)) (node (node (lf 119309428072601) (lf 131956428636256) (lf 119309428072601) (lf 119309428072601)) (lf 1144019320927797406) (lf 128108474212521) (lf 3408201)) (node (lf 24741763391523) (lf 14832771277) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 13221798021) (lf 11274715176) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 53332555816989) (lf 69827243663423)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 104465886920854) (lf 108203214782563847118798918) (lf 3408153)) (node (node (lf 121506572230805) (lf 138555109113976) (lf 121506572230805) (lf 121506572230805)) (lf 125907840344261) (lf 62129722712165) (lf 3490135)) (node (lf 125905692598437) (lf 1827023) (lf 132507192074449) (lf 10469212167))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 69825498701915) (lf 140203706269886)) (node (node (lf 10182728842672787832836) (lf 13422477384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 483373) (lf 57731273498665) (lf 3195179)) (node (lf 14966595743) (lf 1646665) (lf 139104127639781) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 1007715) (lf 1695879))) (node (node (node (lf 6198790635083801870468) (lf 548916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 12986944728738600452128) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 16107823216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309039) (lf 66527500509225) (lf 3408193)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 62129856929895) (lf 3375473)) (node (lf 10920940888539839889416) (lf 65427317907527) (lf 206716307161192) (lf 10200973336)))) (node (node (node (node (lf 10872733828) (lf 109961632350236) (lf 10872733828) (lf 10872733828)) (lf 129205167038635) (lf 15101272217) (lf 8523833435)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 11437260579116744491030) (lf 13134568226422339960868) (lf 3260687)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 401441) (lf 136904835670185) (lf 3539273)) (node (lf 24741763391493) (lf 13758931085) (lf 1974385) (lf 3219847))) (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 3288719399) (lf 12839366271999406604316) (lf 14093884496544902529118)) (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (lf 136901614182553) (lf 108203214782563297027211302) (lf 3522841)) (node (lf 990878240020267148) (lf 15369609413) (lf 59930565189677) (lf 3277149)) (node (lf 1026915284316102818) (lf 62127843418185) (lf 141303419347121) (lf 11543830572))) (node (node (node (lf 79791760533807327459983364) (lf 11543371820) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941189365801) (lf 69825364451415) (lf 141304358969585)) (node (node (lf 10268876933) (lf 131954818023496) (lf 10268876933) (lf 10268876933)) (lf 434205) (lf 66527500755017) (lf 3391797)) (node (lf 14966841503) (lf 44535120437257) (lf 132507057823949) (lf 3408231)) (node (lf 127004935774371) (lf 132505178546321) (lf 8523817079) (lf 15033491552))) (node (node (node (lf 86321394720901) (lf 704564) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 8302034753247350751392) (lf 3252619)) (node (node (lf 1253401) (lf 16913129596) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 128108608659625) (lf 3522881)) (node (lf 123705863938201) (lf 647245) (lf 69826572574767) (lf 3482023)) (node (lf 92919941079177) (lf 12618104422856315822102) (lf 206716307046488) (lf 10201194520)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 136904298930377) (lf 1711436586065690716)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 11437512784544503480342) (lf 129757943210148) (lf 3178773)) (node (node (lf 10604478619) (lf 139653278580836) (lf 10604478619) (lf 10604478619)) (lf 811075) (lf 1925227) (lf 3260747)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 62129454063665) (lf 3359103))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 15101304989) (lf 14093884494345342271550)) (node (node (lf 7674638256168252833928) (lf 704579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136351858360472) (lf 1071984270166769830) (lf 3309863)) (node (lf 6375612447) (lf 1630279) (lf 68727060930637) (lf 3408225)) (node (lf 30239321546787) (lf 53331750363153) (lf 9445818464107210014896) (lf 12214919222))) (node (node (node (lf 110510650499205) (lf 125355869110316) (lf 110510650499205) (lf 110510650499205)) (lf 3288703017) (lf 123160269275294) (lf 141304224751841)) (node (node (lf 47830433718291) (lf 704591) (lf 47830433718291) (lf 47830433718291)) (lf 1024029) (lf 62129454227529) (lf 3408183)) (node (lf 6509830175) (lf 99135754527523827993837576) (lf 132507057627309) (lf 3539303)) (node (lf 127005875298467) (lf 1810649) (lf 8523800679) (lf 16644104312))) (node (node (node (lf 112711552966797) (lf 16107044916) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026295952) (lf 6913040483) (lf 3416479)) (node (node (lf 18143619751945) (lf 15301640278) (lf 18143619751945) (lf 18143619751945)) (lf 105015911309487) (lf 136904835915977) (lf 3227973)) (node (lf 1008894837821472912) (lf 1925327) (lf 110620845065368920025317422) (lf 3391859)) (node (lf 128104447385737) (lf 53332287348809) (lf 136904835801273) (lf 125354526933016)))) (node (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (lf 130304007577765) (lf 1117015867454455960) (lf 17181941980)) (node (node (lf 5436088337) (lf 13893058618) (lf 5436088337) (lf 5436088337)) (lf 855785096552431766) (lf 1062977070777794724) (lf 3211543)) (node (node (lf 6241394717) (lf 139653412798566) (lf 6241394717) (lf 6241394717)) (lf 55530236715013) (lf 15906726059) (lf 3342673)) (node (lf 95119098552483) (lf 778319) (lf 13577312605488242360368) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 16980353181) (lf 140754603065566)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 104466155389082) (lf 1908841) (lf 3424553)) (node (lf 86441664369572614550798358) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 3514795)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 9445818463007429755056) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 138550008840236) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 53332689952801) (lf 1157564759124410592)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 11658900732827557789724) (lf 57731139051561) (lf 3522871)) (node (lf 2214797329) (lf 128107132035269) (lf 139104127393965) (lf 3244399)) (node (lf 8486322024707295297670) (lf 1613973) (lf 7986798647) (lf 17046757502))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 3557187603) (lf 6913024035) (lf 3383707)) (node (node (lf 84122774184073) (lf 16912449622) (lf 84122774184073) (lf 84122774184073)) (lf 140200551866527) (lf 132506789388489) (lf 3227975)) (node (lf 11476967587) (lf 6241787981) (lf 140203907735787) (lf 3375481)) (node (lf 8560118005452542083208) (lf 48934106505241) (lf 136904768684216) (lf 138548666662936))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 102816082665643) (lf 66526426767385) (lf 8389615707)) (node (node (lf 1695889) (lf 12214517814) (lf 1695889) (lf 1695889)) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3162383)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 516145) (lf 136905372803273) (lf 3424585)) (node (lf 55528088969251) (lf 15906513101) (lf 8855513644349823500462) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693907596) (lf 68725987057741) (lf 69827243532351)) (node (node (lf 11879456909) (lf 131953878499386) (lf 11879456909) (lf 11879456909)) (lf 101717107875993) (lf 108203214782563847118798886) (lf 3424537)) (node (node (lf 720662262378037388) (lf 139654620758136) (lf 720662262378037388) (lf 720662262378037388)) (lf 15369576645) (lf 68727060930667) (lf 3539287)) (node (lf 125905424130181) (lf 1958095) (lf 132507192074417) (lf 10470088732))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 10182836931262867980292) (lf 123158724870216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 483357) (lf 66528037642343) (lf 3178801)) (node (lf 10671579287) (lf 44535120453701) (lf 130307900350637) (lf 3457381)) (node (lf 88859811120685952352403462) (lf 132505178579089) (lf 1007667) (lf 704519))) (node (node (node (lf 7379382255801213173892) (lf 13422362676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318524526761) (lf 12986944728738332016672) (lf 3187075)) (node (node (lf 100615985504407) (lf 16643981391) (lf 100615985504407) (lf 100615985504407)) (lf 4228309023) (lf 132506789404901) (lf 3440961)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 69826572574827) (lf 3408241)) (node (lf 10920940892388331929608) (lf 52232641372183) (lf 206716307161176) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 10469629980) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 16711885001) (lf 8523833403)) (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 11437512784544503578662) (lf 130307766132933) (lf 3293455)) (node (node (lf 7969822190145161576584) (lf 131956697071716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 175926021586976) (lf 9150666052579048063176) (lf 3162443)) (node (lf 55528357437477) (lf 15906611405) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 4228259887) (lf 12839492372788972978204) (lf 14093884496544902529086)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 101717040758936) (lf 131407277777063) (lf 3522847)) (node (lf 990879889489035404) (lf 13758931077) (lf 68727060930661) (lf 3277151)) (node (lf 1026913085091496068) (lf 62128917192781) (lf 141303419314385) (lf 425991))) (node (node (node (lf 79791760605864921497911300) (lf 13892943916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 10537312389) (lf 136352864600136) (lf 10537312389) (lf 10537312389)) (lf 1024053) (lf 66527500754985) (lf 3473717)) (node (lf 1318945) (lf 48933166948361) (lf 132507057823917) (lf 3424615)) (node (lf 100617059377319) (lf 132506252353681) (lf 8121147495) (lf 15436144742))) (node (node (node (lf 95117487743109) (lf 15033172020) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833321) (lf 9445746397716005126304) (lf 3260675)) (node (node (lf 18143619768341) (lf 17046683727) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705591) (lf 136905372803303) (lf 3547567)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 69826438324327) (lf 3506545)) (node (lf 101716705222823) (lf 12618104419557713690646) (lf 141303956185305) (lf 13892780056)))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 97318390292645) (lf 123709622395033) (lf 141304224653533)) (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 105015777091751) (lf 1062977070777794724) (lf 3195157)) (node (node (lf 12483543195) (lf 131956831289446) (lf 12483543195) (lf 12483543195)) (lf 1613893) (lf 8255299691) (lf 3342667)) (node (lf 55528894341157) (lf 1695823) (lf 13577312605488510992464) (lf 3383707))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 139103322218653) (lf 141304358887615)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 105015911211163) (lf 127558852591782) (lf 3326247)) (node (lf 2080595991) (lf 56630687899719) (lf 68727060930605) (lf 3440993)) (node (lf 56627600613411) (lf 62127843385361) (lf 8892402629997261095088) (lf 12482723847))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (lf 26941055115281) (lf 139652943691934) (lf 141304224686305)) (node (node (lf 30238650343447) (lf 1695830) (lf 30238650343447) (lf 30238650343447)) (lf 3557138461) (lf 62129454227497) (lf 3424567)) (node (lf 2214830105) (lf 99135754527527676485877768) (lf 139104127590605) (lf 3359083)) (node (lf 127005875364007) (lf 1777861) (lf 8523800663) (lf 16912449543))) (node (node (node (lf 918828891648401540) (lf 16643981364) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 7181475939) (lf 3449251)) (node (node (lf 10330573015638421454868) (lf 15435874390) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105015911309471) (lf 136904835915945) (lf 3293509)) (node (lf 1335331) (lf 15705161932) (lf 110621361578709332567638062) (lf 3424627)) (node (lf 6789194545579406164104) (lf 66526963769431) (lf 140754200363224) (lf 126454038577176)))) (node (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 130303739076749) (lf 6376104027) (lf 16980476124)) (node (node (lf 5436219409) (lf 12482953274) (lf 5436219409) (lf 5436219409)) (lf 104465954168998) (lf 1892455) (lf 3227927)) (node (node (lf 6241361941) (lf 136355548954736) (lf 6241361941) (lf 6241361941)) (lf 11953832472922519257092) (lf 16040943787) (lf 3359063)) (node (lf 125905424130211) (lf 909391) (lf 13577312604388730732592) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 11745452199) (lf 139103053652125) (lf 140754603065534)) (node (node (lf 29138736029715) (lf 17046683715) (lf 29138736029715) (lf 29138736029715)) (lf 12550750362) (lf 62129454243941) (lf 3457321)) (node (lf 10805829787) (lf 113263121064070) (lf 132507057873125) (lf 3539297)) (node (lf 56628540137507) (lf 123709085556937) (lf 1007735) (lf 647175))) (node (node (node (lf 110511187435657) (lf 139649520484396) (lf 110511187435657) (lf 110511187435657)) (lf 7583703081) (lf 53332287299617) (lf 1157564759124345056)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 1564735) (lf 66528037642313) (lf 3195197)) (node (lf 53328528744465) (lf 128107132035209) (lf 9298240007368016167116) (lf 3285391)) (node (lf 1384489) (lf 14832836805) (lf 7986667575) (lf 85772107743256))) (node (node (node (lf 647199) (lf 12214362166) (lf 647199) (lf 647199)) (lf 3959873587) (lf 1876069) (lf 3178761)) (node (node (lf 101715094462613) (lf 17046683734) (lf 101715094462613) (lf 101715094462613)) (lf 140200551833775) (lf 132506789388457) (lf 3260743)) (node (lf 11476983971) (lf 6241755205) (lf 140203907735783) (lf 3408249)) (node (lf 8560118009301034123400) (lf 66526426882073) (lf 1153058409375531192) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae26984c1122d 0x24ac48684c7121d 0xfdc20287f09257 0x23cc1fd88c6925b) (w 0xfdc20088c4925f 0x110c231492f925e 0x10a42344931884a 0x11241f64933875e)) (q (w 0x15ac253493581be 0x172414749378382 0x7fa49cc1bd094e 0x24249dc4f303a2) (w 0x89a49ec16f02ce 0x1e2c363493f856e 0x1b1e04082650d0e 0x1dfc4a0c7910d99))) (q (q (w 0x251636982909287 0x1e3c4a3c7910efd 0x252e21986189293 0xdbc335877b0e25) (w 0x10e41bb494d800a 0x1bb633d86ec929f 0x1d1a4a8c55106ed 0x19b433549538eda)) (q (w 0x1e34344466b800a 0x19b600280810cd2 0x1e044aac7830dcd 0x256628485f892af) (w 0x1b8c4adc7970da5 0x257e3cb874a92bb 0x256c3be49618e82 0x259620985fa92c7)))) (q (q (q (w 0x1e443c749678556 0x25ae2a7849492d3 0x172a4b6c2cf10cd 0x1d343bac6750eea) (w 0x17a433d878892df 0x1df42f249718da2 0x25d6369867d12e7 0x17924bbc42b08c5)) (q (w 0x1b3636686750efe 0x19ce04086730d21 0x1c411546918e02 0x25ee105800c92f3) (w 0x177425385c90525 0x1a1c3c5867e92fb 0x172a4bfc081009e 0x2423b9c67d0ee6))) (q (q (w 0x60c100498182e2 0x26160cf800c9307 0x1b424c3c3ff1189 0x58418746d18cf6) (w 0x262e0de84a69313 0x1c824c6c5230c35 0x26463cd898f8f06 0x1e0c36b499387da)) (q (w 0x187a4cac79b0daf 0x111c2314997887a 0x19f438f83ec9333 0x1df24cec4471337) (w 0xf6c24d499f92be 0x268e3c187809343 0x26963a787830f35 0x1d043cac7970f29))))) (q (q (q (q (w 0x1b7633d86dc934f 0x129a3a7c7830e9d 0x1e543b249a9934a 0x26b62cc862d1357) (w 0x1cea4d7c4130bf9 0x26c6375873b8e7a 0x253a4d9c43d0c39 0x26d630d861d0a92)) (q (w 0x12624dbc4fb0bed 0x52c07449b987ae 0x1c424ddc29f0546 0x2041b786890f1a) (w 0x26fe2b58565137b 0x1b4e36987970d45 0x1e5c3b249c181ee 0x27164ad86b89387))) (q (q (w 0x17da4e3c7950e65 0x141424949c989d2 0x27363dc800c9397 0x124a3a2c7830e89) (w 0x131c2f249cf864e 0x274e32a860093a3 0x17aa4eac2ad10ed 0x13042f245eb898e)) (q (w 0x1806329860093af 0x1b124ecc3270931 0x1eb400646c58f1a 0x69428281fa8f5b) (w 0x27762ac861a93b7 0x43a4efc7b10019 0x134c2f249e18822 0x27961fb85e693c7)))) (q (q (q (w 0xc3a4f3c51b06ed 0x134c2f2895792ae 0x19d43bf89d693d3 0x154c30d46758e86) (w 0x19de33b873693d7 0x150c1bb49ed88d2 0x106c28685fc93df 0xc9c4c2849893e3)) (q (w 0x1e463c8874293e7 0x167c24689f58ece 0x1d0e4a3874293ef 0x27e61d083a306d1) (w 0x2424fdc1cb0545 0x27fe11d89fd8286 0x122a500c1cb0539 0xa1a501c4750982))) (q (q (w 0x1b341434a0584ee 0x7ea366c5d304ee 0x7260ce82670392 0x32503c40f0bf9) (w 0x28260ff820102f6 0x1e1233ac6751405 0x1d1c2f28a0b8cf2 0x1bfe3af86fe8e8f)) (q (w 0xd9c1b4832507a5 0x15fc31f4a0d93f2 0x28462a98618941f 0x26ba4e9c41913a5) (w 0x7440fe4a13855a 0xe2c1c48618942b 0x148c2108618942f 0x286e2a584949433)))))) (q (q (q (q (q (w 0x20ca50ec64d0bed 0x156424a4a1f8ba2 0x288e2a083769443 0x289619385590925) (w 0x242513c19f03f9 0xb7c15d4a298482 0x9bc0d282009457 0xb2c167885c945b)) (q (w 0x28c616787fc945f 0x242519c6470bed 0x270c3a54a35839e 0x7fc0bd82008e97) (w 0x28de2868a069387 0x28e616582c3108d 0x2084401864b1369 0x288a4dac815103e))) (q (q (w 0xfdc4364a238aa2 0x27ce28289f29477 0x187251ec3bf08e5 0x32c0844a3f886e) (w 0xbd414e4a418822 0xbec15c4a43839e 0x291e17c82a0948b 0xaec15f81431451)) (q (w 0x25ee4bd82be9453 0x18c2524c13f1451 0xbdc1504a4b888e 0x293e223886c949b) (w 0x294617d82fd0121 0x1872529c3f30bcd 0x15741bb4a558c8e 0x10f430f8a578a92)))) (q (q (q (w 0x296e17a82b894b3 0xa8252ec71106dd 0x6945104a5f85be 0x2986291861e9443) (w 0x296a531c5690b2d 0xbdc15d4a5b840e 0x296c0488a658226 0xae416f89e894cf)) (q (w 0x91c11e81fe94d3 0x21dc0c98910847b 0x29b627285ec94d7 0x179c26c85cd1229) (w 0x171c3184a6f8bda 0x16fc3194a718b86 0x175425346338c6a 0x2641a9463588ea))) (q (q (w 0x2541874a7386aa 0x132c49c4a75812e 0x29de2ec82e90ad2 0x162412482430571) (w 0x13e419f4a798a36 0xee42cf4a7b8686 0x6fc3364a7d84c6 0xa4414780dd0382)) (q (w 0x29fe23a8488837f 0x2a062b484470c65 0xdba541c5d11025 0x1792333c6670e1e) (w 0xfec409470f8b9a 0x2a1e54185e4950b 0x2a0c2f383f71025 0x16419483669513))))) (q (q (q (q (w 0x9ae13580909517 0xd0c546c32706c1 0x130440d88170792 0x20443d38819098e) (w 0x2a3e1f98815097a 0x124c2a6853f06ed 0x15ec2594a91864e 0xca40068377039a)) (q (w 0x2004031836b0646 0xf24548881709b6 0x205425e88110f4e 0xffc3ef8a8f07e6) (w 0x27cc0d38498951f 0x138440b8801064e 0x1e9c547881b09a6 0x15ec25849f3897a))) (q (q (w 0x27ce4f98812951f 0x179a548c5cd0bcd 0x2a1c54489f31506 0x2a0e2a5861893e7) (w 0x20842bf833f0961 0x20443d38a851522 0x206426f881b097a 0x2a1c4f9880d099a)) (q (w 0x69c198849893e7 0x2a1e27589d8950b 0x314332878b0d29 0x240d840c5800a) (w 0x1e5c38f41ad835a 0x6f426881e48363 0x13140de81e28d2b 0xac01682928e3f)))) (q (q (q (w 0x215c27b88229513 0x123423a81970326 0x17a2549c4bd090e 0xa3a54ac5d30802) (w 0x17b254bc5dd037a 0xecc1ab4a99880e 0x10042f64a9b89c6 0x26060b48980953b)) (q (w 0x1a9a54fc20d0451 0x1cf43554aa192aa 0x17b407b87870d57 0x45e0a381169547) (w 0x1c52552c0750455 0x1cb4338c36f0ce2 0x2a9e0e5829e8e2b 0x4ba554c50b0b79))) (q (q (w 0x13342f443938726 0x2ab62e7891c9557 0x2abe15584190bf5 0x17da558c04901f5) (w 0xb7c14f4ab38a02 0x2ade01c81e8956b 0x1aea55cc475090d 0x1db43544abb8f22)) (q (w 0x2afe07d8abd8d7e 0x11a2389c71306dd 0x255435e4ac18766 0x2b0e0f4830f12ab) (w 0x1252562c6551215 0x1e0c35e4ac789ce 0x2b260e8829e8d7b 0x17a211cc2390425))))))) (q (q (q (q (q (q (w 0x1e2c343496392c6 0x1afa565c0810e32 0x282c35f46798cf2 0x282e03a82288d7f) (w 0x2512566c4f50bed 0x19f633e85df01b6 0x12924a2c2ad12c9 0x2b3e19b896588ea)) (q (w 0x1ab2344c6890101 0x250c2f6467b8cf6 0x1e0c35346ad850e 0x250e2018ac08d4f) (w 0xa42568c3370951 0x26ea569c0db0bbe 0x64c5024ad58396 0x35c069866c95af))) (q (q (w 0x1434031836695b3 0x27b43c04adb8836 0x2b761d985ed13db 0x1e3e3c789470bcd) (w 0xa8c150824513f9 0x27f61da8356928f 0x298256fc5d111fd 0x2aec2444ae18842)) (q (w 0x2aee23a84c50e3e 0x2b8e0c984d703d1 0x17f42fd85070cbd 0x1c5e38b836e95cb) (w 0x10f4573c41d07c5 0x1806284860095d3 0x23fa575c95f0d71 0x192576c8950bbe)))) (q (q (q (w 0x40e054801d0206 0x19de23186770e41 0xd4c1f581b10e05 0x12c2390c4c9066e) (w 0x1dec3414aef8afe 0x2bc606883ee8d07 0x1e063c087830ed1 0x2bce2e884d30bc5)) (q (w 0x1237ac77b0de9 0x4ba332c78b0cca 0x18c257ac07102d6 0x110c1f54af78c06) (w 0x2bee105818095f3 0x2bf60ce820b0441 0x124a57fc51f0421 0x13842f24b0189fa))) (q (q (w 0x2c161d9859e9607 0x2c1e1d383a10b75 0xfbc584c1b10ef9 0xc040484b0b8bc6) (w 0x133c4654b0d85fe 0x133441c4b0f905a 0x20da587cb0f09ca 0xfb2588c1970316)) (q (w 0x17345564b1381a2 0x16f41c789e6955b 0x39c51a49e78b76 0x12e251ac2a1053e) (w 0x125a58ac3a70746 0x15fc2dd4497834a 0x111c44f4b1789e2 0x221a58cc8a1115a))))) (q (q (q (q (w 0x2a5a58dc5d10ba6 0x64c42a4b1d84ee 0x2c861f384a8963f 0x1bc2346c75f0d19) (w 0x158c2ce4b238cce 0x2c9e2c1863e964b 0x26f2594c5630975 0x17a2595c44f089a)) (q (w 0x2ac0134b2d89b2 0x17ae2e785ea965f 0x1852598c193121d 0x180c38789499292) (w 0x2cd62be863e9667 0x1c3a59bc20d0571 0x2adc0884b3989c2 0x7da59dc0bb050a))) (q (q (w 0xd41524b3d8346 0xadc1104b3f8066 0x2d0e3ca877c9683 0x15d4388878d0eb5) (w 0x82c15c436f86de 0x9c413480908e23 0x17343c786148eb7 0x2bc4ff478f8c06)) (q (w 0x136c270890e93ff 0x2d1e0de81e4968b 0x125a4c05303ed 0x1a3404046698cd2) (w 0x2d2e23a84a68d1b 0x49408a4b4d8ad2 0x40e0188102969f 0x1a257fc24315fd)))) (q (q (q (w 0xe9422a40698062 0x115e1d2845688ab 0x16222c5c3a70b15 0xd40ee4589874e) (w 0x76601a81d883bb 0x76a2c3c3a70b0d 0xcc07541db806a 0x3a601980e881d7)) (q (w 0xf4a1e8c3a107a1 0xc403343d38742 0x196018806480cf 0x38a5a8c2f90c89) (w 0xac07240e38056 0xeee1cc83ba81cb 0xcea19cc02f0671 0xbc19e433b805e))) (q (q (w 0x12e014804a867b 0x13a026c0290099 0xc4418f404f8052 0xc861888320863f) (w 0x15e2228c39d08a1 0xe7c2ba4579873e 0xef61cc83bc8aeb 0x7122bbc39f0aed)) (q (w 0xac07041c5805a 0x70e01681c281c3 0x28b20e3c02d038d 0x130453f4a2d89fe) (w 0x2a7e2a48a9e96a7 0x24da545c4111515 0x173c4eb49378bba 0x2d562e789d093af)))))) (q (q (q (q (q (w 0x29224bfc02912fd 0xe9c53c4a49811a 0x2b7626f8adc94f3 0x24d21b7c39f06dd) (w 0xac56c49358bbe 0x1c862ed872095b3 0x28d24f3cb0713cd 0x176c0df4a35854e)) (q (w 0x146c2d18588837f 0x19bc00246378c6e 0x19be3458080800b 0x202343c6870101) (w 0x1a4c05040818d1e 0x4f6357813c8143 0x172a28cc7570a31 0x1de42e5468b8eee))) (q (q (w 0x14663cb85188b97 0x1d42347c76d0e11 0x1db43b546938eda 0x2863b680a08d5f) (w 0x1c92384c73d0e15 0x1e0c383470b8e7a 0x1a2e3c1868a8e0f 0x4f2361c6ef0d85)) (q (w 0x1e2c37c413d8dde 0x1a1e3c586868ddf 0x1b7a34bc78d0d2d 0x1e3437946df8f1a) (w 0x1be63c6872a8de7 0x2972334c78d0cd1 0x1dec37e47258f1a 0x1a663bd86988dfb)))) (q (q (q (w 0x1aca34fc77b0d3d 0x1d7c00246b38ef6 0x1bde39886f6800b 0x1a12040c7310101) (w 0x1b8435b46858dc2 0x1b2e37086ca8d6f 0xcea19cc3130671 0xc4c19e433b8626)) (q (w 0xce61cd8338867b 0xcf219dc39b0675 0x1f14006433d8736 0xd061d183408dc3) (w 0xd0a19fc3a3067d 0x92431b43438746 0x1cae01b800c8c6f 0x29ea398c7c30019))) (q (q (w 0x1ef4006473d8746 0x1d5e3d3800c8ea3 0x323afc7cf0019 0x1ed4006476b8f92) (w 0x1dde3d1800c8edb 0x323bcc7d90019 0x1f44006477b8f9a 0x2260448a488f07)) (q (w 0x26d23c5c40115b9 0x27bc113478d9022 0x82c37080908f2f 0x9dc14747a3840e) (w 0x1ed613b82908f4f 0xaf23dec0eb020d 0x11dc3b947c38226 0x1f2602980b48ee7))))) (q (q (q (q (w 0xaf23e7c2f90571 0x19aa3e8c11305ee 0xb0213dc27b04fa 0x10043f542c185f2) (w 0x101c46349b5880a 0x1fc24dac9b50fe6 0x1faa4f7c3fb080e 0x235a4c3c9ef130e)) (q (w 0xffc3f949ef87ee 0x2d2524c92d11e6 0x27bc46d4a5d8796 0x942af822a93df) (w 0x72c0c0455f8662 0x11b253dc20b033a 0x148256ec4730c72 0x149c4de4b078b06))) (q (q (w 0x1c41104b5784a6 0x2d6e0a380ea96b3 0xa3a5aec5830961 0x63c0f44b5f8bb2) (w 0x2d8e27785f696c3 0xb444234b658ca6 0xb144044b67858e 0x167a5b3cb671006)) (q (w 0x1a4419e4b6984b6 0x6140f24b6b8736 0x1af43b44185836a 0x2dbe12c859e96db) (w 0x2dc636d870b07dd 0x2a6a5b9c4410c81 0x167a5bac0490806 0x13bc2fc4b778a46)))) (q (q (q (w 0x2dee1d789bc96f3 0x15d25bec68f0d51 0x1c325bfc0810ec2 0x254442c4b818d86) (w 0xf40f24b83909e 0x12427181e8970b 0x111422589bc970f 0x2e2e27a84b29713)) (q (w 0x1da25c6c4750951 0x13145c64b8f8e0e 0xcea5c8c5dd037a 0x18ba5c9c66f0dfa) (w 0x17f25cac5d50ad2 0x175c5254b9789ea 0xc5c19a83529497 0x148c2b184930962))) (q (q (w 0x1a3c357859f0b3a 0x2e6e2b387249733 0x2e761da83ab1711 0x2e7e29185630b31) (w 0x96429983b313ed 0x2e864c883ea93ef 0x91c2c44ba38c5a 0x221a2c4c4b1096e)) (q (w 0x183c5ca4ba59496 0x2ea62748494974f 0x76a5d5c60f1495 0x1cec3b74bad848a) (w 0x2ec64fa8598975f 0xdda5d9c1b10d45 0x55c40a4bb5910a 0x52c0744bb782c2)))))))) (q (q (q (q (q (q (q (w 0x12225dcc29f0546 0x21ac1bb4bbb831e 0x210c2918bba977b 0x183c1718a4a977f) (w 0x155c2a28bbc9783 0x1c163c887049787 0x1c625e2c3550916 0x12225e3c3bd0cce)) (q (w 0x2b8a5e4c475098a 0xbb43374abf957e 0x1a4c3674bcb85d6 0x1b8c3ca8632979b) (w 0x2f462b184b0979f 0x62c58f4bd3866a 0x6cc06882a4963f 0x2c8e591831e97ab))) (q (q (w 0x16625ebc5450c3d 0x6cc2594bd99356 0x175c47d4bdb83c6 0x132c2b489ac97bb) (w 0xc942758492935b 0xc961928b0097bf 0x2c062b385250b31 0x2f862ce845d0c65)) (q (w 0x2f8e29284770911 0x164e23385930c65 0x2f962b485d50c59 0x2e5a5f3c6b3038d) (w 0x2ebc2ce4be9882a 0x2e9e1718ba697d7 0x2ca25f6c5310e25 0x1a2c3cd4b298366)))) (q (q (q (w 0x2fbe2ac861e8d17 0x18ba5f8c83106ed 0xebc5cd4bf38ada 0x18b25cdc59f0b32) (w 0x18c25fac39f073a 0xc3a09ac133026a 0x24525fbc25d02ba 0x238a5fcc85f17de)) (q (w 0x119a5fdc8d90cae 0x17b25fec399073a 0x255e270825f12ae 0x16725ffc559121d) (w 0x2412600c399073e 0x242a601c64b0c92 0x242e60189230cae 0xa6015802901f1))) (q (q (w 0x79a601c47d0951 0x1a22009c1e30026 0x2e6e2cf8b9b0772 0x1222602c60d0c61) (w 0xbc43444c07830e 0xb7c31f4c0985e6 0x30362a48bbc9817 0x152c42a4c0f8aba)) (q (w 0x154c5ff4c1190b2 0x243c46f895097ff 0x2396472837692a3 0x2392609c54b0aae) (w 0x2542472c5530aba 0x23b41bb49519826 0x305e2b18520982b 0x167c11a8acb0775))))) (q (q (q (q (w 0x2f540f34acb8b32 0x7a40bc81e697ab 0x306e03980269833 0x307601e819503d1) (w 0xfba5eacbd501f1 0x15445f84c1f8362 0x308e2ac88229843 0x1eca603c479180d)) (q (w 0xe742304c259512 0x1c542164c278732 0x1c562b3862e885b 0x2a5a614c09b01f5) (w 0x7542594c2b84fe 0x113c19c4c2d89e2 0x30be38986fd137a 0x1c946048bf31379))) (q (q (w 0xa2e14581e697e7 0x18f2604c1b3053d 0x11dc2434c318afa 0x8d411881e29867) (w 0x30de5a18630986b 0x21ca61cc4771775 0x2b4a61dc86709ea 0xbbc13f8bab132a)) (q (w 0xee41d789be85df 0x16724cac59f0b32 0x1c2c36d49bf9356 0xf2420a8472987b) (w 0x91c0ec4c3f8cb2 0x14ee29d8bba848f 0x1e541f58bd30c59 0x18b25e9c5d70362)))) (q (q (q (w 0x218a620c5d7088e 0x6f40f34c43859e 0x311e4d58596988b 0x180c2b485d50c5a) (w 0x1d4c38583ea9893 0x17740de84a91897 0x2a5c61e83ea989b 0x17742688c4d0b92)) (q (w 0x313e38583ec989b 0x63c55d4c518db6 0xc7c379868098a7 0xa0414186688d03) (w 0x9642998aba98ab 0x3543364c57831e 0x14b461c4c5981b2 0x30e62e3862e8a5b))) (q (q (w 0xce262dc6930db1 0x129c25281bb0d22 0x317637e87128d23 0x6cc55a4c5f8672) (w 0x318e18b836298c3 0x17dc27785070681 0x9cc1354c658cb2 0x319e0bf821084d7)) (q (w 0xa1a634c7110ef1 0x8fc63341998332 0x19a437d833898cf 0x31b6161887898d7) (w 0x310a637c6af0dd1 0xb244314c438592 0x286e27f8a1a98e3 0x2292639c54b0c35)))))) (q (q (q (q (q (w 0x257c2544c75896e 0x6840d4800c98ef 0x31ee12f8b8698f3 0x17ea347c68f0e71) (w 0x2ebc2cf4c7d8c8e 0x7a455e80f898ff 0x320626e8049157b 0x320e21986550c39)) (q (w 0x1d4a642c6470c7d 0x25741874c878e16 0xcdc6264c89952e 0x253e44e894e989b) (w 0x2b62645cbb307dd 0x27644514c8d926e 0x324620785f6991f 0x3da649c40f1131))) (q (q (w 0x119a64ac3ed1766 0x1cdc2ce830f0c56 0x1aa435386af0dce 0x1241d984e301f6) (w 0x253a64bc16104be 0x253e30d861d0a92 0x227a64bc403192d 0x102c2fd4c99866e)) (q (w 0x5160a284569937 0xdda64ec6c3170d 0xcdc60f4c9f8a92 0x328e16588629943) (w 0x314a652c6551935 0x102c2fb4ca784aa 0x327e64f861a9953 0x62c5d48559108d)))) (q (q (q (w 0x104c3f44cab8306 0x32ae65588a2995b 0x1224657c19310c5 0x312e62584a49963) (w 0x32c2659c74b0949 0x2b3265ac7670f22 0x28e44314acd881e 0x16624a7c94f196f)) (q (w 0x138c2ce4cb98a66 0x110431e4cbb8766 0x26c64d8830e997b 0x18fc22082df08ce) (w 0x25743da4cbf8c7a 0x32cc2ce495d861e 0x330e210861c9983 0x1152662c4f70bf1))) (q (q (w 0x6c41f54cc7829a 0x2f22665c7331993 0x331c31e4bc98326 0x33364af84a4998f) (w 0xfb2648c5071921 0x2a02667c0db07f2 0x175c17481bd1352 0x117c2ce49a98ad2)) (q (w 0x1e7437686af061e 0x15a45408cd18f42 0x302660484a699a7 0x11d42eb8cd58d26) (w 0xee45bd4cd78ad2 0x1d944af8c0896f7 0x182c3068b7b0b3a 0xbac66b879d1882))))) (q (q (q (q (w 0x21f466982df05da 0x11d42b4825f1352 0x143445188a51052 0xfd444c850109ea) (w 0x225c44d889f0bae 0x12f445688a10f6e 0x140423a88a29353 0x1ee419a8341094a)) (q (w 0x17f2604c8a5097a 0x191c45383f31352 0x26a6641894f0ca6 0x2a04669c3371741) (w 0x22b4450889f1632 0x1a4c53b882899af 0x1e843ce85030dba 0x171423a8b951146))) (q (q (w 0x335c44c4cd985d2 0xba42ec8c831352 0x229c32388ad114a 0x2e5266dc94f0ca6) (w 0x1b743cd8a970b8e 0x6f425387550e9e 0x336466d850d1052 0x12f445388a50ad2)) (q (w 0xba42ec86530bfa 0x33664a78647115a 0xba466dcb190c65 0x2b5c4314cdd915a) (w 0x1fa40a7810b0176 0x1bb43688989061e 0x338629889bc99bf 0x119c2cf815502c6)))) (q (q (q (w 0x34466f873f0ee2 0x171c311860d0522 0x17643db88971136 0x159c2b6825f05d2) (w 0x1bf419e8a9a99c7 0x2fcc54dc713008e 0x1c343b8859f0a62 0x218a386c3b30bb2)) (q (w 0x1c3466f80d10f6a 0x18c4525844b088a 0x1edc44b889b19c6 0x97c1d982e90bb2) (w 0x30144de470d8ace 0x14c40aa81631712 0x1abc371859f061e 0x159c38686d912b6))) (q (q (w 0x225c44d8cdd0ada 0x22b417485d90f6e 0x228444c83b31146 0x1b7c16e470d84be) (w 0x1ed42b685330d12 0x167c0aa815b02c6 0x1abc18780d10b3a 0x1e7437686dd19be)) (q (w 0xecc12f870d0f42 0x13dc45188991052 0x336424f84e909ea 0x1edc44d85d905d2) (w 0x22b445388a10c22 0x194c2fe84bd1352 0x1c364a786471906 0x2cec020827b050d))))))) (q (q (q (q (q (q (w 0x14cc16e819315c6 0x1b7c44c83b30b3e 0x2294337868909ea 0x225c44d85690ada) (w 0x318a13dc4bd0f6e 0x64c571848b0072 0x175423a88631812 0xea444c84f5114a)) (q (w 0x58c13d859d1976 0x1fa40a7815502b6 0x1a4c3578989061e 0x1bb436886c30f22) (w 0x12f43d087990f3a 0x336c456427b84be 0x2dac18c835285bb 0x44236fc4471712))) (q (q (w 0x2cee1ab80390196 0x148c5f9c319090d 0x1714306861f137a 0x108459d833d1496) (w 0x1c1c39d86df08c2 0x1d9c3b4876f0f22 0xecc32388ad112e 0x53c4a78653114e)) (q (w 0x56c40481610fd2 0x226c0b1866f0dfa 0x320c45081550f6e 0x1834525889e980b) (w 0x30142cf8531137a 0x159c12f84bd112e 0x229427a88990766 0x15b43db81630ad2)))) (q (q (q (w 0x17f4308827b05ba 0x22b432988a71352 0x22840aa894f0c8e 0x26f2602c89b1906) (w 0x2a6c36f4c098c1a 0x14c420f84470896 0x1cec2cf846908ce 0x1ba437587070d5e)) (q (w 0xecc602830f0dce 0x159c45284f51132 0x9ec16e85690ada 0x18443db88971136) (w 0x12f44d488ad1142 0x97c3238c830bfa 0x9ee4a78653114e 0x229444c85d519ad))) (q (q (w 0x228c274850105bb 0x26a445688a704f6 0x191c64186530bfa 0x27d4243427b929e) (w 0x11d4298831914c6 0x143416e49f58766 0x229c13d882909ee 0x194c2fe89a9115a)) (q (w 0x9ee4a786471906 0x1abc233830b0b39 0xb763cf879d0e76 0x58c1318beb08cd) (w 0x97c64c8cc094c7 0x27d445185031052 0x183453185c5137a 0x226c16e862d0c16))))) (q (q (q (q (w 0xbb425e87b7112e 0x17542b483b305d6 0x26a445388a11632 0x9ec64186530bfa) (w 0x27d64a78647115a 0x149428c8c070405 0x1b7c36284770a5a 0x218a101c3b30d12)) (q (w 0x1c1c101804715c6 0x1d9c3b486c30f22 0x18ac65d87650ee2 0x1edc44b889b0c4e) (w 0x80e12f82eb05da 0x18344de853117e5 0xcf462085c50c16 0x56c3f488091676))) (q (q (w 0x1bf4233814f02c2 0x2f2c3c887070e76 0x298c3b387690ede 0x225c44d8cbb05ba) (w 0xecc17582ed0f6e 0x2e4070451984be 0x43a05cc77507da 0x71c06881e70072)) (q (w 0xcf405c847907da 0x56c3f488091676 0x1cec233814f02c2 0x1dbc0d886c30e0e) (w 0xbb43b287710ed2 0x189412f83b305d6 0x1c3410185190c52 0x13a445184f71052)))) (q (q (q (w 0x17f425e89f5114a 0x228432988a71352 0x1acc34f86fd1906 0x1edc13d889b1796) (w 0x2e64a78647115a 0xfb43f480d1021d 0xcf401c8049029e 0x1cec1a9835908ce)) (q (w 0x1ae436081b10e12 0x120424181c703c6 0x38635986fd08f2 0x227a19ec30904f5) (w 0x122c0f4834915f2 0x1cfc0d886c3195e 0x38419e84670e66 0x2e42cf8531137a))) (q (q (w 0xbac17688970f22 0x18a42b3825f0766 0x20a438682030a32 0x229427488a309ee) (w 0x26a42fe84bd13ea 0x320c4508653114e 0x1edc13d889b1796 0x2e64a78647115a)) (q (w 0x1d9c2308ae10b3d 0x97c1d980b90e6a 0x228c27b88290406 0x9ec4fa88a509d2) (w 0x22844d485fd097a 0x22b432988a71906 0x167a05cc94f0c8e 0x1abc0f48359090a)))))) (q (q (q (q (q (w 0x1cdc39c86c30e0e 0x58c02384670e7e 0x20a412f82030172 0x229427484f71146) (w 0x229c45083b313ea 0x17f425e89a9115a 0x253c3238c830ca6 0xee453140b984f6)) (q (w 0x18346708cb081c3 0x1d9c31687910c16 0x225c44d859d05ba 0x22b417582ed0f6e) (w 0x229c070825f0c8e 0x320c450894f0ca6 0x18b466a879c8407 0x26b216ec5d50c1a))) (q (q (w 0xb745bd860b0a4a 0x1edc44b889b0406 0x21f425e89a91142 0xbac17682df0e1a) (w 0x1404451847504f6 0x13d445285d50ad2 0x1434414825f115a 0x320c2fe80b91132)) (q (w 0x253c32988a70c8e 0x33045808b7a8407 0x1bf44af83390eca 0xbac1768bcb0d22) (w 0x97c2ea856908ea 0x1bf42928bec85bb 0x33042ce8339196a 0x111c22282dd0772)))) (q (q (q (w 0x15a42ea825f0406 0x228c452882908ea 0x226428084f50a1a 0x17f425e827b0172) (w 0x22843db88971136 0x194c32388ad114e 0xc3a05ccc83129e 0x2ea2101c2eb04a6)) (q (w 0x125c423427b834a 0x16742cb825b0a46 0x320c3238b1885bb 0x18d4451433d929e) (w 0x6cc0e881a5114a 0x3102240c1ff0402 0x149444f89bd0c1a 0xc5c1c082dd1146))) (q (q (w 0x1edc44b889b06b2 0x167412f88290b2e 0x211c24080391926 0x97c12d887d1052) (w 0x167417482ed0496 0x1e544af80e10c66 0x1abc39b87070e66 0x1cfc37682030e72)) (q (w 0x29c414740e188ce 0x74443e85d905d2 0x64c45142dd8366 0x60c2918ba910c6) (w 0x20a412f81e30b3e 0x229425981b305ba 0x1abc07085630ad2 0x1ce44ad87950d86))))) (q (q (q (q (w 0x38623387330e7e 0x19cc5e5856d0c65 0x3022240c7010dfa 0xecc64944838c16) (w 0x18ca070c0e1090b 0xbac2b68253137e 0x18960b08cac8a33 0x229c450833d01c2)) (q (w 0x320c3298647115a 0x253c05c85ef1352 0x166c651853c81c3 0x94c319879d0d5e) (w 0x12da19ec2eb0ada 0x256c3ca82dd067e 0x1a240b184670e66 0x1ee43db889b067a))) (q (q (w 0x199c39287591632 0xd1445688971136 0xcf645288a10766 0x14a45d481a5108d) (w 0x31bc2cd45298a46 0x156413d453d861e 0x1e54620889e84f7 0x211c12d859b0eca)) (q (w 0x182c2b3852904f6 0x228c4528829067a 0xecc26a84c909c6 0x22b445388a10c22) (w 0x26a464186530c8e 0x3844a780b90bde 0x229213dc0b91926 0x1e54620856917a6)))) (q (q (q (w 0x119a19ec4450c1a 0xcf444f45298c4a 0x111424285290e66 0x191c45688a71142) (w 0x17bc4d48c830ca6 0x12da19ec94f0172 0x138c452882905ba 0x103c44c833f0992)) (q (w 0x1ee4399895b0f2a 0x194c32388ad114e 0x3844a780b90bde 0xebc05c89a90a52) (w 0x22844a78653114e 0x320c3238b191906 0x164418742dd929e 0x1cfc3ca86ed0c66))) (q (q (w 0x121423345298e66 0xbb422581550a52 0x38419e82dd04f6 0x320c45089a90172) (w 0x191c4568653114e 0x264c31940b9929e 0xa7c15182df01a2 0x2b8c0c18c8e81c3)) (q (w 0xaa4414886303d2 0xe407c80db10fa 0x1cec23383a906d2 0x1b9c37586a70d7a) (w 0x7a213dc7e907f2 0x1af435380fb050a 0x15a425888a485bb 0x1ce4357859d0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x22841b483a908ce 0x2afc451433d914e 0x28c09783270176 0xd8401080650152) (w 0x119c23183a90842 0xcf401c82dd0e6e 0x20a443182cd1012 0xc3c174887d0552)) (q (w 0xfe40b088a704f6 0x2b4a13dc8a10fd2 0x9dc17480db18a2 0x20a4154886310fa) (w 0x1fa41fc827b04be 0x9ee2eb88a71142 0x2e6c5bd838308c1 0x15b42b3860d137a))) (q (q (w 0x18cc525815502c6 0x1cdc3b4879b061e 0x6cc63a433d8dce 0x1b5c3a787a714ee) (w 0x2f44452448585d2 0x12143cd8a810c66 0x20a4431887d05d2 0x228413d82ad0556)) (q (w 0x17cc2f88653114e 0x175c6418b190172 0x253c32388ad113e 0x121621e8a6084f7) (w 0x117c40485918b3e 0x1b9c3b4830f02b6 0x21f41748653114e 0x22841fc87e90556)))) (q (q (q (w 0x191c45680b91906 0x3344319459b929e 0x1e9c0d984b30ac6 0x21f4174859b0dae) (w 0xfe43f482ab10c6 0x194c4538c831142 0x22b42eb80b90be2 0xfaa2cdc94f0c8e)) (q (w 0x226c19e8625931e 0x320c45087b7112e 0x22b42eb8653114e 0x1892313c94f0c8e) (w 0x64c65546258bae 0x2e443182a91052 0x1c9c2b186c317b6 0x10bc3068af91746))) (q (q (w 0xee41d786870e52 0x1cdc2338463059a 0x218c3f481610c4a 0x21f415482ab1052) (w 0x189c17482ed05d6 0x228430887b71136 0x2e42f88653114e 0x166c19a88ad0bae)) (q (w 0x2c643dc827b0686 0x227c641894f0c8e 0x30f41f8459b9132 0xfe406d82e90f6a) (w 0xaa43f4886310fa 0x166c12f8829055a 0x2c642eb827b066a 0x229c64188a1113e))))) (q (q (q (q (w 0x253c32388ad0ca6 0x129213dc8990172 0x32da2cdcb950b8a 0x226405c85f1144a) (w 0x229c13d84d71146 0x2572312c94f0ca6 0x36c29484670b2a 0xba444f8b1907f2)) (q (w 0x218c43e81610bb2 0x20a415682a90fd2 0x320c450827b0c4a 0x191c4568653114e) (w 0x1cfa13dc0b9129e 0xba423387b50dba 0x218c43e816101b6 0x175c15682a90fd2))) (q (q (w 0x18cc4d58cba8b2b 0x6cc25a85630c4b 0x1b5c45288630f4e 0x226c174833d19ae) (w 0x1ee419f87b7112e 0x138c12f85d7068a 0x2c641fa85951052 0x228445683b3113e)) (q (w 0x18a616e87368c4f 0x1fa40b0804908ce 0x189c43e82ab10c6 0x1654414825f09c6) (w 0x22b444f8b1907ea 0x1ed22cac8a10766 0x165413d46279382 0x191c45380b90be2)))) (q (q (q (w 0x2e6641894f0ca6 0xfc213dc3b308cd 0x7541524595990e 0x1a4618b84868c6b) (w 0x322a34fc99107e1 0x1a7c57b46c58bb6 0x17144a485e28d3f 0x15a456746df8b82)) (q (w 0x12fc5a6470d8bae 0x17542b489648eb3 0xcdc1ab47b7897e 0x15ac66047b98992) (w 0x12aa43ec4c9066e 0x13dc25c48978366 0x15b42b389bc8973 0x2e462188aa8acf))) (q (q (w 0x132c2b5859c8173 0xbac17689bc914f 0x135c0c981e29293 0x263e27d85f8929f) (w 0x26a624385c50c29 0x17e24d5c2a91989 0x270615489bf8a06 0x27d6297819314fd)) (q (w 0xfba512c2a912b1 0x110c4de4a63866e 0x332c2304a7f8892 0x196427d85fe9537) (w 0x2b3e27485fc957f 0x6f434a83490951 0xab44df4b3b8bba 0x2d3621083e2937f)))))) (q (q (q (q (q (w 0x140c2fe4bd3862e 0x121c382835297b7 0xab42098bda8e0b 0x2fb606583e297d7) (w 0x28725f9c64d1921 0x15a45ec4a1d8a0e 0xa2c07c4c05972a 0xd62145c67b0d86)) (q (w 0x17da5c7c59f171e 0x271414a4c098c9e 0x2f643174c3d83ce 0x18c44e3846297b3) (w 0x31d633d87a098c7 0x321e0b08a4b01f2 0x2a405589e7187d 0xd841b4802100ca))) (q (q (w 0x279e20a86590792 0x12a261fc4ef15dd 0x1b7434982930b92 0xfbc2ee87270e46) (w 0x177406d83fd066e 0x6e40da866c8e47 0x322e19b83f08cdb 0x2d5e131853516ad)) (q (w 0x3012647c56f1379 0x9bc2da4c93897e 0x328e12581fe9933 0xfaa655c99f0955) (w 0x133c2f24cad866e 0x2542334caf8b9e 0x139c57740958132 0x25c04c859e9963)))) (q (q (q (w 0x32de2a0861a996b 0x187a0f6c1ed06c9 0x1232660c43f0aa2 0x139c2494cc58326) (w 0x33461f6889e9997 0x129a507c649141d 0x19ba66ac231045a 0x192430c4cd78d66)) (q (w 0x4440a0810c99b3 0x33762bf84b299b7 0x252a50ac2a71429 0x1d0c2444cdf8a46) (w 0x1994378831e99c3 0x298424443818702 0x339635f85e899c7 0x11142304ce783c6))) (q (q (w 0x47c2344ce9884a 0x337c244411b8236 0x33b620285e699d7 0xa8a677c3b308c1) (w 0x11142314cf183a2 0x2fc1434425884a 0x60213ec19304fa 0x3ea679c241048a)) (q (w 0x288a67ac0490806 0xba461b4a2391d2 0x2e8a67bc5cd1522 0xfd42238c4b0b8a) (w 0x17f25d1c3370bae 0x940064c4b89ee 0x146c5d4849319f3 0x12dc2c484b103aa))))) (q (q (q (q (w 0x20441bb4cfb89d2 0x67c39584b699fb 0x106c4dd472b834e 0x74425b8037067e) (w 0x7f24ddc4f70bfa 0xa8a67fc1f90156 0xfc07d4d0183aa 0x10441f14d038186)) (q (w 0x51c0744d058196 0x341e0b08cf4828f 0x342623a84bf094d 0x15a46848c4f0ea5) (w 0xe9431e4c4f888e 0x17543ac4d0b874e 0x270e4e181dc8eb3 0x343623a84bf0911))) (q (q (w 0xd40ff4d0f8a5e 0x1b2c38b4d118062 0xa8416f8a809a27 0x313c3a780d10f36) (w 0x34562b485d71a12 0x34542b481b301c1 0x217a68ac5db088e 0x214268bc85d0c8e)) (q (w 0x191c4914d1984b6 0x1c641de4d1b9242 0x180c2978c928e33 0x34761c383d29927) (w 0x16c68fc1a70401 0xbac2b9862e9a43 0x6cc6844d238baa 0xb7c3b2829f12be)))) (q (q (q (w 0x14bc25f8c930b32 0xd92692c5d50ad2 0x166202dc05b0656 0x51c150474b8e96) (w 0x802694c2bb1a4f 0x34ae13680530346 0xbfe0e782ff053d 0x34b601980350545)) (q (w 0x32f2659ccb30b2d 0xbe431f4cbd8ac6 0x25864b084a49a5f 0x1ff4698c2cf0fc9) (w 0xa8c0a5829e9a67 0x34d622383ea8297 0x253618c831d1299 0x2b46261847515a1))) (q (q (w 0x11a269bc3b508cd 0x3269cc3b502c6 0x130c5c64d3b9a5a 0x34f60e684b2971b) (w 0x34fe26485691745 0x2f463ca8bd11881 0x1e546848c611501 0x14cc6864c6192be)) (q (w 0x34fc4364d41832e 0x3516525886c9a87 0x187430d838f1819 0x3526223827a9a8f) (w 0xa7a6a5c0cf13bd 0xcfa6a6c1cf05ea 0x13b425b433f806e 0x3546210861e9a9f))))))) (q (q (q (q (q (q (w 0x2ef26a9c44707d9 0x13e42594d558872 0x111c2228c5e9aaf 0x2d260d18b4898bf) (w 0x353a623cc470c65 0x347424e4d5983a2 0x16e282832b00b6 0x45224ec3f511f5)) (q (w 0xaec05a83950246 0x9400f82170436 0x34fc47a421780de 0x350c4334d1d9192) (w 0x356e47883769a87 0x1c8e0de84d10e45 0x357628486590bfd 0x2e3a550caa101ed))) (q (q (w 0x13241a94d5f8072 0x440624d618766 0x12240618380818b 0x1e4456b827d0916) (w 0x5dc14986d51282 0x22fc43d81af04ee 0x210448a81830fb6 0xe0610682be84fb)) (q (w 0x78a3edc7410915 0x194c4f548bf8d86 0x172e36e85ca93d7 0x358e265825f03c5) (w 0x29726b2c17f03b5 0x2fe44944a5d80e2 0x22a25fcc2cf0596 0xdc1a048a98172)))) (q (q (q (w 0xd0e01b83428683 0xdda39ec0370e79 0x22741bb4d6791d2 0x35ae42783769ad3) (w 0x304a5ffcbff1821 0x15244724c118a8a 0x304e2a58cca91cb 0x2e0a044c0830111)) (q (w 0xbc5b54b8391ca 0x31b61648c6c96d7 0x26ea192c54d0649 0x14146904ccb8552) (w 0x35b61548c4a9a43 0x31925a4c26d1691 0x141c4f34037806e 0x31962e889e493cf))) (q (q (w 0x1c326b7c5d30bc9 0x944453470d897e 0x229e0058ad484a3 0x251a395c4ed0e55) (w 0x132c4fa49479a5a 0x2b561ce8c5e93eb 0x2e2202dc1a700b5 0xe745954b89873a)) (q (w 0x26b62ea89ac9657 0x21f262cc02b18b1 0x177449c487d8bb6 0x317e2ef8cce9273) (w 0xfb2336c02d0cd9 0xe7453f4ccf8bbe 0x2dee1cc8b7a94ff 0x34d22b3c39f0acd))))) (q (q (q (q (w 0xe745ce4d718bae 0x2536188894c973b 0x27da2afc0230abd 0x134459d49f789c6) (w 0x313e2ed8c4e9677 0x2652617c39d185d 0x175c07049959802 0x2b2e6008aca81c3)) (q (w 0x2b5219ec4470679 0xcbc2af4ad58626 0x27de0c789f68abf 0x2b2a600c313185d) (w 0xab46ae4acb805a 0x15ec2904c2f8832 0x30526aec20d0a86 0x1c7a6b9c5550a86))) (q (q (w 0x1b743618a97060e 0x9dc0de84a90eaa 0x224c0c984c50bba 0x11d415682ab107e) (w 0x2b5c5e684a89aeb 0x2f3623a85dd037a 0x2f326bbc6dd0e91 0x2cec2454bcd898a)) (q (w 0x1b643c886790d26 0x17740de82930daa 0x1b560c9847504ee 0x1b4e07c86d30529) (w 0x2bea59dc4dd16c1 0x29c454b4afb833a 0x35e616f864096c3 0x23426bdc72311f9)))) (q (q (q (w 0x1b9c20786bd18f6 0x97c4ab8989124a 0x2bd40b787fd1212 0x35f61f98921029e) (w 0x35fe2a6853f1829 0xc0a6c0c507140d 0x52c14f81810482 0x111c1fa8c629b07)) (q (w 0x222a6c2c42b02b6 0x3926c3c91505d2 0x2a426c4c68d0d42 0x15045da4d8b880a) (w 0x363e30d8cc11b1b 0xae26c6c5511b19 0x81c1104d918a3a 0x18c411b862c9b27))) (q (q (w 0x365e039822a9b2b 0x2c0a6ccc5691761 0x1d144d184890b82 0x1afc5c34d9b89c2) (w 0x1d4235fc4e11532 0x21026cec0070016 0x27f26cfc83b1a7e 0x97c2bb4da1808e)) (q (w 0x20433487610026 0x18722bbc39f0d12 0x191c6d1c61b071e 0x6ac00f836a9b4b) (w 0x369e167886e8357 0x14bc2464da99212 0x36b616788709b57 0x25b26d5c7911b56)))))) (q (q (q (q (q (w 0x36ae6d586bb18f6 0x36ac6d7c2cf10e9 0x13744664dab9a62 0x138c4644db1921e) (w 0x36ac6d8cdb109ae 0x36ce16788249b57 0x35dc54b4dab9b56 0x224c48d848d04ee)) (q (w 0x2a026bbc8791226 0x20ec41c848d134e 0x36d641a8833106e 0x20dc41d84bf1071) (w 0x131426b89169b6f 0x2434265890e9b73 0xc126dbcdb71b72 0xb3c4364db98476))) (q (q (w 0x36f6167883e9b77 0x36dc6da4dbf904a 0x2e965d288889b6b 0x370643a8b9510e5) (w 0x20b44198d9f1071 0x156c1bb4d9f906a 0xcdc06d869e9b87 0x209c41c87e1088e)) (q (w 0x20d44168833107e 0x89c2aa87968d3f 0x148412483049b8b 0xddc15f85430292) (w 0x82c3268dc500ea 0x37263918d309b8f 0x37266e482cf10c1 0x23346e5c25f1575)))) (q (q (q (w 0x37266e488c91102 0x37246e6c2cf10e5 0x23d46e588f69b93 0x35f46e488f9110e) (w 0xf646df8071025e 0x68429184b707aa 0x2d64113818302f6 0x371c32f8a5100e2)) (q (w 0x17f416f820b0016 0x2426e3c5f9067e 0x2ee417a817b16b2 0x3726105800b0fa2) (w 0x371e52c82af1b8d 0x1e445408d0f1229 0xc3c37186e50f2a 0x369c6e5cdaf04be))) (q (q (w 0x35f46dd8dcf9b9a 0x2d40a781230242 0x60c03883d1057e 0xf461058b590342) (w 0x246a6ddcdbb11f9 0x24a44908dd19a7e 0x36ec6e7890911a2 0xf441c380b5029e)) (q (w 0x17dc19f84b71b3e 0x60c0bd81a10cbe 0x1c45ac82271b8a 0x1f3c3e882f50122) (w 0x2c00480691b8e 0xf4616f8a590416 0xafc6e3c1490121 0x6745ac80670392))))) (q (q (q (q (w 0x82c005800907a2 0xafc6798dc680cf 0x82c005819d16b2 0x92410f85208393) (w 0x524533830519e6 0x1c41bb8a51057e 0x87e105800b00ea 0x146c1e8c33f0975)) (q (w 0xf4653c83d09b9f 0x97c29e4dd394a2 0x97c4ae453d8766 0x21bc44480db0bbe) (w 0x36bc4b6853d0fe6 0x25760a78dbf1afa 0x23e4462853d1065 0x12ec2b1895d11e6))) (q (q (w 0x48417c83e3067e 0x2d40a782bf07a2 0x10ec1c58dd3070e 0x5ec2888dcf06ee) (w 0x371429184910306 0x72403482270442 0x82c005800900ce 0x19e10f82df14b2)) (q (w 0x11a4034c1611a65 0xecc2cf876f0e76 0x25b446841c987ea 0x24820e4c1c90923) (w 0x36a40e4853d9b5e 0xf542fe84bd1b76 0x2443ad826d055e 0x4bc09384210292)))) (q (q (q (w 0x27fc125821f14b2 0x148c00580670476 0x25762a38dc28393 0x20da4b6c20b057d) (w 0x35f62c68db109aa 0x2332034c069061d 0x370e41d87f91a0e 0x12441d98d7d0b3d)) (q (w 0x1ba435386af1b86 0x2ec6d480690dce 0x92c16f8a590392 0x1d6c11d809104da) (w 0x148c033896d0292 0x292a0e4c00b12ba 0x7541e844918c06 0x17e414b81809b87))) (q (q (w 0x1f3c32f8dc30a22 0x296410e895d0392 0x8ec048826d0416 0x2c4b681490eb6) (w 0x2e1c41241c980ce 0xb3c3f2887510ce 0x1ff26e1c6e70d7a 0x20fc468892118f6)) (q (w 0x370e37386bd1b86 0x29646e180691b51 0x244136824b05be 0x25b40a4875b0476) (w 0x8a40c180670016 0x19e10f820b0392 0x72641a825f1209 0x3712033c0670e21)))))))) (q (q (q (q (q (q (q (w 0x52410f800b0eb6 0x370e10582b9057e 0x29ec1368a511b71 0x87c0058dd395fa) (w 0x44414c8b5a9bab 0x8ec04880ab0212 0x197a6ebc14913fe 0x17da6ecc9670f9e)) (q (w 0x104c1e885110cbe 0x244c55d891a9bb7 0x21ca6eec83f1126 0x21c443088251576) (w 0x20926efcddd059e 0x24826f0c87504be 0x3784167883f04be 0xddc6e78ddf9bbe))) (q (q (w 0x376c5288af50876 0x25740c1817b1bb2 0x375c11382210a46 0x87c0a48dc31baa) (w 0x32c20982b9057e 0x2964105800b00ce 0x1d5464e87fc80cf 0xcdc0c9870d1aea)) (q (w 0x234449488fd1226 0x21e264ec25f059e 0x327443d88711926 0x373448d4c9d84be) (w 0xb7c29e8c9d1aeb 0x144460485fd1b7e 0x5ec1e84c098816 0x327610582270442)))) (q (q (q (w 0x8ec23680b30121 0x2c22b8c9d13fe 0x82c15c82bf0292 0x4bc06582ae993b) (w 0xbec17c85fb127a 0x373e21a840b0c9e 0x37560d0895d0451 0x29646e78c9d1811)) (q (w 0x87c6ea8dc3086a 0x82c033840b0572 0x87c0a48dd30016 0x82c00582b9057e) (w 0x2bf40f7818080cf 0x7be1058a37033a 0xa5c5ad8a41055d 0xf741ed812e9813))) (q (q (w 0x13d41a18363193b 0x2ac0598c09140e 0x33cc0c089ff0122 0xafc0a4800b0442) (w 0x82c15c821f03de 0xd0a604c067081e 0x376e1b5836309ea 0x24405580b3193a)) (q (w 0x2ae20789ff0476 0xd6e1ad84b30685 0x378e2918a671bbd 0x210441c84471891) (w 0x20d4419883f1076 0x11d406d827c9893 0x1ffc48e85df037a 0x9f644a891511fe))))) (q (q (q (q (w 0x246c2238569188d 0x248412f8ddc912b 0x167c6378068922b 0x24546d7825f1b52) (w 0xb7c5ad8a411b7e 0x1e542484a418306 0xb3c3b2886f10f6 0x372a623c25f0b3e)) (q (w 0x241448b87f902c2 0x2482623cc4718df 0x311c4848929112a 0x1f3c6ec8dbb1892) (w 0x12f46f18a5d1482 0x146c1ad83670976 0x376c1d4838706ee 0x375416f8dc314b2))) (q (q (w 0x30240bd818303de 0x52405582270a46 0x87c64e800b057e 0x19c207820b0572) (w 0x22566ec8dde86b7 0x1af437380691b4d 0x2906637825f03d2 0x246c54089a71791)) (q (w 0x24a443c89211226 0x22545208a5d9212 0x378a44acdb705be 0x10d42364a41815a) (w 0x148c44a8dba988f 0x290422b8c470072 0x60c055822706b6 0x87c6ea81ef1812)))) (q (q (q (w 0xae46e182bf0292 0x103c0058a590416 0x269c687489580ce 0x20ec42088390922) (w 0x20d44198837107e 0xb7c22b8c47112a 0x2ac113835b1482 0x37540f78c090306)) (q (w 0x370c15f8149043e 0x19c207820b0572 0x1d0244ac00b14b2 0x1f8468782770cfa) (w 0x20fc41d8839104e 0x19f64128833106e 0x36a40f4895500d1 0x19f448a8daf04be))) (q (q (w 0x294417c8dcf00be 0x370c52c8db7112a 0x60c0f78dd505be 0x2ac11385231812) (w 0x87c00582bf0292 0xe410580670572 0x18dc259435b86b6 0xaba44ac4f5159a)) (q (w 0x255652882f902d6 0x5b449e82f5055d 0x324a4d3c9550cbe 0xb3c43a8c3b1bc2) (w 0x19f46bb827d1b5a 0xd1432f816d1b92 0x36dc291818305be 0xf8c18b80091baa)))))) (q (q (q (q (q (w 0x269c50381230242 0x2ac113889506b6 0x30240bd82bf0292 0xae46e1821f03de) (w 0x2c52c820b081e 0xbe46ef400980ce 0x60c52c800904fb 0x370c0f78dd50a46)) (q (w 0x5240558227112a 0x30240bd821f0016 0x82c03382bf0572 0x29746e58dcc8013) (w 0x19f46da88408cfb 0x115c6dd846b1b52 0x17ec2fb895506ba 0x4841f183170012))) (q (q (w 0x22541ad814f0246 0x5ec05582270a46 0x37540f78c090306 0x370c16f821f0292) (w 0x19c20782b9057e 0x26105800b14b2 0x2ae301825f1809 0x2492091c2cf10f5)) (q (w 0x249c48c891f0156 0x3734055812283df 0x17943a18b528157 0x2ac487891706b7) (w 0x1d1c68640ab955a 0x2ac49089131236 0x36dc6df81ef155a 0x26cc055c2df04fa)))) (q (q (q (w 0x247c297892483df 0x10ec1ca427d9222 0x162c290837706bb 0x122c44983170f9e) (w 0x1dfc4ad8791163a 0x246c65784750efa 0xb7c297883f10f2 0x8ec04880b31b6e)) (q (w 0x9f429182270292 0x87c6ea896d1b86 0x9f6004800b0416 0x21c42c5c2cf1225) (w 0x82c10f8dd504fa 0x375400481ef0a7a 0x87c4d98dc30416 0x20ec598887483df))) (q (q (w 0x14f60c9858a84fb 0x159414a81310aed 0x24e449b81bd0506 0x257c3618861152e) (w 0x1df43c482f912b6 0x32bc23a887b13d2 0x21e44398c930b9e 0x14f43d7886510e2)) (q (w 0x20f2098cdbf05be 0x24c13e813114d6 0x884125823b0122 0x5dc6db81ef0306) (w 0x2c1058dd50012 0x26cc4b68dc30292 0x25b40a48dd3043e 0x25b2098c21f0016))))) (q (q (q (q (w 0x2bf4136823b1b8e 0x4ba0f7c21f0016 0x196c21a8add07b2 0x370c04880b30cc6) (w 0x27fc11d896d0292 0x2c10f8a590012 0x60c05541318262 0x89c1108dc50a46)) (q (w 0x82c6ea80090262 0x2ae10f8a5903de 0x148c098c1830911 0x1c420f7c2270442) (w 0x29646de40ab8156 0x73457d43d9904a 0x87e10f87108a7b 0x10842bbc0cb15e9))) (q (q (w 0x171c07986150fca 0x25a4147829503ce 0x1e243bf895b0d86 0x174c2f289e90efa) (w 0x21dc430887509b6 0x1e9a079c2cf10e2 0x24842e9894f138a 0x21e448989251126)) (q (w 0x524048875b01e6 0x8a4125852312da 0x5ec0e981d50442 0x2c1058dd50366) (w 0x87c1ec8a590012 0x1c4416f80ab0a7a 0x2ec21d812e81e7 0x224c58386cd06ee)))) (q (q (q (w 0x60410e81831b72 0x244c26d887901e6 0x2ac29e83d91baa 0x87c4ff896d0292) (w 0x2c00489250e22 0x2f820e9ca590416 0x10ec4848377182e 0xad45dc458b886a)) (q (w 0x1abc2c5812f0196 0x27a43be87850f2a 0x1f3c49485cd0e1e 0x249449084db03a6) (w 0x29640048dd51226 0x92c16f853d07b2 0x2ac0798181043a 0x25b40a4875b0416))) (q (q (w 0x2c388821f13fe 0xad45dc830483a7 0xc5c1918daa8b17 0x162c5838377072a) (w 0x6040c180cb169e 0x2ccc091458b8292 0x48e6d78dad0a5e 0x10ec0918b0706ed)) (q (w 0x2d142c5812f0842 0x162e16788768247 0x1d6c05981d30246 0x8ec4b681490122) (w 0x2c6ea821d13fe 0x14f410f83d90012 0x2ac07981810e22 0x11bc43741238416))))))) (q (q (q (q (q (q (w 0x2bdc1d4845d0882 0x1e6c210859f029e 0x2ccc12f89e90ed2 0x18842e6865b1b36) (w 0x2adc05a41d385be 0x1e241d4814f0d86 0x35bc3b4859f13d2 0x21846cd825f0ba6)) (q (w 0x74c43d87cf14a2 0xb7c52c82cf10e2 0x89c291858b168a 0x1c4407981810306) (w 0xf640918dc50012 0x87c6ea80ab0a7a 0x37146d7800b0416 0x74e105821f0246))) (q (q (w 0x7a405b80ef0189 0x1e244ad86c30f6a 0x35bc36689e90efa 0x1f3c449825f0ba6) (w 0x31626d88bd0fae 0xd341bd845d1595 0x7a42cf809d026a 0x18c412f830f129e)) (q (w 0x1abc0f78cc50b8a 0x1e5437686c30f22 0x1df43c4877f0f0a 0x31449485cd0e1e) (w 0x244c492892109b6 0x371429181d310f2 0x6040c18123044e 0xf6438882df01e6)))) (q (q (q (w 0x2452c80ab0a7a 0x87c6ea81770232 0x2f9c5e540098416 0x1da45f0830e8157) (w 0x170414740c58dce 0x36645e440f38b92 0x175c436412389ae 0x18d407f829e83a7)) (q (w 0x170c14640ff83aa 0x64c43941ef852a 0x271438f421d921a 0xc3c22f859e843f) (w 0xa566cc8d0c851b 0x21da1ecc13b01ed 0x1176438882509b6 0x11be0a58d4d0121))) (q (q (w 0x2ec231aca07067d 0x19f62998d41097e 0x18f2366c6471365 0xe9c1d288f10c8e) (w 0x243468e89008e8f 0x25b669f884a92ab 0x21424d3c25b1a32 0x350c4d3867d12da)) (q (w 0x96c33e496d8ad2 0x25b443788530cfb 0x195451f496d8ad2 0x28fe165884e934f) (w 0x23b4520c2cf10d5 0x235c06d87ee94b3 0xe841d2846d02da 0x29ae1ff88d694bb))))) (q (q (q (q (w 0x2ab61d383a30961 0x2ade14180d30525 0x2762565c33711ad 0xe9c3224add89fa) (w 0xb2c4354afd874a 0xdd452c8b831663 0xd6e260835a96a7 0x12425d8c2df0c89)) (q (w 0x2cc44274be185be 0x9dc1748b5e9663 0x2f9e25888e096bf 0x235a602c06313f1) (w 0xca40324c0987f6 0xe84207836113f2 0x7924fcc3a3010e 0x10cc2354c178326))) (q (q (w 0x31be0d984ba9893 0x1dd2649c5d111ad 0x68c6cb477588ea 0x34360de81ee993b) (w 0x34661478c6f11c1 0x2ec61d283a71761 0x347602686830cdd 0x2d4e67e8b53132d)) (q (w 0x2a9a6a0cad311ad 0xb344354d77854e 0xdd41b88b531b2f 0x366616788ec96a7) (w 0x29626d5c3371185 0x840324a5996a6 0x31446d4b5386c2 0x1b5c67e89a70f36)))) (q (q (q (w 0xb3c58e82cd11da 0xdd41b884cb0ad2 0x36d61748a5904be 0x23b46dcc9b319f9) (w 0xdd41b882cf059a 0x36e61668db89b7b 0x762556c4e91559 0x370e25d82b902fe)) (q (w 0x2ebe2cf8baf04f5 0x3126decdbd10d5 0x365c67e40c58f36 0x230a6cbc37106ea) (w 0x34fc4614acb9596 0x2964556850111c2 0x1ce43578590955b 0x29641d9825f1b2e))) (q (q (w 0x16466de865511b6 0x148c4a78c07038d 0x187c35e87450d66 0x554210833d0cde) (w 0x119c230830902c6 0xecc1fa85190b22 0xe5c47084f51186 0x12f414488b30f82)) (q (w 0x237c52c825f088e 0x36f432a88db155a 0x1214091459190d6 0x97c6cb886b0b22) (w 0x236c55688df14b2 0x23b42fe8dbd0caa 0x23b2242c2ab1482 0x23c43238b511886)))))) (q (q (q (q (q (w 0xe941d384850b23 0x3662242c4131b7a 0x21ac6de88db0caa 0x124314827a9b2f) (w 0x18a60b0825f09c6 0x27e44618d3f17cd 0x29641d183a70bde 0x365c2428dbd03be)) (q (w 0x21ac3148a5897cf 0x111c24287ef07f2 0x2d4c5064d999b2e 0xe8c04383a1155a) (w 0x283622c8a590b1a 0x13d44708d1514b1 0x283446f89f90be2 0x77c5f38d991186))) (q (q (w 0x1fbc6cb83f91b7a 0xe9c2c888d7090a 0x22a2242cdbd074a 0x36d447082c31b86) (w 0x23b432388f1060a 0x21ac24288851482 0x2341d385e11b7a 0x12160ef83a3011e)) (q (w 0xe8c1d38b1d1a31 0x9dc24288e90ba6 0x17943be895b1762 0x23a452c84e10ba6) (w 0x27bc19e4591890a 0x164447882e911ae 0x22cc3e0839708b2 0x174c2f289a304be)))) (q (q (q (w 0x12144748a5909c2 0x1cc064812e8b23 0x1c4421b86e113f3 0x1fbc0a7884f19fa) (w 0xc3c16582cd1ad2 0xba416183051a82 0x2341ba83710c42 0x9dc144825f011e)) (q (w 0x1e24376877d12b6 0x296427085d30bca 0x342a047c48511d2 0x236c04788f10c96) (w 0x23e43588ed0b22 0x29642c686611b71 0xdc416f8afd090a 0x235a2c8c86b06ea))) (q (q (w 0xe9c5a888f1067a 0x22cc3e08397074a 0x17b42c889a311b6 0x296412f84e113de) (w 0x21aa2c8c48511d2 0x1644370c89d0586 0xf8c08183628b23 0x53c4f488df064e)) (q (w 0xfec461843308da 0xe841d283f311ae 0x296412f81df0746 0x27be2c8848511d2) (w 0xe841d2843308d9 0x27bc4ab840d029e 0x23c42e6859114b2 0x23a41d383a516a2))))) (w 0x9ef890a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(4,927844339186688157),(9,10920940892388331929605),(20,1261056276323049479),(27,1121528813467664583),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(45,594280438125202146881805877381),(50,756688309946753156),(51,75263233230391775883190429),(52,11807051197849604177968),(64,14942214005766452543494),(68,12550676639),(71,113807775424553),(74,12986944728738331500553),(80,128451320029296518781566984),(85,21103563432002800655364979981595836422),(92,16711630906),(98,1039908020563951809190045401136),(112,455617248938158360551316193367),(113,10256777031044749778962),(114,10256777044239291965458),(116,10604445847),(117,12215107735),(121,1396170314471628838),(127,8523251546599267180693),(129,92369782481033),(139,12483518615),(141,12986944725439259844629),(145,314470926117851349310339678249),(152,13134824933800324931682),(154,14093884496544901898271),(158,130869688240410236721250326),(162,17047478433),(163,10403119255),(165,101167352037535),(194,89464347821972611783745544),(204,11363649242107861958661),(213,4706053881015717916512963284738210),(214,125355869667493),(216,3383639),(223,3456755716564354659121853755961995210138894340),(225,10846928735012546469922),(226,10847144907794660253730),(227,10847144912193109418018),(228,1080987067146305585),(233,8523800628),(236,819750800968704162),(237,1035923583082487970),(238,1035927981531652258),(246,574467049787519346391219757221),(247,1396149973036613654),(257,1441221707330609184),(267,34564086254850299881791036889486205061),(270,1035953265466220581),(271,93997782959210404656783396),(284,1053944579265757355),(286,8818588603513530818696),(291,1076460377775333538),(296,13577312601638340780073),(309,8892258482369363951750),(317,106389641527148872540430368),(318,1080989266169692197),(325,71946574860353840919886549875855400968),(326,7464719049925096728649412895031344),(330,314470926117855854012699901988),(352,1148520721598988442),(366,8539151961263848210167951115100168),(375,4685909891718796730393),(383,1148519072331587753),(399,1459208065542299652),(400,1459221259950268420),(402,132506520756425),(412,179226167279687),(413,179227241021511),(414,4683329373911281747709623909527177551816294406),(415,1638599),(416,15436677319),(417,1884359),(429,4464643549974282149924),(430,8707800064226497896588),(439,277332120402588647808542720046),(448,129205167038618),(457,8744747595567029526676),(477,12396644407632368042000),(478,12396716465226405969936),(488,76775645050164451881738406),(489,1080987069898653840),(492,84628054283725385901482004),(530,106390158035981287140098077),(534,262472305979671133941301526556),(552,12913288357382577635358),(554,15034212510),(555,17047478430),(558,1117018063188598836),(567,510087820256869727949154287750),(576,7748690119768194900954016613793798),(577,2576170576490284032236265043787782),(578,16711802921),(584,14093884498192760496190),(587,8707908163811694452905),(590,1116958684795838537),(604,9187550532425552830630),(652,4685981958661032509487),(660,106692389562950235455995936),(662,13134563722822712401961),(669,107599010100150317097525289),(670,1040434329870999715),(687,76171182126827645103874181),(691,2576145827663652890332513010057222),(698,13503521126143666995246),(699,990887036314656913),(700,13503584176538450182190),(707,1080995317913796782),(708,9372026982013452738758),(709,16644022392),(712,1139533864920080425),(713,63477776521381144031128456706700746784),(714,108505446165401113207554070),(717,63477898215840277688793395428265082942),(741,1400686562241167410),(757,1693419987928932440),(768,9335174030109896540329),(786,2576145827361679770914531381215273),(787,2393542229418190921537392270819348),(788,279803768798005839645024526361),(793,1720444884026638398),(794,136904768544952),(795,141303285129407),(818,14351864145614343290884),(819,14352044320389790793794),(820,14499438098204019703812),(821,14647012050793696116740),(822,1582191373794258791636246970105860),(823,14610172612439680614406),(824,14794766178158820032578),(825,15089787958356128956422),(826,4464643547225368592420),(827,12654903335411828588576),(828,3481897),(829,3547417),(830,4169459613248996679725),(832,1193495687527440388),(833,3252489),(834,3350793),(835,14351918195407746891782),(836,14462598659850004201478),(837,1724945735411843122),(838,14794640053176776130566),(839,2892105),(840,13134969048988400787554),(841,3481959),(842,89464311009554755215458312),(843,3219733),(844,3252501),(847,2810206992014866593779216375068372840705671208),(851,3449113),(853,3514649),(854,36573843362455771744075796),(855,3481969),(857,3252519),(859,3350823),(862,3449129),(863,36574175336292354722398233),(865,3547433),(866,10367534088570737836054),(867,2271823009066154195719340926566406),(869,3350833),(870,140204713123997),(872,3547445),(873,2393542229418190853983397860261896),(874,257522661737785269782520864790),(875,3449143),(878,3547447),(879,37783396461468940426248280),(880,1695930),(886,3547457),(887,3187015),(889,3219781),(890,3252549),(891,3318085),(892,3219805),(894,3252551),(895,3285319),(898,2190757759251544668352068463411268),(899,3449161),(900,3514697),(901,3514711),(902,108203546837467422882717769),(903,206716709838952),(904,104466155413667),(905,14610298737421724516418),(906,115457101795695841719967806),(907,15053020595190753755202),(908,14315177848892199338000),(911,89464311135655545251635236),(912,279805582186735269287180181572),(913,3800421132487614603289),(914,14499618272979467206722),(917,1040457419346722981),(920,10872717391),(925,3514721),(926,15637995689),(929,3088741),(930,3449189),(931,139104932716670),(933,13245271212161739063344),(935,3449191),(936,109962035494984),(939,89070911914012),(940,13208440776058035019814),(941,8892258482369632387206),(943,126454709911654),(949,10872717398),(950,100066430844982),(953,15237560108916996350002),(954,15385134061506404327474),(955,89070643478552),(956,138549337817212),(957,123156175028320),(960,3088753),(961,131952268050544),(965,4464621025928092917792),(966,5755951672726592520220),(967,4686036011203349413976),(968,3416421),(970,3383679),(971,72845381609170868729364620),(977,56523665410635824786096260),(979,11437512784544503603238),(982,94568872706092),(986,11437512784544503603222),(987,13208440776058035019846),(988,812122821726039217393512292360),(990,55617303037778584380014728),(993,855786744947400861),(996,62870636635070970534658181),(999,140200283398314),(1000,842273747042033821),(1005,15200585546629831491620),(1086,279805582334304714428468559919),(1098,9187546028826126966950),(1099,108205022599515166275854406),(1107,828762948092846232),(1108,12483231802),(1119,15975348768584749072420),(1138,139104127131760),(1157,1157564200911765600),(1162,41875550215051059955736145800338939940),(1173,1080990369707925609),(1174,83571004678233),(1175,123158725075033),(1176,106389051204313617468227613),(1177,106389641527145573267013661),(1178,12618009843965538787359),(1179,108203030288100962167349295),(1180,886458763938104537795170590761),(1181,72846303856306410151551112),(1182,8301962670360853979270),(1183,71333670855769177309012108),(1184,3416373),(1185,106389641527147772021833753),(1186,140754199847065),(1187,7600887321315891134608),(1188,2576128490155799620174094440464390),(1189,140754468831457),(1190,2150185509078721673959301611405318),(1191,89464680070535919931039782),(1192,1139541013557018724),(1193,3481957),(1194,69521647352055065318662244),(1195,4464621020978277064736),(1196,1153058409979248809),(1197,3383607),(1198,130307497509037),(1199,3383655),(1200,107900983327660189825122374),(1201,1400686012485402712),(1202,108203214782563847118823494),(1203,140754199961753),(1204,3416445),(1205,1085495068914458788),(1206,67707225370737680084426853),(1207,1616859344354951218),(1208,1391678813230661720),(1209,226507516461160),(1210,170982179258472),(1211,106390084249006641569333277),(1212,8707655931444088512657),(1213,842268248409948292),(1214,886458763938104537794700689430),(1215,193140408490553001469529890820),(1216,8301962670360853946502),(1217,8560118009301033877541),(1218,1031417234474451076),(1219,109961364316249),(1220,1441205211233648665),(1221,886400735498763035597200613417),(1222,17181941869),(1223,1153058409979617464),(1224,3137879),(1225,14130737436900499054614),(1226,500914421643819640010762882085025894088710),(1227,16980476061),(1228,106390158035981836896362528),(1229,15237542081323072151574),(1230,124826276879683272764481558),(1231,3088743),(1232,129757741818020),(1233,3449209),(1234,3137895),(1235,139104932864157),(1236,940942028867007175288410570820),(1237,1153058409308151977),(1238,314473646385435442063478226985),(1239,136904768422041),(1240,194067963445280),(1241,17181941917),(1242,1008916277895307353),(1243,1153058409979617496),(1244,127558718529700),(1245,1121523313157791913),(1246,2150158270771006118235229424582662),(1247,1153058409173819545),(1248,1153058409173934249),(1249,4706088536082561923127191480361096),(1250,2548009),(1251,3137889),(1252,1153058409308528856),(1253,1062975419631304873),(1254,102265454100538),(1255,129757943210185),(1256,1693419988264558695),(1257,9335174025162698195097),(1258,833258850064728116),(1259,206716307038309),(1260,127558718398628),(1261,69218419556783805007446152),(1262,140754468774061),(1263,10872717364),(1264,7416419867933875028104),(1265,1693419988264558693),(1266,1693419988264427607),(1267,75264524615074624495222936),(1268,36574359983906215380254752),(1269,139104932995245),(1270,13909281931324297969696),(1271,76472195884945556954923049),(1272,1121506820483260569),(1273,206718655995932),(1274,107599010140683813456879657),(1275,34155881083305464107999273),(1276,8117346603139205374085),(1277,828762948092846230),(1278,812120101421584147896101642248),(1279,927846538478362758),(1280,7010591510957722460310),(1281,13134626772667739963428),(1282,1387138925356941332),(1283,136904768561336),(1284,70124486732194069525610628),(1285,8707786535833684967581),(1287,1148557009375518910),(1288,1153060609002799277),(1289,136904768299161),(1290,70126220757662197494259848),(1291,140754468577477),(1292,140754467790941),(1293,1139543212245196964),(1294,1148554810352140489),(1295,92367097880616),(1296,1139538264442904745),(1297,1139547061341757560),(1298,1153058409979240617),(1299,70126146975189502417723528),(1300,7600900820019675529350),(1301,12550619199),(1302,8892362069009352695944),(1303,16912842805),(1304,138548666081304),(1305,1148557009912398040),(1306,62266690297153062937165958),(1307,136902688047273),(1308,12483657781),(1309,66526963769396),(1310,77379554481080115515695264),(1311,13892943925),(1312,1695869),(1313,6899911046515867852950),(1314,140200283332778),(1315,1148520721666203798),(1316,123155503849561),(1317,14093884496543493054526),(1318,842274297670262934),(1319,69825498701876),(1320,9408767324131020636294),(1321,206722749636726),(1322,140204713124060),(1323,139104127402157),(1324,1695856),(1325,102816619552941),(1326,68010194893606652781977623),(1327,101167351906367),(1328,16980344941),(1329,103367511472571335861411862),(1330,102816619421853),(1331,62266579616690819971547270),(1332,463040958504709397275124039712),(1333,113807574376473),(1334,1693419986250965033),(1335,13873095583087381381193),(1336,1720444882952634419),(1337,99135754527523827993837585),(1338,175926021333001),(1339,108210298408854293053890601),(1340,1144046262788399291),(1341,842273747243442339),(1342,13577312604388730871825),(1343,2150175607069896720337866078683142),(1344,115457101755155197662519358),(1345,1153060609002873052),(1346,127558718136453),(1347,127008962584740),(1348,1396180759362289671),(1349,1044945627757355141),(1350,8560320693277115883718),(1351,1085496718383702214),(1352,206716709838936),(1353,881488572200419183259267137589),(1354,13872496536165609447479),(1355,11437445230550093021225),(1356,1693419987324706841),(1357,292183169190877665041144479814),(1358,1693419987324903497),(1359,9335110950025413558412),(1360,11843206029682604687380),(1361,36573843362444225194147860),(1362,8707786537483153735837),(1363,855785096552456355),(1364,77380144848943669944123561),(1365,13872496543862593617993),(1367,1153058408905498777),(1368,84628054328766330044620820),(1369,1153058409174204617),(1370,101167352037439),(1371,11437512780695071825939),(1372,13134568226422474448964),(1373,32644797613767974040444964),(1374,2109588490735310581555671108599816),(1375,9187564042126735638712),(1376,106389641527147773028802592),(1377,31434358922440823045095432),(1378,9482770507296993689696),(1379,1085497268072390820),(1380,1040435979876753577),(1381,113812876091463),(1382,140754200355017),(1383,1121523316177961144),(1384,108203214751036999385817126),(1385,11437373172956055093273),(1386,38387305919409498479984711),(1387,11363649243207575085076),(1388,1582191373794443236556237485244420),(1389,9187383881097264046233),(1390,132506520723620),(1391,139646433435767),(1392,16979435613),(1393,89464680070535919931039752),(1394,76776087826061569222582456),(1395,74961665948353913049776276),(1396,626472621544260698817818722452),(1397,2941225),(1398,139650191573111),(1399,1148550411701772486),(1400,12618253054838158581830),(1401,13872496541113680330839),(1402,8117346601489669456017),(1403,14093884498194169839678),(1404,103367511445551387431854150),(1405,842268249416843427),(1406,17114456254),(1407,131403183644834),(1408,111225861386506195044180016),(1409,1693419988264558633),(1410,111225344855152483302449200),(1411,1148547663124029610),(1412,3088727),(1413,36574359943366673586241558),(1414,9408767324130752200838),(1415,1035937876733272169),(1416,1026913077574344741),(1417,12618253054838561243223),(1418,127558852665510),(1419,77380661380308376802107568),(1420,1144037463137443898),(1421,12214804599),(1422,11437445230550093045801),(1423,1026915276597567525),(1424,7261394823392441142182530987114519),(1425,262470492037476336092465086468),(1426,13577880060690558484528),(1427,1153061708111863998),(1428,127006881472551),(1429,2576128491667288936085706539925510),(1430,13872496543862459400265),(1431,59243896047190635223023749),(1432,1695916),(1433,4686036011203349512284),(1434,1153061708514549950),(1435,129205368479917),(1436,1693423287000768553),(1437,89464237222574612355031048),(1438,55617081735402543207481477),(1439,12752183431),(1440,57733107761610763644657804),(1441,3137913),(1442,1080989263015518249),(1443,89464348038150891455676424),(1444,6789181034780523896965),(1445,108203214782563847118823462),(1446,118760410349661),(1447,121506639339669),(1448,1148548761762881719),(1450,206716307120231),(1451,2535581007851886648684504450056198),(1452,6494033130150792765585),(1453,12215083159),(1454,1148547113166889158),(1455,1396185707164639270),(1456,945879886450987580949023612969),(1457,1153058409979633880),(1458,1139547611097522392),(1459,12483657884),(1460,13577312604388730732589),(1461,3763523139640452431888),(1462,3023145),(1463,111225344855152482161369129),(1464,11474406286987721490454),(1465,140754602672223),(1466,99136086609449551411879961),(1467,13577871053491303743536),(1468,1153058409979633848),(1469,2292174757820739162940200003551238),(1470,2695449),(1471,2271904730338006148787891343589382),(1472,2695465),(1473,1139541013557018668),(1474,89464347758918368374235141),(1475,89464679944432381115793433),(1476,2576128492272046993798200480104454),(1477,1121527164602753190),(1478,108203214751036998446268454),(1479,2292179711696442697310855957446664),(1480,13208332683067693391913),(1481,252563344724350988826827685894),(1482,14093884496544566927422),(1483,1121523315305423032),(1484,70619943367099216258004313766825107504),(1485,33615953909756450349072306871418365109981552033798),(1486,2576128492272047016320048250077190),(1487,13577880128860883583024),(1488,14130737436900499054662),(1489,38387453524891685003911241),(1490,115460680734267067421147190),(1491,1720444884228038715),(1492,1121526065091354788),(1493,14093884482798926413883),(1494,1035932928931324066),(1495,18777536198219979176041059576071979040),(1497,2810137),(1498,128656552149046),(1499,123155771564057),(1500,101167352037528),(1501,107598382910851810972770345),(1502,15705145396),(1503,881484943172151313756024373289),(1504,1720444883154165819),(1505,139104127590452),(1506,2109620692289638907222691686940680),(1507,2271892346101135253292025345753104),(1508,13134568225872584024105),(1509,14610393306415822405638),(1510,31133566412661804620914708),(1511,1445725306757038142),(1512,1022608598670549300166018211927),(1513,118757188673605),(1514,402940849268354554979701151309569871519752),(1515,139103993372892),(1516,2576168112700828914875934930616368),(1517,1121522215793655977),(1518,136347965653111),(1519,1062976521022054601),(1520,14094172729670302965847),(1521,13134590746069945851940),(1522,14093884496544566927454),(1524,1121523315909402808),(1525,136904566972569),(1526,990910678431932569),(1527,139103590645933),(1528,128656552034344),(1529,140204444623049),(1530,1720444884832141391),(1531,1441185968370688017),(1532,1144035260087697461),(1533,1157564199972110415),(1534,1585320401054588960),(1535,1139541005369638956),(1536,21103644603739337658805854290623725574),(1537,108203214755541697383677987),(1538,8560262141533687718041),(1539,13134568226422339739683),(1540,113807574376521),(1541,140754603065407),(1542,1139541011544252468),(1543,139104127131700),(1544,139104127590512),(1545,1139543212379906244),(1546,138554170245244),(1547,89464348029142592689324040),(1548,10920940892388331905032),(1549,59243748473242993550229637),(1550,89464348029139843910148101),(1551,15237542078024470020118),(1552,9335137999115062149160),(1553,9335119980314075955240),(1554,1396215947962236935),(1555,1585320401323098191),(1556,84628054220671142089334792),(1557,11437445230550361497641),(1558,8892402627246401446051),(1559,1121528813467279513),(1560,1153061708514549982),(1561,13134568228071808999492),(1562,10920972448372451778596),(1563,13909417055807806881854),(1564,14093884494345342009395),(1565,1121524407165583412),(1566,2393581843499448031193139580682248),(1567,1148554810352263366),(1568,14093884496544365551703),(1569,1523837),(1570,89464348038150891925479432),(1571,8302034751047790231709),(1572,9445872500154973225168),(1573,1121523315305283753),(1574,255044061096568090691623116841),(1575,2576145825246207174060566898851862),(1576,11474406290286323621910),(1577,32644797613767974040477737),(1578,14499438109751106387972),(1579,4169428086949006385193),(1580,1764762774112797123438590556241924),(1581,2941239),(1582,12064648055249806393410),(1583,12618009847264073670681),(1584,562177046109288824612286951456648547016791),(1585,2576168112700238546999185020272672),(1586,206716306989143),(1587,128654404575399),(1588,9298014799894762520700),(1589,212947450041573385342862540804),(1590,2064443),(1591,130857387474983),(1592,12483272756),(1593,140754468872421),(1594,3137817),(1595,124825944775242850415198246),(1596,125905692565638),(1597,10920981438528873594905),(1598,1148557009912266936),(1599,13023910282177444184112),(1600,2048741269480400219812491260272662),(1601,16980582625),(1602,1148557009912447166),(1603,2576168106353045921087360786939912),(1604,31132127499067311750717472),(1605,846786653983331405525145952278),(1606,32702359268957250212440356246034249900080356261892),(1607,172881887523589297107181947861687311925254),(1608,140754200436937),(1609,13892526199),(1610,292182262275129476396125175828),(1611,38387564173814433436606484),(1612,77380144857966264442003625),(1613,140754200305848),(1614,8707655931444424056965),(1615,1153060606653857965),(1616,124825944770731003712446486),(1617,8560118005452541853745),(1618,139104932864184),(1619,3984960646211910869033),(1620,140754200363233),(1621,113945612425733335698423846),(1622,103367511472574634463518793),(1623,206716307038249),(1624,1148550411634647238),(1625,2393604140929220610521119094079558),(1626,13577312604388730216457),(1627,140754468872427),(1628,111225344864159682825420845),(1629,111225344864155832655675433),(1630,140754602025055),(1631,633902377916202209991721353248),(1632,139104395829405),(1633,17181941853),(1634,107598382910851808959569961),(1635,1153061708313133247),(1636,15237542081323072151622),(1637,136904701305001),(1638,124825944802264998271008838),(1639,12617996333166656675862),(1640,103370020297322653372858390),(1641,115759001123624583504257097),(1642,108203214755541699262816303),(1643,10883930309550351187974),(1644,1148557009375559900),(1645,7969822189595405746312),(1646,1148550411701772454),(1647,140754468741229),(1648,13909331477518141374500),(1649,107603732989052392986918948),(1650,1337635617702215768),(1651,299617156656059768576068075556),(1652,106390158035981287140491293),(1653,881490688558711960389932564516),(1654,1693419988264427545),(1655,106389641527148872808988745),(1656,1040432681274646678),(1657,105015105847459),(1658,84628386370159656816549908),(1659,4686022500403527745591),(1660,108312969625734),(1661,628948804444721803116758360198),(1662,128656551936028),(1663,8560118005452542083217),(1664,1040432681274597526),(1665,84628054328772927114387461),(1666,990902432094724249),(1667,10330613570576129925140),(1668,108203214796077944535818278),(1670,11437445230550092947478),(1671,13134644792563942072356),(1672,1044936280432255111),(1673,11252991316006586122306),(1675,9482747944760381505580),(1677,9482747982143776850032),(1678,1582206226354241226135316910358532),(1679,70126146975193350909526149),(1680,8449514110450958409861),(1681,1720444884832018479),(1682,455617247499303317252587954224),(1683,855785096552341656),(1684,855786745887121560),(1685,8560118007651766509701),(1686,12349530247),(1687,1153061708312830135),(1688,10201571352),(1689,16912678936),(1690,103367843581523604913446982),(1691,106389051217824415410814993),(1692,12986944727638820331537),(1693,101167352004740),(1694,1071984270166532259),(1695,4685981958111478079561),(1696,11437913604911339552793),(1697,7379269648765816676404),(1698,14093884496543492849716),(1699,140754468315188),(1700,871548175221081536211844669472),(1701,89070979162164),(1702,842274297670394025),(1703,1040457421292904614),(1704,16980475997),(1705,103367843581523604913446934),(1706,139103926198324),(1707,1071983718397452454),(1708,1040457421293019305),(1709,139653681873022),(1710,1085496718316232877),(1711,2778969922793991792745972505280560),(1712,812122821726079750339444654148),(1713,10920981455021548027940),(1714,1035923583283822759),(1715,136355146989688),(1716,128656552181818),(1717,128656552067116),(1718,1121523315305275561),(1719,206716307046455),(1720,12618144956902229598278),(1721,1135039613154730108),(1722,16913317990),(1723,855784545857069209),(1724,140754602934335),(1725,76166901892162815460188185),(1726,8412616109903590531145),(1727,1135039613155188860),(1728,136905372541112),(1729,76773652563087320438571171),(1730,2576175541550174855654608487301149),(1731,1144039661892304959),(1732,1744480360882367976155257424183302),(1733,1693423287000637465),(1734,1139543212782174262),(1735,9445872508948381409334),(1736,130307900031163),(1737,6899875013320668119180),(1738,14093884496544902397999),(1741,127243907135471696648413220),(1742,13422878792),(1743,76775645018635406199291944),(1744,812120101421584147896101838865),(1745,17181941965),(1746,140204713124045),(1747,15033409632),(1748,16913268832),(1749,932355080941396039),(1750,15301845092),(1751,16107151472),(1752,1080989268317118505),(1753,11275313192),(1755,1080990369708310633),(1757,2064470),(1759,16912810024),(1760,115461271246250208240582708),(1762,8892258481819876671628),(1766,15436062822),(1768,623991297720491002931641507913),(1771,534852363698447890672432349318),(1773,9187451440589568508040),(1776,131952670048305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2318008,get4 s2318008 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2318008 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a42b68cd7038d 0x1242cc81e71832 0x102430f88c30a46 0x1e2436187c1072e) (w 0x29ac2f687850d5e 0x12144748a5909c2 0x55c67e843708da 0x255c0a7815102ba)) (q (w 0x23c44f787ef14d6 0xdc41d386e116a2 0x97c1ba83a1074a 0x164424288e914b2) (w 0x1b86476808f110a 0x1e8a4f7c1190229 0x21c21b816d13f2 0x2cc408a87c5011a))) (q (q (w 0x1fbc15c82bb011a 0xdc41718d690b22 0xb7c57e88f106ea 0x77c15a8d26810f) (w 0x21c15d848501da 0x2bf447882e31ad2 0x1b8416f837506e2 0x21e476808f110a)) (q (w 0x31a046cc6f129d 0x21a002c0050d36 0x13dc58a40879482 0x23e043883103a2) (w 0xdc647081d10975 0x21c41881d11629 0x12162698d6e86eb 0x12c22c8c0871061)))) (q (q (q (w 0x1e8e47086e189ee 0x1f16209850d1809 0x2a1a418cb7b08cd 0xe8c1d0832703da) (w 0x7b62c884ed162a 0xe8c1d085051519 0x2ae447049f98b22 0x230c3868370941b)) (q (w 0x257c2c88a590746 0x10f45f788df0efa 0x2d444788a4111da 0xdc646b83a7074a) (w 0xdd62c884f906e9 0x165c243837b1801 0x11d4305860d0c66 0x23845ca85690f6e))) (q (q (w 0x27a4101826306ea 0xd142048c47029e 0x2d44478866106e2 0x1f041d083a5074e) (w 0x1df43ca895f0b1a 0x1e14357877f0f22 0x187c29189b30bc2 0x22745f788df09a6)) (q (w 0xb34408843d0586 0x1e2437682cb109e 0x80e52c8a4111da 0x1be41a98319085d) (w 0x9ec344844307ce 0x167c18682530f16 0x29043e083970766 0x29f43c3873b0e12))))) (q (q (q (q (w 0x29643c286af09a6 0xc5c27c8a0c8df3 0x16442088d05180a 0x283652088ed087a) (w 0x1be446d840d14b9 0x1fbc50688c307f6 0xa4446b80db01be 0x134c101888504ee)) (q (w 0x187c5f7852311be 0x213c1668811087a 0x1e443be895b0596 0x29044768a590efe) (w 0x22141b8889c8407 0x19821b8c2e905c6 0x198237cc9b315fa 0x163437c484f8c8a))) (q (q (w 0x80c16f8a590bc2 0x190a37cca4111da 0x1be41b888f10c96 0x290447683a5074e) (w 0x204451f820305be 0x1acc5e54371859a 0x34242cc81c304c6 0x23841ad85690312)) (q (w 0xba4175888506ea 0x237c32584d311e2 0xe9420489f908d6 0x21c3e083970742) (w 0x1df44af8a4111da 0x80c52c87850d5e 0x213c30e408786e2 0x23b42c683a5074e)))) (q (q (q (w 0xb7c52c85e11482 0x21e29180870406 0x134c47081ed11bd 0x187a0f6ca59098e) (w 0x21e52088ed010e 0x21c21e82cd1021 0x21e4358a4111da 0x80e520874711d9)) (q (w 0x237c2868acb0f6d 0x257c2c889c10bf2 0x23a452c82030efa 0x14c45c44371810e) (w 0x165c13182530a4a 0x100c1d9827b0b3a 0x140c28688df1186 0x164445987c1097a))) (q (q (w 0xdd60b0820314b2 0xecc2cb8ae108d1 0x29044768a590992 0xe5c51b88c2872f) (w 0x5841ba85fd07e6 0x1fbc1b8865511b6 0x1abc3c3873b0b22 0x15a452088ed0f0a)) (q (w 0x21c474820314b2 0x34fc4f888c286e3 0x80c52c859111b6 0xe5e32a85fa86eb) (w 0x235c1ba86f98832 0x23b404388e906e2 0x36ac25243719482 0x257c2c884bd0a1a)))))) (q (q (q (q (q (w 0x23a410185690efa 0x1fba1baca59010e 0x17141ba89d315a6 0x256c174862f0b8e) (w 0x80c2b4877d0f2a 0x235c1b8888514b2 0x2904476808711d2 0x1e541748a8086eb)) (q (w 0x236c1b888850efa 0x23a41018a5906ea 0x35021b8c8d7010e 0x21ac3f7827705d2) (w 0xdc415482ad110a 0x80c3be895b0b22 0x21aa1b8c08711d2 0x6cc442820316be))) (q (q (w 0xdc4470808f0972 0x1df44ad808711d2 0x21e2c883a3074e 0x17f21b8c7c50b21) (w 0x31d454043758552 0x221406d82e901f2 0x103c1b483750072 0xdc43f7816107f2)) (q (w 0xe8469f88c30a1a 0x80c2c88a590746 0x111c628437191ae 0x1d1e27b8a128973) (w 0xe8c1d383710f45 0x102c62443718b22 0xe941b888db0caa 0xdc652088ed0742)))) (q (q (q (w 0x296426f80871531 0x1fbc461837111d2 0x10cc235840d0812 0x290447683a1074a) (w 0x10740f685ec8743 0xfcc1b888e9010e 0x137c2f643a381da 0x1fbc20883a59186)) (q (w 0x296404383f30746 0xe921d1c37111d2 0xfdc57988df13f2 0x23a452c88db010e) (w 0xe8e46b83a306e2 0xdc447480870bd9 0x23a452c84df1812 0x7b438743a586e2))) (q (q (w 0x192c47883a51186 0x290447683a30742 0x21e1b888e9010e 0x23c44241ed9926) (w 0x80c2ea85d911c2 0x21e04381ed11d2 0x23e48c8509122d 0xb3449289b31039)) (q (w 0xe465141ed859e 0x34416f80f9061e 0x19ec37682a3053e 0x247c2a9861e8407) (w 0x33f21b8c92510b6 0x30521d0c43d0872 0xe841d1c81f0876 0x118c1be8466874b))))) (q (q (q (q (w 0x16460678778874f 0x186c329843d1035 0x10f449247a397fe 0x156442847c1903a) (w 0x10f440947c591ea 0x10f440347ef91fa 0x357449048119126 0x2142427c91b10ba)) (q (w 0x23f4165861f14ae 0x21ae2eb82cf010e 0x175c43582cd0fdd 0x2fbc42d47ef859e) (w 0xcac006486b8596 0x22764d98812910b 0x22ce29984d71775 0x22ca461c4d70911))) (q (q (w 0x141c2ff48b38b82 0x17642eb88868bff 0x236e01a84b691af 0x232c46fc2a9146d) (w 0x2cc0ff48e19072 0x10e46b348e9815a 0x23c618b8ae891db 0x7ec010801d07c5)) (q (w 0x834401401d8346 0x356a4e0c43d0742 0x345c4f8c5490aba 0x184430e861f0c8e) (w 0x369421f882093f3 0x21c59b8376941b 0x2bfc31f885e947f 0x27e45068a3f1a2e)))) (q (q (q (w 0xb3416188a90572 0x1c4430885e10596 0x27e62f082c31152 0x27c621e89f10c3d) (w 0x27e417c8a0d9042 0x178416188a9059a 0x14746b549f98fde 0x217c6d1861b0f9e)) (q (w 0xb0c45489f91a2e 0x18442f087ef0596 0x33f42a4880293f3 0x269e6d1861b134e) (w 0xaba1bbc08706ed 0x21424fcc0ed13f2 0xb3c4944a418bbe 0xb34167881e94b3))) (q (q (w 0x29ae19783e294bb 0x29742f98a8d819e 0x2a3420584549533 0x340898a990c82) (w 0xbe459f82bb147e 0x297400487ef14b2 0x25e254cc08713f2 0xe3c1c28217165e)) (q (w 0x28fc54c81250712 0x299c089800d00de 0x1f3c0048b3f0576 0x29743f78a5905f2) (w 0x22a2092c08713f2 0x2a662f0838f8586 0x27e454c8125145d 0x224c2ef88fc824b))))))) (q (q (q (q (q (q (w 0x201c2ef881293f3 0x3b409282ae955b 0x29065208844824b 0x1fbc09282a915d9) (w 0x2ab61668aac9573 0x21c3238da5193d 0x2b8616789f89597 0x246a574c2cf1125)) (q (w 0x2b2c5704afd859e 0x2ae609282a91572 0xaa455c82cb1481 0x176c47f4125824a) (w 0x115c6234a41923a 0x21c49e43cb8796 0x246043809088af 0x28a249ec08714cd))) (q (q (w 0x21c4c04a29810e 0x251e04389469303 0x28d23adc0870eb5 0x21c5284a35810e) (w 0x299e0438b0c94a3 0x1e5a4ffc08713fd 0x21c1354797810e 0x26043800884d7)) (q (w 0x375a033c08700cd 0x21c6e24ab9810e 0x2576043895c95ff 0x11ba52bc08714ad) (w 0xcb41bb4087810e 0x11a420f845088df 0x27e632389f888a3 0x2c3644085df1189)))) (q (q (q (w 0x2c5644785df11f1 0x1862597c51516f5 0x208a598c3e3091e 0x252a588cb11163e) (w 0x176c47e4b1f9846 0x176c4434b539236 0x2eee21c83769763 0x2f9e44685df11ed)) (q (w 0x33d25d8c5dd1761 0x300646588190182 0x301644585df11e9 0x20625b6cb6d03cd) (w 0x2f9a604c8130bb6 0x1fbc5204bb19762 0x2f9c3238b5297cf 0x4941678a0709ea))) (q (q (w 0x308e0a382ba97cf 0x311e323864f1211 0x2b166238ac51251 0xfa455e819317f1) (w 0x2dda5fcc7ef11fe 0x2dde16e861f0ed2 0x138c410843d17f1 0x584166825f0c52)) (q (w 0x194c02484031a36 0x2f9c420892911a6 0x2dd25fcc7ef158a 0xfa41f280f916fa) (w 0x23f41f2c4030092 0x346c0b084030c52 0x191c326883f11a2 0x2f9c3f78ac517f2))))) (q (q (q (q (w 0xbe469443e9859e 0x2df616f829c958b 0x2f9e41385df1065 0x23fc2ed89bb1239) (w 0x191c4dd8b5297f3 0x1fbc09283e917f2 0xfa44fc8aec87d3 0x2f4a1f4c2cf0fde)) (q (w 0x4ec07c49bb8176 0x18a41f288fe93f3 0x1fbc42088d31246 0x18fa420c16107e6) (w 0x22a417c829f095e 0x13d442085e10586 0x17ec2fc84f709de 0x2ab2420c12507d2))) (q (q (w 0x21041f48ae11366 0x2ab62a48bf09083 0x26cc47e85db15f9 0xfa41668c09059e) (w 0x26cc48448419082 0xb2c1668c9b0f1a 0x4941f48841059e 0xb3c5a941258fde)) (q (w 0x64c26d86ac87d3 0x2b7c49345c38b86 0x7b2356c7ef024a 0x359a3c6c91f0c92) (w 0x21062ae87ef8a92 0xb2c56fc61f10b6 0x49416687c116a7 0xb2c3e24bd38c22)))) (q (q (q (w 0x1f1623f84eb139e 0x204c3c8843d19c5 0x170c2f680c10efe 0x1f1447a819309b6) (w 0x173c2e88a4911ee 0x1f1607685c117a6 0x1f1450fca1f1079 0xf9431447c5824a)) (q (w 0xcfc47d8cb1123e 0x494467840302c2 0xb343e0886a87cb 0xecc5bb4a498c22) (w 0x100c024816104be 0x137416687c10f1a 0x241c46783e51222 0x341a1f2c611024a))) (q (q (w 0x97c33d86bf050a 0x32c453688f90f12 0x23323c6c33f118a 0x212a5bbc4e509c2) (w 0x187c5f78523160a 0x10f43c5880c97f3 0xb341658bf90842 0x1e14357816104be)) (q (w 0x17443c64bf98bda 0x23cc07683e5136a 0x23c23c6c3e50ba2 0x170c245880d0176) (w 0x170446482cd0326 0x17b43bf8791024a 0x170e07689b5168a 0x1e24361828518f5)))))) (q (q (q (q (q (w 0x23c42454c098bda 0x3024487827d1036 0x170c68380bb0182 0x1e243bf867b0f22) (w 0x4942e08b450bda 0x226213ec0ed136a 0x170e44082f90586 0x1e1c39d8cc308c5)) (q (w 0x18f422085c314da 0x9f43248a0f0afe 0x3b44da85d302c2 0x1ab43e2878d07ca) (w 0x72435f89048b87 0x23c432489b291e3 0x231c0c982cd102a 0xf943c685c31202))) (q (q (w 0x29221f2c7c50d5a 0x10f460045c3824a 0x19243c48a830cf6 0x2fe40b0891714da) (w 0x26d458788cb1206 0x1ab407685c30b9e 0x20622e1c3e50f8a 0x9f416686491366)) (q (w 0x170c5e985cf1206 0x9f63e286ad07ca 0x287a1f2c2c31051 0x23ea13ec12504fa) (w 0x24922e1c9190bb6 0x9f4092878d859e 0x23c616788fc8f8b 0x9f63e2827d0ba2)))) (q (q (q (w 0x3e23e2c32907c5 0x192c0f649b581a2 0x287e092827d0d5a 0x1e32524c1d51771) (w 0x227250fc125143e 0x9f435688fd0c96 0xb3c50f82cd0ba2 0x22766d18d6684fb)) (q (w 0x23e250fc43b1519 0x1862536c3271826 0x1182541c4390aae 0x136c46443bd877a) (w 0x15741bb4a8d89ca 0x2f4e2a28376968b 0x23ea5fcca831296 0xa92600c8910bbe))) (q (q (w 0x302617c82bb028e 0x187a609c2c31152 0x3043e088419082 0x22440e88c12988f) (w 0x9f407688fb0bbe 0x4942e181250d5a 0x12662378498824b 0x170e1618c09113d)) (q (w 0x273c2a2855706ed 0x304e2a483769813 0x170a624ca570c3d 0x3b458d88f703a2) (w 0x17442e786ad04fa 0xbe41524125824a 0x170e1bf835284fb 0x359a356c6490c39))))) (q (q (q (q (w 0x10fc5da4c51887e 0x273616189cc98df 0x1d7a63ac2c31155 0xb0c4044c93800e) (w 0x31d2651c2cd193f 0x160c25d4c75859e 0x13cc2bf84b49963 0x12ec39e84b29987)) (q (w 0x157421f861e99af 0x342e59b837719c7 0x34563ff85d70fe1 0x23da68cc1250556) (w 0x290652085d50bae 0x24f268ac1251a29 0x32c21e8af51a5a 0xb0c40988510172))) (q (q (w 0x24f268dc2cd0596 0x32c21e8d2795ea 0x208442f88ad1a83 0x1f7416682cb0586) (w 0x359c2eb8d1a9acf 0x186a68acd191a2a 0x1f8c68ccda31826 0x175c47e4d698596)) (q (w 0x345452c82cf1b2f 0x2bd406481ae9a2b 0x89c1068c5110d6 0x24f4138807112f2) (w 0x216c45480090aa6 0xb3416582c3103a 0x277442d41af8faa 0x2f7449342718596)))) (q (q (q (w 0x14341a0486b9a2a 0xa9c678434189ee 0x235e46b8aec92f3 0x2bb62ea85d91119) (w 0x35a2435c86b11ad 0x49432385f90556 0x31460928a3097bb 0x26ba678c25f1975)) (q (w 0x21ac5ee8c510556 0x34560b5811097bb 0x34526ccc05f0121 0x39c0484dab80be) (w 0x299c14f82a103ae 0x1440884db59a5a 0x259c0928d689b73 0x34526b4c86b0c8e))) (q (q (w 0x31a46da80c900a2 0x297451782cf05f2 0x21ac2f782ab1532 0x259c5ee8d6918a2) (w 0x259a5eecd6918a2 0x176c3fb4c518c8e 0x1fde0928c510fe2 0xfa2321c4410c85)) (q (w 0xfa64358bdd0fee 0x1fde0d3806d004d 0x28d2513c1cb144d 0x12da5eecd2d14ce) (w 0x349c45441d583aa 0x1f5416582c310b6 0x4943fd87c10196 0x1e34166881d0c22)))))))) (q (q (q (q (q (q (q (w 0x2cc2da43e987d2 0x10f45f645b58b66 0x1fee1538bdc8fab 0x4425eec2a70545) (w 0x9ac49d4bed87ba 0x1f9c2ef87f09277 0x2b82628c1250fcf 0x35a65d884f51466)) (q (w 0x28cc2578cc71909 0x104c6b444af8c8e 0x1e446754cc798a2 0x30140c9894f0d76) (w 0x170432384af1392 0x2b840d98be71762 0x30fc58a84e304be 0x104c6638b0d067e))) (q (q (w 0x12be5f38bb118a2 0x32c45708da506ed 0x12bc5d88d69067e 0x2c1a257cc510826) (w 0x12bc43545c1841a 0x5ac04844af87d2 0x49450987e690d7 0x2ec425783e909ee)) (q (w 0x32460d44af87d2 0x284e2798c988fcf 0xfa61f484af1801 0x224a257cd971251) (w 0x126a570c9290bb2 0x442583c3310352 0xf3458b4b0d819a 0x2c5e2728a9c962b)))) (q (q (q (w 0xfa42e885cd11fd 0x174409287f09763 0x5ac084412587d2 0x2f9e06480510fe3) (w 0x10f417c8b3f1a4d 0x204c428889f0196 0x174416682cb0586 0x23c41f48b1b1762)) (q (w 0x49609283e90ba2 0x1fc21f4c42108c5 0xb5c4034b3f8192 0x18742a2884518de) (w 0x227a16bc9dd0c36 0x74c43d49dd8586 0x941b241d3824a 0x10ec5de4365803e))) (q (q (w 0x3006277865e9763 0xa92082c105128d 0x187a602c1d705ea 0x10f44d986611446) (w 0x288e43b82cf124a 0x288c60dc2cd1039 0x194c2fc4a2390ee 0x30fe06487788bf3)) (q (w 0x7b2628c4131445 0x13cc25b4c6f8cc2 0x2c4c1514c9983a2 0x180c6c24cc78362) (w 0x35a6028800c99d7 0x20926c2c2f70122 0x31d443c43e587ca 0x5542314d979886))))) (q (q (q (q (w 0x27364e689de9b6b 0x28e443182c51085 0x21e416988429b7b 0x16345c14dc3945e) (w 0x187c3308dc58a82 0x19826e3c43d1366 0x372e30f8dc98aa6 0x30826e7c43d1366)) (q (w 0x26cc30f86610a82 0xb2c6e34c21887a 0x374e6288dc78bc2 0x37562a085511779) (w 0x10f44d9861f0cc2 0x31442f08dd31baf 0x21445e088469ba7 0xe8c677884e9bb3))) (q (q (w 0x4040824cef8842 0x1cc6778af5025e 0x234447e8779088e 0xb3c16580cb0012) (w 0x46424f83f31b86 0x1dac5f082a48203 0xcc00380350fb2 0x32c0048af5127a)) (q (w 0x1e1c39d81008067 0x314452c83f30bce 0xfa401941019ba6 0x4162488dc30612) (w 0x21b43ca873b088e 0x21e42f3877d0f0e 0x31441f9810110f6 0x2f0445541019ba6)))) (q (q (q (w 0x4046cb43e991fa 0x372c30e41019ba6 0x16a42d184b097c3 0xf5430e861f0cc2) (w 0x2f82677c5e1067e 0x33bc6284dcb87aa 0x204c5e0880899df 0x377616a88049ba7)) (q (w 0x378e52e8ddf90f2 0x22d2080c10119de 0x33be0d883131ae2 0x4025c9c39b1725) (w 0x372c42941018822 0x21bc16782cb1212 0x40662885e10202 0x292a628c1591a6d))) (q (q (w 0x1df255ac1d1156a 0x3244ef4cc7998e 0x21c5a487569bcb 0x328c4018afb1a5a) (w 0xa9c0e882cd0596 0x180c22388fc95f7 0x37626f3c62f0c66 0x1df43ca83e905a6)) (q (w 0x111c4c98bc087d3 0x37ae16a89089bd3 0xa9415c823f03b5 0xb2c166880283b7) (w 0x210c16888049bdb 0x218a6f8cded1bdf 0xae26f9c2c71946 0xcf20bfc2a502fe)))))) (q (q (q (q (q (w 0x36626fac25f09c2 0x9745e34d998062 0x37de18783a708ce 0xbd414e823f0571) (w 0x37e658483ec853b 0xdba6fdcb431521 0xe9c6fb824f066e 0x1cec3c486ed061e)) (q (w 0xdda6fec39b0f0e 0x19846608dff8a82 0x380621e861f0c3a 0xb2c4114e038bc2) (w 0x381e16688129c0b 0xbc1f84e0990da 0xcdc4064e0b8056 0x37f40ad8e0d9032))) (q (q (w 0x182c306839b1bea 0x33bc5258d710c66 0x1df43ca81b11346 0x32b44064e0f888e) (w 0x1df40d884471032 0xb341f98b0f0bda 0x19cc1d387169c23 0x31440ad856f15f2)) (q (w 0x219c4028ba3066e 0x3844432886910e6 0x382c70782ed05d6 0x6c439d8e09088e) (w 0x2c3c2f6877d0f0e 0x380c08083f30822 0x38461668800961f 0x380c5878e13904a)))) (q (q (q (w 0xb8c6fd8baa961f 0x76a414c8331052 0x17846e7417f82fe 0x2c3c43d82cb10be) (w 0x37ee166882083b7 0x76e587887b03b6 0x2c3e1658dcf10a5 0x2052701c86f0bc2)) (q (w 0x21bc7018e15859a 0x8140c041db83b6 0x18742a58660840b 0x5940934e038c3e) (w 0xc4c69a88b49c2f 0x386619b8d709a6b 0xb3c70dc8fd11a2 0x2bf42f3877d0362))) (q (q (w 0x76c1f981010822 0x118a70ec1db14b2 0x388657b8e1f8612 0x111c2088cad10cd) (w 0x294c3be81b110da 0xfcc70e887b10e6 0xb3c4844e1d8202 0x76c70e8da89c47)) (q (w 0x3876106852083b7 0x9c4488898d0245 0x6bc48f866104be 0x9c6329898e835f) (w 0x104c0d7c1af1231 0x8fc6b24e258202 0x359615c829f047f 0x2072712c1db1c49))))) (q (q (q (q (w 0x104c41e4e278826 0x249a712c1db1c4a 0x38960ed8e250826 0xa82714c4130f19) (w 0x38a2151c2a3175a 0x21da5d6c1db1c4a 0x76e0ed8bad0826 0x2eb64f98b431ba5)) (q (w 0x1df26e9cba11781 0x6cc63b4e259992 0xb8c61b85e698ef 0x229648c88a50c1e) (w 0x188e2e28623094d 0x18342b98d1304c9 0xc3c1d382cb0c16 0x1cec54086310c66))) (q (q (w 0x1e243c387950dda 0x202c40785e70efa 0x1e6261bc447100a 0x59443547758eea) (w 0x1740b5810690d7 0x16b42d48d109a27 0x293430f86610122 0x16b621e8a431366)) (q (w 0xb0c44c8e19113d 0x29362f3877d0362 0x218c43683371ba5 0x344c2d68a4d10ce) (w 0x76c15383f30196 0x1d4470c876a949b 0x17404882f71402 0xa9c521803100ae)))) (q (q (q (w 0x1b2c13240318362 0xe9c04f87170596 0x41c0a7830f08ce 0xe7c2b485730062) (w 0x18c4319860b0c1a 0x34d43ca82a703be 0x1bb439d8a5f0362 0x179c3be87890f0e)) (q (w 0x6c46b84031854e 0x1334365c5e30efa 0x3446433886d066e 0x30de1668c371025) (w 0x187c40d85531005 0x18cc2b482cb059a 0x1d44656876a9ba7 0x3346e982df1402))) (q (q (w 0x6c4153803107c2 0x34442f3877d0f2a 0x29346888ca307e6 0x16b2018c1db07e6) (w 0xf8615380cb1a26 0xf842d6c2cd1031 0xfcc0188873114a 0x2c62018c1db0202)) (q (w 0x76c43683e10586 0x3822500c031088e 0xc45008a4d888e 0x15446ff40318822) (w 0x33463078cd09403 0xb8c44c8c8b113d 0x6c43ca8cd10c62 0x229645285e70efa))))))) (q (q (q (q (q (q (w 0x111c645c2c310d9 0x381a452c8a51632 0x179c3be81b107da 0x37e42f34b199a22) (w 0x38045268b1911ee 0xc4068841107e6 0xa9c15040318202 0x2bdc6698c92949b)) (q (w 0x2c3ec8d9d0ed6 0xb7c17b8091000e 0x32c6898a43149a 0x29746884b19854e) (w 0x2c666cb8b191aea 0x2c64649c4471b75 0xc40ed810107e6 0x6c41f688f09633))) (q (q (w 0xfc2668c5e70efa 0x133419b85e31612 0x3344439886710da 0x104458c80d11926) (w 0xc608083f30062 0x290c52682f70121 0x290e15380cb1a26 0x288a58cc65d03d9)) (q (w 0x59404840318062 0x15c0648d13020e 0xcdc71285e29927 0x2bdc70d4cd1899a) (w 0x22826cec7950362 0x38543e68a430586 0x386616588529bff 0x231a714c0c90ef5)))) (q (q (q (w 0x179c3be81b114c6 0x298e479890707e6 0x1fdc02d826b1a41 0x1044531405b8656) (w 0x76c4378dff01a2 0xc601881011206 0x298e47a896d11f1 0x1e0a4aac955121d)) (q (w 0xb0c40247839a7e 0x350c43a4d21858e 0x11d44b7870c9bff 0x2404386890492df) (w 0xc2715c5030a12 0xb0c45640318826 0xd941e68a34915b 0x9ac0ff82010536))) (q (q (w 0x8060738063054e 0x7dc133826d0121 0x290c4564365833a 0x2bc23eecdfb0fba) (w 0x247420888d3066e 0x249c2f3877d0362 0x76c47f87dd07e6 0xc443d80310202)) (q (w 0x40628485f88063 0x1fc2018c4130061 0xbdc17a80911b32 0x6c416787d91c36) (w 0xca0edccaf0efa 0x17e608c82cf0746 0x76c59b877d0f2a 0x76e65780311b86))))) (q (q (q (q (w 0x38040ed83f711e1 0x37f40a781088fbb 0x18cc6cc860b0c1a 0x383c5258a811ae2) (w 0x6c424f82df05ee 0x1fc6223877d0f2a 0x34d42238e0b02fe 0x6c424f80311c12)) (q (w 0x3822456ca5b0efa 0x37c445688ff87ee 0x17e23eec7dd195e 0x1e547008dc3166e) (w 0x38222fcccaf0efa 0x32bc3be81b11aa6 0xca4013491d81a2 0x17e447f891c9487))) (q (q (w 0x374a2fcc7dd0532 0xafc16f82f7169e 0x3343ab820b0e22 0x382416684471be2) (w 0x32bc065877d0f2a 0x17e40658a5d0fbb 0x15041c58bf08bf3 0x10f44d9861f0cc2)) (q (w 0x27c2334af18faa 0xc45788dbe9aa7 0x17e62fc8e110bf2 0x17b470088ad1bdd) (w 0x2094267886d07ee 0x1c49e48ad8bf2 0x10840048af513be 0xb547108dc3100a)))) (q (q (q (w 0x1cec436844707ee 0x32bc3be87870f2a 0x17e441288ad10f2 0x374e6fc85ec915b) (w 0x344436844707ee 0x17e441284cf115a 0x187c6e48842915b 0x10846e4c2d10c3a)) (q (w 0x1e1c39d8def88c6 0x21b422383f70bda 0x21e26fcc15b099e 0x20146fc8e0f85aa) (w 0x17e441288ad0196 0x10f45f08dd88bf3 0x20cc1fb8828915b 0x22b616588ac9053))) (q (q (w 0x32bc3be87951946 0x31d42fc88299052 0x2d0c2f64dd98bf2 0x133c43683f71782) (w 0x37646fcc82510c6 0x6bc41e45f98bf2 0x376627e89ce835f 0x6be43b849f035d)) (q (w 0x17e443b8b190bf2 0x2c66472861e8bf3 0x24270dc38f10ed 0x434085829d0152) (w 0x17b43f882a0853b 0x37c452d891d099e 0x38242238e0b1a6a 0x133c2f6877d0362)))))) (q (q (q (q (q (w 0x20140ad8dee8fe3 0xc470087f0923b 0x148c66245f98bf2 0x380c30f831711ea) (w 0x38243f8c7d5087a 0x21b4657877f0f22 0xc426785f907ee 0x2bc65788e108bf3)) (q (w 0x17e601885f9104a 0x36ec2238b1303b5 0x76e657877d0362 0x111c0ed810510f1) (w 0x1cec3be87951b76 0x36ea082ccaf0f0e 0x378c08281db87ee 0x6bc082c5f91b7e))) (q (q (w 0xc9c27e8360835f 0x11d4262853a8bf3 0x162e2c589248a77 0x2472082c105035e) (w 0x17b43c3873b0fba 0x38241fb8447099e 0x32c70981050196 0x4140658de3020a)) (q (w 0x6bc60d8876835f 0x37e2082c1050196 0x4146cb81051052 0x2cda082c1051c36) (w 0xddc0288b3f0532 0x24f457a843f0ef6 0x1443bd41af8f9a 0x6bc49e816b0222)))) (q (q (q (w 0x214c00482cf1212 0x1f3416688150596 0xb0c43741af90de 0x6be0d782999142) (w 0xb2c714800910a5 0x6bc43782cd102a 0x41414c8031020a 0x136c70188f4820b)) (q (w 0x385a0d7c7f1087a 0x1cc5f380910226 0xb3c00487d90ef2 0x23c214ccc051b86) (w 0x1dfc3c88031035e 0xa620d7c81310da 0x35d41fb84471626 0x2cdc5d880328533))) (q (q (w 0x21e424882df1b86 0x4140188e010532 0x6bc3be81b10f2a 0x27046fa8b188067) (w 0xfdc15d82bf05be 0x1d5c1d08a6a8533 0xbdc3888b37147e 0x200c4078299022a)) (q (w 0xfdc69a84471c16 0xcc40282cb14ba 0x1df44d181b1035e 0x302447a40338062) (w 0xc9429f8376835f 0x23d447c8dd9064b 0x179c26d84e1125e 0xcc63280330bca))))) (q (q (q (q (w 0x14fe166886c8067 0x37223e6c2cd1c1d 0xfdc2318421059a 0x1cec3e6853f088e) (w 0x21b23eec15b0f0e 0xcc3ee82cd18ca 0x1f7616a88fc8067 0x21b23f8cc9f1009)) (q (w 0x22b4414c8631782 0x365c019877d0f2a 0x37ca456c0330fe2 0xcc45688f18232) (w 0x12f426d81ae915b 0x2c5c63285e5118a 0x3194645889e835f 0x2bc2019c8ad0066))) (q (q (w 0x36fc01988250062 0x37cc3f840338066 0x22b62b186328fe3 0xa6248ec5ad10e5) (w 0xbdc6f882cb022a 0x32c407875701fe 0x382c69a82cd019a 0x2474703844707ee)) (q (w 0xfdc6f740ff8196 0x2014436815b088e 0x6c439d80cb01fe 0x4143be87871346) (w 0x319447b40ff8066 0x138453688f48533 0x31942f288c509b6 0xa6614c891d962e)))) (q (q (q (w 0x2eb207fc10501fe 0x1e5441480cb059a 0xa6407f80330efa 0xb3c40240ff820a) (w 0x3fc3e680cb103e 0x32c70840ff8066 0x288c07f88250066 0xb3458788148067)) (q (w 0x273a07fc03310de 0x3fc7114105864a 0x2162019c03310de 0x3fe428884b1a7e) (w 0x2440b58d850221 0x299452d8d2d1aca 0x2469d42998012 0x288e1558d1a864b))) (q (q (w 0x10f43ea848f0c3d 0x206c69f880c891f 0xb342478a3f9032 0xaac4d785111446) (w 0x242247c9670ca6 0x29946d58d6505ea 0x382536cd2d0196 0x253c2ce81b308be)) (q (w 0x1bb436186af061e 0x15a454087a10f3a 0x206440d82df04be 0x111c1668d65102e) (w 0x12f45118a6d0556 0x123c28089670ca6 0x38654c82ab135e 0x376c08a832912f5))))))))) (q (q (q (q (q (q (q (q (w 0x1e74357859d0752 0xbd417b8a811b32 0xb446b2884305be 0x378443687b1097a) (w 0x20144d788750ad2 0x194c4398dff14da 0x318222fc2ab12ce 0x265c690448f8ad2)) (q (w 0x2e430789ad0a46 0x378443a844708be 0x194c070887310da 0x36441bb40e192ce) (w 0xa741c583d10536 0x10f43ea8a650c3e 0x13d44b386530196 0xa6e1558d2d135e))) (q (q (w 0xcf42b186bd0119 0xfd412f84470c4a 0xaec0738114811b 0x203404682df0542) (w 0x205c3d2880f1016 0xcfc25e82cd0536 0x2b3c4d784f51446 0x23601880330556)) (q (w 0x23414ec2cd1035 0x3844b386530536 0xcc54c80330062 0x10e470e8bbc811b) (w 0x148c29988430c3e 0x1abc678859f0ac6 0x20140ad827b0e72 0x2b3c43884bd0536)))) (q (q (q (w 0x30ec1d9886d07ea 0x21d424f82ab135e 0x201222fc9670ca6 0x167c0ad8523132e) (w 0x1e7439d86af04f6 0xecc22f88290f3e 0x378443a844707ea 0x127c046886d1876)) (q (w 0xaac4d784bd01c2 0xc401989670ca6 0x367c5368e10811b 0xaac4b386530062) (w 0x1a2c5d540e18066 0x2e430782e304f2 0x140441b847501c2 0xaac4d78d9f1072))) (q (q (w 0x194c0468833104a 0x3842070c03312ce 0xf9401880330536 0x236046882501c2) (w 0x7c070c16b0169 0x1de4039822b127a 0x34b46e182cf00ce 0x35a449e445f8556)) (q (w 0xfd419b85948c4b 0x117c52e459595a2 0x1cc070445f9b2e 0x19c4ef893d0c4a) (w 0x2e8441440678f62 0x210c16a880500ce 0x111c1fa833705a6 0x21cc43c886d10ce))))) (q (q (q (q (w 0x16c42d785a908be 0x23432f84ef1b02 0xcc1558967135e 0xcdc1fa83ea80cf) (w 0xa640048e28811b 0xb0c16588a110a6 0x12aa070c2cd102a 0xaac070429995d6)) (q (w 0x228414d8e1481c3 0xcc01880e10586 0x19c6d4806710de 0x17ec60085fc8067) (w 0x38607f885680cf 0x2cc207fcdff10e5 0x13fc33080cb087a 0x211a14dc0310066))) (q (q (w 0x34b44c2445f8596 0x16a61538a851436 0x1f5430c854508dd 0xa6c2d48661087a) (w 0x389214dc0310066 0x111c1fb8a6f066e 0x23d4488890d1192 0x336c02d429b8536)) (q (w 0x289c00680c90686 0x16e15380630a0a 0x299404880cb1b55 0x21c416188a31a9a) (w 0x34b4018829b00b6 0x3832064c033054e 0x1df40d88d71059a 0xa6e60d892f18ca)))) (q (q (q (w 0x21dc439892f1a21 0xd9a2d4ce090536 0xa9c2828a27110a 0xb3440b45af80c6) (w 0xd0c2d785b190e2 0x34b401880c90b52 0x1b2a064c033054e 0x280a2d4c4c1066e)) (q (w 0x16be47b8851032e 0x2f0406883e108bd 0x1e442d7844707da 0x1df43bf81b10f2a) (w 0x373c019892f1522 0xf8601887d5062e 0x111c0cb8cc90fb5 0x11d424e84c3066e))) (q (q (w 0x246446788fb10b6 0x1f5418b8dcf07c2 0x24bc2d441978062 0x21dc439886710da) (w 0x65e064819707c3 0xf840cb829b1c11 0x35346de41978192 0x373c6d58cdb0122)) (q (w 0xa9c69680310196 0xa6e019819700c6 0x53c04982df186d 0xf8608789470542) (w 0x142c13582011411 0x123c1f0881b01ce 0xa9c0ef8e09059a 0x23fc4eb877d00c6)))))) (q (q (q (q (q (w 0x2272100c3430b5a 0x306a1f0c61b0a92 0x65c14d8d2d0402 0xc401982a70192) (w 0xda428588748403 0x1cec23383a9091e 0x56c2f1877d0f0e 0x2014260844707ee)) (q (w 0x80443b887310da 0x65c031829b0686 0xcc15380310192 0xc9c28283668193) (w 0x2a2c504419780c6 0x19f2100c50b04d6 0x18c100429b8ad2 0x24402e8d148403))) (q (q (w 0x335c0a5829f0492 0x34b40e882a70196 0xc401980c9054e 0x7446638a9088bf) (w 0xfdc2238033054e 0x1cac50a448f9c12 0x21da24ec1d109da 0xcc064848f15f6)) (q (w 0x344c4a340c988be 0x117e06582a70216 0x99c0fb81a31399 0x24ac2f183e906ca) (w 0x3534452805b0402 0x4440b58091039e 0x3440658343054e 0x229202dc45f01ce)))) (q (q (q (w 0x17403180911a9a 0x117c06880e700b6 0xcc15380311a5a 0x378c06481db0192) (w 0x1df4548405b8192 0x27720edcdbb133a 0x21b46d580911a9a 0x39c0ed83f7125e)) (q (w 0xa9c065845f01a2 0xc402d8d2d091e 0x162c0648033054e 0x2c3c437405b8192) (w 0x21bc70a805b0193 0x16c4378e2300b6 0x99c59e876a80b7 0x76e47b8a6306ca))) (q (q (w 0x35340ed8de90171 0x3440b58091039e 0x117c2848cdb0222 0x2f6c4d78a370196) (w 0xcc153805b1a5a 0x1dd446542018062 0xfd430782791782 0x73c6a681db0172)) (q (w 0x4444aa816b0122 0x28dc065850919b6 0x34b45ed8201135e 0xc401982a700b6) (w 0x340438d8283b7 0x7d64d781f103ea 0x17402b82a71a5a 0x76e02d803303b6))))) (q (q (q (q (w 0x1dac3a887830ebd 0xa9c08689fb019a 0x112c12989bc821b 0x24cc674859d0a4a) (w 0x1cec3b2848704f6 0x1d343a9895f0f22 0x9c0d983171a12 0x5cc04980a51692)) (q (w 0x56c06681a30222 0x8061d9856908ea 0x1dac13cc1cb06c9 0x298c47c820107d3) (w 0x1f1c45a88f7118a 0x2554153881311aa 0x25b40d98b488403 0x1cca22fc29d189e))) (q (q (w 0x2384047827b1336 0x4440a7817308be 0x3442f081df019a 0x4340738201088e) (w 0x26bc25e850912aa 0x23e1538bdb146e 0x25b43a881b306c9 0x16b414e8d3f189e)) (q (w 0x3440738201011e 0x12f42848955021a 0xc45ed89af146e 0xcc153805b1a5a) (w 0x148c115408f83b6 0x34243a68791090e 0x2d2401381b3062e 0x4440b980af014a)))) (q (q (q (w 0x15a423a80cd0346 0x298c47c83e902e7 0x14244aa84bd11ee 0xa9c5ed8a37135e) (w 0x5cc13c87508403 0xfd446588cd12da 0x255408680e70402 0x26bc51b84bd0a12)) (q (w 0x34b40188bdb011e 0x76c01982a700b6 0x15c02e81f4811f 0xa9c02d8d2d011e) (w 0x142407f408f8066 0x23c15389af146e 0x5ca047c05b0066 0x35043bd80cd19b6))) (q (q (w 0x1e6c5d388a114f6 0x197c715896d0e9e 0x12f428488c7120a 0x34b44b389af146e) (w 0xa9c5ed89011206 0x16c6b6808f11e6 0x2282086c0310066 0x1d3c3cd8ba7010e)) (q (w 0x14240f88e2b120a 0x17403188c7135e 0x23c48188f3021a 0x16c6b682a71a5a) (w 0x2f92018c0310066 0x257c3ca84a70b8a 0xcac0d487e68067 0x21ec6b38a5880b7))))))) (q (q (q (q (q (q (w 0x97400940318062 0x1a743508c550d1a 0x15cc189844b01c6 0xa0c538802b073e) (w 0x343449c80f30952 0x257c4ad81bd152e 0x1e24361877d0f2a 0x2d82047c4cf05d2)) (q (w 0x33da086c95b0f2a 0x2dfa0b9c48b0b8a 0x18cc3058c25073e 0x12d20edccf714e2) (w 0x354a0f8c5630366 0x3cc59041f58136 0x6f4267810d1a1a 0x91a100c95f12b6))) (q (q (w 0x5ee25b84b102f6 0x33da123c1430609 0x12e454442798c06 0x3634330432b8056) (w 0xfa621e89b30c3e 0x2142011c0230665 0xcce43682cb17c2 0x2a342f385c519c1)) (q (w 0x216c42a852319ee 0xb2c5f0861f1622 0x2efc30f445f888e 0x1dfc2e2879117c2) (w 0x21c443b85ed19ee 0x111c701845f08ba 0xfa421e83f30666 0x308401884130822)))) (q (q (q (w 0x2ba443043338826 0x76c0b18dfc87d3 0x117e6fa845d8372 0x2d7c49a83eb0c66) (w 0x1e54677820111d6 0x182c306895b0362 0x33dc3be89a30c06 0x9dc195844714a6)) (q (w 0x104c0f683f305d2 0x9e443c448f9b76 0x36ec223848f10ee 0x123e20983f307d2) (w 0x182c306845f051d 0x35c4538863311d6 0x382c49a84911496 0x6c43ca8cef0402))) (q (q (w 0x294c3be89a312b6 0x117e22382e907e6 0x9e2292c2c91151 0x20f4419883f088e) (w 0x19742478279904e 0x104c1f980310666 0xccc20980c88667 0x7ba064c3331b52)) (q (w 0x37da199c02b005a 0x182c30686ed0e76 0x179c67b87890f0e 0x3782247c2e912ae) (w 0xa3a2d4cdf113d6 0x18cc305860d08ba 0x24d46b88a4b14e2 0x256c0d887951bea))))) (q (q (q (q (w 0x31342d6c77d1346 0x20341748447162e 0x1e94407880b1026 0xfcc4038e271002) (w 0x2f8416888448b5f 0x118c4bb84211126 0x111c58b87870e76 0x56c44888871102)) (q (w 0xfac6fe86328c4b 0x2314223848e8cfb 0x123e45788c1119e 0x1a2e1688dcb10a1) (w 0x6c43ca8cef0cf9 0x33dc3be860b0c1a 0x111c1748957162e 0x97c4d8827a8cfb))) (q (q (w 0xb441ea83708d97 0xba422386cb0c22 0x1a2c33e83f302b6 0x56c24783f302b6) (w 0x104406485af0c4a 0xf5601883f30826 0x117c4678ceb1249 0x189417483d50fba)) (q (w 0x104420985af07e6 0x120a1eac0310192 0xc3c62883a7045a 0x1bb439d828f126a) (w 0x1e243c3895b0362 0x33dc2f385c70efa 0x20b422382e902b6 0x1ea4413883d1066)))) (q (q (q (w 0x16bc1ea882f1056 0x104406483f30062 0xb1c45043d58826 0x152430d86611aba) (w 0x117c5dd8be088bf 0x37ac16888531206 0x13942f6877d0402 0x241c47988c705d2)) (q (w 0xf544448835102a 0xfcc06484130822 0x16402d40c98062 0x23e0478cae80b7) (w 0x282026c0130099 0x30e4147403b8076 0xf560de8b4a8143 0x363a22fc65318e5))) (q (q (w 0x2a7c1bb448f8ca6 0x2fbc21f80730352 0xcae19587c68b5f 0x1e7436e869314ed) (w 0xba42b486330f42 0x186c2a08bbc8c4b 0x1a2e3298cc10cfb 0x1d7e4398b6510e9)) (q (w 0x6f426586231729 0x1b5c3cd86d90d26 0x1b5c4d289388daf 0x1dae2b484cb172a) (w 0x2a5a2ffc6530bfd 0x1b5e36b876b0b8e 0x97c2b48bcf061d 0x1dd60a481148ed7)))))) (q (q (q (q (q (w 0x159a2c9c593061d 0x1dee31986310c1a 0x1e0e2b384830c5d 0x18ca3cec4b90f69) (w 0x12dc2b183351742 0xca3e3c4f51716 0xe945f040338ad2 0x1fc430d86611aba)) (q (w 0x200c04785591032 0x380a3edc611103a 0x1f7630882cd1022 0x23c65782010ef9) (w 0x10f4701408f85d2 0x206c6ae83a08403 0x268c6fa8e030fcf 0x27cc401881907ee))) (q (q (w 0x1e94407880b175a 0x3b404782010fb6 0xc43ee82e90596 0x20746e7885a8403) (w 0x80616682cb0402 0x201c6e782cb1089 0x5ca3edc031059a 0x136c22383f70f22)) (q (w 0x21544288b110efe 0x1f546e781af062e 0x3243ed82cb0402 0x2f846fa87e682e7) (w 0x20645d689a307ee 0x202c4f988031026 0x5cc16687a5101e 0xba416580ed011e)))) (q (q (q (w 0x373c60d41738fb6 0x5ce165817310b6 0x5cc7028dcf1c21 0xfac22e8de682e7) (w 0x6c43ca8df516be 0x182c30680df12b6 0x33dc3ce877d1346 0x23f422383f718ca)) (q (w 0xb3c45e87d711d6 0x2ba43c682e9011e 0xfdc13c41af81da 0x5cc0d7883d1066) (w 0xc443041738062 0xfdc2d641af82e6 0x21cc436891d088e 0xba43d7886510d2))) (q (q (w 0x111c1fb84628403 0x3b4047820084f3 0x23e01881af02e6 0xdbc3b183b10ce5) (w 0x21da100cb7b0aea 0x802047c173011e 0x18cc23382350946 0x1cec147893507d6)) (q (w 0x18344ad81b10f2a 0x1df43c385c70c16 0x111c1748c6519ee 0x20040ad836f87ee) (w 0x1ea441e88331842 0x6bc047882f1056 0x111c1fb8cf6811f 0x218443c886d0c06))))) (q (q (q (q (w 0x5cc04781af90ee 0x16a4187408f8062 0x265a0b9c80502b6 0xb3440383b194ae) (w 0x201a22ec2cb108a 0xc422e45a9859a 0x1da4146833c8b5b 0x12343a487450dda)) (q (w 0x2f5c588885509ae 0x213442c8d6b04be 0xb2c42887ab1092 0x35ac5eb8854851b) (w 0xe2c1d8828c8f1b 0xc5c30f86530a46 0xba43ea843d1366 0xae43ba82be851b))) (q (q (w 0x187c2ae8cfc8eeb 0x1e963ba89c1041a 0x8345dd8b450c3d 0x2a641468ded0eea) (w 0xa3604780c90b5a 0xc141228b8b07a1 0x364428e82bf0292 0xe2c312856110e6)) (q (w 0x187c43a8bc314f2 0x1f5421e83b10d16 0x1ac01d45ad90c2 0x10a42b387130cd6) (w 0x37406f8b7b08ca 0x18342b6825f036a 0x1d7c14782910c16 0x1cec5388a4b0c66)))) (q (q (q (w 0x56c4ad8795021a 0x201437186e90dd6 0x111c17485ad02e6 0x21843d7886510d2) (w 0x303c4cb403b90da 0x1ae05c82c51086 0x2e403582c71009 0x324018828d0076)) (q (w 0xec4702403b811e 0xee01d88251c22 0x60c48a889507a1 0x1e5c2918547048a) (w 0x2ae449f83050442 0x83415c82bf0292 0x3450f807306ee 0x1ae3ec80090196))) (q (q (w 0xc41678c75145e 0x43601d808f0192 0xae450f820d06ed 0x29720b9c009001a) (w 0x1852086c03b021a 0x8842918025169a 0x83415f8ab9127e 0x3450f807306ee)) (q (w 0x1ec400480cb02e6 0x210c248879912d2 0x2e2122c60310da 0x21e416982450592) (w 0x434018886105d2 0x377c064808f0076 0x36fa047c03b021a 0x23201dc08f0076)))))))) (q (q (q (q (q (q (w 0x28ba047c79f0e16 0x1b5c31240b982e6 0xec440a40c985d2 0x4361658853059a) (w 0x21bc01d8e230076 0x99c6c9403b8076 0xa360e684b6848b 0xafe1cf839d0c65)) (q (w 0x58c187809f08d1 0xf462258db4813f 0x1252214c4c112c9 0xecc5b444658a8a) (w 0x23a224ac4d50a66 0xf4c04280b31386 0xd061a085fc8167 0x21421e9c0570ef1))) (q (q (w 0xcf22d6ce091b9e 0x8d40ed8b9309be 0x18cc0b1830d0946 0xafc1b789351ae2) (w 0x6c43ca8cef16be 0x179c3be89a312b6 0x111c17482770656 0x1f045f0885a82c7)) (q (w 0xb3416585ad02c6 0x68c3ab41db8c22 0x19841378223033a 0x27041d085490c36) (w 0x88e4018ca317c2 0x76c2d683f710b5 0xb3416582231b9e 0x76e3ed803b0062)))) (q (q (q (w 0x2b6c1b483230165 0xab420980630a1a 0x221c69f88808167 0x3822111c88d111e) (w 0x3841d8832b947e 0xd0405982cd0596 0x104c15687470c02 0x76e01d803103b6)) (q (w 0xcf60ed88051bae 0x1ebc432886906dd 0x2184436815b10ee 0xcf619e81db0062) (w 0x18041a080b301fd 0xcf420982ad0e8e 0x2ce01d803103b6 0xb3c0f6816311f9))) (q (q (w 0x58c1fb88fc82c7 0x6bc57481ed059e 0xc605980310cba 0xab432f8509135d) (w 0x2514018803b0166 0xd0a018c03b0062 0x7340fd403b893e 0x1e542cd40b3833a)) (q (w 0x4320b1c56912be 0x388c018886f0062 0xc6018886f0062 0x2a5a0d7c5411ab5) (w 0x11c33641cd843e 0x7b60de8d6283b7 0x217a10fc4f70519 0xb2c410828d8762))))) (q (q (q (q (w 0xc443d8031059a 0x21ec19ec03114b2 0xab45ed40318062 0xdfc1c1848c8683) (w 0x1834222863086df 0x112c2b8868c888b 0x19c430586310c5e 0x15c6222842f0e5a)) (q (w 0x1e5437387370b25 0x1dda2c9c6a30d4e 0x187a2cdc0090b5e 0x32dc6b545ad8aba) (w 0x342c42c86531982 0x180628683748b5f 0x122c24485311645 0x118a312c5c50c1a))) (q (q (w 0x1b8c3ca83a70ae2 0x1e722b8c6eb0e76 0xe40fd468b81b6 0x1cb604a80f88daf) (w 0x187a232c50308c9 0x1c741de475f8aae 0x25aa1dec6731712 0x156424b471d8a12)) (q (w 0x95459d44978a06 0x223c24788068eef 0x1e5e550830e891f 0x7a23afc43f0ebd) (w 0x29c23d4c04909ca 0xac6c447db9322 0x1f9e39d8bfc8fbb 0x12923f8c1d11771)))) (q (q (q (w 0x32e2189c313062a 0x81c13a480b84b6 0x205e02481e684eb 0x24097807313bd) (w 0xc4418a8486907b 0x2ea45cf84b2910b 0x1de4028893c913b 0x10643ec82ab0222)) (q (w 0x22860048c3f02da 0xde20a803713cd 0x210a452c2ab0bf5 0xb2c4d348cf9a8e) (w 0x35aa470c655059a 0x14743ba48ff8aae 0x269438649118ac2 0xf4c0884915972a))) (q (q (w 0xf4e0048c3f02da 0xba41838d2510c1 0x10543004919859e 0x1fc615487f08c03) (w 0x2a4a48ec2ad0fc9 0x151c5de492b8f22 0xab44e9492f8ab6 0x574131830e9267)) (q (w 0x259662a829084c7 0x187a4b5c4e103cd 0x1d7c42a496d9786 0x1740fb49778f1a) (w 0x8e1c6802292f7 0x35ca1c6c54b1afd 0xd146be45538aa6 0x1e9e09287a6933b)))))) (q (q (q (q (q (w 0x2b423dac1250f69 0xbc5c949a58bb6 0x1b5626886d4934f 0x1fda1adc5cf06b5) (w 0x2c1b247f780a6 0xf5626283d486cb 0x324a311c5bf0c45 0x49431349ad800e)) (q (w 0x26c62ed8ca08c4f 0x1652043cd2d010d 0x176c66945958bb6 0x23e2ed808e9383) (w 0xca0b1c5d502c5 0x176c04640338baa 0xa5625f8294811b 0x321a100c39f0401))) (q (q (w 0x69438e49c387f2 0x6fe19981be8e3b 0x1a7a10bc083042d 0xafc3c1469f95da) (w 0xef661383bc8f07 0x3221eac5dd07a9 0xfec4e040c98baa 0x27362978d9a9383)) (q (w 0x2882314c4030c51 0x29c414849d389da 0x1e544ad8139026e 0x15b40dc80a0826f) (w 0x2b4a050c79512b6 0x17644ad87951872 0x22e4269848a8273 0x233a18ac311062a)))) (q (q (q (w 0xca4ebc86f0caa 0x7444398dc10c46 0x1e544af858d0366 0x279e0e882a493bb) (w 0x12a24f9c6b70ec5 0x326a016c02f005a 0x11bc2494a098cb2 0x22a22bdc5a30af6)) (q (w 0x172c54b4a15858e 0xb343ef45cb88ea 0x28860a080e89437 0xa5246dc8db19f5) (w 0x286a511c25f14c2 0x31243f14a53887a 0xdda529ca530596 0x1ff2530cbd70ebe))) (q (q (w 0x294e3f28d3114a6 0x298e20c81d30061 0x5b406584351079 0x29b662182d5100a) (w 0x210a537c65916c5 0x74a536c2d314da 0x320c43c4a778c42 0x188453b803114da)) (q (w 0x2a260668db894db 0x29b2546c0571619 0x20fa549ca53059e 0x228452e4a9991c2) (w 0x195416188ab145e 0x494310833d12ce 0x28bc0358a5c9143 0x298c16188a911c2))))) (q (q (q (q (w 0x1ae0928621067a 0x2a620edc04103b5 0x188419e88a100d6 0x294c5368a93024a) (w 0x2604546877880d7 0x2e9c4548d4d14f6 0xa6c3a7885d0f36 0x23f448d89210e1a)) (q (w 0x180469686f911a2 0xcf46178747055a 0x25ba300c1250c42 0x23f445488d10c1e) (w 0x248415683d3146e 0xb2c42e8a5d185e 0x9dc0928621067a 0xe5c48d86011126))) (q (q (w 0x298c03582ad0e8e 0x29b40928621067a 0x252a1cbca9314a6 0x244a1e9c2cb17fe) (w 0x188419e8a9311c2 0xe5c5298a6d024a 0x155c2a28bb4872f 0x11fc1e980c91296)) (q (w 0xf4c1658b1e87a7 0x180628d8ba887a7 0x183e2c484b102f6 0x298c1cb834100d5) (w 0x2aa035c62114a6 0x75467c40ab85d6 0xd062738ac70926 0xe5e2b484c90949)))) (q (q (q (w 0x162a273c0cd07c5 0xcc427346f980d6 0x1d3e06687c489cf 0xb3442d83b11039) (w 0x1ac43b86f90596 0x1be6075810880d7 0x256c09c81f103dd 0x36c4e141f181b6)) (q (w 0xc741aa47c585d2 0x7940db8c589143 0x260620f83ea92df 0x298e20183fd11e5) (w 0x2892536c40b14dd 0x196643a88250cb2 0x20f2537c5090bed 0x3452d80cf08ae))) (q (w 0x370c4028009086a 0x26d2546c2d50f62 0x175c66482a30d46 0x1a3c1ab42a3893e) (w 0x8643e849b588ce 0x17d42d985bb0eb6 0x108c33b42198be6 0x5bb95f2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163423802475829895813851561988),(4,102815948365981),(9,10920940892388331929605),(14,574470677118281420653844545669),(17,125357748953229),(20,1261056276323049479),(22,13208400238713586335751),(24,139653010366582),(25,124826276857169123925016614),(27,9187564039926101377176),(29,1630311),(37,9740061028098951421956),(38,49186790657690541945617043362045624329),(39,9740205152083120300036),(45,8449514104402369257605),(50,756688309946753156),(51,76776087826065418050273464),(52,11807051197849604177968),(53,8523808792),(64,14942214005766452543494),(67,6899911046515465175184),(68,12550676639),(70,12618036870511575359561),(71,14130669884555758592073),(72,95668115996806),(74,12986944728738331500553),(79,106397278479194288783081489),(80,1022576860198437413784872411177),(85,2576118583008154376871759281520646),(89,70126220726139199461548168),(92,76170296484948224607567925),(98,1039908020563951809190045401136),(100,572019281995685929),(112,72544035579966148873822252),(113,10256777031044749778962),(114,10256777044239291965458),(116,10604445847),(117,12215107735),(121,1396170314471628838),(127,8855473093254566387764),(128,1139547611097137321),(129,92369782481033),(130,132506722279625),(134,139103254085685),(139,12483518615),(141,12986944725439259844629),(145,314470926117851349310339678249),(146,974901),(152,13134824933800324931682),(154,14093884496544901898271),(155,124826276879664029095944219),(156,124826276843648976442286105),(158,130869688240410236721250326),(162,17047478433),(163,10403119255),(165,101167352037535),(177,124826276857169123924820030),(185,7969849226587675009158),(189,8560329690579020873893),(191,8486358060652213633174),(194,89464347821972611783745544),(203,8449581673792694198425),(204,11363649242107861958661),(213,4706053881015717916512963284738210),(214,125355869667493),(215,9372085532657234575486),(216,3383639),(223,421967250557172199599835663569579493425156),(225,10846928735012546469922),(226,10847144907794660253730),(227,10847144912193109418018),(228,1080987067146305585),(230,255046175757377596626382954532),(233,2080887),(234,1044962120432017571),(236,819750800968704162),(237,1582208708279871308746537518120969),(238,1035927981531652258),(246,10920981455022487576612),(247,1396149973036613654),(248,8377209640309139866940777389547545),(250,12986944728738331762705),(256,18445188629502782599727253331441336326),(257,8782857818176741681820235129421849),(258,788225053687054499),(267,4219248810406530747288944932692101),(268,338961285274378544717382287639316555604102),(270,1035953265466220581),(271,1121523314097201315),(273,72544035579971646431961142),(284,1053944579265757355),(286,8818588603513530818696),(287,126455314186407),(290,6899870508621260685452),(291,1144019320927797409),(296,13577312601638340780073),(305,1441214007326482449),(309,1085464828318040198),(312,1139547611097505976),(314,72542449056393571132047504),(316,106390158144070977000759328),(317,106389641527148872540430368),(318,1148520721598955670),(325,71946574860353840919886549875855400968),(326,1144053404110143532),(330,38387564223370526038818852),(332,89767096033440752204300326),(333,4685981958111746236461),(334,131951865233461),(337,16809309576187719125266181813131952268581192015880),(351,210015244378174),(352,1148520721598988442),(363,9445872502351310798901),(366,8539151961263848210167951115100168),(375,4685909891718796730393),(383,1148519072331587753),(393,13208400242012188368963),(394,13135108667724278554660),(399,1459208065542299652),(400,1459221259950268420),(402,6899911046515733536900),(405,72544035579957352780800028),(409,170428463505415),(412,179226167279687),(413,179227241021511),(414,1144037460923039797),(415,1638599),(416,72846488535441619977429126),(417,1884359),(429,544994935452770340),(430,8707800064226497896588),(434,55616971036922052972101768),(439,13134550210374026240036),(440,9150575920655734013996),(442,1121523865061089449),(443,1917132),(448,129205167038618),(454,132507057823868),(455,12483231797),(457,8744747595567029526676),(459,886403455877045606088843010118),(464,139103926198300),(465,1135035763789889564),(466,128657692524572),(467,12986944728738331992096),(472,16979959965),(477,12396644407632368042000),(478,263409273004556988532299159350387844598478189591920646),(485,628941550004225253878994804881),(488,12987079838376689074207),(489,5192923325414011058467784518066229),(490,13208364209366676987945),(492,84628054283725385901482004),(496,1153060609472176248),(498,12483625000),(500,16912924726),(530,106390158035981287140098077),(532,108203325499060384929980486),(534,262472305979671133941301526556),(546,14093884494344469831742),(552,58493130969887786348735114278743572510),(554,15034212510),(555,1013405584475791494),(558,139100435169333),(559,139104932995301),(562,9335174026812233949348),(567,15705350341),(576,7748690119768194900954016613793798),(577,2576170576490284032236265043787782),(578,1693419987928916023),(583,9335173997667323133980),(584,14093884498192760496190),(586,13577312600539970215981),(587,9335174023511484506281),(588,128658431582372),(590,8523427186985137283208),(599,139654889177207),(604,93998668479510228809474070),(627,1031445275443667077),(652,4685981958661032509487),(658,12483272824),(660,106692389562950235455995936),(662,13134563722822712401961),(669,13134644787066249257001),(670,1040434329870999715),(671,704541),(681,132507057365116),(687,76171182126827645103874181),(691,2576145827663652890332513010057222),(696,240212319150661702159406782400787096999250351530049542),(698,13503521126143666995246),(699,990887036314656913),(700,13503584176538450182190),(701,9482711952804116488421),(707,1080995317913796782),(708,9372026982013452738758),(709,16913465464),(712,1134996177076527228),(713,695760689642557540474770931744),(714,255046177048825342514161827862),(717,76473007541679302886227992),(724,100066027552821),(726,139102986543277),(727,76473745424960746731470892),(728,15302099044),(730,9445818464107210014865),(733,2535593383625649676154847927779360),(736,9408902456312050704557),(737,812120101274010199155186147398),(741,302093036697795595471124054057),(757,1693419987928932440),(764,8892362086603887812806),(767,9335174030109896679608),(768,9187555038226418540708),(775,5152348606011197913644874597843112),(785,108203546882503969046519846),(786,3969705529220019365885815557890145161790652420),(787,217896187293811511616619069460),(788,34155733495842074542809113),(793,1720444884026638398),(794,136904768544952),(795,141303285129407),(801,1153061708312854623),(812,9187491959236345626664),(818,14351864145614343290884),(819,14352044320389790793794),(820,14499438098204019703812),(821,14647012050793696116740),(822,1582191373794258791636246970105860),(823,14610172612439680614406),(824,14794766178158820032578),(825,15089787958356128956422),(826,4464643547225368592420),(828,3481897),(829,3547417),(830,1153060609002668084),(832,1193495687527440388),(833,3252489),(834,3350793),(835,14351918195407746891782),(836,14462598659850004201478),(837,2576158202832731638045163607466009),(838,14794640053176776130566),(839,2892105),(840,13134969048988400787554),(841,3481959),(842,89464311009554755215458312),(843,3219733),(844,3252501),(847,343042845704939769748439498909711468052520),(851,3449113),(853,3514649),(854,140204713058524),(855,3481969),(857,3252519),(859,3350823),(862,3449129),(863,36574175336292354722398233),(865,3547433),(866,10367534088570737836054),(867,2271823009066154195719340926566406),(869,279803768798005839645628506144),(870,140204713123997),(872,3547445),(873,2393542229418190853983397860261896),(874,31133566426172603503026198),(875,8560081976655523119113),(878,3547447),(879,37783396461468940426248280),(880,1121527164602728617),(886,3547457),(887,3187015),(889,3219781),(890,3252549),(891,3318085),(892,65288709594695617777664136),(894,3252551),(895,3285319),(898,2190757759251544668352068463411268),(899,3449161),(900,3514697),(901,3514711),(902,108203546837467422882717769),(903,206716709838952),(904,104466155413667),(905,14610298737421724516418),(906,115457101795695841719967806),(907,15053020595190753755202),(908,14315177848892199338000),(910,1121528813735747753),(911,89464311135655545251635236),(912,279805582186735269287180181572),(913,3800421132487614603289),(914,14499618272979467206722),(917,1040457419346722981),(918,7140101456227307312058351917121553),(920,10872717391),(925,3514721),(926,15637995689),(929,3088741),(930,3449189),(931,136904701190297),(933,13245271212161739063344),(935,990910678767444101),(936,109962035494984),(939,89070911914012),(940,13208440776058035019814),(941,1085464828586475654),(943,139103590523037),(949,38387564200847577482338336),(950,100066430844982),(953,15237560108916996350002),(954,12550750364),(955,10920927395333613625352),(956,138549337817212),(957,519972560543231193803855317375378369150982),(960,3088753),(961,4259615215970149929737662445656066197924478982),(965,4464621025928092917792),(966,9335043405376784203820),(967,4686036011203349413976),(968,3416421),(970,3383679),(971,26598655643977357805666324),(974,2576158202832731638045163607466006),(977,76473745564531099668152348),(978,9334894769545576546332),(979,1396149973036736550),(980,89464975092337560468619289),(982,94568872706092),(986,1396149973036736534),(987,13208440776058035019846),(988,812122821726039217393512292360),(990,55617303037778584380014728),(992,1117014211945234460),(993,855786744947400861),(994,38387896215215457729454088),(995,41376907103126020980240275347679666238),(996,62870636635070970534658181),(998,2064413),(999,140200283398314),(1002,1139529466135158937),(1005,1544804497485185075),(1006,212949262803023434589264822288),(1011,1932097572362117152),(1015,9335169524310440517752),(1016,1121523313090568344),(1019,69218235057809073017856133),(1021,1148518521636069520),(1029,13577312605488242532397),(1032,995395581528948764),(1035,89464347903039054343880729),(1044,1720477320760533044),(1048,3925084980185476507737392852832277893042388998),(1054,66497819940298878983766068),(1056,1139547059931947128),(1063,76170997447677589051981868),(1077,783714856385847430),(1086,279805582334304714428468559919),(1090,1603340847951945795),(1098,9187546028826126966950),(1099,108205022599515166275854406),(1102,61149538700571441563366353491154763824),(1104,812120101569158100485777981445),(1106,1153058408301519001),(1107,828762948092846232),(1108,12483231802),(1110,1720506457818644542),(1113,13134617770966043172905),(1119,15975348768584749072420),(1121,107598567396306946577735716),(1127,140754467323948),(1131,17047142519),(1133,628948804444726307817977856183),(1135,136902688039081),(1136,139104932864053),(1138,139104127131760),(1140,8560230603689764896913),(1142,1139547060871864440),(1144,1523741),(1151,9335119983066949713964),(1157,1157564200911765600),(1160,72544293960501566587109532),(1162,314473646385412922965360189502),(1164,55615273738279747003916351),(1166,1121498023382646808),(1173,1032517256993235576796960292917),(1174,83571004678233),(1175,130307497238580),(1176,106389051204313617468227613),(1177,9335174025162698072217),(1178,12618009843965538787359),(1179,108203030288100962167349295),(1180,886458763938104537795170590761),(1181,596756921190862108112477814918),(1182,6899906537417474179206),(1183,71333670855769177309012108),(1184,3416373),(1185,106389641527147772021833753),(1186,140754199847065),(1187,828762947555868816),(1188,2576128490155799620174094440464390),(1189,140754468831457),(1190,2150185509078721673959301611405318),(1191,89464680070535919931039782),(1192,1139541013557018724),(1193,3481957),(1194,72544035706095530641711204),(1195,4464621020978277064736),(1196,1153058409979248809),(1197,3383607),(1198,15906676909),(1199,3383655),(1200,107900983327660189825122374),(1201,1400686012485402712),(1202,7971754532725210340484412470247428),(1203,140754199961753),(1204,3416445),(1205,89464975272481545563455496),(1206,139103590645812),(1207,221502997050022458877900457933252728683611064518115332),(1208,1391678813230661720),(1209,226507516461160),(1210,170982179258472),(1211,9335043387783591526444),(1212,1040432130579177622),(1213,55617081717386495296479377),(1214,886458763938104537794700689430),(1215,193140408490553001469529890820),(1216,103367511427536988922372166),(1217,8560118009301033877541),(1218,1031417234474451076),(1219,109961364316249),(1220,1441205211233648665),(1221,886400735498763035597200613417),(1222,17181941869),(1223,1153058409979617464),(1224,3137879),(1225,14130737436900499054614),(1226,500914421643819640010762882085025894088710),(1227,16980476061),(1228,106390158035981836896362528),(1229,15237542081323072151574),(1230,1026913081601368137),(1231,3088743),(1232,129757741818020),(1233,3449209),(1234,13208332683068834390054),(1235,3763460089245669244944),(1236,940942028867007175288410570820),(1237,1153058409308151977),(1238,55617007930405251917725829),(1239,136904768422041),(1240,15237474524030059487254),(1241,17181941917),(1242,2109610787560398836092710112460808),(1243,1153058409979617496),(1244,127558718529700),(1245,118753497489429),(1246,2150158270771006118235229424582662),(1247,1153058409173819545),(1248,14130750952647586144329),(1249,314473645795045033567978700808),(1250,2548009),(1251,3137889),(1252,1153058409308528856),(1253,1062975419631304873),(1254,127244054745455832122859556),(1255,129757943210185),(1256,1693419988264558695),(1257,1139537714687090857),(1258,833258850064728116),(1259,1139547601365270572),(1260,127558718398628),(1261,69218419556783805007446152),(1262,8377088303445795997528811545018420),(1263,10872717364),(1264,7416419867933875028104),(1265,1693419988264558693),(1266,1693419988264427607),(1267,1040435979809530006),(1268,36574359983906215380254752),(1269,139104932995245),(1270,13909281931324297969696),(1271,10604470301),(1272,1144053405184139390),(1273,3006759),(1274,107599010140683813456879657),(1275,34155881083305464107999273),(1276,84628054283725385901481992),(1277,828762948092846230),(1278,812120101421584147896101642248),(1279,105015240040582),(1280,16980517101),(1281,13134626772667739963428),(1282,1387138925356941332),(1283,136904768561336),(1284,136905372737720),(1285,8707786535833684967581),(1286,1144053405183885340),(1287,1148557009375518910),(1288,1153060609002799277),(1289,77380144857966264374894761),(1290,12483231773),(1291,140754468577477),(1292,140754467790941),(1293,85772107948056),(1294,1148554810352140489),(1295,118761014403205),(1296,10805772439),(1297,626464155484463181815311835172),(1298,1153058409979240617),(1299,70126146975197199200444552),(1300,842261651340263558),(1301,12550619199),(1302,8892362069009352695944),(1303,16912842805),(1304,138548666081304),(1305,1148557009912398040),(1306,7010586999660439797894),(1307,136902688047273),(1308,12483657781),(1309,66526963769396),(1310,77379554481080115515695264),(1311,594280739471010633980314312732),(1312,17047535735),(1313,7416329789343385321605),(1314,140200283332778),(1315,1148520721666203798),(1316,1040432681274597528),(1317,14093884496543493054526),(1318,855784545856987286),(1319,69825498701876),(1320,1148522920890466438),(1321,1245208),(1322,140204713124060),(1323,16980484269),(1324,139654889193525),(1325,102816619552941),(1326,16912711733),(1327,101167351906367),(1328,139103590645917),(1329,123151275597849),(1330,102816619421853),(1331,1148522920622030982),(1332,463040958504709397275124039712),(1333,990910679035838597),(1334,136905372786913),(1335,1153058409979510953),(1336,1720444882952634419),(1337,99135754527523827993837585),(1338,175926021333001),(1339,1040503),(1340,1144046262788399291),(1341,842273747243442339),(1342,13577312604388730871825),(1343,2150175607069896720337866078683142),(1344,115457101755155197662519358),(1345,140754468774093),(1346,127558718136453),(1347,127008962584740),(1348,7969822190145161535621),(1349,1044945627757355141),(1350,9298172425882391519284),(1351,1085496718383702214),(1352,206716709838936),(1354,13872496536165609447479),(1355,11437445230550093021225),(1357,292183169190877665041144479814),(1358,1693419987324903497),(1361,36573843362444225194147860),(1362,8707786537483153735837),(1363,855785096552456355),(1364,77380144848943669944123561),(1365,13872496543862593617993),(1366,9335119966570517168168),(1367,1153058408905498777),(1368,84628054328766330044620820),(1369,1153058409174204617),(1370,7748452452510427919416937321078871),(1371,11437512780695071825939),(1373,32644797613767974040444964),(1374,2109588490735310581555671108599816),(1375,9187564042126735638712),(1376,106389641527147773028802592),(1377,31434358922440823045095432),(1378,1148520721666203800),(1380,1040435979876753577),(1381,140204713124013),(1382,140754200355017),(1383,1121523316177961144),(1385,11437373172956055093273),(1386,38387305919409498479984711),(1387,11363649243207575085076),(1388,1582191373794443236556237485244420),(1390,132506520723620),(1391,1139547059931512876),(1392,1144052856032034935),(1393,89464680070535919931039752),(1394,76776087826061569222582456),(1395,74961665948353913049776276),(1396,138550679355445),(1397,2941225),(1399,1148550411701772486),(1401,13872496541113680330839),(1402,8117346601489669456017),(1403,14093884498194169839678),(1404,103367511445551387431854150),(1406,138553900974133),(1407,1085464278830760076),(1408,111225861386506195044180016),(1409,1693419988264558633),(1410,111225344855152483302449200),(1411,129757741424773),(1412,3088727),(1413,36574359943366673586241558),(1417,12618253054838561243223),(1418,77380661380308376332140689),(1420,139102986281072),(1421,12214804599),(1422,11437445230550093045801),(1426,13577880060690558484528),(1427,1153061708111863998),(1428,127006881472551),(1429,2576128491667288936085706539925510),(1430,13872496543862459400265),(1431,4766646060626792949985613248184326),(1433,4686036011203349512284),(1434,1153061708514549950),(1435,129205368479917),(1436,1693423287000768553),(1440,57733107761610763644657804),(1441,3137913),(1443,89464348038150891455676424),(1444,6789181034780523896965),(1447,121506639339669),(1448,1148548761762881719),(1449,1139547059931512885),(1450,206716307120231),(1451,2535581007851886648684504450056198),(1452,6494033130150792765585),(1453,12215083159),(1454,1148547113166889158),(1457,1153058409979633880),(1459,12483657884),(1461,3763523139640452431888),(1462,13614165527149926465544),(1463,111225344855152482161369129),(1464,11474406286987721490454),(1465,140754602672223),(1466,99136086609449551411879961),(1467,1080973869852729385),(1468,1153058409979633848),(1469,2292174757820739162940200003551238),(1470,828762947891413055),(1472,2695465),(1473,1139541013557018668),(1474,89464347758918368374235141),(1475,89464679944432381115793433),(1476,2576128492272046993798200480104454),(1477,1121527164602753190),(1478,108203214751036998446268454),(1479,2292179711696442697310855957446664),(1480,13208332683067693391913),(1482,14093884496544566927422),(1483,1121523315305423032),(1484,70619943367099216258004313766825107504),(1485,33615953909756450349072306871418365109981552033798),(1486,2576128492272047016320048250077190),(1489,38387453524891685003911241),(1490,115460680734267067421147190),(1491,1720444884228038715),(1495,18777536198219979176041059576071979040),(1496,128657692794932),(1497,2810137),(1499,123155771564057),(1500,101167352037528),(1501,16980459741),(1502,15705145396),(1504,1720444883154165819),(1505,139104127590452),(1506,2109620692289638907222691686940680),(1507,2271892346101135253292025345753104),(1508,13134568225872584024105),(1509,14610393306415822405638),(1510,31133566412661804620914708),(1512,1022608598670549300166018211927),(1513,139104127590604),(1514,402940849268354554979701151309569871519752),(1516,2576168112700828914875934930616368),(1517,1121522215793655977),(1518,824251651682672790),(1519,1062976521022054601),(1520,9372085536504652988589),(1521,13134590746069945851940),(1523,7969700589106730508421),(1524,1121523315909402808),(1525,136904566972569),(1526,7969880750134926712968),(1527,139103590645933),(1528,128656552034344),(1529,140204444623049),(1530,1720444884832141391),(1531,1441185968370688017),(1532,140754468774113),(1533,1157564199972110415),(1534,1585320401054588960),(1537,108203214755541697383677987),(1538,1040434330542137494),(1539,13134568226422339739683),(1541,140754603065407),(1542,1139541011544252468),(1544,139104127590512),(1545,139104127385773),(1546,138554170245244),(1547,89464348029142592689324040),(1548,10920940892388331905032),(1550,89464348029139843910148101),(1551,15237542078024470020118),(1553,104466155241623),(1555,1585320401323098191),(1556,84628054220671142089334792),(1557,11437445230550361497641),(1558,8892402627246401446051),(1560,1153061708514549982),(1561,13134568228071808999492),(1562,10920972448372451778596),(1565,1121524407165583412),(1566,2393581843499448031193139580682248),(1567,9297888682611179692156),(1568,14093884496544365551703),(1569,1523837),(1570,89464348038150891925479432),(1571,626472619662350487939342082069),(1572,16980345005),(1573,1121523315305283753),(1574,255044061096568090691623116841),(1577,32644797613767974040477737),(1578,14499438109751106387972),(1579,4169428086949006385193),(1580,1764762774112797123438590556241924),(1581,2941239),(1582,12064648055249806393410),(1583,12618009847264073670681),(1585,2576168112700238546999185020272672),(1586,206716306989143),(1587,128654404575399),(1588,9298014799894762520700),(1589,212947450041573385342862540804),(1590,2064443),(1591,9372063014108468805685),(1592,12483272756),(1594,16912957493),(1595,124827752619213018826031174),(1596,125905692565638),(1597,10920981438528873594905),(1598,1148557009912266936),(1599,13023910282177444184112),(1600,2048741269480400219812491260272662),(1601,16980582625),(1602,1148557009912447166),(1604,31132127499067311750717472),(1605,704571),(1606,32702359268957250212440356246034249900080356261892),(1607,172881887523589297107181947861687311925254),(1608,140754200436937),(1610,292182262275129476396125175828),(1611,38387564173814433436606484),(1612,1085494517078352041),(1614,8707655931444424056965),(1617,12483526709),(1618,139104932864184),(1619,3984960646211910869033),(1620,140754200363233),(1621,113945612425733335698423846),(1622,103367511472574634463518793),(1624,1148547113099509926),(1625,2393604140929220610521119094079558),(1626,13577312604388730216457),(1628,111225344864159682825420845),(1629,111225344864155832655675433),(1630,140754602025055),(1631,633902377916202209991721353248),(1632,139104395829405),(1633,9408924972108949561510),(1634,107598382910851808959569961),(1636,15237542081323072151622),(1637,136904701305001),(1638,124825944802264998271008838),(1639,12617996333166656675862),(1640,36574359938866372561002569),(1642,108203214755541699262816303),(1643,130857387237542),(1644,1148557009375559900),(1645,7969822189595405746312),(1646,1148550411701772454),(1647,140754468741229),(1649,139101979648157),(1650,1337635617702215768),(1651,299617156656059768576068075556),(1654,1693419988264427545),(1655,1860056471602659395),(1656,13577312605487772540969),(1657,105015105847459),(1658,84628386370159656816549908),(1659,4686022500403527745591),(1660,108312969625734),(1663,8560118005452542083217),(1664,1040432681274597526),(1665,84628054328772927114387461),(1666,990902432094724249),(1667,10330613570576129925140),(1669,1139515171880149149),(1671,13134644792563942072356),(1675,9482747944760381505580),(1676,17181941933),(1678,1582206226354241226135316910358532),(1679,70126146975193350909526149),(1681,1720444884832018479),(1683,544750141319921844904694808710),(1684,855786745887121560),(1685,8560118007651766509701),(1686,12349530247),(1687,1153061708312830135),(1689,16912678936),(1690,12618144968447705677891),(1691,106389051217824415410814993),(1692,12986944727638820331537),(1694,1071984270166532259),(1695,4685981958111478079561),(1697,7379269648765816676404),(1698,14093884496543492849716),(1700,871548175221081536211844669472),(1701,89070979162164),(1702,842274297670394025),(1703,1040457421292904614),(1704,16980475997),(1706,139103926198324),(1707,1071983718397452454),(1708,1040457421293019305),(1710,1085496718316232877),(1711,2778969922793991792745972505280560),(1712,812122821726079750339444654148),(1717,128656552067116),(1719,206716307046455),(1720,12618144956902229598278),(1723,855784545857069209),(1724,140754602934335),(1725,76166901892162815460188185),(1731,1144039661892304959),(1733,1693423287000637465),(1736,130307900031163),(1738,14093884496544902397999),(1739,2064570),(1740,905319193217540233),(1742,68626506944830805622426274119939719230),(1743,76775645018635406199291944),(1744,812120101421584147896101838865),(1745,17181941965),(1746,140204713124045),(1747,15033409632),(1748,16913268832),(1749,65289410679056260041703569),(1750,15301845092),(1751,16107151472),(1752,1080989268317118505),(1753,11275313192),(1755,1080990369708310633),(1758,1523884),(1759,16912810024),(1761,2064556),(1762,139104396091436),(1763,9372085523306016350261),(1766,15436062822),(1767,9372085536504652603549),(1768,623991297720491002931641507913),(1769,36574359943369972188373014),(1770,139104396091444),(1772,132506990715081),(1773,9187451440589568508040),(1774,10470006836),(1775,16912711732),(1776,131952670048305),(1778,729669461565677620),(1782,11544002613),(1784,1409180),(1789,139648446742581),(1796,1278038),(1797,12618104422856315822087),(1802,123155772080181),(1804,123156845822005),(1807,12986944728738600517695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2318008 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25244de80d91385 0x26d41d583b50b76 0xcdc5d1856f0ae6 0x5842eb8603098a) (w 0x17ce02483f9088e 0x14bc12f83b3175d 0x2f4435c467789ba 0x34da3e8c4ef0c06)) (q (w 0x79c35380ab0e6e 0xb7c1838bd51832 0x2ae02481610512 0x31644de831d1865) (w 0x301c187824f04ba 0x108c06c86ed0f22 0x1e843cc84270c26 0x2ac2488c631386))) (q (q (w 0x137433b88750fa2 0x219c02485f310e6 0xfe43d7886510d2 0x2a344378161088e) (w 0x180c19f886d0bae 0x2ae16488a900d6 0x14bc5ec8b291879 0x21bc53688751bc2)) (q (w 0x36c39187c510e6 0x218402484dd05d2 0xcfc46b886710da 0x2ac0ef86030c42) (w 0x246448a40ab80d6 0x180c32c87f110e6 0x2094154886d10ce 0x2524132830e8be7)))) (q (q (q (w 0xe9c39283b50d92 0x1ccc2b7857308ce 0x16ec6648ba30dc6 0x1ebc6a183370986) (w 0x74c433886910ca 0x99643684470c42 0x13dc55a82030f41 0x584132887303a2)) (q (w 0x180c15485f310de 0x219c1fe882505a6 0x2d02101c0ed10da 0x20f4132c12d13fe) (w 0x277c06781a300e6 0x1ec4205843502e6 0x264462f45f38012 0x21bc22384910cb3))) (q (q (w 0x80c43082e90be6 0x21b44128dc3100a 0xb2445480ab05aa 0xf8a055c87100d6) (w 0x2ac43c42038046 0xa45d98e0a8157 0x1e7c0b087e68cef 0x1b263018bf511b2)) (q (w 0x22a23e2c2cf0155 0x1f4616f82e302e6 0x1de43f3c0cf025d 0xbd422b809100e2) (w 0x1f640b9800905ee 0x19e463d47f1886a 0x282456989210db2 0x1fc444982af04ee))))) (q (q (q (q (w 0x207c51787d1071e 0x77c3ec80ed059a 0x23f4205806b0326 0x158c1d482188fa3) (w 0xcdc5d189b50546 0x86600484470806 0x305403883c70729 0xe8c1eb893d0aa6)) (q (w 0xb2c42e8219109e 0x58426e81df0fb2 0x12448982cd103e 0x23f422386291242) (w 0xba434542a39212 0x49447e82a31126 0x2e2151c9090806 0x2bfa05cc81f0fb2))) (q (q (w 0x4b21cac3a3041a 0x1de42a980cf127e 0x24840048071072a 0x92c12a825f10ba) (w 0xbdc17a8ac30122 0x64c3ec80b905be 0x207c48988d109ba 0x19c6bd891a8173)) (q (w 0xa8c05c8893055e 0x58416182cd1152 0x77c02487d11212 0x234403580ed0c42) (w 0x2e605587c51226 0xa8e42e87f114b9 0x68c0398265025d 0x5cc0048779019e)))) (q (q (q (w 0x207c21a87d9145e 0x9961c7840b059a 0x1f1405580b9107e 0x3440d98594872b) (w 0x2b24150829f1236 0x24844d58dd08b2b 0x242446886210cbe 0x28bc69587788fa3)) (q (w 0x14243ec82f70122 0x229c22385950fa2 0x3b41548d4d11fa 0x1a2a2cac8d11212) (w 0xba447e868b824a 0x100c48985951126 0xe546cb88d11212 0x2ac3e280b9107e))) (q (q (w 0x32443940ab80d6 0x2afc56788750173 0x2a346df8861055e 0x102c055806b01da) (w 0x60c0d9889c872b 0xe54292459583ce 0x138c2ca8c7a872b 0x165612f84e90092)) (q (w 0x307a3e2c5f31009 0x1f146e147f181b6 0xe543e2cc4305aa 0x207e27488da872b) (w 0x1db21cac2cf0729 0x3324351421f843e 0x134410c8dc28edb 0x21b443981610092)))))) (q (q (q (q (q (w 0x1ec443380ff104a 0x277a10ccddd10de 0x2f2c34c80c7001e 0x3e423380b7076a) (w 0x1e7c33d873b1a0e 0x1242238c410f42 0x21a4433882510da 0xb5443781610f5e)) (q (w 0xd02007c3f30c06 0x1b2c6e188750a9e 0x219c412886d088e 0xd4007886f02c2) (w 0x75425884b70ac6 0xcfc1f9821909d2 0xd623d84a4801f 0x323a007c2cf001d))) (q (q (w 0x26d45d183ab076a 0x111c19b84d10b76 0x13a40bd89b88433 0x58410c888d0683) (w 0x1ecc44388890092 0xbac413888110fe 0x1b2419f82e905da 0x16ee1f9862111ae)) (q (w 0x23cc44487231205 0x317c4304699918e 0x111c525879f0e16 0x16ec301869910da) (w 0x3b42dd869f001e 0xcfc007834107e6 0x2ac0358525059e 0x12410c400f872a)))) (q (q (q (w 0x19dc432886710e6 0x2904364886d088e 0xbb443781610c42 0xfe4462421985d6) (w 0x23c439434194c6 0x21b42238a4b10ce 0x180c43783410432 0x298c1a088c6811f)) (q (w 0x23e167808e8433 0x2724258857b0cbd 0x23c6d9434189d2 0x3c310833f0682) (w 0x3e1ca80ab00d6 0x32047c54d0925 0x3b44538d2d150a 0x292a292c5030552))) (q (q (w 0x21b417484470cb2 0xb3c2a6c60310c2 0x3c2928da70af7 0x3e055806b072a) (w 0x21e4151c2cb0545 0x3c63688a90816 0x13a4536860e872b 0xcfc47e87231236)) (q (w 0xe54449883f11a2 0x3c055806b0c42 0x21e45b887b4872b 0xba43108ae101b6) (w 0x102c28183751126 0x149646883fd066e 0x162425881eb0c01 0x102c5368c4b1a9e))))) (q (q (q (q (w 0x149448d41eb8a06 0x188419f88fd03d6 0x3c055839500d6 0x1b0c1258bd483d7) (w 0xe3439385b70cf6 0x58416f894915f2 0x340c142896e872b 0x1a8c35c8d0701f2)) (q (w 0x13ec43c83951b3a 0xed42b1856f0ae6 0x248444983a90756 0x34fc39189b51746) (w 0x22f4475833709a2 0x12420181610fae 0x111c31084af11a2 0xe34249439591fa))) (q (q (w 0x13a41a0881f07ae 0xba406d86d28683 0x12dc0d983411126 0x5841ca891b09d2) (w 0xcfc46880490806 0x1884257890911fa 0x1ac00781eb0156 0x28ba1a0c00f107e)) (q (w 0x23f43e888790e3a 0xba43458878871b 0x100c47e838d1126 0x7ac1a088d11212) (w 0x162c03580ab001e 0x2ae652886e801f 0x51c6c88c670549 0x10f415d861f0572)))) (q (q (q (w 0xd06166880c83d7 0x7aa1c6c7a51005 0x111c31441eb9a16 0x7ac4448827110e) (w 0x21840f58804872b 0x275a257c2cb05a2 0x1cec07d811f1582 0x6cc0f386c10d56)) (q (w 0x201443a8147054a 0x13741fe89eb0576 0x21b442181eb0092 0x12bc430882510e2) (w 0xb341c6411f81da 0x14941ca85ae8a4b 0x3b4257811f11c2 0xb340f5880c823f))) (q (q (w 0xc2408f88671102 0xba416f80ed060e 0xe56329829c823f 0x40456480ff0155) (w 0x28fa055c8610552 0x204c40388151996 0x16ee07088528a4b 0x1492300c2a91a51)) (q (w 0x119a307c80313d6 0x148c26a844718fe 0x222c44388890766 0x10f40f585af0c3e) (w 0xb3447082190c1e 0x2ac1838309095e 0x47c17482df01da 0x16bc30088808b5f))))))) (q (q (q (q (q (q (w 0x47c17482df01da 0x19545e1894a823f 0x188440f80fe8b5f 0x16bc437845f067e) (w 0x19545fc45af90c2 0xcac0608c968c1f 0x18846cf83411c2a 0x3043b680fa8cb3)) (q (w 0x24140248447066e 0x233447c89171036 0x188440f8d9f0cb2 0x117c5db8219067e) (w 0x16bc07681eb0c1e 0xba408f862103a6 0xf4c446465985be 0x16bc32a840b1392))) (q (q (w 0x22a432c82e9023e 0xf4e035800f05c6 0x111c3148271111d 0x221c15783d31112) (w 0x16bc32c88271102 0x22a408f82e901da 0x9c6035800f05c6 0x87a1e9c0ed0c01)) (q (w 0xcfc2818223150a 0x16bc32982d68b5f 0x2ac1e988e11112 0xba4454811f04e2) (w 0x3c03582df05c6 0x21b46a4886e8157 0x1cec07d8285023f 0x2b0c37386eb0d4e)))) (q (q (q (w 0x97c4ce8bb7061e 0x58436542718092 0xb5e436886f088e 0x97c18782dd0dcd) (w 0x2cac3bd42dd8092 0x166418c856d07a7 0x1e443b48cc517c6 0x1ae435d86bd0f2a)) (q (w 0x1f2c45b819315c6 0x5740b088f31202 0x148c16b82dd02a2 0x124138843d0c3e) (w 0x267431081d304be 0xfb40c48c5884e3 0x17140c4c58f0912 0x292c319830f04c6))) (q (q (w 0x6c43ca86ed0f22 0x340c399873f0e6a 0xecc2c9827b0a32 0x20cc41a844702c2) (w 0x20dc417882b104a 0x18840e9899d04e2 0xb7658c885884e3 0x21d41ca82cb087a)) (q (w 0x10c2b8439584e2 0x5844c482cd1586 0x36c412f8193088e 0x232446288cd118e) (w 0x219c46088af0f76 0x74c3088395105a 0xe5664182190c42 0x9c414ec29d10e9))))) (q (q (q (q (w 0x9c41a0886684e3 0x320c10c83951366 0xd066d1867c84e3 0x18742a082cd0741) (w 0xd041cac6530c36 0x21d2138c2710ca6 0x9c403543418586 0x2222138c0ab001e)) (q (w 0x26845f742238446 0x1abc2ca85bb0ab2 0x62c37386e90d7a 0x124561830f0306) (w 0x29820c5c25f09c6 0xb5c0c58bb7087a 0x1e8a0c5c60f0432 0xb2c42c8bef059a))) (q (q (w 0x117c0c5887508fe 0xb5e3ca88ac8317 0x232c37184e90962 0x58412f876b1312) (w 0x15c422f88cc8ae3 0x62c46288c7088e 0x1cca0c5c33f0c1e 0x9ec27484b105ae)) (q (w 0xcfc310883b1b3e 0x20cc41a8447105a 0x320c41a816108be 0x62c416883307fa) (w 0x2ac007806b04e2 0x55c06086268317 0x55e641800e8183 0x9c66718c130c3d)))) (q (q (q (w 0x205449e8d2b0019 0x240c14d8853059a 0x34ac19242d790de 0xb2c53280e10122) (w 0xb5c07f82cd0656 0x229c6968d4d12aa 0xb72070c0ed0552 0x1ccc23182cb0842)) (q (w 0x58422383371992 0x23e44828875122e 0x86431081d3119a 0xb76166886e85af) (w 0xb7616e82cd01fd 0x1b8c372892b13b9 0x15242dd825b061e 0xf8c1bb814f062e))) (q (q (w 0x33c50f806d025e 0x148c048800d1772 0x26cc30f82f70bde 0xb74292843d03d6) (w 0x229c16b80e1097a 0xa241548d4d1a5a 0x204a036c95501da 0xb2c16688510762)) (q (w 0x316c38640e190da 0xb5e43789030f6a 0x36c16b868b01fd 0x231a16bc21901c2) (w 0x86443388c50d16 0x2414345887485bb 0x88c16e82d711f2 0x1b610c895500da)))))) (q (q (q (q (q (w 0x10f430f8a790dc1 0x188443682cd1026 0x187c2a4858885af 0x2054165843d10a6) (w 0xc96310886f059a 0xc3c2e28d030311 0x18cc430888b04c6 0x1e4428c82bf174a)) (q (w 0x1e540f88cef0dda 0x1cfc39a85290362 0x111c13d85930e66 0xb5c19281610766) (w 0x188466584f703a6 0xb5e16e88808313 0x241443a868b111d 0x332c16b818911f2))) (q (q (w 0x1b610c833f00da 0x210a0c4c5a910c1 0xb7640282d113d6 0x36c34580c11029) (w 0x26cc16e81891c12 0x8640368653144a 0x20a44e3811e80db 0x864433886f02c2)) (q (w 0xaa408083410586 0x21bc17788608313 0x22a40c482c310da 0x3c035815700da) (w 0x21ba036c18b0156 0xf7c5f740ff81fe 0xb2c2dd4189892e 0xdd408080ff0312)))) (q (q (q (w 0x140c19f82a91ab2 0x7c4399811e8203 0x21bc43080ff02c2 0x86419f886d10ea) (w 0x11941bb40ff85ae 0x47e24b81a5065a 0x47e08f82cb10a1 0x6945f784650741)) (q (w 0x1a2c06d88530182 0x47c10c82230596 0x87c3458e188183 0xcfc06089d3150a) (w 0x3fc08f82190a06 0x55c22f81010a06 0x2ac007806b00da 0xb2c1b8406d8316))) (q (q (w 0x317a055c2cd0f82 0x30625c8ad30fb6 0x2d4a07fc2e901b6 0x1b443b800f0866) (w 0x47e16588768203 0x1844055858d18dd 0x4043108877001e 0x324449400f80da)) (q (w 0x3242036c83f1236 0x15a440540ab8ca6 0x1b603689208193 0xba406d84b903dd) (w 0x246c44983f9037a 0x235c484883f11fa 0x301410841018c42 0xae40a3817d0436))))) (q (q (q (q (w 0xf2a0abcd910576 0xbdc17a809108ae 0x370c3d8880502e6 0x18841678c4305aa) (w 0x31d20bec00f082a 0x10540be88790546 0x2e4430417d801e 0x1b46df82cf10ea)) (q (w 0xdc0be82af17d2 0xde035800f01da 0x2b4032801f13b1 0x196193836706c2) (w 0x153c2d58c2d0355 0x124c157865f0b46 0xd0c31a8ab3150e 0x103c280832700ca))) (q (q (w 0x2e63d8817280db 0xf34283869106c1 0x131423a876b10ea 0x1e443e3834310e6) (w 0x318c04887990c26 0xbdc17a82970922 0x153457280b905be 0x20141fc844702c2)) (q (w 0x21b43d8886f10e2 0x310c6df82d51b86 0x103c0e98603059e 0x3b4007803700da) (w 0x119a036c62100d6 0x1de205cc3a70e32 0x141c1b483610042 0x1dac0488921079a)))) (q (q (q (w 0x5cc16f82f705ea 0x103c1a181011236 0x2422381610fb2 0x23f416188a914ba) (w 0x242441f806b001e 0x1b443c8a2f006e 0xb7c14b87c68043 0x8403382af02e6)) (q (w 0xb0c4548a2f14ba 0x23f443c83f9088e 0x103c03687d91212 0x3b431081d3006e) (w 0x320c010c00f00d6 0x103c2808064806f 0xfe422380fe80cf 0x235c41a8833104e))) (q (q (w 0x24c4418406d8c42 0x183462e40ff9602 0xaec0a3817e8203 0x3b416f82e31152) (w 0x265c40a417d80d6 0x24040918523059a 0x24140e4890310de 0x307458086248247)) (q (w 0x21b447a8b950326 0x62615f88b511ee 0x24343058c1d0c49 0x2a045258d35043a) (w 0x1abc15f818907f2 0x6c43ca87910d7a 0x1b8c37286e70dd2 0xd14035825f1312)))))))) (q (q (q (q (q (q (q (w 0x62631081d3001e 0xb3440d843d1631 0x21d40c5c2cb10b2 0x36dc0918189034b) (w 0x187c6718aac8247 0x208c1668801087a 0x20dc41c883b0536 0x19c0be8123104a)) (q (w 0x2ac03580ed0686 0x5f601b800f0042 0x3fa0c4ce1510dd 0x1b0435e873b0ed2) (w 0x2f464a40ff888e 0x61c5e58c590cd6 0x30740f381e30086 0xb34434886501fe))) (q (q (w 0x19dc12f82eb05da 0xe3426b83f9088e 0x74c16f80ed095e 0xa7470485b10c42) (w 0xa940d98bb70512 0x7ac0c482bb028e 0x3b416f82e31152 0x3c01b80210156)) (q (w 0x55c24940bd80d6 0x22a405e8327150e 0x1ac07682df05c6 0x2f6007817d09ea) (w 0x187c31b82971715 0x10f416188a903d6 0x1ac076886f0312 0x281c56680370042)))) (q (q (q (w 0x3fe007817d09ea 0x7ac30f81b31129 0x3824454894f087a 0x5f40768c8b10da) (w 0x97c4c486e70d7a 0x3c01080bd00d6 0x40419d415781fe 0x35c45258cef074e)) (q (w 0x2c040ab83f9088e 0x5f424f834509ae 0x1ba435781b102c2 0x1e5415f86eb0e76) (w 0x1ac12f89890dc6 0x55e05e800f01fe 0xe9c19d860b0201 0xfe42238d711496))) (q (q (w 0xafc0ab88b911ea 0x1bac0d887950e76 0xd1412f89890dc6 0x2f40be849f001e) (w 0x69403580ff02c2 0x2ae00780210156 0x15644b682cb0f19 0xc9c24986170aae)) (q (w 0x13d401080ab08fe 0x2ae007817d159a 0x225205ec72707d5 0x281c0f5861f052e) (w 0xb34400843d09ea 0x3c0be882501da 0x2ac1f2806b0042 0x2044511848e8157))))) (q (q (q (q (w 0x21844468193059a 0x188430882e91b0e 0x1b41a180670246 0x2ac15785ff006e) (w 0x84207806b01da 0x2ac1578b97001e 0x3c207806b01da 0x8446f800e8043)) (q (w 0xde22380c0801f 0x21e406d83f90f39 0x235c174857b11fa 0x3c1f440678c42) (w 0x36a43e2887880db 0x3c010806d00ce 0xb3c13240ab80d6 0x1b40338da90156))) (q (q (w 0x860358021001e 0x84007845d10c1 0x1b6086886e80cf 0xde06d83f9006d) (w 0x19c174806d01c2 0x188400788d700d6 0x162c007c0211906 0x10cc1688ade8043)) (q (w 0x2662033c00f0042 0x8343ba406b87f2 0x2f844768a1510b6 0x8431082d110b6) (w 0x19e033800f0232 0x1fba036c00f023d 0x187c036885b19c6 0x3c03387c1103a)))) (q (q (q (w 0x322007c0210c22 0x33343be4021897e 0x1b66f2883c80cf 0x2ae26c83fb0bc5) (w 0x4b409580711451 0x32628f8c668183 0x1d22070c56316a1 0x131429d818f117e)) (q (w 0x40609983d881ff 0x43626b818f03c5 0x46628f82430b0d 0x2a8a091c51b06ed) (w 0xe4c30f41578176 0x62615a82a082fb 0x1d6c1e382171549 0xae410380910aa6))) (q (q (w 0x11520d2c2bb0226 0xa7a0d5c63f0c96 0x316c5c841c985f2 0x177c3f841eb952e) (w 0x25442a0890e8423 0x257c49c42199822 0x161431f421b92b6 0x17a210ec09114ce)) (q (w 0x6ec62c421f933e 0x9a111cc1903ce 0x484029c0530346 0x32741c3838b0f92) (w 0x44c039809104da 0x277c103820d177a 0x243d882b90576 0x90e06d86268243)))))) (q (q (q (q (q (w 0x23945c1854110b1 0x4b4052812a84cb 0x4860908824814b 0x216a14bc64d14dd) (w 0x47e6e186cd023e 0x7e214dc6c501f1 0x47c6f8429d833e 0x100c5928cbe823f)) (q (w 0x74466142a38766 0x23e237808e854b 0x162a16bc6f50641 0x2cba16ec11f07c2) (w 0x1f0447684691262 0x1a9c39b88410842 0x90c07b82e505ce 0x184445d87d301b6))) (q (q (w 0x2102121c3f902c2 0xe3c17c8b3711da 0x192448f82431122 0x241c08f88fb10ee) (w 0x311c16e858b0c96 0x47c2c5861110ee 0x47c0908ddc8487 0x128c2cb42dd9886)) (q (w 0x18540e2845b0942 0x1b1c3378b570d66 0x171c1408443045a 0x2b4c667893503de) (w 0x6c43f889690d5e 0x1a8c35286a912b6 0x5841fc879701ee 0x377207bc0db0bbe)))) (q (q (q (w 0x21b407b886f0be6 0x21943d880910126 0xbf443087af10d2 0x90c08f821505f6) (w 0x21e416e8c4305be 0xadc5d880a481ef 0x68c4ef40a5841a 0x9b403880a50442)) (q (w 0x1ec4004812114a2 0x2ec08f88791bba 0x2b12052cd9701ee 0x22a205dc2a901da) (w 0x90c05280bb18da 0x2ee1678778814b 0x83411040f7819e 0x48603980270abe))) (q (q (w 0x14c09780890121 0x914003832f0876 0x242154c1a300e6 0x8841368a510f86) (w 0x9141548377041a 0x2ec00381a300e6 0x29408f800901ee 0x29463a80a514ba)) (q (w 0x19344db40a59b7e 0x3de472861a8177 0xaa630d8da51819 0x47c1218acb0149) (w 0x47e1bf8486814b 0xfec2e7821f1349 0xfc18d8358843f 0x4ce09989f8807f))))) (q (q (q (q (w 0x12a2121c19303d1 0xb762e88337099a 0x24a2018c1710061 0x4a2171c2f9001e) (w 0xb8461542ef828e 0xc960e583648637 0x269a086c2590219 0xcae1f683eb01be)) (q (w 0x179214ac5330529 0x135c3a289a31166 0xd0609285e4865b 0x31f21a1c4071659) (w 0x14cc1ad43658826 0x83e10782b886cf 0x8fe160823f04f9 0x1f92160c32306ed))) (q (q (w 0x159401a43718596 0x1f8c6e78a30806b 0x11642f083938596 0x3c16687df0c42) (w 0xb341c987de8743 0x1f7c21b82708727 0xb2c51882cd0fc6 0xe4a138c3a10fe6)) (q (w 0xfc21c9c5e10c42 0xe4c3f243a1888e 0x5142354393801e 0x2a1c5428984828b) (w 0xa8e0b082a2874f 0x46431f43c78ed2 0x1bd438d41198572 0x181429586148797)))) (q (q (q (w 0xdd62848374879b 0x2f3434a83490915 0x19e426e819308ea 0xd2656b86cf12a6) (w 0x11d426289611791 0x134440b43d9824a 0x136c4b88ad687bf 0xcec1f743e18ba6)) (q (w 0x6d40de86690df6 0x1df44ad81b10526 0xf842f480bf0186 0x36c1ff85d309b6) (w 0x269457581e4817f 0x57c07c43e189a2 0x15fc69743e5808a 0x98613081e687d3))) (q (q (w 0xfbe2b581bb0955 0x217a1f8c5d71335 0x192c30e43fd9892 0x17b43c0859e886f) (w 0x10cc21b445784b6 0x28f41df8144886f 0xff20a2c4330812 0x10dc43d84330596)) (q (w 0xff6165887a877f 0x10de09285d110d9 0x116e3d882cf0fb1 0x23222ec0db11e9) (w 0x7aa22fc6db0e16 0x1041ab41eb866e 0x26f434483ab0cd2 0x1b7c24440419b42))))))) (q (q (q (q (q (q (w 0x8dc06e804088cb 0x11f423d80f30526 0x2be425584490b92 0x6f419b808d05ba) (w 0x121a020c4e50ba2 0x215a046c52f09aa 0xb7630f8a570596 0x1f9a237c77d0bd9)) (q (w 0x25ec3fd448f80e6 0x1862249c2a70396 0x10f440c449797a6 0x8b61168b6a8943) (w 0x12be1e484090bf1 0x2dba050c2f10141 0x108c30a42f18a6e 0x1a143b144b98c0e))) (q (q (w 0x3ae0758be689ef 0x347a14ec1cb0539 0x10440cb450380ae 0x246c16e8872832f) (w 0x28cc19e42dd9b9a 0xb342504519824a 0xb7616e887315fa 0x15e2250c0cd14d5)) (q (w 0x184422d451f93e6 0xb2c1d887ac88b7 0x1f6400580070f62 0xb343d8445b88b6) (w 0x2c003845b0eae 0x2e22383f0800f 0x121a0ccc0c30331 0x1cb21f8c35b0036)))) (q (q (q (w 0x134c2ce415f82be 0x1a5411681e488b7 0x2d1a116c0490f52 0x25c0f245258092) (w 0x13bc16e452999ce 0x143e24f850e89df 0xb7229bc57f05b9 0x12dc16e44b18962)) (q (w 0x12ce25982dc896f 0xb7225ac4b505b9 0x127c0ee44bb8976 0x153624f858683bb) (w 0xb72278c4f105b9 0x13d416e44eb89d6 0x13e627c82dc89eb 0xb72276c4ed05b9))) (q (q (w 0x13a416e44f389e6 0x144624f851089d3 0xb720e8c1d105b9 0x161416e45538b06) (w 0x75e0eb82dc8ab3 0xb722afc9c905b9 0x2e6416e456b95de 0x15ee5ae82dc8ae3)) (q (w 0xb722bfcbdf05b9 0x283c16e4583959e 0x161e56682dc8b0b 0xb722c4c72b05b9) (w 0x14f416e458b912a 0x163e6ae82dc8a7b 0xb722c9c74705b9 0x25e416e459599ae))))) (q (q (q (q (w 0x7560ea82dc8b47 0xb722d4ccb105b9 0x24ec16e45ab964e 0x16c650982dc8b5f) (w 0xb722ddcb1505b9 0x292416e45c18b82 0x17ce68082dc8b8f 0xb722ffcc0505b9)) (q (w 0x127c0bf417b82f6 0x127624e82dc82ff 0xb72300cc9905b9 0x356416e40b38166) (w 0x181e69e82dc8c0b 0xb72312c9e705b9 0x2d8c16e41f183e2 0x18d654782dc8c4f))) (q (q (w 0xb72152c2a505b9 0x337416e421d843a 0x194e6ab82dc8c6f 0x8fa08cc49f0231) (w 0x2de416e423f893e 0xfa61f482dc893f 0x3216ec3a705b9 0x2df40b1400d800e)) (q (w 0xcdc26689b101a2 0x112c09a846282c7 0xd76197835c826b 0x2aaa1d3c3391805) (w 0x1c048465987f6 0x19de003893c8123 0x28d233cc0070eb5 0x1c528467d800e)))) (q (q (q (w 0x1a460038a668d17 0x9aa34ac00713fd 0x1c63c426b800e 0x16be00385ae8d33) (w 0x5ca34fc0071a4d 0x1c0604173800e 0x876003821c8183 0x33e20d2c0070349)) (q (w 0x1c43546a3800e 0x1e00382dc8d4b 0x7e40fb80610a1d 0x82c004877483f3) (w 0x8bc04b8d1c8417 0x2c7409d871f182e 0x6f413b81250526 0xb7602289fc812f))) (q (q (w 0x1fe400780a51245 0x1a9e0ef85e1055a 0x1aa64a1868f16e9 0x58a355cb4313a1) (w 0x15a42638337112e 0x6cc25d46b392be 0x38641d889088977 0x12d2360c2cd102a)) (q (w 0x256c23746c589e6 0x1b06360886e88df 0x292237c46f15a5 0x15ec24c46c983be) (w 0x7b20bdc4e902f6 0x180c31741ed8d86 0x15ee01d81968933 0x18be35d87910a75)))))) (q (q (q (q (q (w 0xcfa27ac4f50bf9 0xa9c15285af00c6 0xc7c1e583ba854b 0xb3c360437b86f6) (w 0x8342a382288777 0xf2e02e87fa8453 0x24208cc2f90231 0x21ba133c26d04ce)) (q (w 0xe4c3ff43bb8776 0x12021c9c125067a 0x244c1ad833b01b2 0x60c1f583ed1242) (w 0x111c29185550ab6 0x15447e835d004e 0x5d41a280930782 0xcbc2478ae70112))) (q (q (w 0xeec20285e10876 0x255a044c0cf00e6 0x20fc4908b3705be 0x2d6411381a30a86) (w 0x4b40898175015e 0x8340678073091e 0x108403588fc844f 0x6c40448377044e)) (q (w 0x19ec014877d0f2a 0x343c3873b17fa 0xb0c455885d0012 0x10142f3878902c2) (w 0xe4c49483bb024a 0xb3c6e38125067a 0x1ac40940898596 0x37c41668be10842)))) (q (q (q (w 0x1e1c39d85e114ba 0x10140b081250bce 0x37ec04483bb0726 0x26cc52c40898112) (w 0x22400782cd1042 0xeac2138468844f 0x29645068d16867b 0x89c16782cb059a)) (q (w 0x89e044800f124e 0x12921c9c587067d 0x23521f6c39b073e 0xfec656448187d6) (w 0xd0626783408b0f 0x1aee3f683ff11a9 0xfb44af877d0681 0x12ba1a0c125099e))) (q (q (w 0x101c55544af8076 0x1b0425788c08d83 0x33b41dd46c1824a 0xafa360c1250d82) (w 0x196446a42bf85d2 0x1fb4092857b1182 0xb2c426457b8d82 0x2762360c06313b6)) (q (w 0x69c39841f383e6 0x1b040f981fd033e 0x2ff20f9c4ff00c6 0x7cc3f6840502c2) (w 0x1e1c39d84af0776 0x13340d988c10af6 0x1df44af83ed095a 0xe7c1cd81250af6))))) (q (q (q (q (w 0x27420f9c341105e 0x131c1f6895f0efa 0x7ce09281f311c6 0x25ca1a0c3f711a9) (w 0x13041f684ad92be 0x7ce09281f311ba 0x23542c38b090cb1 0xb6442643ed9182)) (q (w 0x37642a5854f11d6 0x6a40d0873085b3 0x126c4178259109a 0x16742cb85231396) (w 0x131c5aa87850d5e 0xe6419382d911c6 0x7cc23a88dd073e 0x6861ce812507da))) (q (q (w 0x203a0f9c647044d 0x203a08ec9b3023a 0x7cc08e42d99366 0x2ff40d088e708b2) (w 0x23ac1ce839908c2 0xe6c0928480823b 0x47439981b1073a 0x20bc14b88e2823b)) (q (w 0x237423a83d91966 0x186425e85230c1e 0x10cc00788ef1952 0x4741dd840b0caa) (w 0xe7c1cd8399024a 0x4760d088e711d6 0x143420d89330a31 0xeec1fc88d4864f)))) (q (q (q (w 0x337c1ec43ed823a 0x1434280882f11ba 0x239c32a839f0736 0xfb432a85f70342) (w 0x68447388eb0fda 0x239a1f6c11d07e6 0x64c0f644af8bee 0x12ac47188dd0eaa)) (q (w 0x12bc25e85070a02 0x19545578883037a 0xfcc1cf839b024a 0xfb4193882f023a) (w 0x7b60d088e711d6 0x140446e898d07b1 0x20bc0f681f30a32 0xe7c1cd83ed064e))) (q (q (w 0xfcc0d088e711d6 0xfd446a41ed823a 0x7b4460811d0776 0x68447088e6823b) (w 0x476167811d11d6 0x23bc32382cd05b1 0x189a0d0c5e1001e 0xb3c47541ed8c9a)) (q (w 0x193424f41a18342 0xb6620a83ba83e7 0x1182193c3fb11a9 0x6c424043d99aa2) (w 0x4942f383ed8efa 0x684473839d0736 0xc9e0d088e7064e 0x181c0a281231295))))))))) (q (q (q (q (q (q (q (q (w 0x35dc441412389f2 0x1e543bd82bf05be 0x2fec269870f0efa 0x1efc1ce81250246) (w 0x22c41b6807f00fa 0x6844738621023a 0x1164219874f0e62 0xefc46e83271182)) (q (w 0x68447383f30d76 0x1f41f68a9080fb 0xe741cd8125077e 0x226a03ec1a111ce) (w 0xbf4135407f8586 0x116c47185850247 0x5161cf83990496 0x161432485bb0d15))) (q (q (w 0xe741cc83d8857f 0x134c2cb85230682 0x1abc0a282bf11c6 0xe643c387850e76) (w 0x47404488dd073e 0x684473807d0776 0xafa0a2c3271182 0x278c47185850246)) (q (w 0x230408e8125028a 0x239c04488dd064e 0x1f603f807d0342 0xc9c46084f9000d) (w 0x15fa003c11d00fa 0x15144e7407d8aae 0x47403e837680ff 0x309a03ec3271182)))) (q (q (q (w 0x17943c3873b0682 0x1c417812509b6 0xeec21081a111ce 0x97c22d40898866) (w 0x51632b82268247 0x150404486370c32 0x1abc09188e309e2 0x49426d85e50f0a)) (q (w 0x6844738007105e 0x230408e8399073e 0x19240a24089864e 0x6cc0448bba828b) (w 0x1e24361819303c6 0x48c47181450c3a 0xe641cf87850d5e 0x20bc09284db0bca))) (q (q (w 0x9540d088e7000e 0x238c0a280f7109a 0x17943c286af0246 0xe7c1cc812509b6) (w 0x6844738007105e 0x13ac03f807c800f 0x230408e800711ba 0x10241dd4007864e)) (q (w 0x1fe32783ba80fb 0xeea044c40b0775 0x195c1dd40f78c96 0x48e20c83ba823b) (w 0xeea0d0c4330775 0x5bc1dd4227881a 0x5b60b683ba82df 0xeea15fc4350775))))) (q (q (q (q (w 0x10c41dd43278ca2 0xdb61e183ba8683 0xeea1ccc4530775 0xf3c1dd439b8792) (w 0xe7e1e283ba873b 0xeea1dfc4170775 0x59c1dd416982d2 0x5c60b883ba82cf)) (q (w 0xeea1e1c4730775 0x11b41dd43c588d6 0xeee23883ba8793 0x198a1e7c45908a9) (w 0x116433043d988b2 0x102622c841c87db 0x19720bac45902e9 0x116432f440b88b2))) (q (q (w 0x1056208874e881b 0xf921cbc5d5072d 0x175c1d043e58806 0xfbe26583ee8743) (w 0x196210fc4c3043d 0x176c65644178bb6 0xb7620182dc8833 0xda09bc5d9026d)) (q (w 0x176c05e40378bbe 0x2862ec80a0817b 0x172a20ec4d10a49 0x177c19544318bba) (w 0x10ce2ea86b28657 0x187221ac5d519a1 0x115607b84538342 0x1afa003c00710d1)))) (q (q (q (w 0xd041e2445984be 0x1df4055445b86da 0xf0a236c95f08d7 0xb3c43444718682) (w 0x25fc003c00711d6 0x6fe00381be88e7 0x19ba240c00715b1 0x1c389449f800e)) (q (w 0x13ae0038686895f 0x1a22040c0070101 0x1c3464507800e 0x149600386728a33) (w 0x1c922a0c0070e2d 0x1c338454b800e 0x15ee00386668a9f 0x26f2216c0070859))) (q (q (w 0x1c5cd457f800e 0x161e0038c8c8b0b 0x19b22ddc00718b1 0x1c4a645cb800e) (w 0x120e00384828bab 0x1b1a2ebc0070fb9 0x1c0ed45d9800e 0x177e003894883b7)) (q (w 0x2f1a111c0070445 0x1c0204607800e 0x1e00380968083 0x25e0a283ed02d9) (w 0x125e54181a1092d 0xc7a307c1bb14fd 0x1a0402746378de6 0x12be37a84ae8c97)))))) (q (q (q (q (q (w 0x1bfc397464f863e 0x2e1c5c08b748ca3 0x33040d789968cab 0x195e3558b94835f) (w 0x7ea16cc2d9067d 0x95c240465980c2 0xf7c0c2818d049a 0x6160de8049083a)) (q (w 0x1ca20c6c39b06d1 0x230a126c42f0af6 0x16fc2e289e30e86 0x14bc4e687930c2a) (w 0x10be5a1862c84af 0x2bda2bdc6790b71 0x9bc55445bf94ee 0x197e19f84b08cbb))) (q (q (w 0x32d400a834d06f5 0x9640f4848d0b3e 0x1b0c3c88533031e 0xcb43c4877f0ed2) (w 0x198e269870f0cc3 0x198626986610bc9 0x15e418f86f70ec1 0x12341d983af002a)) (q (w 0x16640f48c350a5a 0x1da436187910b3e 0xcb433087890efe 0x174c26985331ade) (w 0x198662b8259031e 0x78c333caeb1349 0xfec22384348cdb 0x7bc00985868cdf)))) (q (q (q (w 0x1b9c4ad895f0d7a 0x24c2e482810dc6 0xb7c3458c891312 0xa060b084cb037a) (w 0xf122c3c16f0121 0x15ea338c4410752 0x15ee2be8c310732 0x133420b833700cd)) (q (w 0x14c6298858480cf 0x254c246837b0b3d 0x68430c46738d5e 0x1a1e01880908d03) (w 0xdae285839b06d5 0x982344c14507d9 0x6545c242618086 0x34c0da86688d1b))) (q (q (w 0x6d662a8965051e 0x39434e8697018d 0x1bf41d340e5816e 0x36c06b849f0902) (w 0x6440618a04874f 0x46c1f380e48187 0x2dd423381330516 0x262468380f9183a)) (q (w 0x19ec36187070e76 0x1dc43b4876f0dda 0x12412f83b309aa 0x37ec43d41918806) (w 0x1a76129887c8d2f 0xff442f89f10d2d 0x97462243fd9252 0x108469c81a08d2f))))) (q (q (q (q (w 0x11c12e82428d57 0x7d622381f48d67 0x1d741c1859f0ae9 0x118437d86fd0a96) (w 0x182c1f582010676 0x292c31981f50c1a 0x1e5439d86af1a6a 0x1df43c387850362)) (q (w 0x1ec22383f70bda 0x7d604e846080f7 0x5641ac837f0499 0x1c24248807b012a) (w 0x158c19a84b5097a 0x80423084670366 0xa3c11a83eb0946 0x182c66780df14e2))) (q (q (w 0xccc0d88d350c66 0x1e1c39d860d12b6 0xfdc3ca8a4b0bce 0x71203dc4470ba6) (w 0xd640ed804b0002 0x120c33f86b506fe 0x1ec27580810656 0x12d410084bd08c2)) (q (w 0xcd425187090e76 0xfac0d982350f0e 0x182c2b1828f0bce 0x29c406f80dd0c1a) (w 0x34d46678a4b0c66 0x256c0d887950666 0xdc22383f70ba6 0xdc3be89e4806f)))) (q (q (q (w 0x104408840378ba6 0x65c438407b80c6 0x5663f2882510ce 0xda0e2c1f508c5) (w 0x158c259403785d2 0x1df40d883a083b7 0xefc1cd85f883eb 0x93613286188403)) (q (w 0x9d2147c3290019 0xd745058aa5015a 0x9c11483770ab6 0x1652056c33100e6) (w 0x10fc0be422983a2 0xec24e417d86ee 0x2420cbc063032e 0xcae0b8827582d2))) (q (q (w 0x2482199c6990935 0x304a0c5c2cf0316 0x68430f433b8b5a 0xe0e0e884b286bb) (w 0x2c2a1d0c51b0b29 0xfec19b84cd0b9e 0xce223803287d7 0x21c221fc06313c1)) (q (w 0x17aa241c87509fe 0x52c13544918efa 0x52e15381cb053a 0xa760a580570ea1) (w 0x127642582cb10cd 0x2334464829d145a 0x12f426384cd0982 0xb2c425429d854e))))))) (q (q (q (q (q (q (w 0x10f40a28a108947 0xb3c406884b11a2 0x219c259c2cd0596 0x226453d84a2896b) (w 0x1c3c3be8795174e 0x89a263c867053a 0x44406883f30016 0xcc13a400b820e)) (q (w 0xc404381b3039e 0x1e545d388990016 0x15c066870f0efa 0x188446284c70ea2) (w 0x233414e85cf054e 0x29c3fd400b896a 0x234c0668331004e 0x7f428781f70016))) (q (q (w 0xc625a85e1054e 0x126c1ee83d70221 0x1a5413682390a3a 0x2a9c0c087fb0392) (w 0x7f428780310ea2 0x12d42f082a703ee 0x128a018c00b11a6 0x37c2019c50f1a56)) (q (w 0xcc401387f700de 0x219c06685e10066 0xc40e587510ff6 0x2c46984b5054e) (w 0xce0d1849c8063 0x67446483671095 0x60c0198751033e 0xf2c25a88cd0062)))) (q (q (q (w 0x3532018c00b11a6 0x5144d94033854e 0x227c21e869e814f 0xb3c161885111fa) (w 0x14fc40980cb0596 0x1fc452423990da 0x5c408742758246 0x10fc005429d80ba)) (q (w 0xc0c5e081431382 0x21ec22382a710c6 0x1a1c083400b8472 0x2c02b80cd05ee) (w 0x72c0e782a713be 0x8e45ee81d10bb6 0x277a005c87b001e 0x41e1538805135a))) (q (q (w 0x41c4788a470015 0xa9c5ee81cf0396 0xcc40d380268017 0x2e0058a4c820f) (w 0x2a6c3fd809314fd 0x159406583e30842 0x32cc18b8319100a 0x21e4297870505aa)) (q (w 0xcdc1d983650d3a 0x21ec43a847507ea 0xdd443884bd10ce 0x26bc51b800f0bb6) (w 0x17842c9841317d6 0x1ebc4328239054e 0x2d2419289de8287 0xbde07382a700ba))))) (q (q (q (q (w 0x143c42181d10ff6 0x21c4005858d092a 0x12f42f187850d5e 0x50c43b83f70ba2) (w 0xa92181c8670472 0x219c18188751362 0x1df400580e701a2 0xfdc2e884bd0bc6)) (q (w 0xc0e11c814310ee 0x280c4ef81830925 0x2c41b183170652 0xcc62088063015e) (w 0x72c19281c91b79 0x1fec1988a8913be 0xc0c031841109f2 0x1cf42f1877f0f22))) (q (q (w 0x2c07382a7097a 0x21dc11c83f70ba2 0x23a2181c8710286 0x2a2c1b489df0396) (w 0xcc602e82a70822 0x210c139849510e9 0x26940d982f703fe 0x257c357833110ce)) (q (w 0x13042f1877d0f0a 0x174400582a70076 0x50c43b823907ee 0x202a139c05d10e2) (w 0x134c3c286af03b6 0xbdc43a884315e6 0x39c13981d1054a 0x21dc11c83f70016)))) (q (q (q (w 0x1fec18188710286 0x210c14a859483b7 0x92c135826710ea 0x8f40fe81ff0306) (w 0x7520fec1cf054e 0xcfc43389df0cde 0x8e40fe806300ae 0x7fe25e8dd283fb)) (q (w 0x2c07380d103fa 0x50c43b83f70ba2 0x76c43d844710e2 0x3440ff41fd8472) (w 0x21dc1fb85d10016 0x76c43d84470286 0xcd40fa41ff8472 0x16bc43a84b715e6))) (q (q (w 0x1740ff827303a2 0x76c43d81fd0122 0x39c06882a710e2 0x50c43b83f70016) (w 0x140c4ef41db8472 0x7d6153826b0296 0xcfc43383eb0c09 0x50c43b81db032e)) (q (w 0x2e11c800b01a2 0x14741138bed0935 0x1740b882f70426 0xbfc3fd81c90302) (w 0x21ec4ef89fb033e 0x277a0a1c00b054e 0x6320a1c1430396 0x277a0c0c063077e)))))) (q (q (q (q (q (w 0x11fc43a84830296 0xfec21984908297 0xec0a58159031b 0xa9c07681df0b46) (w 0x50c007847f0472 0x219c0c686048297 0x8e41538197067e 0x7d20a1c143001e)) (q (w 0x39c0a188750906 0x1e20a1c47f0296 0xafc0b883770a8e 0x44408389a10682) (w 0x69c11380cd09ce 0x2c153814300ae 0x7dc34a867c80f3 0x4440b88091039e))) (q (q (w 0xa9c005822719b6 0x41c0d18df0820f 0x2c113811102da 0xc946f84107854e) (w 0x4440b6810713be 0x2c11382a719b6 0x4a40198116820f 0xafc08583e30046)) (q (w 0x18c11382a702da 0x73c0ce82048067 0x1e40198df113be 0xce08380570016) (w 0x24407381690215 0xa9c083805d0066 0x1502019c00b044e 0xc640e180578d6e)))) (q (q (q (w 0x12941aa85730ade 0x11344af8709171a 0x2ac21a877d0f0e 0x130c19b800f07f6) (w 0x17cc0e9887b08ea 0x17407e88670ff6 0xa240ef803900c6 0x21c44328239054e)) (q (w 0x3344ef817700f2 0x251c08740798066 0x2c11382a7053a 0x32c6f8400b80f2) (w 0x2c073832501fb 0xa9c01980cd13be 0xfac018400b80f2 0x142c0c040318472))) (q (q (w 0x1e61e781a08067 0x345a066c3a906d1 0x370a073c85b001e 0x39e07381078c22) (w 0x41c42e89b31be1 0x5341e740e781ce 0x43e0f085988217 0x186a08bc54511fd)) (q (w 0xe4c2b5412984ca 0x26cc401414389de 0x644582414b859a 0x5665178842829b) (w 0x5a607383ff10a1 0xbac69186230c65 0x5fa0b8c5730376 0x1924094417785f2))))) (q (q (q (q (w 0x36446b5417f90b2 0x186c6d182df16ce 0x17841f689891366 0x60612f858d01ce) (w 0x210a0c6c28f07c5 0xe840be41979472 0x353435280cb132e 0x21620bec2a703a2)) (q (w 0x217c1cb89b3028a 0x87c19b81b30392 0x28bc6f8817d08ea 0xfec2f4877d12be) (w 0x39c421812509b2 0x208c11c82a7032e 0x26cc04b807a82fb 0x28bc07385e10196))) (q (q (w 0x6ac322407b9be2 0x1f3c17c81c90192 0x28bc6f88a6500f6 0x208c15381971086) (w 0x33fa03dc17d1096 0x13b40e880870b12 0x69c3d64097854e 0x21c02e8cff144e)) (q (w 0x21544118197054e 0xfec0b1408780f6 0x179442588590efa 0x21c25e850509fe) (w 0x210c09281c910be 0x25c11c82a701ce 0x208c0cb807b10aa 0x291c219885e810f)))) (q (q (q (w 0xfec20b80d10efa 0x13fc425803110b2 0x8e415380e70a0a 0x65c03d8855012e) (w 0x2a143d640319046 0x21c0e5807b10aa 0x265a018c0311046 0xb344018a2f022e)) (q (w 0x52a043c84300f7 0x5a43f14097828a 0xb3c42140c98062 0x94c04b88588297) (w 0x27a40b08454812f 0x16642b6823710be 0x148c0a2885909a6 0x25c6f889971366))) (q (q (w 0x4942f387850d5e 0x15a442f409781ce 0x319c074862504fa 0xc1c6c882b90b32) (w 0x58e2918a6505be 0x165a0b4c1d10ca5 0x15a424383f106f6 0xfb453c816908ea)) (q (w 0x1dfc3c885e10c42 0xd14291816304c6 0x1e14357899709a6 0x179c3c486ed1046) (w 0x26cc0a28859024a 0x215406480e71bda 0xc40cb87e3010e 0x58e421814b10ba)))))))) (q (q (q (q (q (q (w 0x364463380e904f9 0x58c42f82f90f9e 0x21746f6899714ca 0xc40cb88430296) (w 0x110407085968297 0x11540b0827b0766 0x121c1a3859681c3 0x8a423a85690f6e)) (q (w 0x2164070885f14f2 0x265c4d98523028a 0x3240cb88231bda 0x1e443be895f09b2) (w 0x1abc3c3873b0efe 0x52c42583430f0a 0x494043885501ce 0x28bc01887e31086))) (q (q (w 0x148c33940319086 0x200c0e489970302 0x307416680430366 0x11646e18243129e) (w 0x1bb43c2819304be 0x1e2416188470d86 0xad409284db0bca 0xc40ef884301da)) (q (w 0x37c2021c0e70bc2 0x21e42c8a2f014e 0x210a021c8430086 0x34144254087810e) (w 0x33142cf8317069a 0x136c4cb843d0a46 0x1e446f880a781ce 0x1f8c3c286af0efe)))) (q (q (q (w 0x97c6e182430086 0x17943c486c3010e 0x210c073812509b6 0x1ec42a40318062) (w 0x25da018c8430062 0x45c30f4043887a 0x1f4289865e80f7 0x3260a08090810f)) (q (w 0x3862e984cf1315 0x516008801703c9 0x52e07383fb10a1 0x217c01b811d0499) (w 0x39c2c6815902fe 0x58e4288031108a 0x35ac079851b0975 0xc5c1c58523090e))) (q (q (w 0xc442283e30c3e 0x1e4438682e901fa 0x1df43bf895b12be 0x174c01b80ab044e) (w 0xcfc4288031108a 0x58c42c84df068a 0x11d42bc40fd81ce 0x1dca0b4c4871866)) (q (w 0x12c3dc85790a2e 0x1d840b4831d18aa 0x127c28380810d06 0x2c142cb825f04a6) (w 0x1c24357893514fa 0x1e1c3c281b10f22 0x2ac1d9877d0efe 0x187430f80f70a46))))) (q (q (q (q (w 0x21142e988490f56 0x2144076814b0062 0x39c0b1885909be 0x18fa025c0fd10be) (w 0x1ec42a40ab8216 0x2142025c1590096 0x1844517407b806e 0x3f43af885c81fb)) (q (w 0x3f66f88d6b1086 0x113422782350f05 0xde4667813903de 0x21642b082e904c6) (w 0x21243d58037023a 0x6c44ad80e70ba6 0x21143f180db0f2a 0x55c1f1410b8062))) (q (q (w 0x158420481610716 0x42c42f86ad01ee 0xd142f0885101b6 0x1bb43be84d90296) (w 0xd0c3c4861d0c3e 0x1f8c2e980fd10aa 0x39c01888450096 0x185429c85408097)) (q (w 0x154c32240fd879a 0x1eac05f88508217 0xc442282771092 0xb0c421413981ce) (w 0x55e08e84528297 0x217c073807b0d01 0x994018884502fe 0x45c6d1891082b3)))) (q (q (q (w 0x16340a588471366 0x210a08bc61b02b2 0x5664cb8803059a 0x6fc3ea8a7d044d) (w 0x2b4c06f83170fc6 0x11d41f88851090e 0x1ed43d381b30742 0x256c2698d9105be)) (q (w 0x1abc3bf87910efa 0x200c13b85230f0a 0x211c0ac8843059a 0x39c42a84850296) (w 0x37e4248031108a 0x2b8c05380f50fc5 0xb7c187884315ae 0x1bb40a588470572))) (q (q (w 0x1e443c486c30da2 0x12143c286af0efe 0xc442280e710aa 0x208c12f81590a3a) (w 0x211c1b9891101be 0x29e0ac858d0296 0xc7c00c801501f5 0x3e453e84728033)) (q (w 0xb9c42f830901ee 0x4e404b819905d2 0x1f8c56980db07fe 0xb344018d0510a2) (w 0xe2c425884304ee 0x185c05385610096 0x19ec35781590a46 0x1e243c2895b0da2)))))) (q (q (q (q (q (w 0x215424284d30efa 0x45c018884501ce 0x10c401404b8b1a 0x12c42182cd08fe) (w 0x4dc225813c8087 0x1ec42f404b81ae 0x10c42c811d0c92 0xc442280e7022e)) (q (w 0x10e026896a8063 0x24dc0e082e501e5 0x370a026c95f12b6 0x18e41e440318062) (w 0x14a41d3407b8786 0x315411b81870526 0xce437d81b50cd2 0x6f41ea8b91156e))) (q (q (w 0x12a04bc4db0ba6 0x172a025c15305e6 0xdc43640a7983a 0x2d0c620403790c2) (w 0x39e0b3858681bf 0x2ae2be80ab1861 0x11aa07ac2330385 0x3e208bc4190362)) (q (w 0x19ec0228357013a 0x1163c387090f12 0x47618884af0641 0x17ea09bc0d102bd) (w 0x5cc40241398112 0x52e6d28bbc827b 0x54e0e28d950779 0x277a0acc74b07a9)))) (q (q (q (w 0x3ae402800901d6 0xabc34582fd05aa 0x3fc01885fb0c7e 0x209416488a9037a) (w 0x1784007887b10c2 0x36ac0048de482bf 0xa043f282d5100a 0x4f20b1c8650d16)) (q (w 0x17c40b1803105aa 0x22a4018815f00fe 0x20940de82c901fe 0x3c43d88670a1a) (w 0x33209ec8610bc2 0x1da45c8859f066a 0x121c3a0874512be 0x1cc02c8027062e))) (q (q (w 0x11d43888de513be 0x1545214059897e 0x1a2c6f289df00e2 0xb5440280590012) (w 0x2aec15780310306 0x218443381df18ae 0x29448e40558a5e 0xb244548055104a)) (q (w 0x3c43d813d0bfa 0x24742fe40558bc2 0x1662f0850d0d92 0x12fc0ac856300a9) (w 0x21ec02c88250a5e 0x218443385e1001e 0x16c00489de80ab 0x184416a8dc3100a))))) (q (q (w 0x21c428085fd055e 0x16416488a900aa 0x1784433800f10f6 0x21ec02c858d1bc2) (w 0x15643385e1001e 0x191c62982a90061 0x21844128de1131a 0x191c559887100b2)) (w 0x287443a805510f2 0x219c2f0800f10f6 0xab 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163423802475829895813851561988),(3,28319894875150207070679122471971175489453024133124),(4,102815948365981),(5,100616656592948),(6,1327236),(7,1040504),(9,10920940892388331929605),(12,802269773511268712308472545305),(14,574470677118281420653844545669),(16,13577375657532226052141),(17,125357748953229),(20,1261056276323049479),(22,13208400238713586335751),(24,1409068),(25,8892235975916099149920),(26,108203214796076295335501894),(27,819724959290761268),(29,1630311),(31,812120101089506727971535396869),(32,267918647371447312145606142390411403329257048249802758),(33,402938189412703410889899835394244791697424),(34,933438224939442465862746030097),(37,130881457555898974932819993),(38,15237519568823499808815),(39,9740205152083120300036),(41,59243748495756043683463301),(42,9187451426289339662388),(43,1328620170230988866),(44,9408960992659832643636),(50,70126147119322284827148440),(51,36574359970396518426009673),(52,11807051197849604177968),(53,106390158035981836828803097),(54,544750140950937425484138618932),(60,139103188000926),(61,77077138540716923630649440),(62,14564270176),(63,141304358969440),(64,1823983139865886726),(67,614090803816402613209521766496),(68,16711884896),(70,107599010140682713744089156),(71,1085496168627871949),(72,11678236816),(74,12986944728738331500553),(75,2194765611098959631999663781142547876599447844327285374980),(79,106397278479194288783081489),(80,15237582624162864029737),(82,140195785932825),(83,3300651863630013557354403917883070486088400912),(85,1153061708514549857),(86,4868345337938059003041569418936453),(89,70124191570778093102628966),(92,7870446469858007073151727343763472),(93,1148554810352247000),(94,15938450802129624555590),(95,164713448857928919711826546411868415795206),(96,8117409660680814149780),(97,11363442076524398977029),(98,1039908020563951809190045401136),(100,95668317380752),(111,13909417055807270035543),(112,108203325463027739284398121),(113,10256777031044749778962),(114,212942009174246711825828847620),(115,95668317429856),(116,10604445847),(117,4381463518975961621363412999503900),(121,1396170314471628838),(122,10846969271807239315490),(123,141304359002208),(126,1010273924621969207202721513538),(127,37782732347126299540922406),(128,10330573032681254363156),(129,92369782481033),(130,132506722279625),(131,1409149),(133,1148547112495464550),(134,10920981453922304860198),(135,911158025127214137753154674725),(139,299617156619224852515726745673),(140,9445881515598216093799),(141,12986944725439259844629),(142,3911160153072286081028),(143,107598382910851810973163597),(144,41875550108572500209479062399088656517),(145,136903761535072),(146,974901),(148,140754467815468),(152,13134824933800324931682),(153,10330573032681254363144),(154,7748752016770491319457928920629279),(155,871594418035634348678304702481),(156,140754199969888),(161,1153061709051469926),(162,10920940888539839766533),(163,10403119255),(165,1148557009912414260),(166,153825576535827973836583479363607508287513),(169,19184980752107063317480451345890478286796806539945834707140614),(171,16980516960),(180,7424243366329741547411545810042926),(182,88521223381088),(183,88521223315552),(184,115465624213968196416692265),(185,972881985667440797),(186,725166411626971233),(187,9408681751338779066471),(189,77078208510414495778406502),(194,49183545469678380495379195807093956631),(196,9150440845105727471766),(197,16107044917),(198,990910678767517844),(200,7484488948725300824789712093052953),(208,16980353120),(210,596749063394413558504822448252),(214,125355869667493),(215,1144053409747542142),(216,3383639),(227,10847144912193109418018),(230,255046175757377596626382954532),(232,100616656707686),(234,1044943977483362406),(235,100617059360870),(236,819750800968704162),(238,819750800901554279),(245,255046176679795871702692806697),(246,1148554810352140390),(247,1396149973036613654),(248,8377209630332882304871629257629721),(249,1148554810351878246),(252,41210936212193543456770558058296385639),(256,8892362078356879122528),(257,8412706208290255831181),(261,12550774947),(263,129205368479907),(264,15237406969484752117785),(267,4219248810406530747288944932692101),(268,139104126632036),(269,124825649627337668646330409),(270,9445881484260188225638),(273,3300651863962746514136990435403236947538280452),(275,14563876960),(278,3300675003329830372354129167358101015073333264),(287,77075920906967278381351015),(290,6899870508621260685452),(291,1144019320927797409),(296,13577312601638340780073),(299,37783396483985288825479204),(304,89464680084040121072164881),(305,1441214007326482449),(306,139104126631980),(307,97318390276254),(312,83571406970904),(314,1148554806459310176),(316,106390158144070977000759328),(317,106389641527148872540430368),(325,71946574860353840919886549875855400968),(326,1144053404110143532),(331,1148554810352140457),(332,89767096033440752204300326),(333,255042247670868596864304988168),(337,7464560636517119263734297530859545),(351,14832345184),(352,15705120965),(363,1787984032748314628),(364,136903761911904),(366,99135754568056224639819793),(369,9298019303495060914296),(375,66496823744056906180886668),(376,111225787599528249327460393),(393,13208400242012188368963),(394,13135108667724278554660),(397,1396172513293557801),(403,141304358903904),(405,95668317397088),(406,15532703507747539623977),(409,129757741613229),(412,179226167279687),(413,139104127516845),(414,106390084249003342296588320),(415,1638599),(416,14832738400),(420,31133566426172603503026196),(429,544994935452770340),(430,16980476000),(434,1148557009912004761),(437,72845750530552538885849184),(438,132505178579040),(439,13134550210374026240036),(440,10200915992),(443,1917132),(445,3542139693309100163076),(448,129205167038618),(449,1071984266945306726),(454,1139513520531275804),(455,12483231797),(458,139104932995125),(460,140202699120736),(461,132505178546272),(462,132505178087520),(463,114912723607648),(465,1135035763789889564),(466,128657692524572),(472,16979959965),(477,9445732883617782431840),(478,263409273004556988532299159350387844598478189591920646),(479,119310501748832),(481,9445723876418527690848),(482,9445732885817342951520),(483,8519245935907006125779554597732377),(484,8191345279406278180960),(487,14966571105),(488,12987079838376689074207),(489,34894767849227468548956722116567694498154816864262),(490,13208364209366676987945),(492,1157563659344281697),(495,89464311009550906924777497),(496,255046176679795860156679749640),(498,10330613570575056158737),(500,9445881516147971907686),(502,1157564758855909473),(503,108203214796074094030086185),(504,881449881962199249174848618501),(510,17046683772),(517,1157564759124410465),(518,1157564759124344929),(522,120959769190533),(523,1693419987257712713),(524,12618036868861905264713),(526,89464311009554755215458329),(530,106390158035981287140098077),(532,108203325499060384929980486),(534,32040076413534073833144348),(535,13909417055807807012958),(536,36876037982423024912449577),(539,991351),(546,14093884494344469831742),(552,58493130969887786348735114278743572510),(553,17181941856),(555,36574175493949131160420397),(557,9445818455309774594144),(558,1026875694313054231),(559,11474338737941583159369),(562,7220847340483807024486292795359268),(566,13245307245356334637129),(567,299612924825390811113144598553),(568,9445705857621770371168),(576,163424709612943488351884935172),(583,990887036516016261),(586,13577312600539970215981),(587,140754468773984),(588,14093884498194169970750),(591,1783450743219552262),(592,990910679035879557),(598,197370458325096),(599,1463728159052103746),(600,130857454583910),(601,132504573509685),(603,127556637737062),(604,1711436585126076507),(627,1031445275443667077),(628,136904835899494),(629,1751925545827958790),(631,136905372803174),(632,132506789159014),(633,132506788896870),(634,1121515067961442406),(635,3006729),(636,128106594902118),(643,1765436344710070278),(648,8855486619451510816871),(652,1805968741356404742),(655,10884146518071693852718),(658,1841997538375368710),(662,13134563722822712401961),(664,33615953909755785674227185602490008446462238900230),(667,140203907735654),(669,13134644787066249257001),(670,842268249416818790),(677,1769972933713297474),(678,1080995317913337959),(679,1806001730732261442),(684,140203772993638),(687,1153058409174204518),(691,2576145827663652890332513010057222),(693,1148550411701502054),(696,70619943362112396920043567895135461424),(699,990887036314656913),(701,633902378027508755604878762080),(703,262470491963644309505084358662),(705,1121522215793655910),(706,4103509998749566693001990584835884055947100166),(709,9187546012332781256806),(711,1085496715363328102),(712,1134996177076527228),(713,136900540309606),(717,76473007541679302886227992),(724,1148547110884655206),(725,1153061708111528038),(726,139102986543277),(728,77380144857966260482547814),(730,9445818464107210014865),(733,215421515808933400127878594564),(735,1720444885033271358),(736,9408902456309097799782),(737,812120101274010199155186147398),(739,828762947690102886),(741,163424709428498568361369796612),(746,262473817026188621641226010630),(747,25993897577256564964868112),(748,277313379838514095941922979846),(751,314468809833462620625018421254),(764,8892362086603887812806),(767,842273747377504358),(768,1085476374129746022),(771,277330608654923735874344075280),(775,144296839352552605758951502419591453343750),(786,855784545856962662),(787,1153058409979510886),(788,34155733495842074542809113),(791,10957928986368522166313),(794,1085496718383431782),(795,1769956439830863876),(801,1153061708312854623),(805,22972247214594934089785348),(807,32039854976034099578814468),(808,2875719),(810,279803768023161510011229995033),(811,38387896323318895109529662),(812,70125113921492577663877265),(814,77380144848943669944098985),(816,38085627938888943636160553),(817,38387859393792603681300521),(818,14351864145614343290884),(819,10957829906076269092902),(820,14499438098204019703812),(821,14647012050793696116740),(822,2109625644956453519954519305535524),(824,9445723876411010965585),(826,4464643547225368592420),(827,842273747243344016),(828,132503030833310),(829,3547417),(832,140754468831328),(833,3252489),(834,3350793),(836,9482770507296926343221),(837,140200551866512),(838,89464348029135995418124293),(839,2892105),(840,140200551833744),(841,3481959),(842,12819243169),(843,89464348038150891455520776),(844,15369347237),(849,13221798050),(850,95668317429913),(851,1121528261027111024),(852,279803768724151307705702940697),(853,12987647360099190120465),(855,3481969),(857,89464348029153588610932753),(865,3547433),(866,8892402609102311964774),(868,140199074922521),(872,3547445),(874,31133566426172603503026198),(875,8560081976655523119113),(878,3547447),(886,3547457),(887,3187015),(892,65288709594695617777664136),(899,3449161),(900,3514697),(901,3514711),(902,108203546837467422882717769),(903,206716709838952),(904,104466155413667),(906,115457101795695841719967806),(912,279805582186735269287180181572),(913,3800421132487614603289),(925,3514721),(940,13208440776058035019814),(955,10920927395333613625352),(956,138549337817212),(961,4259615215970149929737662445656066197924478982),(965,4464621025928092917792),(967,4686036011203349413976),(968,3416421),(970,3383679),(979,1396149973036736550),(988,812122821726039217393512292360),(990,55617303037778584380014728),(998,2064413),(1029,13577312605488242532397),(1090,1603340847951945795),(1104,812120101569158100485777981445),(1106,1153058408301519001),(1108,12483231802),(1121,107598567396306946577735716),(1127,140754467323948),(1144,1523741),(1157,1157564200911765600),(1166,1121498023382646808),(1174,83571004678233),(1175,130307497238580),(1180,886458763938104537795170590761),(1184,3416373),(1186,140754199847065),(1191,89464680070535919931039782),(1195,4464621020978277064736),(1196,1153058409979248809),(1197,3383607),(1198,15906676909),(1199,3383655),(1201,1400686012485402712),(1203,140754199961753),(1204,3416445),(1209,226507516461160),(1210,170982179258472),(1214,886458763938104537794700689430),(1216,103367511427536988922372166),(1217,8560118009301033877541),(1219,109961364316249),(1220,1441205211233648665),(1221,886400735498763035597200613417),(1223,1153058409979617464),(1225,14130737436900499054614),(1226,500914421643819640010762882085025894088710),(1227,16980476061),(1233,3449209),(1234,13208332683068834390054),(1236,940942028867007175288410570820),(1241,17181941917),(1242,2109610787560398836092710112460808),(1243,1153058409979617496),(1245,118753497489429),(1247,1153058409173819545),(1250,2548009),(1258,833258850064728116),(1263,10872717364),(1265,1693419988264558693),(1266,1693419988264427607),(1268,36574359983906215380254752),(1269,139104932995245),(1270,13909281931324297969696),(1271,10604470301),(1274,107599010140683813456879657),(1275,34155881083305464107999273),(1280,16980517101),(1281,13134626772667739963428),(1291,140754468577477),(1292,140754467790941),(1293,85772107948056),(1294,1148554810352140489),(1296,10805772439),(1298,1153058409979240617),(1301,12550619199),(1303,16912842805),(1304,138548666081304),(1305,1148557009912398040),(1309,66526963769396),(1314,140200283332778),(1317,14093884496543493054526),(1319,69825498701876),(1321,1245208),(1322,140204713124060),(1324,139654889193525),(1325,102816619552941),(1326,16912711733),(1327,101167351906367),(1330,102816619421853),(1332,463040958504709397275124039712),(1335,1153058409979510953),(1337,99135754527523827993837585),(1338,175926021333001),(1339,1040503),(1342,13577312604388730871825),(1343,2150175607069896720337866078683142),(1352,206716709838936),(1354,13872496536165609447479),(1355,11437445230550093021225),(1357,292183169190877665041144479814),(1358,1693419987324903497),(1368,84628054328766330044620820),(1369,1153058409174204617),(1371,11437512780695071825939),(1374,2109588490735310581555671108599816),(1385,11437373172956055093273),(1386,38387305919409498479984711),(1387,11363649243207575085076),(1390,132506520723620),(1396,138550679355445),(1402,8117346601489669456017),(1407,1085464278830760076),(1408,111225861386506195044180016),(1409,1693419988264558633),(1410,111225344855152483302449200),(1411,129757741424773),(1417,12618253054838561243223),(1421,12214804599),(1422,11437445230550093045801),(1429,2576128491667288936085706539925510),(1433,4686036011203349512284),(1434,1153061708514549950),(1435,129205368479917),(1436,1693423287000768553),(1444,6789181034780523896965),(1447,121506639339669),(1450,206716307120231),(1453,12215083159),(1462,13614165527149926465544),(1465,140754602672223),(1467,1080973869852729385),(1469,2292174757820739162940200003551238),(1476,2576128492272046993798200480104454),(1479,2292179711696442697310855957446664),(1486,2576128492272047016320048250077190),(1496,128657692794932),(1502,15705145396),(1504,1720444883154165819),(1506,2109620692289638907222691686940680),(1517,1121522215793655977),(1521,13134590746069945851940),(1528,128656552034344),(1529,140204444623049),(1531,1441185968370688017),(1539,13134568226422339739683),(1541,140754603065407),(1546,138554170245244),(1553,104466155241623),(1556,84628054220671142089334792),(1560,1153061708514549982),(1561,13134568228071808999492),(1562,10920972448372451778596),(1565,1121524407165583412),(1567,9297888682611179692156),(1569,1523837),(1572,16980345005),(1574,255044061096568090691623116841),(1586,206716306989143),(1588,9298014799894762520700),(1589,212947450041573385342862540804),(1592,12483272756),(1594,16912957493),(1595,124827752619213018826031174),(1597,10920981438528873594905),(1600,2048741269480400219812491260272662),(1602,1148557009912447166),(1617,12483526709),(1619,3984960646211910869033),(1621,113945612425733335698423846),(1628,111225344864159682825420845),(1629,111225344864155832655675433),(1630,140754602025055),(1634,107598382910851808959569961),(1642,108203214755541699262816303),(1644,1148557009375559900),(1649,139101979648157),(1650,1337635617702215768),(1656,13577312605487772540969),(1657,105015105847459),(1658,84628386370159656816549908),(1659,4686022500403527745591),(1667,10330613570576129925140),(1671,13134644792563942072356),(1676,17181941933),(1681,1720444884832018479),(1685,8560118007651766509701),(1689,16912678936),(1692,12986944727638820331537),(1698,14093884496543492849716),(1701,89070979162164),(1706,139103926198324),(1711,2778969922793991792745972505280560),(1712,812122821726079750339444654148),(1719,206716307046455),(1724,140754602934335),(1731,1144039661892304959),(1733,1693423287000637465),(1739,2064570),(1740,905319193217540233),(1744,812120101421584147896101838865),(1746,140204713124045),(1750,15301845092),(1751,16107151472),(1758,1523884),(1759,16912810024),(1761,2064556),(1762,139104396091436),(1770,139104396091444),(1773,9187451440589568508040),(1774,10470006836),(1775,16912711732),(1776,131952670048305),(1778,729669461565677620),(1784,1409180),(1807,12986944728738600517695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2318008 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef41e7843900f5 0x376a02dc35f0152 0x16c5de8a170782 0x321431e86910602) (w 0x15443385f710f6 0xf0a02dc5e1001e 0xe1c1e78ddb0206 0x2ef421c861907c6)) (q (w 0x22c12486410582 0x287402c805b0a9a 0x1784007886710f6 0x33628d861a80b7) (w 0x1784007887b190a 0x1e452a410380b6 0x15443d81030602 0x18f203cc5e1001e))) (q (q (w 0x21ec02d8079019a 0x310a02dc5e1001e 0x336320807985f2 0x1784007807910f5) (w 0xc40b98c428207 0x1e4416a853b100a 0x18fc2b185990ece 0x40c29788250996)) (q (w 0x2acc438805b10f2 0x21d402c8de100aa 0x1784007887b143a 0x310c43c405b90ce) (w 0x3c43d805b0c8e 0x5cc6e1413d8bc2 0xbe40acc2d5100a 0x191c43c8055027a)))) (q (q (q (w 0x1784007887b00b6 0x16e0ac887880ab 0x4f643c82c91152 0x30ec51988790206) (w 0x1542f0800f10f6 0x57e6a5880482b3 0x4f20b1c1690b31 0x21ec02a8c3b1466)) (q (w 0x1be20b3c5e1001e 0x17c6e180091bca 0xbec34582fd0d4a 0x1f3416488051152) (w 0x21e40ac82af02ce 0x15461d84f51466 0x219c007887b00b2 0x19e457f40558bc2))) (q (q (w 0x1a2c17e80ea80b3 0x184462182d51b86 0x17e2f0800f10f6 0x3fa075c5430af5) (w 0x3c1fe40ff84aa 0x56643c85e10c8e 0x37c20b3c5e1001d 0x233c10a8a55087a)) (q (w 0x21e40ac816710f6 0x16ac0a5405f80be 0x2474288813d10f6 0xd142f085f70bf6) (w 0x3c02a805f01da 0x355430c413d8bc2 0x17dc64285a10afa 0xd045de414b90f6))))) (q (q (q (q (w 0x11820b4c32b0786 0x794245834d069e 0x2ef41c8822b0306 0x1a94036417d8842) (w 0x5a40be87cd100a 0x1b0c3c8873b0e22 0xf543aa874d0ea6 0x16042be85a70882)) (q (w 0x19042b185a10b4a 0xc423a84c30c7e 0x1b60de887901fe 0x182413f82e10861) (w 0x52c43c806d10c6 0x21ec2fb8297104a 0x15409e862702ce 0x1b602f886110e2))) (q (q (w 0x193407fc00f10f5 0x1844206413d8bc2 0x184402d8c428297 0x17e036815900be) (w 0x3fa036c07f01fd 0x52c0b4c5e104ea 0x52e4528159027a 0xf8c08883171abd)) (q (w 0x11842338421029e 0x1e4085417d8766 0x310a03cc3e31762 0xe4088816b0cee) (w 0xc5c4fb8b8f0062 0x32c0be844100f2 0xfd439d82d5100a 0x3784582886d0ede)))) (q (q (q (w 0x52c00588250a22 0x21d429781690766 0x17f40ac813d097a 0xd1402f82ab114a) (w 0x53202fc87100aa 0x103436488251bc2 0x135430885e102c2 0x56409e88750a5e)) (q (w 0x21c402a805f0fca 0x19c2036c5e100da 0x18542cb862d0842 0x180c3c987690f36) (w 0x564229887880f3 0x3c6d2887a8217 0x64415141118bc2 0x13740b088751bc2))) (q (q (w 0x2ac5de413d904a 0x4460ac88790222 0x1a020a5c5e10d91 0x44643c81111baa) (w 0x2ef20a6c62f0eed 0x88a0acc5550a86 0x5a606c849f049e 0xed43488b731369)) (q (w 0x19ac0b4417d8126 0x6ec333417f81aa 0x61c0ca85bb02fe 0x16ea0c0c04909a2) (w 0x2f140db81bb063a 0x60614d818107c2 0xa620acc159020d 0x176c2dd817f0376)))))) (q (q (q (q (q (w 0xcf40c382d682ff 0x1cec0f2816906aa 0x1d543a986c30e12 0x5fc23e81b7094a) (w 0x176c19b84d102c2 0x190c4da41698092 0x16cc2da83a90d22 0x5c12581e882ff)) (q (w 0x1b0c1d48d070b7a 0x58405e89b50cf6 0x5e024833709a2 0x193433c83010c81) (w 0xcf423d860e817b 0x257c39b84a50956 0xea41ab87030e0e 0x5c22080bd0b7a))) (q (q (w 0x41c2ed87af02d2 0x5640bf856310ca 0x50c26883370092 0x19340b085e1014a) (w 0x1240b0817c802f 0x2f400b829a817b 0x219c26883370092 0x224207814302c2)) (q (w 0x52c05282af0222 0xfcc32685e101da 0x1f9200bc86d0bea 0x5e00b81078826) (w 0x11d443287af0301 0x5840248337098a 0x1c8c4308089017a 0xfcc19b84130fca)))) (q (q (q (w 0x263c43884c510da 0x209205ec64d002e 0x103c43380bd12b2 0x5c0f9864d002e) (w 0x2f63268110802f 0x5ca088c33710d9 0xb244548ddf05f2 0xabc0a680310c22)) (q (w 0x12432685e10c4e 0x21c402a87e5104a 0x5c05d805f017a 0x1b2400b864d0bf6) (w 0x5c05d805f0fca 0x39c6ee40178bc2 0x8741a0839f0786 0x18fc1cc8bbd0ab2))) (q (q (w 0x42c08185ab019a 0x144407685fb055e 0xd142f086c90bee 0x21c409e801700aa) (w 0x1542f086c9002e 0x46c00d80e48177 0x3e463d87b906b2 0x1cec4c48d070266)) (q (w 0x1bb433d86c30e0e 0xa8c3b887690ede 0x138c20183b302c2 0x4646cb40bd8092) (w 0x21d414480bd08a6 0x17ec15780bb09d2 0x378441280ed0bee 0x15400b85e10d92))))) (q (q (q (q (w 0x1da430989948177 0x1aa438384490886 0x138c19b87b9136a 0x5841d984030092) (w 0x21943d7886d017b 0x209400b8de110ea 0x33602a85e10d92 0x26246cb82df00b5)) (q (w 0x33427485710dd2 0x1fc43c84030766 0x138c05d806d0c8e 0x3784412887500aa) (w 0x16e00b85e10d92 0x158c0d98b6d19e1 0x2f4036c4b1096e 0x1ebc2f7864710f2))) (q (q (w 0xcfc4368de110ca 0x5c43a84e30112 0x16c20788670092 0x2ee2f086c9104a) (w 0x1b627184e900d9 0x1b43dc8707078d 0xecc05d813d10e2 0xcfc43384e30092)) (q (w 0xfcc044840f10da 0x1b244128de100b6 0x16e00b88750bc2 0x1202036c52f1609) (w 0x257c4c5897d08fa 0x2ee0de85dd12b6 0x152c1f78da10a0d 0x158c60580f2817b)))) (q (q (q (w 0x256c4af84ab0952 0x32f467840cd8bba 0xecc399876508c2 0x108c293811c81cb) (w 0x4c6b08b05084e 0x1ae4381876501ca 0x21b41fa8337019a 0x20946f0847f037a)) (q (w 0x259c4a2805f10c2 0x5c43a84c90826 0x3ce43c805b0fca 0x156433841b00a9) (w 0x1d940728a191609 0x40e02d810681cb 0x132407281110199 0x6f400b8de110ea))) (q (q (w 0x26fc41288a510c2 0x154079810300be 0x21b2072c05b0fca 0x15407280f387ea) (w 0x17a072c05b0fca 0x40c02d87e5092e 0x86c3b2410781ca 0xcac1dd83a90b3a)) (q (w 0x18f46bc82490ac6 0x1c2c20c410b8c82 0x158c088c4ab0ea6 0x132462682df0c7e) (w 0x46619b85dd037a 0x1f3440282bf0aed 0x158c018863f0d16 0x4641a8859d05e2))))))) (q (q (q (q (q (q (w 0x33435c876503ce 0x42c220886d066e 0x41c43c82c91152 0x378443081bd01ca) (w 0x17c4df88a5104a 0x21d42f084c90206 0x16c3f28055002e 0x104c2af805e819b)) (q (w 0x33602d87e5019a 0x257c38380350179 0xd626487650ed2 0x29fc69c868f1b41) (w 0xd467882510aca 0x176c19b84c90766 0x5ea05ec4430892 0x164c2c182ab067e))) (q (q (w 0x104c02f8055068a 0xcca072c05b0fca 0x1c1c1a9892f062e 0x14d458287691b86) (w 0x1fc1d9864710f2 0x5c43a8055019a 0x16c3f2841300be 0x17844ea8bda8207)) (q (w 0xcdc08180bc820f 0x1ebc39c846110da 0x33403f83b310ca 0x15400b88750992) (w 0x104c02f8107104a 0x21b2081c05b0fca 0x21d443287af017a 0x154066807f002e)))) (q (q (q (w 0x104c02f8107104a 0x1c8205ec05b0fca 0x201406583e3062e 0x42e1d984210856) (w 0x2c1429a80bd1535 0x191c43c81030d5e 0x1324066807f0766 0x15419b801710ea)) (q (w 0x2f62ed805b0fca 0xd400482f10061 0x21943d7810b0892 0x176c19b84c90766) (w 0x10ac4028423084e 0x31c421084e713be 0x33403f864710f2 0x41c412801710ea))) (q (q (w 0x1f9402a841300be 0xd6072886d00b6 0x21b401a8de10179 0x104c02f80e5020e) (w 0x3cc02d87e5002e 0x1fc02d87e500aa 0x178407f8017819a 0x3644c98630806b)) (q (w 0x1562e683ff089e 0xd443b83ff10d9 0x17e3be8d6e80b7 0x1fe43884d910cd) (w 0x1f8205ec32b0775 0x5cc01840cd814a 0x396007892281b3 0x3362079c42f0bc5))))) (q (q (q (q (w 0x2c43040ff8872 0xd42f388768207 0x41e01a8877086e 0x10a205ec39b0179) (w 0xba432b410b8b9e 0xd7208cc00f14ee 0x46e01881a10676 0x23c1bb411d86e2)) (q (w 0x47608e8d32811f 0x3fa09ec2710fc9 0xc207fc3770aa2 0x60c32c414b8762) (w 0x56612c8cb8829b 0xf5402fc95f00bd 0x24b42f44169899e 0x5ce2e9811d099e))) (q (q (w 0xb2c018859b1435 0xf543fa831b0fd2 0x1f940b9877d12be 0x19627e806482e7) (w 0xcd41f987eb0ff2 0x17a454a8b550fea 0x1a4c3be83d50956 0x4740b986d912b6)) (q (w 0x6f426781df0ba6 0x8bc240411d9a66 0x3c407781450516 0x4c63540ef8d86) (w 0x11744be40f187be 0x5ce4ad895f07aa 0x1df42e983ff0bd1 0x4c05d417b92be)))) (q (q (q (w 0x134361831304c2 0x6f43be878912be 0x133c0b9404d84be 0x174c4b9811d037a) (w 0x174c67240bb899e 0x1345814173899e 0x66a026c4cf0ba6 0x51433286b1050a)) (q (w 0x2ac204dc09b1562 0x61404d80ef0616 0x19ec0de84cf083a 0x30a204dc02b0d86) (w 0x19a4292803d028a 0x26c19c86fb0e02 0x3c411780d70cf6 0x133c0de86c30056))) (q (q (w 0x19a4061805a807b 0xf420383390df6 0x12ac49c802b08fa 0x2adc4be831301c2) (w 0x1e244ad895f0da2 0x6f426785d30efa 0xf608e80bb08fe 0xfcc4c3806511f1)) (q (w 0x13401e85e90076 0x47426781df0ba6 0x258c4be403d8176 0x174c06d83ff02f6) (w 0x47401e81bd099e 0x13626785ec807b 0xee438086850085 0x19665d859d0672)))))) (q (q (q (q (q (w 0xce204dc45108cd 0x264023809b0ca2 0xc1c0f340478d2e 0x1c0404d83390696) (w 0x11c28c85250e5e 0xac0de84cf0612 0x5cc17282e90276 0x174c25587870e76)) (q (w 0x257c49c81bd12fa 0x1343be895b099e 0x19ac04a849e808f 0x2e2009c01303ce) (w 0x97c12e830b09d6 0x10406e83e70026 0x4ec23e82e5008e 0x38425589390056))) (q (q (w 0x1c2439d897d0626 0x1e1c4ad81b112be 0x174c0b9804d0efa 0x2312009c1bd099e) (w 0x19447a88f915ba 0xf546b787850d5e 0x78c0c1803d01da 0x10041fb81bd099e)) (q (w 0x9742e984ad0026 0xbc1728525099e 0xfdc19c870105ce 0x25d2009c0130802) (w 0x4a020c4cf0ba6 0x174c2f287890d86 0x1a0c24f4013899e 0x4c25684aa808f)))) (q (q (q (w 0x4e0de84cf0ba6 0x4c026c05f1271 0x132009c4cf0082 0x1a026c041099e) (w 0x32ac20b4007828a 0x21b4433805f866e 0x864653826480cb 0x13204ac6190a46)) (q (w 0x68404a890b05d2 0x1c56b40958026 0x1d5436886dd0d86 0x1e0de83d50326) (w 0xe6c00385f91225 0x21e402f88d1077e 0x2543eb88fd1242 0x3b40de84cf0ba6))) (q (q (w 0x1e01d8013007a 0x26e4368095859e 0x19205cc169121d 0x6f426785d30402) (w 0x25401d8013007a 0x422032c09510ea 0xf0c1cc8b4f1b32 0xae4103832b017a)) (q (w 0x25f401880d10576 0x257c451832705a6 0xefc1cd82c91b0e 0x35bc16f88c90efa) (w 0x2e4020804d02d2 0x1c04d805f00ca 0x6f426785d30512 0x10a003c013007a))))) (q (q (q (q (w 0x79c04c834b008e 0xbc172825f0b3a 0x12ac020897d0276 0x1e14357877d12be) (w 0x174c58187890d86 0xf40768007009a 0x1f92003c4cf037a 0x182c38a401380b6)) (q (w 0xf61108030805f 0x2482020c2070061 0x1b243fc86a706ca 0x10e6d785e101ca) (w 0x7c2023c18b10e9 0xc2026c211066a 0x9b4018405f84de 0x2560d4803080cb))) (q (q (w 0xc204cc1a30061 0x150c018409b8aaa 0x2ee11580308173 0xc205ec2150359) (w 0x1d401840c38aba 0x376112803080eb 0xc203bc21500ed 0x1524018407380e6)) (q (w 0x396106803081c3 0xc2077c2690061 0x1bc01840f18412 0x1c6038803080df) (w 0xc208ec6770061 0x2bd4018413b94b6 0x5a659b8030828b 0xc20b9c6790061)))) (q (q (q (w 0x1a64018417b98d2 0x5fe695803082fb 0xc20c0cb490061 0x2bfc0184185842e) (w 0x62e4ae8030830f 0xc200ec01d0061 0x85451740098012 0x65e4f580308323)) (q (w 0x36f20ccc2151b85 0x338c018419b842a 0x67e1c08030833b 0xc2060c0c10061) (w 0x14c01841a3848a 0x486090803080a7 0xc20d2c1a50061 0x123c01841a79892))) (q (q (w 0x6ae2d880308353 0xc20d6c58f0061 0x14f401841b38b82 0x2ce0598030836b) (w 0xc20dbc2670061 0x2b401841bb8416 0x6fe5838030815b 0xc20e0c65d0061)) (q (w 0x16b401840eb81d6 0x16602c80308387 0xf2018cd190061 0x23420e2c2410476) (w 0x224c3fe88fd0e46 0x72e07083768393 0x20da09cc64d0271 0x15aa0e7c4fb0a12)))))))) (q (q (q (q (q (q (q (w 0x74e27781ed05b2 0x19343f0808914dd 0x30c422d837683b7 0x16e405e809a83c3) (w 0x34195869519e6 0xdb41a084a10786 0x14840788090817b 0xb2c07580b9073a)) (q (w 0x18ec05e8bf101d7 0x2fc205ec1e10732 0x11c45f840f186da 0x18fc07885810656) (w 0x48c4db80bd166a 0x5c32681db055a 0x29609c85e1014a 0x1ee03d834106ed))) (q (q (w 0x5b419582fb1945 0x1ee091801700f6 0x1ee03d836d06ed 0x30c41cc857d01d5) (w 0xb3c0cb88fc817b 0x3ae13b81eb0596 0x193400b80bd00f5 0xddc1b6847080f7)) (q (w 0x48c31f85810656 0x1ee326807b166a 0x454074823f071d 0x2241a083c301ce) (w 0xabc32685e106ee 0x5c09c81df00f6 0x1604048839d014a 0xaec0a38176817b)))) (q (q (q (w 0x19041cc80bc81d3 0x2f63268b350c7e 0x74c05e82f9071d 0x2940ef807b055e) (w 0x1ee2f080170272 0x3fc03d864d0155 0x2ae1678016814b 0x178436480cd0392)) (q (w 0x19340a180a517e6 0x29405587fc817b 0x289407440ab817a 0x193405582f907d2) (w 0x2ac0528d968157 0x2ba41658128814b 0x259c1ca8ae88157 0x2f6052864d002e))) (q (q (w 0x5c4b381bd0155 0x193405284130c4e 0x4a46df40ab8b1a 0x5c2c680ab0596) (w 0x2ae32680a5128a 0x19344a281971b7d 0x2c72066c2cb014a 0x19b405e86dd060e)) (q (w 0x5c2fb84bd0326 0x189c05589a50eaa 0x33432680a50826 0x251441940ab802e) (w 0x1aca05ec64d014a 0xf5428c87550d86 0x18fc07185630d42 0x3ac16f82e505ce))))) (q (q (q (q (w 0x1b541a4802b016e 0x189c2fb84bd01da 0x193400b80bd0826 0x259c0558887014a) (w 0x2fcc259864d014a 0xcdc088402b802e 0x11042b188f507ea 0x1ec16f8d790c7e)) (q (w 0x2fcc4648125097a 0x259c44581bd002e 0x17dc01581cf136e 0x193405284130c4e) (w 0x117c65e84aa8157 0x2f636c8693066e 0x5cc05c80e501b9 0x2a5c05e88f48173))) (q (q (w 0x49425e807b0156 0x5c13b8bf31192 0x26dc4b3888b037a 0x189c2fb802b039e) (w 0x5e32680a50826 0x17840078a590069 0x1ee0b483768057 0x178400781af0055)) (q (w 0xb3401a402b802e 0x1784007802b1042 0x6f43464017802e 0x1852015c4db012e) (w 0x25a41438cc51376 0x58a04bc9410f22 0x1e14357877f0f22 0x20241c68a5c814b)))) (q (q (q (w 0x201416588050586 0x10b41be85c28157 0x5c45c440bd9302 0x71a066c79512be) (w 0x30d42968c070a3e 0x1dfc3618791021a 0x376299818f0f12 0x21ea071c2d10155)) (q (w 0xa3452c40e9859a 0x3a4165887b0156 0xafc05540e990f6 0x3c64d980aa81d7) (w 0x2aa07fc0090155 0x27144a7410d8296 0x97c0dc82e50f4e 0x30e06181ca8223))) (q (q (w 0x71208ac0cf0241 0x6a41f180e7004a 0x36400680cf00e6 0x2aa012c2bf0012) (w 0x9452e40cb8196 0x59c074402598ea 0x4860b680aa81b3 0xf8c15c86a30389)) (q (w 0x2640d141238082 0x50e02080588273 0x52e0db80990079 0x21da050c0a10b09) (w 0x75c0644035806a 0x622064c29f0542 0x288417741638c4a 0x5b6076898682cf)))))) (q (q (q (q (q (w 0x23e19f8635011d 0x5de15f82d50155 0x2792082c105008d 0x37e30185cd01be) (w 0x12f4082808f16ed 0x3a400784cf09c2 0x38e4cb80e2811f 0x55c34482cd01e1)) (q (w 0x243c4388dad1226 0x178426d84e1011e 0x2aa047c0e9001e 0x2d6c0844105825e) (w 0xc1c1848abc8213 0xffc05f846f0092 0x136c0c9827701b6 0x21e441f889311fa))) (q (q (w 0x2fe3eb88bd1226 0x33d407c80b70bad 0x39429040b78092 0x65e17c81688313) (w 0x2920d1c0411489 0x20437887610032 0x69403d408189d6 0x2fc044892480f7)) (q (w 0x32020bac11d02ea 0x97c314865507ce 0x2fc52f8956834b 0x23442078925056a) (w 0x23f4518816f034a 0x6a40a7807302ce 0x36fc04a89130306 0xf8c1f987790132)))) (q (q (q (w 0x31d400485910d46 0xb3c16680ab0596 0x2b604a80ac8133 0x16405681750245) (w 0x4fc04880410272 0x1de4039812d0352 0x248205fc0090b22 0x4fc01e80590132)) (q (w 0x2fc0578073025a 0x16443bc81a91462 0xb2c63a8009059e 0x45201ec2cd0156) (w 0xadc60a807b030a 0xf4004877901ca 0x2fc05480b1015e 0x1cc51881a9025a))) (q (q (w 0x2416785910ef2 0xb2c16680ab18ea 0x262416f8168807b 0xafc518873f0dda) (w 0x1646df892104be 0xe8c07280730296 0x31d40048779007a 0xb3c16582cd0156)) (q (w 0x2dec088889280f7 0x3a42218449032e 0x1ec234806b08c6 0x16449080ad1226) (w 0x1f5c45e814b1b7e 0x242c8877900e6 0xafc1fc81610842 0x145451888fd0156))))) (q (q (q (q (w 0xb3401e83a301ca 0x1ae1658c75059e 0xaf4093868b048d 0x22c041811314ca) (w 0xf41d180e500d6 0xb3c2c8877900e6 0x2ac1658c750012 0x53c3de403d859a)) (q (w 0x3c158891313d2 0x3a406c8095003e 0x24408e868b038a 0x5a416f8c3f024a) (w 0x36fc02c892104be 0x67c08980730296 0xb3c3bc80e5007a 0x2ac1658c750012))) (q (q (w 0x162c19f401f859a 0x64c0e685a90366 0x2b43de89130562 0x1de40b482df187e) (w 0x76444982770012 0x97c0b48289060a 0x14404280591242 0x52c6df801f02d6)) (q (w 0x39401e819f0226 0x24167877900e6 0xb2c16680ab18ea 0x15b4298856680d7) (w 0x244c062844502aa 0x1abc05682bf061e 0x1e144d187950dda 0x23c581877d0f12)))) (q (q (q (w 0x224c0cb82e301d2 0x7c049814500d6 0x36fc02c892104be 0xb7c3bc80730296) (w 0x3940cf81690226 0x30fc3eb88bd024a 0xf416782cb0012 0x7e63a82cd0156)) (q (w 0x30fc1d181450239 0x9a02cc0ab0012 0x9e1c281850712 0x44c03a81430121) (w 0x30fc0a280c1182a 0xb3c16583a50012 0xf463a82cd0156 0x7c1d1406b803e))) (q (q (w 0x36203dc2cf059a 0x268c58189250346 0x4bc0a7830f0dce 0x305408980750122) (w 0x49403d81450182 0xf41658009187e 0x7c63a82cd0156 0xb3c035892104be)) (q (w 0x144013406b9b7e 0x5ec3528091025e 0x44c03a81a30572 0xba45158c1501d2) (w 0x9e0048c3f05be 0x19405a83851829 0x1c402e814502d6 0x52a02ec009187e))))))) (q (q (q (q (q (q (w 0x1de404880730082 0x302032c0090226 0x1ac02e8065074a 0x7c02c8893004e) (w 0x31d4004803d187e 0xb3405582cf0596 0xb2c0ce83768013 0x7e16680ab0012)) (q (w 0xb2c00f80e1132d 0x2600482cd0156 0x70a00fc0f701d1 0x62c0df40278872) (w 0x16607380aa807b 0x1762e6846d0e19 0xd200bc0170085 0x1bc029404380fe))) (q (q (w 0x19667b800e80a7 0x192a035c5cf0ce9 0x135c0ac4015802a 0x1b626a806c80df) (w 0x19a03dc3110c9d 0x64401240678bb6 0x1fe2e680f2804b 0x21a041c47507e1)) (q (w 0x139411640858112 0x22620180b6810f 0x3a2045c193012d 0xbe4074408f8c92) (w 0x25e29b80e8812b 0x3a204cc57d01d1 0xbec07440a985fa 0x2be31f80e8815b)))) (q (q (q (w 0x196a058c63d01d1 0x188420540b58c42 0x2fe31083ec816f 0x2aa060c1130155) (w 0x1d405540c58876 0x36621e80aa80eb 0x2aa070c16b0155 0x1cc05540cf819e)) (q (w 0x1c603880aa80e7 0x2aa073c1650155 0x4ac05540e982de 0x158c22080b08157) (w 0x32c07583e28163 0x3de04a80ae81e7 0x27ba088c0ff0019 0x3940cf82b90292))) (q (q (w 0x456067800c8227 0x179a08ec4d31015 0x1204148412393da 0x8c082412588f2) (w 0x4ae06c861e824f 0x2ac03b80a30211 0xc3c0a782d1020a 0x187c6e280be80ef)) (q (w 0x187c50080be8147 0x28c30e40ab8c3a 0x2aa084c0d90147 0x108405140ab81b2) (w 0x1e1c39d846305a2 0x21b41fb844718ca 0x1784055815b0012 0x66c08d40ab801e))))) (q (q (q (q (w 0x2c6118624825b 0x4be16f82e910c2 0x121c244801b06f5 0xf2422086310b8a) (w 0x4bc4f4814f013a 0x842cf88250752 0xd1412d86630a66 0x1e443be879500fa)) (q (w 0x17943c286af0efe 0x46c00785cd09a6 0x55c02381a110e2 0x6e0558009025a) (w 0xb7c174816310c1 0x46a04ec00f0bc2 0x17841688031017e 0x5441e94031801e))) (q (q (w 0x115c4f4856d075a 0x1734017825b023a 0x2c4c04e40ab801e 0xeb41db80ab1656) (w 0x173409e801308ae 0x4742b687af10ca 0x96c5808021001e 0x2ae09380f28043)) (q (w 0x8411380cb0242 0x2fc291810d10da 0x21c42f080f10c3e 0x1df43ca81b110ce) (w 0x10c2f287850d5e 0x3c02385cd0012 0xc3a010c03101b2 0x2e242ef847519aa)))) (q (q (q (w 0xddc1d58515035a 0x108435584630246 0x257c2f080a3004e 0x1cec3c486ed0efa) (w 0x10042e685e50f0e 0x1094168800f02ae 0x1cec3d7886502b6 0x10042e685e50f0e)) (q (w 0x218c095800f02ae 0x1e54433886d1782 0x3c2e685e50efa 0x21c40108a0102ae) (w 0x6e00d80090086 0x6c010c00910f1 0xc610181048037 0x1ba021c0410571))) (q (q (w 0x278c19680dd0ed2 0x28e004886c80df 0x79404388a10b95 0x12406980d701b6) (w 0x1cec09a8152810f 0x2fe3be87950f0e 0x149429c811f01f9 0x35e227844d1656)) (q (w 0xaea06ec0710121 0x2b402140c18182 0x2a605480c08087 0x31a056c0950541) (w 0x412000c0010006 0x282001c0c500ea 0x158c25c80af0096 0x1c04b404b8b32)))))) (q (q (q (q (q (w 0x2443840078ac6 0x1ce039800c80eb 0x2aa04bc1050376 0x28607582270196) (w 0x5a2055c0430121 0x39c05540af812a 0x26c1bb40c181c2 0x31e00480348137)) (q (w 0x412050c1210141 0x376054804301ba 0x114a078c0ff13bd 0x33c078401f803e) (w 0x1c40748105019f 0x218c02180a90122 0x3ce00480eb0592 0x9207ec0091049))) (q (q (w 0x2a4055402580fa 0xb4c16a80f28157 0x7e00f800910f2 0x3ce03a84d3008d) (w 0x2ac3de80510019 0x32c16980ff0152 0x294c16a82d30182 0x31c2f082b11b2e)) (q (w 0x2bc0018bbc80a3 0xb546cb80cb0182 0x14452980090332 0x65400240038042) (w 0x33d407c80d3010e 0xa426d80090092 0x62002c40502c2 0x12242138477095e)))) (q (q (q (w 0x1e2433d8465091a 0x1dfc4b484b90f22 0x12a028c4050bda 0x97c4ab83d905be) (w 0x25a43be85e10b1a 0xa43c286af0efe 0x5842f687890cf6 0x2e404d404b880a)) (q (w 0x1440b981830176 0x301c0258005008e 0x1e24361867b02c2 0x1e1c384877f0f22) (w 0x2443284db0bda 0x3e2002c40505a6 0x12e26d8049010e 0x181c27884430055))) (q (q (w 0x16dc0c1804b10ce 0x1c0b983a90176 0x184c023846908c6 0x148c297852b0a72) (w 0x2ac0498071000a 0xb4c4308d970152 0x1b0c3be895f12b6 0xa43c3873b0e12)) (q (w 0x136c2f687890cf6 0x24432840502c2 0x2b404a8c22800b 0xad40028d9701da) (w 0x1d406385e101da 0x8416a8003003e 0x30406e400381fa 0x39458d8a68800b))))) (q (q (q (q (w 0x23c40138bbd015e 0x7c0ad82cd04be 0x23c094400780ea 0x4340638007008e) (w 0x10dc03740078006 0x63c299866106b6 0x23c30e402b89b6 0x36401580470097)) (q (w 0x1d40038003018e 0xe07e800705a2 0x1e3c584210009 0x34055832900a5) (w 0x1a015c0ff0196 0xb240368863061a 0xb543c280cb0d5e 0x218a003c4d3153a))) (q (q (w 0xb5443382c90056 0x294c00480070057 0x7c0018075018e 0x1b604c8188800f) (w 0x310c055805301e1 0x1e444d483170012 0x14431406f92d2 0x108400480058196)) (q (w 0x1dfc16480cb00de 0x1be52982d5153a 0x14062806d1779 0x11c00482c910c6) (w 0x294c16a806f0a46 0x1f94004802a80db 0xae063806d0012 0x218c06281ad1779)))) (q (q (q (w 0x11c00482c9000a 0x31c52982d50982 0x7c03a80070056 0x165a002c0210006) (w 0x1e1d9827b0162 0x14427c80611305 0x1014297800710ce 0x7e2015c86509a6)) (q (w 0xac68781dd0306 0xc00f80750566 0xae2f0858d01da 0x1440e884f90299) (w 0x2bc003854d10ce 0x10c0db802b01ee 0x218c07f80a90156 0x1e4439d86af0592))) (q (q (w 0x21943bf87870f0a 0x101426983d9020e 0x14bc06385e105aa 0x58400480030b1a) (w 0x1e00f8075000a 0xae279817f01e1 0xac0ee818101e1 0x218c07f80ab0086)) (q (w 0x5c14482c90566 0x5e00480ed008e 0x2ef4078832f00a5 0x3fc0558115015e) (w 0x5c4308d970012 0x24001800705aa 0x242002c021000a 0x12003c0e101ce))))))))) (q (q (q (q (q (q (q (w 0x44c1bb4017821a 0x9c00482c710c6 0x664002c017000a 0x860048860802f) (w 0x9e00282cb0069 0x5c015c0d90095 0x1dc16f820e806b 0xf8c0c683230582)) (q (w 0x218c4338411082a 0x1bb435782c5092a 0x278c00587890f0a 0xd402382cb04b6) (w 0x1d406c80cb086e 0x7c00b80050006 0x19ec0404035804e 0x13dc02740438f12))) (q (q (w 0x40400a8011014a 0x47411b80430266 0x1bb433d86af061e 0x1e141d983b9075e) (w 0x58408384570f12 0x96c3f287af0026 0x11c07985330596 0x1400181df0056)) (q (w 0x7c01a8075002e 0xb440024003804e 0x18dc61940038006 0xa002c57f0a0e) (w 0x5616980118036 0x45a00bc33f0c01 0x7e00180750b9a 0x3ec06a80010ba9)))) (q (q (q (w 0x29d40228a730d36 0x113406b854f02ba 0x1e3c29c801f0c56 0x19c2b787cd017a) (w 0x21944338d23066e 0x1bb43ca81b10c06 0x25a43c887890cf6 0xb43c387090efe)) (q (w 0x5b42f1877d12be 0x130400185cd08ea 0x28c004800180ea 0x5c00fc003027a) (w 0x3c008804702ae 0xba40f840178006 0x2a443be80a30042 0xc09e800f02da))) (q (q (w 0x28a013c4f3067e 0x7c01340018002 0x3c0238157002e 0x3d200bc0030022) (w 0x18b40bc844d00ae 0x16dc2b18499094e 0x121c291852b0a72 0x257c3ca87911406)) (q (w 0xd843be877f062e 0x11d4260803b0bc6 0xc2e6860300ea 0x6d400e800c803f) (w 0x744164886302ee 0x4c4368865003e 0x17c00882890012 0xe6c001800f002a))))) (q (q (q (q (w 0x11c00b850b00fa 0x107c1bf807a803b 0x148c30a84870106 0x12642b1856f0b6e) (w 0x8402d806505d2 0x1e5423a85cd0c06 0x1dfc4b487910efa 0xc03a84c10e1e)) (q (w 0x1343be401f8012 0x8402d82e9020e 0x9e09e80090146 0xe6c285801d003e) (w 0x17c09e8017068a 0xc0078015008e 0xb5405040178022 0x7e00b801d8022))) (q (q (w 0x60c3be8c7703f5 0x11d4260806b0bca 0xac059800c8057 0xdac19a83170652) (w 0x7c28580630066 0x3c2e68017044e 0x54001807500be 0x21b2006c0fd008e)) (q (w 0x219c03a800300ba 0x7e0398104802f 0x17fc17a81470579 0x1724092402b8082) (w 0xeb418c803f011a 0xbc20f856d085a 0xba403282630932 0x256c16a878f0c06)))) (q (q (q (w 0x1e24376877d0f2a 0x1e4444287870e12 0x134c2e689e30efe 0xc00d852f001e) (w 0x4ec02c402f80ea 0x4540178861003e 0x218c00b8867036a 0x1e3c16a82c90842)) (q (w 0x4f4297816d0012 0xc03a801b001e 0x5e00e800d002a 0x15a427c8383004d) (w 0x1c3c4d180790ac6 0x14bc26985cd00fa 0x163430880b500ea 0x3400885e10006))) (q (q (w 0x76001800f002e 0x9600886110049 0x32c09081b5003d 0x2ccc16a81190842) (w 0x3c26980150206 0x1d429780030c06 0x74008802518e2 0x3607e800d002e)) (q (w 0x22c31685630109 0x230c21685c9083e 0x27d418a8be306de 0x163412b852f05b6) (w 0x180c0c985cd03be 0x1dfc3c8877d0f2a 0x1d426d80030e1e 0x43c3ac4017801a)))))) (q (q (q (q (q (w 0x136c001856906b6 0xb54008401d80ea 0xb7c0648020804b 0xc3c15a801300ca) (w 0x53c09080e90882 0x167c1d483c3078a 0x1bb4357825f003a 0x1df43c4878512be)) (q (w 0x136c0ef8b39002e 0x1d42978603001a 0x44308858d016a 0x9407585e10006) (w 0x7c01580588027 0x3ac164815f10c6 0x7401381d50043 0x1e1400b895f0d5e))) (q (q (w 0x178c289833f0efa 0x4c1f9822700fa 0x542c6852f004a 0x136c2e685e103be) (w 0xc008800d00ea 0x3fc0af818c8027 0x54067401781d6 0x3bc0208186803b)) (q (w 0xf8c018802300b2 0x3ac6388017003a 0x5402380110012 0x82009c013004a) (w 0xc3405340178b8e 0x1540f780f90506 0xba406d8ad317ee 0x219c024801710c2)))) (q (q (q (w 0xad4432886d0002 0x2400983f300fa 0x18442f08015027a 0x256c0ef80250c06) (w 0x1b0c33d86ed0efa 0x1d426d85e50f12 0x3400880030b9a 0x184404b8d968003)) (q (w 0x406581210022 0x3c00a802501d6 0xc52780018006 0x158c06f886c801b) (w 0xc00080150356 0x416780368027 0x209200bc0030022 0x148c2f080b70026))) (q (q (w 0x1d4008852f008e 0x209200ec0010006 0x351400040218206 0xa011c0030c06) (w 0xc24436800104f2 0x1e5439d86130046 0x136c2f2877d0f0e 0x1d400185cd003a)) (q (w 0x704433401d8022 0x48c1d48b9d104a 0xb4691861308c6 0x1e1c4af87950e76) (w 0x10140b085e70efa 0x2dc2e68015027a 0xc30185e10002 0x130423a852b0a46))))) (q (q (q (q (w 0x1d42978047003a 0x5c14480210022 0x27c315810a8043 0x1bb41de80bf15aa) (w 0x1df44af802d0f12 0x1d426085cd08ea 0x1cec000800307a2 0x387c2df40258f0e)) (q (w 0x180c0128d39019a 0x1cec29c852b0a5e 0x184c3ca81710f0e 0x11d43be895f005a) (w 0x173403a84c10bca 0x8451d80010006 0x240088001003a 0x2dc04d8012803b))) (q (q (w 0xc00080110bc2 0x4e0798015035a 0x50407c81b70dad 0x13e4011809d01a2) (w 0x5402888670306 0x1df43ca8161080a 0x46c587890cf6 0x86001813d00ea)) (q (w 0x1b142ec833505b9 0x9600080150b1a 0x940238a7d0f05 0x1264118844b0ac6) (w 0x108c2e680690b7e 0x1e54008878f084e 0x1e1c38486ed0efa 0x19ec01487850d5e)))) (q (q (q (w 0x5842028d8b0f12 0x960008003027a 0x13cc23b813103f5 0x6dc023857f0072) (w 0x50458283e501f2 0xbac04e830701a2 0x7c010802505da 0x218c00981b5022a)) (q (w 0xb2400a882503a2 0x1e3c21384230842 0xa43c286af0f22 0x58420287890cf6) (w 0x5c09e8d8b0efe 0x1d400880030002 0x4dc0024013803a 0xbb4175809d001a))) (q (q (w 0x108c0288023032a 0x1df43ca878f084e 0x19ec01487870e76 0x136c0b084050f12) (w 0x46c5877f0f22 0x16001813d00ea 0x16fc127844b0111 0x274525806917ee)) (q (w 0x1402480f901a2 0x1e540b084050c06 0x1e2433d86ed0efa 0xc09e80011b16) (w 0x7400882890026 0x4ec0034005802e 0x218c21080cb012e 0x136c003cb330592))))))) (q (q (q (q (w 0x2c412801d00ea 0x440028015002e 0x1bbc19c40058006 0x15bc378810b01be) (w 0x257c202807b0032 0x362c3c4867b0efa 0x2e03a80030002 0x180c0008a4b0145)) (q (w 0x28a006c0030022 0x4e0018001088e 0x119c2b783b50bbd 0x1cec006801300fe) (w 0x17344af802d0f0e 0x2c301877d0f2a 0x1e440418475090e 0x1d42608d8b0efe))) (q (q (w 0x10143c78423084e 0x4f40008161003a 0x1c00280110006 0x1d400a80050982) (w 0x7400880170006 0x17840848011059e 0x600080150006 0x3c000800910c9)) (q (w 0xb5400d40018006 0x5f4000c0030002 0xf416a81108007 0xb4c00082c910c6) (w 0x126c000400590f2 0x2e2ab8000800f 0x12000c5450001 0x41bb40058012)))) (q (w 0xc00340018016 0x38c0d380c307b6 0x50002 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h32 h58 h64 h73 h90 h96 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2318008 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1022,Z2240,(R Z3104 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4038,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1250 57),Z2547,Z3352⟩,⟨⟨Z579,Z4147,Z579,Z579⟩,Z1598,Z2687,Z3651⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1911 37),Z2841,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1123 u94 94),Z2329,Z3211⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,(R (R Z1390 u89 89) u123 123),Z2604,Z3427⟩,⟨⟨Z679,Z4163,Z679,Z679⟩,(R Z1737 u42 42),(R (R Z2748 u113 113) u125 125),Z3719⟩,⟨Z897,(R u101 (R u71 Z1988 71) 101),Z2886,Z3886⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,(R u71 Z1169 71),Z2382,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z452,Z4103,Z452,Z452⟩,(R (R Z1499 u89 89) u125 125),Z2649,Z3514⟩,⟨(R u71 Z736 71),(R Z1814 u97 97),Z2781,Z3775⟩,⟨Z935,Z2050,(R u57 Z2920 57),Z3918⟩⟩,⟨⟨⟨Z186,(R Z4017 u90 90),Z186,Z186⟩,Z1201,(R Z2456 u64 64),(R Z3315 u96 96)⟩,⟨⟨Z514,Z4123,Z514,Z514⟩,(R u32 Z1554 32),Z2665,Z3613⟩,⟨(R u32 Z777 32),Z1865,Z2802,Z3824⟩,⟨Z971,(R u106 Z2156 106),Z3052,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1053,(R u106 Z2260 106),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z327 71),Z4043,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,(R Z2563 u58 58),Z3384⟩,⟨⟨Z594,Z4151,Z594,Z594⟩,(R u32 (R u30 Z1609 30) 32),Z2691,Z3656⟩,⟨Z873,(R u101 Z1936 101),Z2856,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1127 u94 94),Z2344,Z3229⟩,⟨⟨(R u71 Z365 71),Z4062,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1429,Z2618,Z3436⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,(R u106 Z1753 106),Z2757,Z3742⟩,⟨Z909,Z2011,Z2896,Z3899⟩⟩,⟨⟨⟨Z161,Z4003,Z161,Z161⟩,(R u71 Z1175 71),Z2389,Z3292⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,(R u32 (R u30 Z1504 30) 32),Z2653,Z3546⟩,⟨(R u71 Z745 71),Z1822,Z2788,Z3783⟩,⟨Z944,Z2054,(R u57 Z2927 57),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z191,(R Z4023 u90 90),Z191,Z191⟩,Z1212,(R Z2461 u64 64),Z3319⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4127,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R u32 Z1560 32),Z2675,Z3617⟩,⟨Z791,Z1869,Z2811,Z3828⟩,⟨(R Z996 u28 28),Z2189,(R (R Z3076 u28 28) u58 58),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3970,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u106 Z2264 106),Z3158⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4047,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1364 u28 28),Z2580,Z3390⟩,⟨⟨Z598,Z4155,Z598,Z598⟩,(R u37 (R u1 Z1666 1) 37),Z2696,Z3663⟩,⟨Z878,(R u101 Z1940 101),Z2866,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),(R u106 Z2366 106),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4081,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1442 u90 90) u96 96),(R (R Z2641 u113 113) u123 123),Z3488⟩,⟨(R u7 Z710 7),(R u106 Z1758 106),Z2765,Z3756⟩,⟨(R Z916 u90 90),Z2026,Z2903,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z178,(R Z4009 u107 107),Z178,Z178⟩,Z1189,Z2408,Z3298⟩,⟨⟨Z493,Z4112,Z493,Z493⟩,(R u32 (R u30 Z1514 30) 32),Z2657,Z3570⟩,⟨(R u32 Z764 32),Z1836,Z2793,Z3789⟩,⟨Z952,Z2058,(R u57 Z3002 57),Z3932⟩⟩,⟨⟨⟨Z287,(R Z4028 u90 90),Z287,Z287⟩,Z1224,Z2486,Z3324⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1571,Z2679,Z3632⟩,⟨Z802,(R u101 Z1889 101),Z2821,Z3832⟩,⟨Z1006,Z2195,Z3096,(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,Z2268,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4053,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1373,(R (R Z2591 u113 113) u122 122),Z3415⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,Z1724,Z2722,Z3689⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64),Z3882⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,(R u71 Z1158 71),(R u106 Z2372 106),Z3247⟩,⟨⟨(R u1 Z401 1),Z4091,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2645 u123 123),Z3508⟩,⟨(R u7 Z720 7),Z1787,Z2770,Z3761⟩,⟨Z922,Z2031,Z2909,Z3908⟩⟩,⟨⟨⟨Z182,Z4013,Z182,Z182⟩,Z1195,Z2435,Z3307⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,(R u30 Z1518 30),Z2661,Z3577⟩,⟨Z773,Z1844,Z2797,Z3810⟩,⟨Z964,(R u106 (R u105 Z2147 105) 106),(R u57 Z3012 57),Z3936⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4032 u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1242 57),(R u57 Z2497 57),Z3335⟩,⟨⟨(R Z571 u28 28),(R Z4143 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1592,Z2683,Z3642⟩,⟨(R u1 Z814 1),Z1905,Z2832,Z3841⟩,⟨Z1018,Z2230,(R (R Z3100 u122 122) u123 123),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1044 u5 5),Z2241,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),Z2548,Z3353⟩,⟨⟨Z583,Z4148,Z583,Z583⟩,(R Z1603 u96 96),Z2688,Z3652⟩,⟨Z864,(R u37 Z1913 37),Z2843,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1124 u94 94),Z2332,Z3225⟩,⟨⟨(R u71 Z361 71),Z4059,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1391 u89 89) u123 123),Z2613,Z3432⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,(R u106 Z1749 106),Z2753,Z3721⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z2887,Z3896⟩⟩,⟨⟨⟨Z158,(R Z3999 u90 90),Z158,Z158⟩,(R u71 Z1171 71),Z2383,(R Z3262 u123 123)⟩,⟨⟨Z454,Z4104,Z454,Z454⟩,(R u32 (R u30 Z1501 30) 32),Z2650,Z3515⟩,⟨(R u71 Z739 71),(R (R Z1817 u97 97) u107 107),Z2783,Z3776⟩,⟨Z938,Z2051,(R u57 Z2922 57),Z3919⟩⟩,⟨⟨⟨Z187,(R Z4018 u90 90),Z187,Z187⟩,(R u32 Z1202 32),(R Z2458 u64 64),(R Z3316 u96 96)⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,(R u32 Z1557 32),Z2666,Z3614⟩,⟨(R u32 Z778 32),Z1866,Z2806,Z3825⟩,⟨(R Z992 u28 28),(R (R u106 Z2169 106) u122 122),(R (R Z3073 u58 58) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u106 Z2261 106),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1358,(R Z2565 u58 58),Z3385⟩,⟨⟨Z595,Z4152,Z595,Z595⟩,(R u32 Z1614 32),Z2692,Z3658⟩,⟨Z875,(R u101 Z1937 101),Z2857,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1128 u94 94),Z2345,Z3231⟩,⟨⟨(R u71 Z366 71),Z4063,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1430,Z2619,Z3437⟩,⟨(R Z701 u94 94),Z1754,Z2758,Z3743⟩,⟨(R Z911 u90 90),Z2022,Z2899,Z3901⟩⟩,⟨⟨⟨Z162,Z4005,Z162,Z162⟩,Z1182,Z2392,Z3293⟩,⟨⟨(R u106 Z479 106),Z4109,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u32 (R u30 Z1511 30) 32),Z2654,Z3551⟩,⟨(R u71 Z748 71),Z1825,Z2790,Z3784⟩,⟨Z945,Z2055,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3925⟩⟩,⟨⟨⟨Z258,(R Z4024 u90 90),Z258,Z258⟩,Z1215,Z2482,Z3321⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4128,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u32 Z1562 32),Z2676,Z3618⟩,⟨Z795,Z1870,Z2813,Z3829⟩,⟨Z998,(R Z2191 u41 41),(R (R Z3077 u28 28) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3972 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1073 u69 69),(R u106 Z2265 106),(R u30 Z3178 30)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R Z1365 u28 28),(R (R Z2588 u113 113) u122 122),Z3395⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R u37 (R u1 Z1672 1) 37),Z2699,Z3665⟩,⟨Z879,(R u101 Z1941 101),Z2869,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),(R u106 Z2367 106),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1443 u90 90) u96 96),(R (R Z2642 u113 113) u123 123),Z3501⟩,⟨(R u7 Z713 7),(R Z1761 u97 97),Z2766,Z3758⟩,⟨Z917,Z2028,Z2906,Z3905⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,(R u32 Z1191 32),Z2418,Z3301⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,(R u32 (R u30 Z1515 30) 32),Z2658,Z3572⟩,⟨Z765,Z1839,Z2794,Z3791⟩,⟨Z956,Z2061,(R u57 Z3003 57),Z3933⟩⟩,⟨⟨⟨Z290,(R Z4029 u90 90),Z290,Z290⟩,Z1227,Z2487,Z3328⟩,⟨⟨Z551,(R Z4140 u107 107),Z551,Z551⟩,Z1572,Z2680,Z3633⟩,⟨(R Z808 u96 96),(R u101 Z1892 101),Z2824,Z3833⟩,⟨Z1007,Z2223,Z3097,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1109,Z2269,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4054,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1384,(R (R Z2592 u113 113) u122 122),Z3417⟩,⟨⟨(R u30 Z664 30),Z4160,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1725,(R u101 Z2729 101),Z3691⟩,⟨Z889,(R u37 (R u7 Z1971 7) 37),(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨Z153,Z3995,Z153,Z153⟩,(R u71 Z1163 71),(R u106 Z2373 106),Z3257⟩,⟨⟨Z440,Z4097,Z440,Z440⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2646 u113 113) u123 123),Z3509⟩,⟨(R u7 Z722 7),Z1788,Z2771,Z3762⟩,⟨Z924,Z2033,Z2910,Z3915⟩⟩,⟨⟨⟨Z183,Z4014,Z183,Z183⟩,(R u32 Z1197 32),Z2437,(R Z3312 u96 96)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R u30 Z1519 30),Z2662,Z3578⟩,⟨(R u32 Z774 32),Z1850,Z2798,Z3820⟩,⟨Z966,(R u106 (R u105 Z2148 105) 106),(R u57 Z3013 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4033 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1244 57),(R u57 Z2499 57),Z3339⟩,⟨⟨(R Z572 u28 28),(R Z4144 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1594,Z2684,Z3644⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),Z2833,Z3854⟩,⟨Z1019,Z2231,(R (R Z3101 u122 122) u123 123),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3962 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1050,Z2242,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1305 30),Z2560,Z3359⟩,⟨⟨Z591,Z4149,Z591,Z591⟩,(R Z1604 u96 96),Z2689,Z3653⟩,⟨Z865,(R u101 Z1933 101),Z2850,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3981 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,Z2333,Z3226⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1393 u89 89) u123 123),Z2615,Z3433⟩,⟨⟨Z685,Z4165,Z685,Z685⟩,Z1750,Z2754,Z3722⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),Z2891,Z3897⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u71 Z1172 71),Z2385,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z462 u42 42),(R Z4106 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u32 (R u30 Z1502 30) 32),Z2651,Z3519⟩,⟨(R u71 Z740 71),Z1818,Z2784,Z3778⟩,⟨Z940,Z2052,(R u57 Z2923 57),Z3920⟩⟩,⟨⟨⟨Z188,(R Z4020 u90 90),Z188,Z188⟩,Z1205,(R Z2459 u64 64),Z3317⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R u32 Z1558 32),Z2667,Z3615⟩,⟨Z785,Z1867,Z2807,Z3826⟩,⟨(R Z994 u28 28),Z2187,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3968,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1058,(R u106 Z2262 106),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1362 u28 28),(R Z2567 u58 58),Z3386⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R u32 (R u30 Z1620 30) 32),Z2693,Z3660⟩,⟨Z876,(R u101 Z1938 101),Z2859,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R Z2351 u42 42),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4064,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1440,Z2620,Z3439⟩,⟨(R Z703 u94 94),(R u106 Z1755 106),Z2760,Z3746⟩,⟨(R Z912 u90 90),Z2023,Z2900,Z3902⟩⟩,⟨⟨⟨Z163,Z4006,Z163,Z163⟩,Z1183,Z2394,Z3295⟩,⟨⟨(R u106 Z481 106),Z4110,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u32 (R u30 Z1512 30) 32),Z2655,Z3564⟩,⟨(R u71 Z751 71),Z1831,Z2791,Z3786⟩,⟨Z947,Z2056,(R u57 Z3000 57),Z3926⟩⟩,⟨⟨⟨Z284,(R (R Z4026 u90 90) u107 107),Z284,Z284⟩,Z1220,Z2483,Z3322⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,(R u32 Z1563 32),Z2677,Z3619⟩,⟨Z797,(R u37 Z1873 37),Z2815,Z3830⟩,⟨Z999,(R Z2193 u41 41),(R (R (R Z3078 u28 28) u58 58) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2266,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1366 u28 28),(R (R Z2589 u113 113) u122 122),Z3412⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4157,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u37 (R u1 Z1678 1) 37),Z2700,Z3666⟩,⟨Z880,Z1957,Z2878,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),(R u106 Z2368 106),(R Z3236 u64 64)⟩,⟨⟨Z386,(R Z4087 u107 107),Z386,Z386⟩,(R (R Z1446 u90 90) u96 96),(R Z2643 u113 113),Z3505⟩,⟨(R u7 Z714 7),Z1765,Z2767,Z3759⟩,⟨Z919,Z2029,Z2907,Z3906⟩⟩,⟨⟨⟨Z180,Z4011,Z180,Z180⟩,(R u32 Z1193 32),(R (R Z2430 u107 107) u109 109),Z3302⟩,⟨⟨Z497,(R Z4116 u107 107),Z497,Z497⟩,(R u32 (R u30 Z1516 30) 32),Z2659,Z3574⟩,⟨(R u32 Z768 32),Z1842,Z2795,Z3792⟩,⟨Z958,(R u106 (R u105 Z2144 105) 106),(R u57 Z3010 57),Z3934⟩⟩,⟨⟨⟨Z293,(R Z4030 u90 90),Z293,Z293⟩,(R Z1233 u96 96),(R u57 Z2490 57),Z3331⟩,⟨⟨Z557,(R Z4141 u107 107),Z557,Z557⟩,Z1590,Z2681,Z3635⟩,⟨(R Z809 u96 96),(R u101 Z1896 101),Z2829,Z3835⟩,⟨Z1012,Z2228,Z3098,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3977,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1115,(R Z2274 u107 107),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4055,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1388 u89 89),(R Z2593 u122 122),Z3424⟩,⟨⟨(R u30 Z668 30),Z4161,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1728,(R u101 Z2736 101),Z3696⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R Z2884 u64 64),Z3884⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,(R u71 Z1165 71),(R u106 Z2374 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z441,Z4099,Z441,Z441⟩,(R (R Z1497 u94 94) u125 125),Z2647,Z3510⟩,⟨Z728,Z1791,Z2778,Z3763⟩,⟨Z926,Z2034,Z2911,Z3916⟩⟩,⟨⟨⟨Z184,Z4015,Z184,Z184⟩,(R u32 Z1199 32),Z2444,(R Z3313 u96 96)⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,(R u30 Z1525 30),Z2663,Z3579⟩,⟨(R u32 Z775 32),Z1856,Z2799,Z3821⟩,⟨Z969,(R u106 (R u105 Z2152 105) 106),(R u57 Z3014 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4034,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1245 57),(R u57 Z2503 57),Z3341⟩,⟨⟨Z574,(R Z4145 u107 107),Z574,Z574⟩,Z1595,Z2685,Z3645⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),Z2834,Z3858⟩,⟨Z1020,Z2232,(R (R Z3102 u122 122) u123 123),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1051,Z2243,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z322 71),(R Z4042 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3382⟩,⟨⟨Z593,Z4150,Z593,Z593⟩,(R u32 (R u30 Z1608 30) 32),Z2690,Z3654⟩,⟨Z868,(R u101 Z1934 101),Z2855,Z3863⟩⟩,⟨⟨⟨Z87,Z3982,Z87,Z87⟩,(R Z1126 u94 94),Z2343,Z3227⟩,⟨⟨(R u71 Z363 71),Z4061,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1428,Z2616,Z3434⟩,⟨⟨(R Z699 u94 94),Z4166,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u106 Z1752 106),Z2755,Z3724⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),Z2892,Z3898⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,(R u71 Z1174 71),Z2388,Z3291⟩,⟨⟨(R Z465 u42 42),Z4107,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u32 (R u30 Z1503 30) 32),Z2652,Z3545⟩,⟨(R u71 Z742 71),Z1819,Z2786,Z3780⟩,⟨Z943,Z2053,(R u57 Z2925 57),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z189,(R Z4022 u90 90),Z189,Z189⟩,Z1209,(R Z2460 u64 64),Z3318⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,(R u32 Z1559 32),Z2674,Z3616⟩,⟨Z788,Z1868,Z2808,Z3827⟩,⟨(R Z995 u28 28),Z2188,(R (R (R Z3075 u28 28) u58 58) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3969,Z35,Z35⟩,Z1067,(R u106 Z2263 106),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1363 u28 28),Z2579,Z3388⟩,⟨⟨Z597,Z4154,Z597,Z597⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2694,Z3661⟩,⟨Z877,(R u101 Z1939 101),Z2863,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),(R Z2354 u42 42),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1441 u90 90) u96 96),Z2627,Z3467⟩,⟨(R Z704 u94 94),(R u106 Z1756 106),Z2764,Z3754⟩,⟨(R Z914 u90 90),Z2025,Z2902,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,(R u32 Z1187 32),Z2401,Z3296⟩,⟨⟨(R u106 Z484 106),Z4111,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u32 (R u30 Z1513 30) 32),Z2656,Z3568⟩,⟨Z758,Z1833,Z2792,Z3787⟩,⟨Z948,Z2057,(R u57 Z3001 57),Z3930⟩⟩,⟨⟨⟨Z285,(R Z4027 u90 90),Z285,Z285⟩,Z1221,Z2485,Z3323⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1566,Z2678,Z3620⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),Z2817,Z3831⟩,⟨Z1001,(R Z2194 u41 41),Z3095,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1103,Z2267,Z3198⟩,⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1372,(R Z2590 u113 113),Z3413⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4158,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1712,(R u37 Z2714 37),Z3670⟩,⟨Z882,Z1958,(R Z2880 u64 64),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),Z2371,Z3246⟩,⟨⟨(R u1 Z389 1),Z4089,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1487,(R (R Z2644 u113 113) u123 123),Z3506⟩,⟨(R u7 Z716 7),Z1773,Z2768,Z3760⟩,⟨Z921,Z2030,Z2908,Z3907⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,Z1194,(R (R Z2434 u107 107) u109 109),Z3304⟩,⟨⟨Z499,(R Z4117 u107 107),Z499,Z499⟩,(R u30 Z1517 30),Z2660,Z3575⟩,⟨(R u32 Z770 32),Z1843,Z2796,Z3801⟩,⟨Z961,(R u106 (R u105 Z2145 105) 106),(R u57 Z3011 57),Z3935⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4031 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),(R u57 Z2493 57),Z3333⟩,⟨⟨(R Z569 u28 28),(R Z4142 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1591,Z2682,Z3639⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2830,Z3837⟩,⟨Z1017,Z2229,(R (R Z3099 u122 122) u123 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3978,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,(R u37 Z2278 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4057 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1389 u89 89) u123 123),Z2594,Z3425⟩,⟨⟨(R u30 Z671 30),Z4162,(R u30 Z671 30),(R u30 Z671 30)⟩,(R Z1734 u42 42),(R u101 Z2742 101),Z3716⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),(R Z2885 u64 64),Z3885⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,(R u71 Z1167 71),Z2375,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z443,Z4101,Z443,Z443⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2648,Z3512⟩,⟨(R u71 Z733 71),(R (R Z1813 u97 97) u107 107),Z2780,Z3764⟩,⟨Z932,Z2048,(R u57 Z2919 57),Z3917⟩⟩,⟨⟨⟨Z185,Z4016,Z185,Z185⟩,(R u32 Z1200 32),Z2453,(R Z3314 u96 96)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1553,Z2664,Z3599⟩,⟨Z776,Z1863,Z2800,Z3823⟩,⟨Z970,(R u106 Z2154 106),(R u57 Z3015 57),Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4036,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1248 57),Z2541,Z3351⟩,⟨⟨Z575,(R Z4146 u107 107),Z575,Z575⟩,Z1597,Z2686,Z3647⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2837,Z3859⟩,⟨Z1021,Z2233,(R Z3103 u123 123),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
