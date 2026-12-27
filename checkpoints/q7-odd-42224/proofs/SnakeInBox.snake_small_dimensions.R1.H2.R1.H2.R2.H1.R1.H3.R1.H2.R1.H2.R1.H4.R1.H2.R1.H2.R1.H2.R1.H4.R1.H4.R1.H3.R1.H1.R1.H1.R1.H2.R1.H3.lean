import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1729450434148171840) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 94569274638376) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 53332555767837)) (node (node (lf 42333143932933) (lf 3457321) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128487) (lf 16644489270) (lf 57727649128487) (lf 57727649128487)) (lf 97926681115943859833552900) (lf 107598678076771388835266596)) (node (node (lf 29139004465157) (lf 3408215) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 15301640271) (lf 16040452263) (lf 16040452263)) (lf 7315496973) (lf 62129722712109)) (node (node (lf 120409073885339) (lf 12885426183) (lf 120409073885339) (lf 120409073885339)) (lf 16711606453) (lf 103367511432038939215151174) (lf 8389566549))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 16644374568) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211743) (lf 139103053717709)) (node (node (lf 1187975) (lf 3506485) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 12885450816) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 108203214782563847118569510)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (lf 909391) (lf 139104127590605)) (node (node (lf 121506572230805) (lf 15301927012) (lf 121506572230805) (lf 121506572230805)) (lf 16711491737) (lf 48934106603545) (lf 16577781943))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 11543642156) (lf 125906229502117) (lf 125906229502117)) (lf 864796144030826654) (lf 1004422578034032798)) (node (node (lf 82209907429036952849055752) (lf 3440961) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 90673421238059478307602444) (lf 14227767363) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 99135754527527676485861384) (lf 57731273269289)) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 15435956326) (lf 12550856883) (lf 12550856883)) (lf 5839167571) (lf 62129856946225)) (node (node (lf 86441664369572614550798358) (lf 10201096216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224218816401005428890) (lf 136903762043033) (lf 16980598971))) (node (node (node (lf 40134925950981) (lf 3195163) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540203047) (lf 12080513076) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 6778806307)) (node (node (lf 12013723795) (lf 3244363) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 13422420040) (lf 3288719403) (lf 3288719403)) (lf 1679555) (lf 1049465172316979368)) (node (node (lf 10268893333) (lf 3539327) (lf 10268893333) (lf 10268893333)) (lf 12148056213) (lf 102762974708232082422267924) (lf 811091)) (node (node (lf 35736342700049) (lf 100066027552796) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311917) (lf 104576584825608357357961242) (lf 139104060407996)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (lf 139101174472877) (lf 68725718491165)) (node (node (lf 9887797121271134814221) (lf 3244331) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 10920940888539839889416) (lf 13087752250) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111478853765) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365801) (lf 917583) (lf 26941189365801) (lf 26941189365801)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 981886983952621714) (lf 13422362631) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282306713) (lf 119311441748167) (lf 7852433461))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 102266124582956) (lf 29140078338053) (lf 29140078338053)) (lf 34638576148527) (lf 9298167940976811344076)) (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 13893107776) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 9076870068535266394310)) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 14362214486) (lf 1466419) (lf 1466419)) (lf 1958095) (lf 1135037413930598604)) (node (node (lf 8117414157133615939732) (lf 1106032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998272785121432) (lf 53332287332425) (lf 16712016089))) (node (node (node (lf 319495) (lf 3358995) (lf 319495) (lf 319495)) (node (lf 8412526040113757855906) (lf 102266661453876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 4362592289) (lf 53332555735073)) (node (node (lf 11879587985) (lf 3342661) (lf 11879587985) (lf 11879587985)) (node (lf 130303739125901) (lf 15033172035) (lf 130303739125901) (lf 130303739125901)) (lf 128106595147913) (lf 62129453998121)) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 16912449648) (lf 12550824083) (lf 12550824083)) (lf 14698586323) (lf 974965)) (node (node (lf 10671579287) (lf 13892780056) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 136903762026697) (lf 68727732019261))) (node (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 105565330604086) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 15772459235)) (node (node (lf 1220629) (lf 3440973) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (lf 1925327) (lf 7449976939)) (node (node (lf 14563877013) (lf 10469212167) (lf 14563877013) (lf 14563877013)) (lf 34638307581975) (lf 119311307530389) (lf 2056439)) (node (node (lf 87046201075363972919820304) (lf 13087506460) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570745373) (lf 14832853147) (lf 8255168575)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 11274936360) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 139103053766869)) (node (node (lf 112711552966797) (lf 3440941) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637749925) (lf 116560715481146) (lf 15637749925) (lf 15637749925)) (lf 125908377182341) (lf 1062977070778040484)) (node (node (lf 117110136283283) (lf 3244383) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 16912449615) (lf 62125695672361) (lf 62125695672361)) (lf 13758931085) (lf 68726792429645)) (node (node (lf 51129505521677) (lf 1695879) (lf 51129505521677) (lf 51129505521677)) (lf 12953493657) (lf 8191327264458147414166) (lf 974903))) (node (node (node (lf 11074084997) (lf 3178765) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 109962706092076) (lf 125905424130211) (lf 125905424130211)) (lf 4228309039) (lf 53332690034775)) (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 125357211287616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 47830433718291) (lf 3441003) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 62127843385361) (lf 1135037413527748780)) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 109963242962996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575601) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 15435874371) (lf 130303739076749) (lf 130303739076749)) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 11363716799950764785700) (lf 14698569875) (lf 958515)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 123709622395033) (lf 139105067180253))) (node (node (node (lf 6198790635083801870468) (lf 3359011) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 12214460470) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 15772442787)) (node (node (lf 29139004465171) (lf 3342673) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 16644636744) (lf 7449600047) (lf 7449600047)) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 32437539397651) (lf 11543085063) (lf 32437539397651) (lf 32437539397651)) (lf 11437512780695877238806) (lf 121510599237829) (lf 2056419)) (node (node (lf 123705863938201) (lf 116558702215196) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 9224371956933029675162) (lf 1024065)))) (node (node (node (node (lf 1597587) (lf 3391749) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 123156577386536) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 139103322218709)) (node (node (lf 253969) (lf 3375413) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 126456320278586) (lf 32438747504683) (lf 32438747504683)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 99516339626117) (lf 3375461) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695639569) (lf 125358553464916) (lf 62125695639569) (lf 62125695639569)) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 85837127663781805736230924) (lf 14362402902) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16711590041) (lf 9076798001593970114710) (lf 16712130791))) (node (node (node (lf 13221601413) (lf 3162383) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 117659287601196) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 105784551419033653416149022)) (node (node (lf 3288473613) (lf 3309885) (lf 3288473613) (lf 3288473613)) (node (lf 59927477755949) (lf 138551351017536) (lf 59927477755949) (lf 59927477755949)) (lf 99135164195684672269221896) (lf 57731273498697)) (node (node (lf 30238650327059) (lf 3375473) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (lf 1008921229322191048) (lf 62129856897071)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 7010609527555859234970) (lf 136904298930391) (lf 8255266875))) (node (node (node (lf 22541129293829) (lf 3424537) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 565315) (lf 1013430876934635680)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 2031683) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 647245) (lf 136904835899593)) (node (node (lf 10330573015638421454868) (lf 3383707) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11363716799950764670996) (lf 51133264076869) (lf 974899)) (node (node (lf 18143888220177) (lf 138548666662936) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977645) (lf 9150593986187843141784) (lf 139105000063196))) (node (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150469) (lf 107598678076773038304280644)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 14362001487) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 16040943787)) (node (node (lf 10404368998033204142098) (lf 12214255623) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282290327) (lf 972894631594852500) (lf 1859763)) (node (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (lf 139100906021045) (lf 51133398294557) (lf 8389533793))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 98967321215016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 68725718556749)) (node (node (lf 42334217805837) (lf 3506473) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 138550679928886) (lf 57727112241161) (lf 57727112241161)) (lf 117111747322053) (lf 107598678076773038304034852)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 15302516836) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114897932) (lf 68726792478821)) (node (node (lf 120409073901723) (lf 12886007872) (lf 120409073901723) (lf 120409073901723)) (lf 12953510057) (lf 103367511432038939215151126) (lf 8389566517))) (node (node (node (lf 1409359877) (lf 3490053) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 138549740404776) (lf 29139809902597) (lf 29139809902597)) (lf 4362592311) (lf 121510330736797)) (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 13087801408) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 128108608643271)) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 123159664394326) (lf 97318390276241) (lf 97318390276241)) (lf 1712335) (lf 139104127590573)) (node (node (lf 121506572230797) (lf 15435874311) (lf 121506572230797) (lf 121506572230797)) (lf 864791196094234776) (lf 53332287348809) (lf 16577650871))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 16644407340) (lf 125905692565637) (lf 125905692565637)) (lf 1581121) (lf 1843297)) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 14228676692) (lf 97318390292621) (lf 97318390292621)) (lf 128106595147973) (lf 62129454227529)) (node (node (lf 84023517546408279781031942) (lf 3391859) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 16644882534) (lf 12282388643) (lf 12282388643)) (lf 6107603027) (lf 7584210993)) (node (node (lf 10805829787) (lf 13087473688) (lf 10805829787) (lf 10805829787)) (lf 9224227823600260169882) (lf 123709622493385) (lf 16846250171))) (node (node (node (lf 22541666230281) (lf 3244315) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 16644472884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630403) (lf 7181492323)) (node (node (lf 12013756563) (lf 3260747) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 13893173320) (lf 3288719399) (lf 3288719399)) (lf 1794253) (lf 1117020816129196200)) (node (node (lf 10805780631) (lf 3277185) (lf 10805780631) (lf 10805780631)) (lf 846776247694688404) (lf 102762974726246480931749908) (lf 811059)) (node (node (lf 53328528744465) (lf 102265050841116) (lf 53328528744465) (lf 53328528744465)) (lf 33538661785629) (lf 14967087323) (lf 974911)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 11274838056) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 105181121531399715726917660)) (node (node (lf 86321394720901) (lf 3260715) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920940892388331929608) (lf 109963645616186) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125907571875973) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 3539291) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 1695856) (lf 62125695688745) (lf 62125695688745)) (lf 14027432077) (lf 62129722662989)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 16711606441) (lf 122610110881943) (lf 2023543))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 105564659515436) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 8265136760400524181660)) (node (node (lf 1433735) (lf 3473719) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 9076870068535266394278)) (node (node (lf 1237015) (lf 3506535) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 16644751446) (lf 3691421747) (lf 3691421747)) (lf 1712209) (lf 1135037413930598572)) (node (node (lf 8117414157133615939724) (lf 2031623) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 53332287332377) (lf 136905708339416))) (node (node (node (lf 581639) (lf 3490067) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362477601) (lf 6510321697)) (node (node (lf 14027071633) (lf 3211591) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577765) (lf 15033983072) (lf 130304007577765) (lf 130304007577765)) (lf 128107132035269) (lf 13282160193960349040712)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 16913465468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14295916691) (lf 1007733)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 119311307448473) (lf 8389501021))) (node (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 12214362166) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 15369789603)) (node (node (lf 15944596496403) (lf 3539277) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (lf 1794243) (lf 7315742763)) (node (node (lf 7969714099905612644488) (lf 10470088732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579116744491030) (lf 121510330785989) (lf 2023651)) (node (node (lf 106113677910173) (lf 109961632350236) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 16846151899) (lf 14093861976347205419070)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 13892911144) (lf 24741763391523) (lf 24741763391523)) (lf 139100905906333) (lf 121510733455517)) (node (node (lf 774704907479523460) (lf 3457325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8560081976655523119240) (lf 117660227125306) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172896167502018) (lf 1044961022799544484)) (node (node (lf 117108525703317) (lf 3277151) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672337) (lf 16913129596) (lf 62125695672337) (lf 62125695672337)) (lf 15906611405) (lf 68726792429613)) (node (node (lf 51131384602653) (lf 14227767303) (lf 51131384602653) (lf 51131384602653)) (lf 16711688373) (lf 9076798002144061571222) (lf 7986798679))) (node (node (node (lf 13221568645) (lf 3195149) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 11543371820) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 6510338135)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 126456722931776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 30238650343447) (lf 3195245) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 15033303136) (lf 3959873587) (lf 3959873587)) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 2214846487) (lf 85772107743256) (lf 2214846487) (lf 2214846487)) (lf 94905178115550791936065562) (lf 119311441764553) (lf 1007723))) (node (node (node (lf 1630343) (lf 3326231) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 12080242740) (lf 1368103) (lf 1368103)) (lf 12953575585) (lf 1013431976714764448)) (node (node (lf 1812127763) (lf 3375433) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 15436636262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (lf 11363716799950764785684) (lf 8043744303020015894674) (lf 1007735)) (node (node (lf 18144022470681) (lf 126454038577176) (lf 18144022470681) (lf 18144022470681)) (lf 33539064438813) (lf 136904298930329) (lf 139105067180221))) (node (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 13893025846) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692805) (lf 1876069)) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 138551887888456) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 15906726115)) (node (node (lf 50031738724379) (lf 11543830572) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544503480342) (lf 119311307415701) (lf 2056403)) (node (node (lf 106113677893777) (lf 117658213859356) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 1810525) (lf 925793)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 123709890928797)) (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 12483166266) (lf 58827026571307) (lf 58827026571307)) (lf 8412670172895966150788) (lf 108203214782563847118798918)) (node (node (lf 117108525670533) (lf 3391845) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 126458065109076) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 663631) (lf 139104127639781)) (node (node (lf 88521223397525) (lf 15033171975) (lf 88521223397525) (lf 88521223397525)) (lf 12953395353) (lf 1777753) (lf 16712130775))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 123710025195735)) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (node (lf 90671650296583557193433100) (lf 13422362691) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 99135754491495030974873608) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 15301738596) (lf 12550840499) (lf 12550840499)) (lf 941365585509941392) (lf 131407344877774)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 9224227824150620029098) (lf 123709622509721) (lf 8255135803))) (node (node (node (lf 40133315338245) (lf 3473689) (lf 40133315338245) (lf 40133315338245)) (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 581699) (lf 1859683)) (node (node (lf 12013707411) (lf 3539273) (lf 12013707411) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 2031811) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 876635) (lf 136904835899561)) (node (node (lf 10330573011789929414664) (lf 3441023) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99517816152213) (lf 102762974726248130400632900) (lf 1007715)) (node (node (lf 35736342732825) (lf 92369446043676) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 1794139) (lf 139105000063164))) (node (node (node (lf 24740957921293) (lf 3375401) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021381) (lf 107598678076773038304280612)) (node (node (lf 29138736029701) (lf 3490133) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 14362992726) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 9224444023324234498218)) (node (node (lf 10404369013426501148690) (lf 12214919222) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 990909030104334484) (lf 1728691)) (node (node (lf 7084274890716363292816) (lf 10469900316) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399599773) (lf 68725718605853) (lf 8389533761))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 100066832859176) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 51132995575837)) (node (node (lf 9887797112474236461060) (lf 3522857) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10920940892388331929636) (lf 105565599039546) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125907840344261) (lf 130307766132963)) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 15435874383) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 1105987) (lf 120409073868947) (lf 120409073868947)) (lf 12953510041) (lf 103367511405016791359471638) (lf 7852564565))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 98967589650476) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 139103053717661)) (node (node (lf 1433745) (lf 3359031) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318601250) (lf 109964048269376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 98531217821735768159698950) (lf 131407277777095)) (node (node (lf 7822230220957885309074) (lf 3359079) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766673) (lf 125358687682646) (lf 106114751766673) (lf 106114751766673)) (lf 1695943) (lf 130307497500845)) (node (node (lf 103914654638229) (lf 15436144742) (lf 103914654638229) (lf 103914654638229)) (lf 1116992775226982552) (lf 53332287348761) (lf 16712130793))) (node (node (node (lf 73735) (lf 3440913) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 138550008840236) (lf 125906229436549) (lf 125906229436549)) (lf 4362592317) (lf 6510338141)) (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577771) (lf 14362001475) (lf 130304007577771) (lf 130304007577771)) (lf 128107132035271) (lf 62129454227497)) (node (node (lf 118209782161559) (lf 3539315) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 138553901154406) (lf 12282388627) (lf 12282388627)) (lf 5704933395) (lf 7584194609)) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 136904298930389) (lf 16846119099))) (node (node (node (lf 40133852274697) (lf 3277083) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728707) (lf 6913024035)) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (lf 1925325) (lf 1117020815994978472)) (node (node (lf 10805780629) (lf 10200743943) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 102762974726248130400518164) (lf 679987)) (node (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 14832853203) (lf 909375)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 13087604776) (lf 12013854883) (lf 12013854883)) (lf 103915996946589) (lf 123709890978005)) (node (node (lf 95118293082253) (lf 3309867) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940892388331913224) (lf 12482895930) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 2031695) (lf 35737416605737) (lf 35737416605737)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 51129505521691) (lf 647175) (lf 51129505521691) (lf 51129505521691)) (lf 16711606425) (lf 122609976533143) (lf 974951))) (node (node (node (lf 78582687194285503361908741) (lf 3211529) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528894275589) (lf 11543273516) (lf 55528894275589) (lf 55528894275589)) (lf 4228341815) (lf 9298167940976811278492)) (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 117660629778496) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 8781695141208057757862)) (node (node (lf 17044108140563) (lf 3539303) (lf 17044108140563) (lf 17044108140563)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 62127843418185) (lf 1067481769849749676)) (node (node (lf 8117414155484147122316) (lf 2031751) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638576050203) (lf 48933972287513) (lf 2056315))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 12080144436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779502624) (lf 123710025212113)) (node (node (lf 14027202705) (lf 3227975) (lf 14027202705) (lf 14027202705)) (node (lf 103915460010125) (lf 15301640259) (lf 103915460010125) (lf 103915460010125)) (lf 8560262142083443769540) (lf 136904835916005)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 14698602707) (lf 958563)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 136903762026649) (lf 8389369917))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 13087719478) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 15772475619)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (lf 1925315) (lf 7449960491)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 11437512784544503578662) (lf 121510330785941) (lf 2023635)) (node (node (lf 123708011454623) (lf 10469629980) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 14967070875) (lf 1024113)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 116559507521576) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 918820095555379332) (lf 3522861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 7822338331541218279556) (lf 1062975421309026468)) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416572945) (lf 117661971955796) (lf 35737416572945) (lf 35737416572945)) (lf 14832738445) (lf 59930162339885)) (node (node (lf 85835946946058649289785356) (lf 14228185172) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12148088985) (lf 9076770979996205891734) (lf 7986798647))) (node (node (node (lf 10000375941) (lf 3244301) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 13892943916) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 6376087639)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 12885819456) (lf 1417261) (lf 1417261)) (lf 48933166948361) (lf 1908841)) (node (node (lf 47830836387863) (lf 3309933) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 16644833376) (lf 3691405347) (lf 3691405347)) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 136903762043093) (lf 1007707))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 13893009460) (lf 30239321546787) (lf 30239321546787)) (lf 12953559201) (lf 1013431976714698912)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 917571) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 48929945346057) (lf 3539325) (lf 48929945346057) (lf 48929945346057)) (lf 11363716796102272647188) (lf 1744981) (lf 974947)) (node (node (lf 35736342749209) (lf 10201464856) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 136903761928345) (lf 139105067049149))) (node (node (node (lf 7379454317793297612932) (lf 3227943) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 116560447045686) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715013) (lf 59930162520133)) (node (node (lf 15944596496389) (lf 3391829) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819243183) (lf 14227767375) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 16846266603)) (node (node (lf 50029859659795) (lf 12080021511) (lf 50029859659795) (lf 50029859659795)) (lf 12282388631) (lf 990910679573217476) (lf 2056371)) (node (node (lf 123708011454621) (lf 123155772080156) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 53332555817045) (lf 925761)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 4362592315) (lf 139103322218701)) (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 32438613270563) (lf 16644522042) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 108203214782563847118798886)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 14227996756) (lf 97318524526761) (lf 97318524526761)) (lf 647239) (lf 130307900350637)) (node (node (lf 121506840682651) (lf 15033491552) (lf 121506840682651) (lf 121506840682651)) (lf 16711688361) (lf 53332287348821) (lf 16712130743))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 125355869110316) (lf 125905424130181) (lf 125905424130181)) (lf 105015911309471) (lf 123710025162911)) (node (node (lf 3288473609) (lf 3375425) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238059478307651620) (lf 13423370312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 3457393) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 16644866148) (lf 12148170915) (lf 12148170915)) (lf 1008921229322190992) (lf 131407344681134)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 9224227824150620029082) (lf 136903762043081) (lf 16980599019))) (node (node (node (lf 22541666164741) (lf 3490073) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540153895) (lf 125356405981236) (lf 56628540153895) (lf 56628540153895)) (lf 680003) (lf 6913040483)) (node (node (lf 14161191059) (lf 3162443) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 16912449603) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12175328519692063703106) (lf 128108474212521)) (node (node (lf 10330573015638421454856) (lf 3473791) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12685058213) (lf 102762089264516544363790356) (lf 1007699)) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 6376104027) (lf 139104999932092))) (node (node (node (lf 42334217707533) (lf 3408169) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241189) (lf 126456051843126) (lf 57727112241189) (lf 57727112241189)) (lf 97926090784102505085681668) (lf 107598382910851810972958756)) (node (node (lf 46730922074117) (lf 3539285) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452267) (lf 15033172047) (lf 16040452267) (lf 16040452267)) (lf 5167947789) (lf 1941613)) (node (node (lf 102815008792731) (lf 12482723847) (lf 102815008792731) (lf 102815008792731)) (lf 12953510069) (lf 990910679573102740) (lf 1126035161941164210)) (node (node (lf 1335331) (lf 16644276252) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 53332555767885) (lf 8389402689))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 102265856147496) (lf 12013838499) (lf 12013838499)) (lf 106115557073053) (lf 68725718556701)) (node (node (lf 9887797121270329483268) (lf 3195179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 89464347790445215167578120) (lf 12482797626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377215173) (lf 130307766132933)) (node (node (lf 46732801122309) (lf 3539287) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 15436734566) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 1597575) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711688375) (lf 103367511432038939215052822) (lf 7852564533))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 100067101294636) (lf 55528088969221) (lf 55528088969221)) (lf 4362592287) (lf 139103053652125)) (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 12885549120) (lf 96218878664867) (lf 96218878664867)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 797232803100295312) (lf 126458199326806) (lf 797232803100295312) (lf 797232803100295312)) (lf 1827023) (lf 139104127393965)) (node (node (lf 6936696433977169445004) (lf 917511) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116998272919339160) (lf 48934106505241) (lf 16712130777))) (node (node (node (lf 188423) (lf 3457297) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592305) (lf 53332690051105)) (node (node (lf 14026940553) (lf 3227973) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125925) (lf 14362894422) (lf 130303739125925) (lf 130303739125925)) (lf 128107668906183) (lf 57731139051561)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 2031728) (lf 12550824099) (lf 12550824099)) (lf 14430150867) (lf 111225344864161882050265136)) (node (node (lf 14966595743) (lf 10201194520) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 123709622493337) (lf 2072701))) (node (node (node (lf 40134926016521) (lf 3326235) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1859779) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 117661166649416) (lf 7449485359) (lf 7449485359)) (lf 1794255) (lf 1925227)) (node (node (lf 10268876937) (lf 10201653272) (lf 10268876937) (lf 10268876937)) (lf 30239992635415) (lf 119311307530437) (lf 111830139851395718072385586)) (node (node (lf 87046200935750735069642768) (lf 10469531676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 16846135515) (lf 8255299647)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 109962437656616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 139103322218715)) (node (node (lf 95118293049477) (lf 3391789) (lf 95118293049477) (lf 95118293049477)) (node (lf 11342766245) (lf 13893058618) (lf 11342766245) (lf 11342766245)) (lf 125907840311429) (lf 1062977070778040516)) (node (node (lf 117108525670547) (lf 3211615) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055115281) (lf 2031823) (lf 26941055115281) (lf 26941055115281)) (lf 15906480325) (lf 62129722466349)) (node (node (lf 15944730714125) (lf 1105999) (lf 15944730714125) (lf 15944730714125)) (lf 12953493673) (lf 9076798002144061571270) (lf 974935))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 13087637548) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 1826911)) (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 123158187999296) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 9076843046387410583718)) (node (node (lf 30238247673875) (lf 3178857) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 8117414157133615890572) (lf 16912449543) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665770) (lf 53332287234073) (lf 1024123))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 13087703092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575613) (lf 1013431976714764496)) (node (node (lf 7674638256168252833928) (lf 3260743) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812884133) (lf 15302418532) (lf 130304812884133) (lf 130304812884133)) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 14430134419) (lf 958547)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 136904298930377) (lf 114852565098911132447113276))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 109963377180726) (lf 127005338427555) (lf 127005338427555)) (lf 42336097181701) (lf 15504007331)) (node (node (lf 46730922074131) (lf 3244369) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 13422690376) (lf 4228243495) (lf 4228243495)) (lf 1925339) (lf 109412288176133265261609002)) (node (node (lf 32437673631771) (lf 11275395112) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578646) (lf 117112149942421) (lf 2023603)) (node (node (lf 88521223381137) (lf 13892812828) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187757) (lf 14698569883) (lf 1024097)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 117659019165736) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 123709890928845)) (node (node (lf 918828891648401540) (lf 3309873) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841543503907) (lf 125356808634426) (lf 25841543503907) (lf 25841543503907)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 117108257235077) (lf 3514795) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446953) (lf 123159530176596) (lf 62126769446953) (lf 62126769446953)) (lf 15906480269) (lf 68726792233005)) (node (node (lf 85837127663781805736280084) (lf 14362001415) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711590057) (lf 9076798002144061472918) (lf 7986667575))) (node (node (node (lf 11074117765) (lf 3326221) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 116559775957036) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 6376054815)) (node (node (lf 1140957193) (lf 3522875) (lf 1140957193) (lf 1140957193)) (node (lf 59926672416811) (lf 16644571200) (lf 59926672416811) (lf 59926672416811)) (lf 99135754527527676485877828) (lf 62129454243941)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (lf 123709085524113) (lf 7584211047)) (node (node (lf 2080595991) (lf 94568200896536) (lf 2080595991) (lf 2080595991)) (lf 138001528610971) (lf 123709622509769) (lf 1007675))) (node (node (node (lf 13745036271621) (lf 3408153) (lf 13745036271621) (lf 13745036271621)) (node (lf 56627600613411) (lf 116560312827956) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305052832) (lf 1013431976446263456)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 1597552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 10330320810210796666888) (lf 3359103) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 93091568025196665124454420) (lf 46734814781461) (lf 974931)) (node (node (lf 53328528793625) (lf 16644243480) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 9150562459341049888920) (lf 139104127525053))) (node (node (node (lf 7379454317793767399558) (lf 3260711) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 14228774996) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 15906726059)) (node (node (lf 10404224882845128286226) (lf 12080701492) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292311) (lf 990910679573217428) (lf 1859795)) (node (node (lf 123708011454617) (lf 125354795368476) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 68725718605909) (lf 794689)))) (node (node (node (node (lf 1089541) (lf 3457285) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 11275206696) (lf 24741763391493) (lf 24741763391493)) (lf 35738356211759) (lf 139103322218653)) (node (node (lf 9961593105864873607174) (lf 3473717) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58826892337187) (lf 138550948364346) (lf 58826892337187) (lf 58826892337187)) (lf 56630687899719) (lf 108203214755541699262988326)) (node (node (lf 117110136283269) (lf 3457381) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783085) (lf 16644735060) (lf 106114751783085) (lf 106114751783085)) (lf 778319) (lf 139104127639725)) (node (node (lf 86322065875085) (lf 15301640199) (lf 86322065875085) (lf 86322065875085)) (lf 16711688345) (lf 48934106603593) (lf 16577781975))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 126455380754476) (lf 99517413499013) (lf 99517413499013)) (lf 864796144299262110) (lf 1008928926708908190)) (node (node (lf 3288604689) (lf 3408193) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238057828838834188) (lf 647235) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 84022336846697872777953286) (lf 3482023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 138553766936676) (lf 12148170899) (lf 12148170899)) (lf 1728595) (lf 131407076245678)) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (lf 9224227824150619963546) (lf 119311441666201) (lf 16980599003))) (node (node (node (lf 40133852209157) (lf 3522841) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540137507) (lf 126455917625396) (lf 56628540137507) (lf 56628540137507)) (lf 811075) (lf 7181475939)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 16913031292) (lf 1433647) (lf 1433647)) (lf 1695949) (lf 136904835670185)) (node (node (lf 10330573015638421438472) (lf 3506559) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12685058197) (lf 102762974726248130400632852) (lf 1007667)) (node (node (lf 53330676293661) (lf 98966515908636) (lf 53330676293661) (lf 53330676293661)) (lf 35738221912093) (lf 6241869851) (lf 1139548160517701820))) (node (node (node (lf 24740957888517) (lf 3424553) (lf 24740957888517) (lf 24740957888517)) (node (lf 26940786663433) (lf 12214730806) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 107598678058756990325784612)) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 15034081376) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 62129722712165)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 12282405017) (lf 1761367) (lf 8389566565)) (node (node (lf 2617548835) (lf 138548935098396) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 68725987057749) (lf 7584096321))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1a789db11360ffc40d8a07117e21920f8c38d140a0cac0f8800387b6000a0f8c1f113b5237e243868e91171dc43ef486b91be1372434c43b07752096412886a90cb0f1c5e845df94ce0f34513431d91460d5a15dc2ad0781065631285470aed026e21b85de81330c74059400798022f6a002c3ff0fb9000e0ca834f16aa21a2000c05900ae2ffc4da8be300b22ffc510805900ae2ffc4da800713b6016c50780bd0176026c04c80250042001400185d5073e0e345048a05182a000444d889d1036207445f889118220f14226841b02ee281c43283fb101e280444582bb05821bac1524c1183e21fc451141f18baa30440f88c169823284c5068c11182f1fdc50c4c118c3e19643ee8535182130563c487870f06285450d8a2302261894243857c982714d432c4c118f7a1efc2784c0d8c4a102c3ee4bff80ae30345ff4c0f971e1582606cc0100ae04fe3fa89d48003001c02b8099004a008c001800106b20d541e3832b027e05da605c7890f062c82600c3a118052fee5c7835697f3298c3c48b1e97e72f9452b878514b92fa63fa8a1e97bf1cdc34e41fb8cfe247c410889f06b1001e02c8057000e26d40fd8bde97cf199c34741fb80b2015c00389b5017a02ec012802303f52f4e119836290c309041cac7230d2107ee5108bd3071a280c5f48a04800f016c02b8395138a2fe402b8395000e275a0e3c64f0cb2071c0fd43678a1e14343ec400780ae0e540038be684c71fdc4e7400780ae016c1ca89c5180202f405d802500460f6c00385c90f561e745f489ba800f015c4e489671386016c4e280bb004a008c013802100aa007c4e5878904c60d9c30385f3139e27642e787ab0ed2246c00387d9180e1c8c4db413f90c204fa1cac023004a02ec1ca8c01017a0e841c48a8117d30cac2118be897cb1e1c3c48b18919f24dc4674bd1883611324a9c4a70f3e165248dc7990f3612b2452c76b0d21224e49f895290ef121c3494269845e0c7413482929053118423184d290270d54404cb650cfd177e21c80b289b7247c49f88f8838b0bd40e280b2875b208444f43698a46149426a43678c02098e0cc8869103a227447b83570eca158a0bdc93f112502764a7891a800f098c05e80bb00ae027404c802500460084003800300020f8c1b4835911322274414881d114a21a4448819905820aec2ef84ff0dd613745e888e31012203c4268865027e05040bd879706cd0da61f18263017a02ec02b809d0136026401280230042001c002800300021d243a88bfb069e21dc44c88df11c623944148809101e204c452884d10ca223409f84db06da0eb40bd436786660eb41b6426397ca2fcc02c8023004a02ec05e80990136015c131836906ce2fa45018bd3136930262a48576980f1354269850509352f5e3bb866b17ae15e2602c5410ac1300e3fa8b469803015c5ffcbdb17ea26fa5fec3e70c0e1f3a430c84d129a2182447c94f111d2fee1f1834f05762fde44e894911212fce02c8bf180ae2fc25f2c09b00b2026402b826306ce0da405e80bb004a008c5f98bf7137e2fa45f24bf98dbe275a5fbc05717eb0e744eb4bf38136016404c805704c60d9c1b480bd017600940118bdb17d20e525f8ca09136a2fbe1cf8a2097db1c8c3ed4be987b62fa41a78beb96a622fa5f4c3db0899221e4a6888697a3026c002888709b62f425f3c39713712b0e561801c97cb26e41cb89d697c72f4c501439587420e5453145d18baa174459a4be197b62f7e5108bdd873e28225edc3a107362ada5ecc99515ee02ca5ebc10b003924764a4891c95132a244bf801c97ab0e441ca8a0897a70e641ca8a2089b7136c0b982a497a3237c430809d0132001c001817b0542137243bc3e3069e227440e88691122066416084ff0bbe1bac26e4263800a000c000813f04c6214449b8876979f1e6436687aa979b1fd45774b6f88362dba5e5c72117931a545e3c50d0fc12f165b6887a978707340c348af8c5e22bc2c18827120d2f060ac8bbf914a256442a4bbd813e137441d894d11bd18b6277862c97771ddc2b386929773186c2bb4bb7884611325dac50f0fc12ece2e28bac97631f045d7c6250fb92eb630c85769757151c2ca4ba98de21aa25d3c4910af52e9641388ae92af25644ab4ba3826e2b9a5d0c7c10ef9256e0e480df029522a64ad894911512e7e2a4877c973b1d343a48b9897371bf429587469733097434e48a3904e228a5cbc5470b1d2e560ad8b9391362e464a78856971f23ec4504b8d8216152c2bb494192821d9a415c2110d2101b604f806d1072252c4154b8b823a0d8a5c4c7950d3a1d8c1b8484391a2205e04f881710852e1e04680b2970b08741a84b8387ca2e06115835096ff07b40fc80b296fb11a42b04b7b844a0d425bcc32d0f9e0d4c5bbcb5512a123ee41288fa96eb0cb41a94b738f2a1974110825d0cf61a745b8c919124b25644924b6f8f2a0c3412e844d06da22f645e8b6d92b222925b5c00d002e092a5b4c94911812036004809f100e253441d480b801220344054b678cf62d9644f8b63927e247a5b0c32b06a52d7e4a788f496bb183c30e84f096b7002426e880b128e23825acc6190fb12d5e20287da96ab207444e4b53929e226a5a8c40703ea115a276c4ed0039159612e869d0ec60db22aec55d0e9e15925a7c2610e721a725a6c4870ae9) (ReplayFast.packedGroup 6 0x211648585e08a0723a4281484191d6140a26ec8e509b9080e4388202838321b40e040d59092035241ec84b01a9030642280c09073211c060409f9082027a411c839013d207e41e809e805b207c0164819904600b2408c819005900264088008902b20540044c9788d6325a638c6c918e132ae3c98caa9927011c6494c6f8d9231ba630c78518c123de3c488f680af0d0402b4c738e9232e245ec45f117930ce2d48c72903b1dfc40e4be38a522f8a603c7871865226e3a5889a97af119c5eb4b6f87922dba414c829180d2dce35d8b7280db01140364cb38b4233d22abc74f0aad319e3c28c6698f7185c63d4b5d88ce2d725eec79f17b92d3e3ca8b4e97071dfc5c14c378b7a30da001c34100050166199805884cf012413342658092099223fc45908fd18e628f863889031164240447d88b211f2035c04500d5129602584a48947012c25144a180961282299c51b0a65050e02381428283011c0a0491b88c6246a24ac461092901c6026807080e701340394077809a01da29dc5230a7514f6291853c8a73148c29c414d809e05320a7c04f029d052e027814a84eb014413a463f8a4e18fa2a9c4650aa5124e2308492892f118424b449988c2126239dc5290e751cf6294873c8e7f14a439f46418a4e1902256c463095912a623184a88957118c2554075809a01d217ec2fd196530960d08c2492b7013c4ad4cfb8e6e33e632e869c99ef1e7c25386a899eb1504679c1370b0533c642883bf877e027a5f8c141109b00245f8884c99df04dc1b84807900e0022676c25d051133ae0b380ce916f230c45b48b192b222c20e2c0c9038933a63b1867a99cf1d8c1aa494192b22502672c2ad0775338e3e183ba9917322c1a94ce18a26145416c4cb5951e32d266fc34107f6336a66ec34119b71f0c15783ba99b326d411289d099af089459d4cd5841a1df249bc6370c6a2ef2437c09f1072252c43745978a4e148c32b45918b221db42cb483f8f3e129c2cb43bf926e20fa1dcc3bf0eea0ee2669c225147933461958c348bcf179c2f483bc999f2a543198a928937118424d4ccd82560dc2665c35519930eb414245578ec2155c33f4cc78a82157a629c3f118a533162f285e30b1d330e449881d06a13306115821d143532fe1958b84997b15042c24cbb8cce1aa265cc7590eae329265bc12b0b2532d64bf80b299671be41584cb1845e0ab41694caf855a083a401c94b10060022463c947118d32b609b815a905f251c4174cab8d7a127c25b858111fe234a654cbbf02b9329e492887a994b0d4c5c7855e8bb315ec2be85470bb1239e47384dc87eb0cec1fa836299470894362828c9943197435d8c2f18d619ea64fc15f17260d4a625c78918953276195837099371db42ba4c998eee1aca449c77f0ebe1d8c3e788930cf5325e35e8473117a1a7c34d825f0e6a2d6a45ec6630cca2d6a2ffc7810bfe157a20dc41b0666113445e8c888ebb1d742af4c958656309a649c133025e2032648c225191f0cac1aa48f591ea12f44a788d498d311c46344c8d86aa322e3b2855e910330a41d6c3ad1101206e3c087cf1036157a644c1370f2e0dba629c43902fa0ee24a4c49f0d3d247e192831f0165224e449891e90bf16bc629485992922162413c82710bd20ee41d809e990f0cb4112834f190b2e4c0af4c83893e320632e869a98ff2d941ab4c7b8ee631ea63ec7730aea05a42bd4c7b8cb214142ba4c79839a062263bc6d30f5531d604882da9043208444048ed813e23b44a588388a0f142428387e090ff252443f4c7381f2314a470c8e109b910fe052843e98e30794637c31700d20a340af8881127e216a5c8cb9111e931b63418c6b813a21f2634c65d0cf1191e323815898cf11c4361868298cb04143008c5c98c71974386867a98c319fc3b0856098bb16a462e4c5f88e2301262ec4710ab9314e0ee8c5298b71da462cc5cf18af1b643d54c558b5a314e034815e98a310243f04c4f8ee21b743484c4d8da21a42625c0ff0ac1312628b81ae988f1c843484c45891a1a52471c21f0519203e26e880f11c5310e12c842906d931063b984830b6615d242ec91710b92d763b8866916ba1f625b4c48b0d2522762268b6910b1207644e889f103a20844a8891f0f9e1d6c33d4c3f8b822f3a61ec3cd065a2e1261dc6c90a5e12fa61cc6670f3e129c36786ae986f1e643698bdc986b1e5412e836c98671ad433c86830cba08ac1128a3f0daa2802618c04700920dc2617c6bb04ba0a12616c25d0d820a22611c611184530ae30c85c50af930a63c480ff06b123fe4ac88fe84a30d0421a83bc849309240078250984f1e0c1f28350984b03642f48186984715242bd4c21880a1f7260fc667090e1b3c3494c1d847a12443494c1b8c7615342c74c198a9215d260ac6690d1d237608b8578900b201446e84dc98230514253859498030cb41e3835097ff197433d4bf1929a201a5f1c6f10e7a0c0c17e83ba97bb129c4a987770d5d2f463c884230e6e1afc2b248f781fe16b41a987650ac122fe3db83ae91371d6c3af867f10d32d941a8486594c6089459e481b92a207c64a488f680b31e44216836e80af000c059817d087a0ef2001c2a910d1000602c8bff0042008c01280bb017a000402d8a0f00ae26d40018a230fe201645ff8bf0800728845f18bdd03e20f141c68a050656)) (q (ReplayFast.packedGroup 6 0x644724db18f6e25026d7c0ff044a3582143cc6b050d36b643a82669b5703640934da98dfe369e32f867a8beb150c2fa855e9b4b1214367868e9b471ef438d87de929f00444a74da188221f726cfc67f1246248445188fb06aa1d94625412d843a30a444f817b1142353416082bd010601fc096483d8dfa19d43ec87ad0f1e1d9a096c0ff065a0a7414c82a111c2239c40588170a8a05c4096883c9b3b28ac1c38a269a8f2aa46a34d9b8d662c1a6b0c5ad1ac136666148b9318a9346e0088d1a9b2f20841464cd3843a334a6cac047008a056a6c9c3ad05193646625802909fa02126c7c21d1aad35ee6bd85949b1b1cdc3c68d8b919a0cbc25083550d36109e425889e884b1094213881e9b1329642dc8a5a9b0f197435d867a9b0b2d8c33f4d838e421c6c6a4ca551a913606110867a922f29cc00d80110032245a69cc79b1a7135fe47f88549afb2d7c2ae4d7b829218fc2c74d798b5603e4300855e9aef01a455244ed8cce1b3434843798ee21dcc35783790b2909ce36686670b7a129c61c86a900a20de4139827112a61cf42a784ed0de2122c3474d758d521abc6b9c3010e7935c6253866718721aa4180873d04ea1bc410286909adf17d42fe88e69adb18bc29586549ad704dc3cb8333113222845b688ff10ba32241b8858502b610ac214825d00d2018c6b4c81f119a128a6b2c79504ba1aec6b24647826e15042d58899114223fc42e88fb0c8d359e12e8d658cba1a7a323c9430c8e157a6b1c5bd18ad3586363847118c1347e0088d1e9abf166c2d687ab0da62a2a6aec4091a4134460088d109ab729b41aa4d29961e34cc6944d5980c6078c0af4d5780d21b241464c99993216626a8c15f02b2018c649427f8f2e168409b8d5106e2056c13f82c09aab0a7433282029aa701741444d518b42150409b855f032205626a7c545025e03526a6c30f00f60b026a5c4730059345e57b84091a66345a696c0111a59352600d80190022242a6a3c01b0032004448a4d45910a236a6a1ca55081231443ee8d330e3e1c9c3df801b0032242a4a6c7dd0f7e1f84393871f155234cc00d894c9a83046408689289a7f16e43d54d21951e348269ec78901fe0d4a69dc70d18cd34e63698d378b7a1eaa690cd331a411bb63768d35801222341514d338fba1f843de87bf0e4e0042698c2a116b534be3cc8c769a5b006400d88d89a572db461a4d298fba1f843de87bf0e4e3442693cc35178a0a12692c42d0f220ccc02c8d0d06d9348e00d8019126134863ee87e10f7a1efc3938d1f803600645444d1d80d230ea68dc01b003223aa68cc0690b5e30ea68bc7dd0fc21ef43df8727129f006c4a74811820601fc2398061043e2042686c2591a19345648986389a2704dc67f475388521d4a688c01b003224a2687c2991019343612a8c929a171cdc684c7850e1a2dca683c22117fd3416239855c9a072a141c98a489a0322b446b858499ff056c42a8cfd96da016267acab50726298266dcc9304b20c241454cb984aa084c1444cb38a3a210c2524c6384421e146314b6f96de27741e489e2992f1e643cd8b2698e31b3433386930d22143c24a4b6f87960f7c5144adf853a22fa56dc22105192b5e3c8836c8ea70ccc12c829906da1d4c1d7414f8392037c0a74ad387f602341694acf8ee615da565c16705252b1e1568ce300352b0e1a48cdb00312af629b80ce95470cac4b5835314db2d4c4534a4f8f8a17c2517c5910b261e7c2554a0d8cd21df24f4c349068e13aa197c32f0662202a4e1c43d19c20b64288857a887b144c287857a864b05f421e83b8863f0fbc18f83251329267632f8940932b026c059817d07711ac62f487c50d6226461a383c0930f1dcc2bc49738ef615ea4b5c32b06dd2566195836c8d631f14275818506920f02356c6ad0ed61ac20c2c18509d5253e00c893e929b006448a494b8f2a325a4a3c5af18e1015e1fd8056928b0ccc5b749438f2e32ca00ec9a9003924f64ce893c926726c4499493192ce24c2494c9ad1251245e4bd8916922b260c48a490b92ee242a49fc995158524264cc8908920b269448248eb92d623aa474c9a111d123964b788e491b325cc46c48bb931622ea278c99109e1118e02984629237149448d44ad8a4a12b2254c525095112ae29284aa894b147425244a38a3a128a250c51d0941129622d84a48947116c25144a188b61282278c98709e1006e00d84f0802300442784019803213c200ecad7003924f6565801c92672b7c00e493193860072494cadb0039245e536801c922b2a8c00e490b949e0072484cac700392416569801c91d727a400e48e9959e0072472ca0d00392366517801c91772af400e44eb89d60072231c46300391196232801c89c3138400e446188c20072233c4670039205645d881490cf22ec43348539176214a41bc8bb106d137648a84dc813f245404f4009922a002243ac94710e9213e4a3884e919b251c466486b929a21aa403c94d100d230e4a689329067253441948239296208a442c8c3110922564618894908f253c4234811929e2042459c94f116520f648b883c9033245c40c48d7922e2412438c91711b120e649f8838805b24fc016486d927e24f2425c93f1251212649f88d68bc325642f0420392b2080a06ac95901a91d9e4a28766908f250c3b346ef92621bba2f0c9090bc1) (ReplayFast.packedGroup 6 0x2a62718c7fd152935462118e3086bb0d7412282371512152c5478d510c22188468f8e4b8f7a392638d87da9aa32a3c6a84e01951e1f5c31086950cd2347a6f5c77b0aed367e3de877c9aa3368c6a8857b0f7e123468f4d6d8c42347a679c74f0e922a4c6678cf29aa315ec34687de99cb172c2bc43c387860eec1f8818697a32e3c1a94b4f8f3616d45cb485b8eae15042a2869f100e232c25042f985f2216a20fc787045a0d52013c025004e107a47bc34719c923c66448e191285216e10582b0810f2d24043885b1445225e1ed84231545216e1ce87f51571210e195873988460dba0c9cb5316be23da043cb491c8e1ad44d88087167e1b3436c8b4515e612ac39c885d10e223ec46b8e1f1572392c70f8ab900d216b407c8b11135e1e2462a815b03a204ac4218b2d0b721e6c1c38595150614fc3ca825d065604bc625855f121a1cdc23985f9032622f41a984270d39210e2d687930a82127c70a84bf0b0217cc6b64739810e2cfc36c8af30d9a2d145a486b5115a220c39c87f5157201a45888add135e210c18c830b070e2a0c3ca825d06560dc46168133025e088c44b484380d20a2c12e8e4e8e73220c0438b3f0db22bcc03486cd168a2d2435a8a651c962ae418b828b04ba3802043cb4901f21ad45888add135e021c5a286d315e616b4238867714ca1ce4490884311fa209c724484388e216b43c280f90aba15846b085f90ec2089c6f5473990ba387c7258ab88cef1e141128d9f0ec61d8420fcc0f06a9021e33982771692391c07c86b50d321974370808715061e5412e841f15722f7c3c2892d11463244725441f810e2a0c12e8795095e210c23b847b0cba190c07c8b1115ba26bc0ed83171ca2085c33b84210e722f4443d841f0515108618b825d0f2a215442d8b6d124a20845a7828b00c6324c1b883731c66108441d47399aa2377c0ac8b4f0e7204bc4928815127223c429987469ca30c5c12e87950cba30bc43d892517bd39361958cca810f12bc421847708f619743c280f9162226bc1c0838714ca2ae411281db062e0f6c61488a1113e2d5442e882511f620845b188c119460a146d4867b089a018c12d870d010e15642fc8159037637da043c197033206e404388331075210e32e878501f2210c7268ab91c96089433f892311460d541958e4f870e2a0a726c65d16222b744d783171c9a29941c08a830f2a09745e8887b051637bc20fc15500c61cdc34e892d174a0dc41b98e33083d2f465b6892517a139363c2822507b619fc5b28c289087197407c8b1115ba26bc6cf8a651c962ae40ed8317108638061c08a82908719743c280f90f2a0974421855d180a18142fc8e010d3a1a7c39a84a1119a2382700c785125a249c442809d1c020a146f5c679042e37aa725c39314c9392670f83931571367e3c282251b3d210e12e879511e623f44928827169e1a7c0ac8ddf026e04cc42184a09c8f2cdc722c7f31691390e12e8c350d42390642588aa9c7f15d471ec5771c7700f424b4987930e143456740f580ba03d40af4e0b8e0a382a71cc343068a118271bc1350262203271ac22106221c346504e33866a0cdc4034d2b844230bc650887b0ea234aa718c7950d8238c43b18761186a38642c04e318f2a097434f892d12562e9446b8c350eca1602717c4870d2638b63bb85789c57100c4f1441f8842107c41d4e299516389e3698a989c4b2e1410e889f104230b2711c7131b0138863cc86af0d520c0618082749a7f1e6c69f4b918ac22e440ad4e1f81f2076c62a4e1d8f2a16b42a0849f026e386e68083709c33235c4564e17828e153c4a94c058b42301247ac5ad08b6117422c8a4d11ea312a70ac5a1198d384e0b781d3032d384625386a90d5e35ec18084ef0e79383e52886d314bd17fe2d585fe885710ac214881e9c1b15142b04e0b8cbe3602704c1b302b5310e1998c429bdb0ccc0998dec9c0f2384330880a9c0b221c41d4e038f4219bc13886aa9c0302745af847b044e3182175c3b105d60a8a44bc83b042a201a18dc897063537fe4d38ad5177937f60eb813302b937ee61889789b9b19846e64df98cce1b3c3484df79b2a37145de4df580ca057a6f9c7350d35238e02e88e29be3084c12a82849a1b0db4686836e83c3078440f4def80ba089c1464ded88560dba6ddcda91b761c2c4354deb8e161bfc33b88e7102a1514077856091db23b42994de99626006c00880191265253e57b894e9a471efc3de89c90022348a6f3c7bd0f7e351a6f2c7bd0f7e378e6ed8b3a9bc30c3c1464ddf80c607640af4ddd8e4e37626edc7211bb32c2c00d8011003200726ebc7bd0f7e35224a6c94d145537561968d3c9ba70c4418b8a2a9ba310cc218883a9b9f0f142048c29043a28a26e6c2170cf5043608681191511348e4e487bd0f7e348a2eec5dd0abe24343054a6b9b7a0ccc5354dcb8e462cea45cc46508ce1df2004c009117124362af84f90ac1182e407890d0c15372640388729b8f150c0b985f90bba17826e2c45d08b215826b8c79f0d9e35c26e1c7230fbd17762a185dd0abd37062a08545109b21340a14dbf904620ec46288070a8a157c2b084f908fd07a643781e89b7b117422f89409b7736a4341847710d5222e44586949b7307343204db3942636ca6dbc59b0ac215742a08a170b72180450c4db58e1623826d9c0110036))) (q (q (ReplayFast.packedGroup 6 0xcfc39185490f7e28a410e83110ae61df406d8a89092200ec34945738f0e2a5c3c48a91113a281c08489bd15362a74333897d1532166c2da85c50b922a4c54a8a8b093e01a46ab8d45187504565248787152e1e245488783153e2a6c08489bd153a108444e8a0701c603a45db85730422091c08a866912fa24ac2e285c918a22a5454589471509045607184210f122a443c38a97176e2a2406d80dd0f062a7c54e8109137a2a6c6558a8f0d1e1df424687bf0f7a347a084c42101c6042452487891522045c0858a8882131084071811502122a222b9c73914921e1c54b8a9d01c61a4434b857312f92ede248803b0d2d1ce621080e30222047c5444421953a108454f87ed1535108654d842115221e243c28a49152e2edc0ef873915292ede2108a910f122edc5244421953610846378a490f0e2a5c3358ccf19e635b430c8d509adb1f643b98ba90d1615d42e28d518fe62a52679c42114921e1c54b86d91516003c00b889d140e038c07487d70d0e0cfc3918549145215d410e85cd0b8a26f40908a95128e102c5424ccf92fe1a2438d8ba912561f72637cc6f15352ede1af80e292ff1f6c3f087bd1255108654d842112fe26f41cf8a9c92ff2a7454d8cab02a2038c4bf8bb7150a34fc2f24bb7801e005c3d585b519e525fe4bf8a6715360e1c210497f952604dc54d8cab176e05440078017113a281c07187510e9a1d244bf8c2b153219bc66788ad06de0dc42118253150a1abc25487ab0b9233ce1c98126999f2a4c09b889d140e038c074885d11ae056c67980691516173c3d54cab913a281c3a8874d0e921e743cc879b14ce2a64549813718571afc12e873706e2390434e4bb7953a2a6c6158a8b0b360544007801701c62edc5488c6f149204843c18787153e2a5c312866b090e2d343478549067d31be1c98420976f16ac2d08bb6985716bc2d38a9d176f2a5469f8a92913b227454e4ba9951e1efc3de833f188a347a4bec76b0f5524ae54786111ad922761ce887f950a1fd454d44218fea2a1220bc1dd02b1083646b892a81c7038c5488a9d0f1229241c98a85082e038c548878914922a741068399137908360718a91153a1e245248785152e1e0454f8397140e077c20889e3081e28a42028a850e9a25f45438a8d01f2076c10686b50d9a1b6454c8a9b151616b470f8c6f043e084c1c0842114cd08363c48a490f022a7c3c28a97153a077c20889e3080a2a140ed80f90ea20e0469f8a671526168409b815910aa2db42118c8883cb0c340f2842310fd079670f81db1139077e54781df0f7e1ef419f8d1f0c3a1f820efc7dd0fb6183c19f40e381c62a5c3bf8a9f041a1dcc0ef81e5152a159e30c87dc83cb2a7407181e5152d077e54e80e3152e1e1c524877f153e0e4c54281df0c32105e20b8a9483bf038c54b878714922a741cb8a070efe2a7c1068393150a103c514830d044210444f18399137a0e04533854715261dcc3b6874d03be11a42b387d90f561bf435a867d12462a6c4428c2f1aae38a20efcc2b0afa2a542cd85cd0b92077c4de8a8b0d8e01a4146888310ba057409b887e915f0e5c503487f8702299a39cc3930ffe2a122d1c3171aad105e3ff8a9a841b2a740718a970efe2a7c5d98a9503cb1e1c52483930fee2a12071ca9d12fe07945248783153e105c234848709222a2c2d185490c222ecc2bb859b0b9a16d44de8a930952038c54c8a9b15262a543a7852f199e32aa071ca490f062a7c3df87510e9e1d244bf87990cce1b34357877d04a6083471c834b14ce038c09b85f1115e0dc22d1c417091a07945248783153e2a3c19f8d1f0f7a168c2b587d88b472a3c20b848d1a3e19a40f28a490f062a7c3de833f153a2ecc2d1869109da1ad436d8a991536281c2f28a85070e1f6c533840904ba28a410e8311050a21ec4928737173917963ff8a948b472a740f28a490f062a7c5d98a8f082e123468f87bd067e168c31287d88b471a2c547848d1a3e29243c18a9f0f7a0cfc2438a8b13c6168c2b887d88b47084454a8783153e1d443a78749179e1eac3ed8a990f3a1e6c1e28ccf14ce2a4c2d1849f0b02241c451834f01ee26f41cf83a1150a3544503441783ca29243c18a9f153a30ac1aeca950fe62a6a19fca8f0e361c8468f41e5953a2a3c1ae81e50b8a0cfc1c983630bca30ac2be8e2d0c36183430b8695082e1c7468f45e5953a25fc1ae81e5073226f41cb8a0707260e045338a8f090e123454585e50eee1db42a38549152612a468f81370b4e1ce454c86cd175213b239cc7510e9e1d2412e849f1c3517965428bb3153e1fec54d41e5953a25fc54a887f073226f41cb8a070bca121c54580690b5e0e4c54281e50702299c5db8739025604dc549879b0b2a2f3c25547398ea21d240ae885516da1ce25dbc547152604dc0ae885511fe33ca2f2c35d10fe0cfc1b18a9d07262a142be85790bca38045db433f8ef60cfc19e857909222a2243fca9d10fe0e4c542487f953a0e0453385cd137a16d454981370b9225fc2548a8b03ca21fa5dbc7fd153d21fe2cd87510e920e5c3d387a9140e01a40ae885516da0dc4129825d15320f8633386ae86bb2a7411d8245048208dc5038a291512152c1ae8a9f07260e041cc8a8514ce26f41f0830d1c6208442e285791772121c4f18a8b03b6394443f88c1176d39460348c2d179e) (ReplayFast.packedGroup 6 0x1dfc52e4e978cba1adc33d4e958f1a33ea749c7f3155d3a467488e93162e169458a4e938b5616845914e919396273c2ce89cc839307240a64e8f81f6017c0af4bad8b622eb2746c6a7095533a667483569d1700cc24d4e898c0e38526b6c5ad0d8e35b2743cb371d0b1fb459947fd8ffa3a0e3f98ab48ffb1ff43ff8b489d03003400b824c9cff041407b89ca9a3703dc1a949ef93de346a73ec5470b62186471f4e7b961e1c6c3908d109cf301a42d7815e9cef1f043e28de885ff0bec17f820e9ceb0f4c1d84e6f803639ba739c55101b217c2738c01900220482652c789194939be00c801109e20d2c45c4e599cb20dc25c5c40d171539b6112833101da0d52703c5610ec219e2673c65f1c0d23162ba857708d203a4673867e9007200c462847c9cd718640fdc5770aea03a423481fa9cd321d440f42e785ce0b8c34e4e6781e20d4a732c21b10152a76112868283d707cc0f5451581c62a720f5c1eb0165025e0d481a70a2a025a731c75b0f9d39862a385b50aed397e2d08137065603fc5ca8d3c9cbb04dc4138ba502ba06d46444e5b84b209544064e5984f6056a72bc1cf0295395630d8bb903ea15d432c811b0a0a125a729c2110d253946234805509a538ce5b6892506e21a7c095849d0b2930ae3ca8c2a9c6311cc2b04e2d8f2a04dc2d3849f1c5a16143b2876106e2390434f4e2d8f2a241c4818ba510960dc43b1869e9c5338cc41d4e278a8e16d43cd8b4f1756340c0e785771c37178c31f4e198f2a04dc24f8cbc9c0304745dc4dcf82b636d607780fd100d36be7198370953f1e5412e8c2d09621a7a071ca9b01c61fb454f4d9981ee076c64283589b0f33a41a84bff8e1208945ff4d6d88e204526afc6c5044a0a12440c8810b45357635e849f097d320635b878d0e6e320267dc6b719f5320e3c78737190535465a983589a6f01a4195879504ba30b42f28223042a324a690c3430f4209c41bd420d841a161a683c7990f552f065e0896a9a0716542c781cf01ae052a679ce190b0d33be10e828c999f199c272871b195713b44bec97d0d1d20c641187b5906202123d9c7b30f6931de2a0858098df1bfc6da4bbf8a8e15d23dac7b517792ede3b0869a975319b43be4b7b8c2215da46ec48911b92a563b0868095270c342264a8b81fe3662503c0f710bd25fe1128d8692fb00fc24a4947865603fc3238d3c91932054464492b86562dea457c7bf0c221f7244ec7990b9231da43fcd21145104a63b987da81c72a6c0718d50824b04940068128907b1e6c69b43eb8b6a1eaa004c215044600241f545e586e22efc0ad41e581fe191c64841df8656042612e8cca81c70424548887f01c60e7c1ce8393070e26f45038a4914ce03fc195889d1142227c42e88fb16c6077c1e284091452079454585ad00d236bc0ad8e25152e04dc54c8a9304ff1b3469f41e590fe0424548839f137a0e74503839314920e1c533889d11322db419585cf03ca2a5c36c8bcf18b234fc54c878b1526097467741e590fe0e4c524839d140e077c2048a29043a102c4f183c502122a441cf89bd070e299c44e889f16c605ec45088fb10ba22645b688a3065603fc07181e51a7e2a4c2a08c051c2a09fc2f9883c83cb28a42f2870d1535077e43f810915220e7c4de839d140e0e4c524838714ce227444f8b63114223ec07f81e501c62a3c3ed81df0fba1bf454b85f30c3a183c70a8d1f15261c7c2f28d3e913b03fc0718dcf1922077c54b41e582122a4443f80e3151e1da43df87bd1a3e18746ae8a29113a077c54b8a9b073e0e741c98387137a281c5248a671c6a2a640f28a8b0b9e31da44eca8f0f7e1ef468f8109152221fc2028a490816278c082861d1aba28a41cf839d070e11544de8a0714ce373c10e88a1113e2174410889d0b3616e42e78a93151604dc034815a913b304c5458a9b0ae70c446ab410990fe2a3c2e28619113a1efc3de85731a3e042422a8c7a913b171444e87ab0d6a21fc30c8d5d1452110c681839d140e08741c38a67073e26f419580e30fba0f142058b8513c6227c07b882115360c446ab8ccb15160974713489d90fe18646ae8a290886340c1ce8a07043a0e1c533839f137a0cac071876d0ed21e2c3cc879b17661f7454c8a9301d20f1412e813706b229b41b841e58d8e1e6423881e48e7303fc5514677875a355a2f2ca290d6a038c2f2847115161b7c3698a071a0e2a622f2ca290d6a038c3418c07044222bc5244573951e1dcc3df87bd0aea143c68f442192460d764428d5683cb357c08ac0ff0ced04364a0889882132a3c3ed87e10f7e1ef430e8d1e81c7038c44e8a0708422a7408489bd153632ac08a810d0e72278c54887810f0a2a7c54b835d18b2077c54583c5080a103c54281e514510cfe36c868e822b29243c187890f0e2a7c5488a97022a0cfc3b886850cd224ac3ec433f94921e1c54b878915221e0c54f8a9d021226f454d8cab0842227450380e3067e084410e8ba914521c8c34a803d0ade2a2406d877c867f29243c38a97153a04543c48a910f062a7c54d833f14521c8c4bf8d6d081218642f28a84867f2a745248787152e045436c8a8b0f122a443c18a9f113a281c08489bd1536038c07487510622355c43e8b53069e0f14667411594921e1c54b878915221e0c54f8a9d021226f454d8cab0842227450380e3022a)) (q (ReplayFast.packedGroup 6 0x67a311c77d17c61acc2a384a885a30ab400a800f05760fec1a38091011a006c04d867113221f0c0e5805708820bfc18182d10df509a61568015001e0aec1fd8347045e32c45698091003619c44c882ff1da501ce1568015001e0aec1fd8623045e32c4569809100e6006c13489911da7072c05946239772188c21a8734970f3a0c5574623801e01d41a38623055a00541fd83a308a6026c04682d9170e033a5dcc015001e0aec1fd87c10c4a1f7c5c5c7270e3e006a5c3c5090a711ff63b687a7033d188e1198b8a83431c9400d419f855a005400782bb07f60d1c4628ef900362b1c33889910f8610640e5877d0f3a1e6c3208623130e067c5c382d9042208cc38f8cb1033e068423487990f3a3b4c30d8bb90336194a39ac7fd0e69068e51187ed143d067e0d1819f0aed261e17a89869da70b6437e8ed31df73bec77f8b390d7e2cea77fc6bb0d8a2d0277dca1b143e1adc50e4ed39da63bd450c4ed39da63a1e3f78e869da7299459f8a83168a1e1c3418e9986563b4c61a4b87855a0fec1a3801505fe0b4c4c3c31f088106862ba81a10af1188e2438622918b0ab400a800f05760fec1a388c5130e08d433582ff0c46123400d871d13220b6c0e58b868c4719ac11a85750d2a188c38e801a930f23141568015001e0aec1fd81c9130e15d431181a118eb264400d4987855a0fec1a38015001e125c287850d0a2231d416c8209038a0bd418f81ab076e072c3be879d088123161568015001e0aec1fd88f7158e0ee43e089870c4602440be80e9022604742ba84690a1e123463a82d9042208bc183891f1df63a6451189d915e6299459f8b491e02168c3c3887d16a602744624e999d323bfc5018a0f1436287c1ee86c31dfa2d941a74eff9dfe3c0678086c50d922baa780cb3b0d8e2bba77fceff0ff6275277fc7fb14c22bbc1ee80691b260d3a77ec7090d053bee55a89bf154a292c55c8ab114121e0c363870918da355a39acb370e6a2cca77cc4830c4615d2137c205041609bc56989949def1f6c28987dc9deb1fcc50f4ef3885a2b5a316c4e50c593bc6080832e9ddf03dc42f8eed97260d3a4f4c4130e461efc3ef42bb87f606043e289e905753bae2e48b4c9dd303fc2af4437886e0ee2773c49112e5078e0f1806302b93b965af8c8c93231f0c4c84ee38e261ebc3e74ee18f8a06041de4ce38dee338a76fc1f3011606ba437c6150fb921461df88510285088e11182151015079e43781e69dbb1fd45a44edb8e9a1a7a76cc22115b61c346358c66995f0d1c337822f195d2b6e3638ada9daf151c5cb8d03039e0724006814a953f08943c3865d06561e5412e8371114e22ac04e882110962a7c33f4ed58f361eaa761c6bb1d853b4e5d2892290871e444214ec38cba1e5412e8c91084e1a7a759c18103593ab630081050a8216746524e6d8eee1a3a2eecdc50bb9216e22e885a99571e6465540278f12009a5ffc78317fd370622e8dc092ff1e1c4bf45bf8f4616fa6a7c7871cd932463c38c9081df03bc6a74bad8a8e2eb2398c5250a521ab2395c72b09ca1cc26dfcdc51b7d252e2d4894a825b0f8c09645dd8a3e177272dc7931d8538463d18e1090b71d8442d42738f4209ca54fc6c1153d38961958e249b771e146dd4e29808a38a25bec74d16f911b622c846c991b1e24646420d8b4e0832703c7851c0d390e0248e5a8acb1e542b247398f121ce271bc0471c6d371e3ca8e42804f041c01349378a3e24da44bc791112d1eee3dd8dc69bff1ddc7594bff8d7e2ffa0f2c78503c9200e22c88029b330f6c6cc49478f12251a6e0c0471b8135ee5848dfe98231e8c6bd43798f460de24cac3f113292b1e1a38ac68b7f16fc6084ea18f063a82641c6b7190538662cf8e1892571e1c4954e238efe388a6aac3391aa9353e19b8d4e98d31ae46344da58cce3692659c04b196537766e58a409bb71e8c7564dcb8e3e37726b1c71b1bb534b66e58a409a3f1e6c6b14a35946a34b2547ca8f1a3d34465878d109d1b01447464e778f8639da48dc053123512b602984ac8957014c2554abd811a2af26f9c5430a8a205446888e7094237ca768c6bf062e0a12714c06300ba38a26adc32b0f1203fc6ad83708ecf32245d287669d8f0eb41a8494b91322284492887112963b1a767c88505093b3615783c09d971c7c3ed4ec9826e169420b4ec78a5e1af425b424b84960d8a762c25d1d892036033806110193b163608e2c9d87127c2d3815910aa215c47f8b530b0a1d3c1a94ec1963e151c5954ebf8cba1ae433d47518d021a0c32d86b50d551636209871f0fc1162e2c6858b099d0d3e1a7875106b12ede35e849f11fe24945db85849d7b0d144944ebb823624a275cc4710ac1131e2cc84c70b253ade36e868e9d6b1b441f04b7d8cb61d845be869285af345c51b42b385660b5a655c6670d5235d427286f1195512a602984a89d6715d42bb803d01ae119a758c40b0c4e1f82757c78704561c3474b4ead8a9e051c2cc49498d7219744a4446d88da11d45ad4eab8fee29a2754c7f113b13a9e5b8869a8e6b1fec55746ef8e6a0a843774e9f89ca3a7a752c5530ef93a8e46b8920841b1e5424f8137041a1a6a750c3e504560d5a634c78518d107262bc85770a1a125a06fc0df039114f6284853c9d3f13bc3154e9d8f820cec1fc83bc9d371fbc5994e998f06) (ReplayFast.packedGroup 6 0x14e4067416b86560d420b1c5cf0b7212a202bc16300ad059e0dd8158824f2c6407f89d080e71fb455a405780ae139403983fb002a003c15681c5002e05ac18f82d905a6338428482330e76059c04d81f3035e270c0934167855a0fec0e28015063e0b4c119820500ae0b642848ce100e6003c00b8305132a07ac06781af02ce049a04ccec515dd015e1fd8015001e0aec15681c500362b1c33887c301320b6437d82f50e7e026415683fb002a003c15d801b132205f402b84ca81330bfc0f78015001e0aec00d86fd07f60714156899102fa026456384190412068459d8ab5143e1dfc18f826f086a0b4c77d8b4114fe0844119865d14c23a6433d41ef8fe208220d6cb39044a297a0cfc6c50efe089c23d8efc833b0dcc3ac836a82c708243f8826f05fe2ad20a2c4a71d49015e1568057068e19bc138820f0596135a02bc347055a19bc138820f04660fec137819f041201cc00a800f057607140d082d900ae07440b181ad095206743728e0317c614f41818d21028a0ea20d6c16300ae074415681c507f6005400782bb0cde09c40cf807303421e8413782090d5e1b940cec38d033a2aac3fd8b1c833b067c15683470cde09c41078211186e23140ce87ed0645067655889d115d60f74545416387f60ab41a3866f04e2083c119819f038a0b643d0832504de19440b184a70d662f8c3b985bf0751058e02b819d068e0ab43378271041e08cc3d083fb064a01cc0e28015001e0aec00b85530efa058c21d83b7016606b40f7812682c7005c6908163029906761568015001e0aec1fd8ce1033a31d202bc2ad038a0fec16c87a104e219bc10487c700e6005400782bb098a33844c3801b0f861bc402b8e030d6615bc2648abc8adf08242b78c37855a0d1c3378271041e08cc5a8c7ed14c115be0cf83fb002a003c15d82ad038a068416c84c519c2006c3788e030dca01cc104826f118a0bfc59d856f1639231650487fb143d13161fd8015001e0aec15683470cde09c41078233033e071416c87a1064a01cc0d08017035606bc09388c508760edc0598be31c061acc1c681670dca131406748c582c23482137c073038a0ab400a800f05760fec00b831f05a608cc462826f086a0e14563812719c206ba137c2ff04dd1d466b68a6e84df32c461b88c507f6005400782bb055a0c7c0cf81c505a608cc03981a117e6084413782d91676298450f8a7f1922226444f8b6d16c62d1c5a8809b016a1064530832b0f222c7456a8b090dfa0d1c00780170f320e7c09389d5034e34341db847b17c61d42658c2ad038a0fec00a807304120c7c16982330fda2c7453080ff195f2754629c39f168d30de1048bb98f8e3a1a4e1c45719d6026a4c3cce10c51231610487fd8f8e07d4743473597260562328c0170da61aac35786f1094e1cf41818d21071a0532311c78f14b115be70186d315de0e346b689d489af0ab40e283fb05b2005418f816b84120bfc0b544cb855a07141fd82d9002a003c15d8987158d0bfe3f6820980e60fec00a800f05760ab40e281a1068e005c17f86fd17162c8459f8b4b09ae32c41698a23040a08241198a650996314c1c38a830f2215bc3b4879907762d1420c86228adf1bf41cf856e8c473a644bf456f950627640a580ff1ada32445798899113e23fc5b1897f168a1b4c61b86af165a12742d0856e8997005400782bb05fe2e2c26544d7801e005415d82ad05fe2e2c26b456f8a8204dc2c244258f1a19741468def00c6362c212456b8ac22e3c648453d8f861cf217fc2ff07f60714156801505b2135e18f84cb9dba2ae217bc2f70e790c8e4ea8d6d15dd0bfe1fd87c10fb50b6e07f89d685a31fb45a341c5802a003c15d83fb01220b44563419f84d632ba04cc01519620c8c04c419b943e335c530407380e60fec5d8814f968e03163f68b4a80e70d1c1568015001e0aec1fd87fd17723b4c03985c9033e1dcc1dd83c1039603140ce819b0afa1eac22984cb0c82193c39a40c580e6172400a800f05760d1c5dc8ed3033e1dcc15683fb07760f040e582d1018a0b640a781c50c820b6c30d8650838b031c0e2416b8fe22ad20a7c3fb00e617240cf8347055a1dcc1dd82d1029e005476983c10396031416c800f05762ee40b581c5157a0b6e7438e46838b172429e86410c36194a062c5c9038a0bd405980c5019a053c0b5c4d7099e1b4c256414f8ade15ac0d74073855a0fec1a3801500e6171446287770ee60eec1e082d10396053c1178cb106460bfc059414f87f6005400782bb055a0d1c03985c5118a1dcc1dd82d103421ddc30d8ed30ffa05ac0a741a1846a068416d416b868e0ab41dd83c103960054320816b038a0bd432880cd016505ae156834705b20b4c1028622829f17140b540739da61ff41a382ad002a003c15d83fb00e6044c2e688c50eee1dcc1dd83c105a2072c4e1814f05b20b4c0d082051df132863c38ca09df31734311816b8dc21eaa0a7c1cb038a0bd405980c502d60ddc0a749c385a20ab41fd801519620e244c3407387f6005400782bb00e62b1c47b82ad07721dcc0be89c31df1311611a87251889270e48f89c30336115a039c073002a0ab418f8ef997721cd2769c5470b6a067a569cf010d86286a0d0c71d034109a61958c8880e70b443fe8347055a0fec039826905b20b4c344820504121b8431187730f52)))) (q (q (q (ReplayFast.packedGroup 6 0x32ac034849d1876236c46a88a316be0dca4e4c317156a1e444ca873a93870e1c53e4995870e29fa2f5cb3b0bd62bba4c8cd39130f0e1c53b473f8eaa1d2439f473b963e1cec462c65716691de6362867a8e770b445a58317156e1de439d8a428ef303fc3ac8749043a0d543bc882b86222d1a3bcc21d05a22d2c3c88a810f1e1e343c5889f10422d8c3bc87fb1aae2d1a3fdcb3d16562d0c57884e9094e16dc36782711836385c4948e7b09162f9a3bcc7550e922d1c39fc70d0d8a360239dc4091a5218743078d110f7a3b2a32bc7f3168d0c5e3f883168a531b4c69f43a996462ba459785bd179d0c5e76e85290f1a0ea418b84998fea2d0218bc3170f1e1fdc24c85a3177e2f3c32b87318fea2cea32bc78d0f161cc43fa86568e6335b4353c7f51639168e3c785238fea2ca224cc4990b7216d42de8b1715d235b459786670d9a1a4c5f38b3304221c8c44083d914750c5e3fb87570eb21d2423483170b36148c2dc85b50b7a2c5c57480ff189635b447e8b2f1146199c3668d3d06aa0f6410883951475148e3c784999646058c2e285cf162a2b9c6b68b2509271b34655431788d21e3c3aa878b0e920c5c5948bcf0f562c9435a86d3044a19fc5738c6b0b450c5e221827702a20d341d184690fee1d543ac8749062e03fc2498b33093209cc59782250d8a204a24cc5550eae1e2c57480691ada16b43648b2f1896199c3668ccf11f235d4424849d0979124e07f85550f1e1e340a8878b1a722f3c24985050a1e19643f081d1078a148c45087f510ba315432b431788d21fdc0a8834d0eaa1d2424c853d1a7e34e45e786b50ca22c745728b19062e01a41128ca30ce331ac33f4651975a39f401e850f06ce31ec09081a50fc112663fb844302a21e2c29e843f8a9e051c2ca8e17002628bc1a2800d0c7a34fc5e786a70d46126424b837b0efa2eb428287c1021e10fc0e343a9888609dc0a8834d075116fe5d6803d1c2e129c2418929183634441a1866f1b3d14a63fb878f0eae1d642f985bf0b3619442948b350c32187c58f867113f914a62cd85f30fee1e3c3c687570eb21d243988b31164616d42de8b1715d203fc7748ca51ada23f41ec8b2f114628ec33385288e63166c2f987570eb217142dc861f162a27cc338c0ff07b63292328cb4b166e16e459645bf8ade3b742f9878d0f16186430f87f5168e195c3d585bf0d9a194232bc7ab16821b4c5774651967617ae6b68b1c8b7f2c6c4fc80ff0b5a0f6c63945978eb21d24763828c8adf1fdc29ec7f5166514a636683550e4620aa1dbcb4316562a047608b1f15e2254c25383b7009e2e5c60885eb0bc61df42ba8577007a38e2291c7590e920d441a982250a45149e6968b488a4b2c9c7308b1a8a4703a40938e61164913a65a18b2b15e230e459e44e796862cac5408ec1163e2bc42d983b71c21137e5c98354898b2c7c4fe862516950f7631286110c4227ba1e1cb2d1cc22c821dbc66f0eee129c2d98953172e304402785e31bfd0dce625835508d2394a058c4711895029e5878b0b01620e74053436987e61f6a19bc03f092d0c961f18b608607205446842f5826e1ce2053ca13014e2c3a137ce4306e1099e12e8cfa84673bc41a7420b9cd2099a0a5c237048a152c23240b18fea2aa2057c2c706c5029e053853d1551029e181853d15522c2c05389c907ba08ca053c0a7015e29cc0588aff0b72173c2e28afb15c62bdc7628d6d160e0c9458140b18fe62c2a057c53d066d029e29e8aa9070e054413b8b0b0a4a029c2918a73065602bc3cc879b160e2bec762813715c630ac32e8b030db213341b4848b00e102be1378a73085a14543c8832b0296106429e8aa904ee1494293858f15f604dc17a8b07064a0dcc58186b50da6089457185a700d235b457b80b104161314057800d039203a413ac15b17263242105c371178a0a22058c525016214a43bc834704ea1aca057cb071616139c05880af09d21df41e1866f05620fbc1de81871caa08ca0a5c15104de106429e8aa904ee149427380b1015e14a43bb877b0eda1dcc1c38a73065610b428a814b15f60bd458386b304ea082c00b83c285eb04dc5858ec518562b8c32e8c571605082e1058274829714940578527029509be29e8aa904de0cac17a426f8a7a2aa413782f5870e29ca137c4df09ce13a429e8aa916161fb458985270a461fcc57f826f13de0f744e480f70f220bd445388ad16a62d7c42e8c9116060c942b78b07076e173c2dc825d15ee2b8c70e8afa8adf137c27384e90a7a2aa458587ed1626149c29187f315fe09bc4f783dd139203dc32b864f03a217cc30c8af70f12385462a8afb1a3e2b8a17ac2f519122bea29ec7f516150c963668324829716442a7814a87bb174c1ee43b78a4a149c5a783b715f5135e10e834e899701ac417881e899309041fa419d84ba0672262c7690ee21494294825304ba366a21dc3331de50bd629285270a5230d41b6836f160e094c09582f487bb07dc2cb43b78b9a17244e48ec515c50dce29280b10a521e6435487310cde09d21b5c22505110cde1c38aa8864b1494294879919750c8e195842315ad0c0e1c98a5485ff0cdc097837085eb1e7c64c42cb844a25fc5b28c0085770894434897e84df07d430f865484671fcc57f4209846208bc39641f38c3e1f720f7c6df107907161ff8bb08343) (ReplayFast.packedGroup 6 0x18a21c4c26304e60e2265dc7271a4532c63c88a7e99331fcc5944389873e0e1c1c44c45988a27f21cac23907292bde00c8930957b004400c801b11d11e2e1fe87da8eab276c57b8a0084e309c4357426384c61d543c887598fea29fa3aac79114d11d263c8878f14ed0e263c889ba84c709cc131838b0712275a294c6d50dbe12aa131c263087f300c55b426384c609cc1c68ea9137d098e13182730eaa1d643c58749071a26fc64c878f157a27342948d3f138a1ad436689d119b210fc1a889cb113e11c46c24cab8f1e2ab2131c273071a098c4df4abd878a0f6c1ec83c7136626dc4de80570f820d043ee8ef70fb6185438f8abc99331e344e94c75821e3aea639c71f1a2131ae63583db078e278a635ca85079e2792622c6150c4e3442620c71b0d2930ee6818578986f2d943404be38c422d9a5d8c3ff07792e560fa86589727006c00c801c971716c42468bbe887f18642a385b1087d2dfe188812c96cf0064008801b12792d76008824696270f141f18bed146d1236248848d161f13c400c801b08c1241600c801b00222412585c3431d792c1e02780530b292c0e6b68a3c95ff2cfc6b68b2095f72c5c30f89f095ef185438f8db29103087444048359b5a20d2058c5ad01612b8e2098bec95af18846a34ad38c320eda563c991155d2b0e57685a7164d2af600c84f1002222e2554c7950f2629da539c5471dae165252accc119a62802509c57d130f1a1c3ec40a79cae163a02bc0a700ad247e0538b8a918b029c738488b814e39ba0f5c0a703d5004605380108033029c00c4865814e34ca409c0a7123d0c7e053831e8037029c00d47fb814e2d72372c0a716fd026e053809a8167029c059465196ce0d422ffc7250486123c34b45df8fba3bdc3ed81f30c1e27bc38f89dc8bb3029c66e8ac3002222e22dfc62507ba0abc4ee437382420722139c373168e0dcc1398a210f222a041c187f5156d139e2ba803d0aed137e30886211a210ede2ba857706ce38ea1b9c791076e0dcc3c78a770b7229e41398a05073a3aaa1dbc37304e61e3c1db85b90716285a1dbc38b04e628641c387f714110ea62d585ad15d10dce13987910f1a1e2c1b9827307520e2c50f43a98f1a1e44139878b06e609cc1c583870fea28221b9ca7d140a0c5e36a87aa84e70ea45a387ed069a0dcc1d488650f1e2cac13985550f221e343ac878b0e920edc27385b1166a0c5c26280f709be217a18bc78b0f1a1e443c7827307520edc59584e70b622cd4297859b04ee0dcc25786e500d22d2c59e86c5069a21942aa8ec116860c5c55b81510eaa1d643a485bf0cfe1cfc33d846914861bf42bd84090fbe03a43b887bd06aa35d4450849d10e234722dfc4af0eb21d244918921114621c41aa84c101d211a42ec44e78f1e09cc1d48b4b06e62cf4362834d10ca1554760843f0c321fcc59a443f8eaa1d643a48575087e15da1dbcb4b0aaa3b045408b2b16862bc42d983b70c3216fc2ba43a9862e0ea455a8791132910fe074846910250ea63f683170f220ea44ca8ab487531e343c8878f062e09cc273837302a20d343c583a9095e1fcc21f85df070e2a0c30c8a788bbf1e2c1a687910f1e1e342738277075212bc21f8ad30eaa1d242ff8e610a8e16d42ba803d092e143c1c38a7b150629e41128c5116b239ac3e085de887f29a45568ab9155e151c2da86190aea10fc328473b879e327a2ffc78f0f22261a273ca7d070e2aca1d4c89d13922a921b9c373168e1fb41d485150f1e0dcc59582730aaa1e443c687590f161d245a584e70c32131459a80f7079e0d4c450885d10be2bc42d983b689cf0ea428a879106e62a043c78b2b0f1a2d0c18b8ab704e619cc3c58b4709ce2cd43fd85b100d21b245df848d0bfe1a1c2cb87d88bff17fc5a345978f7a1efc68844e78c860ea428a878d06e62d0c333878f04e615547608317156e139c35a86cf15e201a439d8a43043a0f342cb473b8eb21d2420487231b86368c3df8d11091a31142bd888b01d200ec108892906aa043c45089fd10ba217a273c3a90a2a1e341b98b43062e2adc13985550f1e1e443c584e700d21b242ffc73b0bfe290c10e85978622165a2ffc4090e46370c6d18be70f7e17fa39dc3c5079a0f3c6d18a4313fa1c8c4f48be70bff123468843a98f1a0dcc5a186670f1e09cc2aa8ec10f222a045958317156e1e2c21a83410efa1f043e187c5169634441d4861711890ea624686670eb215d4620857b0b3616c457880e9166a01a41d489fd0236043c4948c451a42290c095821d172a309a1d4c7590e920f9c0ee8c9e86e70c5c3c68373156609cc3c783a915590dce3c5878d0f221e3c1b98272875316d45e74373870e29f453b86cd07d509ce3c8878d0e7609cc4e182730e761e441b9838714e90dce1b9873b0bfe1b343c7878b075232ac2548d3f0f221cec1398991870e29e21d4c673095e31641d445ff84e61cec3c78791132209cc39d87910bfe35b44e4c38714dd17fe139873b0f220de61c38a7a86e71fcc4e4427393921cec18b878f0f221e343ab87550eb21d245598a69155a2aac07f8273156208946b686c506aa2a94450889f0da616f4253852911f62d8c1bc8aaf0bfe35e439f867b0b562ae44f28a2b0dfa3ba420985f30fbd09ce36682731a7e2aba139c6cd0cce2aac07f87570eb21d242d58273154a)) (q (ReplayFast.packedGroup 6 0x1fd44ea8b41071a30bc53f424b8f823c740ea87dd0fb63bdc30782231e36078438f839915ed078639686f703c1088e15a872d0dee365c0f0c33b07823af4006801701b2092a0eac3f91b2d05ae7078d0714bd058e5e6856f1dba09e40b580690b5a079c07f8789069a15542c6816303c22204071832d0f6e375420e8c9f1132228444f88b110ba20841d88d9502b61fd40698b0916821b0447a844b0516088c12d81d491033c747338b9313f622044ee4b9380d216b43c48d99043a2a763fa8a408b1b15543fa85ea84f305ac2b78edd04f2365c1e4c555079216345e643c9878a2e4c44d80e316de0f2430f81f31b461f843df88c18e4228d244dc3c50f823c7478f458d8aaa226c54e80e31726163442c861f03e61f843df88c097271c8c120844d17da1fec34a87bd0f7e385a54ec7c115271f6c3ee860f11831fd46b1489b88220fe420780e30b1a21663fa89fa8b1b10740ed8e1f10b21fd44608a93148109e613c8bcc879728c448f8e6e84f33c040b5889b1b2e1cc42b78edd08e209e41e287f5153a038c1e583c913f6290430f81f3089a21942c687bf172531b63de87bf13dd113630e87270fc109e6238878500d215bc3fa8a9d01c609e44fd861f082207cc3f087bf0dfa3774186822118da2b6a13cc42303b603e470f885510ae21645b68b5f013a230421d8d6104f2113254ec5ad0f820fe478e87dd13f617cc07c8d7d1c3d226e6cb83810eb1213e39389169053106472387c106763a741dd87dd0fb63bdc2f486f7122d177e6688a6d125505ae2b78edd0aaa3c640f3816b0ce6058c09f838d0ad71fd43c48a7f1682108c1958cd1114e2d4c5b08e1b020a34b452089fb0c3e0f6e20987e082c7058c5e7416b83ce05ac5e641e7878e20a41ed416b827e0e347808789069a190c3fa89a715aa29fc59d819b08460cac238892b02d6226c44c889f0ec2198432f8b6d11622d8c4218323153a096437e81e714821e2c07183af07620a8c0db80d31112213c40581410b3e15aa0f3c25912562d54460889f1042228447d847115aa2c244d38789061a1c5456d844d00c2019c0d98e4303ce35ec07985f90ac50f6e1e283db07b2177a78fc7db0fba3bdc38d860f13de0f7c51a427f84fe3aea78ccf19027d3c6e51283ab0f821e2c3ae8ef70e3e3c6a78ec61f00093c6e3078d489e330e646cbc7f514c123d60348c291516227c2258d9683c301a456886c111e907560ea81e09e2f0ebc78ac20104c9058e0b184929e2711a42b14f1180d20a2a476c06300d223b276ec7f11db93c3e11b82450039116e22d845f0d353c1e32e86bb1b0135f66be8856892b00e424a4d419a8227f2428c04710a121fe3138f06906332f46bf815a80430084418475d8fba1f0443f474b8e961d7222cc45f08b21a0456648298f82038a24dc829093601c406384cc8d3b0bbc34e4f0d8e4e351a783c7210fbd2fae31386151a8d00163e0800486b30c3410e844d17d60d620bcc5430a8a05e266fca7f148217663e08f0700ae1e741a08cdf176206042ec4f0b88ee1572784c6270c2a2bda783c6271dcb1c9c3ef4eab96a63b9227fc3311d55117622e84591582312c4e044f989f213fc33e4e998ee61f143e18e988297121c60f814b0af13c1608b8bd69c1b1e240798bd11c1905ae404816a9de31b543378ef09da309747684ef39de632f2781c0671c853bce46584a2988319a46204b7b8a922dea71ece3d177d07fe0ff8264981f041c23d8c0f1de53be6083847b1de62e3c2ae4eab81e63aaa779c107083d38363c480f31c193bc613586ae9d833b0429e4e1b87b22e12341c79b1cc215e424384ab169e16540e78e1a8cfb19f43a686829daf1e1c54e45bf87fa1f043bd85490a963af42df82af0fbe1c9c4f74ebd87763af41e04ed38a1e1cb2767c6d911bd3b1e3508a2b1ba624b410e8ece9d831fdc7414ebd8396061a2b5c789020e11ec2b54ebb895239aa755c545194933e612e8cf89d53097421d4cb78ede32da314c2270c5132de194877b196e0dba5f1c61117c5252612e89489d4b04145b04e99891a15ea743c039092d39ae3cc86cd1cd50c0e18184a29ce31b04578453d8a7a2aba102c6af0d5208141804e6f8e3e006400888ba9cd7199c71086af001e08146384e678e461e2a72bc36d06de04ec721462988f619fa0d3c08f035e069c02085e90c51394e51e84711461110605184409c8f108c20e8a669b17362c1b14d9f9b3e2c7a71dc245046e24a20e4c1c9007e15e271cc22b069d317e3c28c5e9c471fcc577406f80de121c36e84d29c3b045c4944a13959e284a70bc01109290436196810c8ca31e1c3af875b0ca138461fe8a249c0b1fcc4fd4ad78fe629022f7c61115ad154e2f78552846708cc1988e6698d7197435d8e2296eb2a146358b749c071fcc5304dff8fe600726d6c55517f1367e3c28b3c821b0434600478b8f821e2a645c78916a62d7c6454d9b808e012c2c34d8b846e091448a4cc78c0204146634d859c0a0a8a119c223046535a63198c769a6714746b44997808e012c65e8996846708cc1a84d21971e0d3a5d4c7bd175109c633782708c47098c3114d1d8c422bda67dca45080e27fa675c40917d92bde008801b15ed082e024820a8bb313c42ec43898a5612da139c70f01060b02131c2730712275c131879119c30e1454046298a1a) (ReplayFast.packedGroup 6 0x1d7206fc3410f8218941ff88150fbe0eec06f8ce305f20dea335c7170e0e239a1bfc7c314190a3e36d87990cce3ad46ba86a9051e0dfa2f1c85502b5035e3ce8547160e0d04255868317562d3c60880d70bc61f145df84e70efa19ac2304b8b8a8e306c5068b8a9a571af435f8a0e99631fd465880ae9a0f03dc5494cf9823e044400e4ce78b6a1e6c5394ccf8b6a151c5a78c1109c6178c71e4c0f821638725f1c4870dba21dc7828e2e8933124408b857c82c31cdc35e869a827f00fc23040d381a6300a086c7b70219034e09f83a101a604fc0b0844319422f3c24c437f8de213b20b0cbe3027e0dfc0698d9708863b0465086991dba079c1c68ae7095605845f486730fea04f61318a7f15de2ca4211825d19a21b0424f88a711562d4c4258edb02792b9e30c8c590eda3baa3f8c48d0ae9034e0698730827b0cac30c8e1b16c234b40748c0e81a704fc1d08be3027e0dfc6cb87f1199e0e345f484431d8232843fa80d303ce2d22069c4431d8204f428a8e470f6e0cb43c382251802226445883af0762098c5b68dfb113e20846de8b49161229fc5a086190b1e1e84621889d04aa034c0db8aef1e02337c32f8ae7051a0c5618683151b092b9e0308f02827b110c760822516922c2456a8a7f168218643e081c508460cac495889d16b21f741db89fb1132227c5778f010dfa0ff42a38b6d02f62d8c5208b290f42353476b813d08ea2b9a667c7f117c604fc6cb838d0fea333c50f4cdf8f0e043429f81fa999f110c7608ccf169229fc0f385de999f108c53f41618f362eb40b08baa86ff0dfc1318cc7815e1a9a1bfcbe306fe295a650c5d31d810c5e3cc831698bf151c5d6879b1a7e14a46814c5b821e046c4984be397c6300a607cacf16b12f8e1cc813e9783143c2ba424b8f3a092a5dbc9370b012ec602580490d3d0dfe5d8879106fe2ec43c88bb713720e345234bb797621e441cc838113752ec63fa80af168d0dfe53189d706fe2a025c9c1b701a62142543c38b148d10962128a5a94d72a1c3db8a6a8aa703942a94b6f86661edc78b843a93d315042b148ed87fe0ff44ee47578a821d5a380c51b11d90086022802085971e1c16546ef8e021bba4b5c79513d116762ce896a92b316744ac47578eae37ca573c7971cad07ee3c381fa8ecf1e5c3b348ed808a23b21acc3d906b10436131810c9137399c44d4aa387fe337a05bc785181d008605b802088bf117c67342bb8f0e0aea54fc793176d1bbe3dc86ee953b098c5e04a9384c62a8a2ecc3ff0bb10cc61988e0c8c531e1431449e98d7633e24b5c789198d25663c78d6892931e5c4a447558a261d5217ac79705e924d61128ca084cf1e3413348f58d822a7a46ec2631ab522063bf8efc90c31e24774485b8d9a333a39cc2630e7121660258d329087172c46e48158f822ec23fdc61513d11e86131896a8b1f098c4ac458d8f323bc22b5c61917c509c63d082708a4f19cc29343698f820da22a2c5111d0d106e3b08562872b0fe4708424b8f422d0a057c545015e092c36d856f1dba34fc20d42798e461fec1ca424b8e62151476e80af0ade16342c7838b049634fc36f86d515d9092e2b780af074215ac0f382790b9e34bc593824b14f915ae4e9856b1389163e2b781e7015e0e2c2c788590f3616e469f85290daa205453e458d8ade3b742a280af1086163469f86df179916362b780af0837106c2c681e710b3148c125875890871a642b78edd0a8a079c25784710956163c0c9890108361d6470c85230f3616e440ac4710326229c07f878516c2210c450812b11f6165429f80b08b1f02bc2c6c3a1027d15ae2e78d2e83e710440f94545815e1fd41cb8a60884b384478d441b871602ba13cca6f15ce092e21182f484470cac69e41d58b3e317a0b1c381140902be0578be882471f041fe878b089a1c7c3ee860f1b6502be2b78edd0886058c1258151015e316468f8c5b0db21dac3ce83a310c2048c1e2889b03e62dba091ca9307f2104407188590a462a740ed830d08361d62057c56f02c63b7412585cf1a5e1f1c77d80af0f12079c09180e30f6e10741968dd50e62226444f8225116236f45b187f5117e269c5848b4105761974375810d0c5219fc2a1854508ee239c26e8815126a0a7438c41238ade3b7405781e7049603fc3c4834d02c6173c6978efb095e1f0478e87f5134e2c2456a8b3b1682066c4fd8c2903b6228444f88fb10422d8c4bf86fd0fb21e2c2f98a411c2a0c341ac87e5084902be76e856f02c6173c697824b02a23bec2aa80af01c610743db856f0b9e34bc2578d970e621e140918a9d081e0e043fa89a7168229fc32e833304ba30d445388ab013a211c410884b0c5214fc2a0885b1ace2ca410b8dcd093a1e6c2ca867f05121bf42c7846900aa1f84326858a82470c3420e856f0fea2d040ea88590c3e10443f086fd1a56048a0eac1db128a048e1c08a7e815f1f0478e81d50fba1f6c77b860f04463c6c19d81e10e3e00640088ebd024602ba125cedd0ade058c2e78d2f049631643ce86730ade04fc1cc8d9703ce15aa125cedd0ade058c2e78d2f0496038c20e8f190f120cb439882250fea30044ea8b4111320e345b68c3514fd092e78e824b03ce1cc413c8859044a04141a7889f16c61fd45208b410f161bf44bf427990b208740f38105069e227c410821d061a))) (q (q (ReplayFast.packedGroup 6 0x1a0e2f985228c6303e43c08e88879728c439383ca8a03066428087ce898f166426384aa8c472cbc5748d6d143117f61158c668bb317f478545bf86560cb453345a39ac62cea2b7c6bf18c5149e61a8e411ac9148e1968ca48a230874545436786ce1c845f344958c622112225c5430abd111e36282210509084e10982571aa9111630081968847147c17041b58b4215fc4cb8d7f1b29059e0da816687bf2b644d58b0d1a2213cc5de43c981fe088c2d08359826e1cd2191c89911fe250a170c51d18ee2be2159c5ed1785046608c824506c50a4e37c82f8851f2a542b142798c5e250a0f9c33915bd079e3df801882471f0c09141e18f863b320edc511092906964be869082c7004c0058930827b0db41b7826104be324a086c7630d01035e0668c0281a7172436f87aa805f172436c802e819b15bc76e80d3019a037c06b83810b7d037e2e786190ace1dcc3de87bf018f139c2ba8483161d01c62e486d9005e246c62b402f890e134c26680c700e200c40178e2e81a715bc066813d04c602bc76e87f501a62b9c58e40d38fea03342e78edd027a098c05780d3078a037c36f838b1a7e1eac3b68b1d176603a408683ff1c8e2cec53f8b290f0e04dc549410d81a62cec53f8b2913f61e1c0b140df8fea03342e78edd1a5e04f413180af01a60d341e28efb0336287c58e8b3b168218643c3865d03f614fc3b9810d16b2145437e83ff12fe27ec49180f701bd04f66cb813d019a3b7444e80d3072e0e040f983f9081e14543fa8b41143e29fc4fd8a4103b6251209ecd970702035e65886a6819b300c064cedd01a6054406482b3019a16d406b838b1c4e0c5c25540d78b6a0e2c62f40cd8ade03240f386db027a188c25482b301ae3b7406984430b8a1864147827907161eac18a876d0ace2d645d985750e421a340f08415034a194c32c862f0a76031c066829304a61fd45778b2914c229fc5a085a7026e0c8c24f8cf283cf15bc09e82b30192035c76e80d30b8a0e2c18b81e10a2a1edc3fa8b291676298453f8b41026e1e1c0f3832b0cba2a4c3b380e90a7e2eca0f0c38b1e3a1d643fa8aef165229844fd85a7026e0782159c0c9027a11143c88cc683c3076c07b8a9c82c704dc44b413d872e0322091c6f70781032676e8123019204f40b181e11429058e057816304c6280a09ec0c902463b7409e81e18ade071e2da8d3f0c322efc18a8986827b16fc0698edd019215bc1e486a6819304f40698edd01ae048c0648c1682c702bc3c881628193054422185b9038e280c13180af019228520e3c5b905c20e0450a8a050f2202ba064c359019104f62b781231dba034c0a884430b7204f41ef81e10193151c5d68e7d0c320edc273857509ca31ec28785450a0a1f840d28121038e105400b8e81014a032415943df8b720e0465886a705c3151c5d68e7d0c3215d41af8bb4827b0544221813d07be07863fa85eb14c104f678e87c107f20e042b387dd1dee1f6c658860f129e1c7c0f041239dba034c09182e10a2a2fa4221813d1d810f1e2b88c14827b111c21187f50b8a186418a8b590e36159c1e28bcf0ce629845a08de3027a15243ce85750d0e1eaa18ac7730f7a1efc3f842e197d20b842df856f0f823c745ac889b179a1f1c03487f514c22ca44fd85270b4e076c07b821d0e2d0b863e083f90ade159c1e487dd1dee1f6c30781358e36253a091c0d71dba034c0918515179a15bc5f484470f6e01a478084230b8a186429185a70fea298459d89a71612066c1e3832d19be1e1c600865f0cc22264450889f1162217441083af051a0b8418a844b026a0572223cbcd0ade108c1c081f30fea287c5948a7f13f601a42d3813703b632a402c442593e6278476289f883e717140f987731c01108e3fa85a3015e2c7220ec0f70e2d048e091841d0ade0d663e0856707fa3c743fa8a1f14c22cec4fd8a410f0e076c07b8358883b1f041fc8123038a3bdc3ed87dd0c2207843fa8dca8247048c31180af142a295c2ec8ae482470e043a48cc681af108c22380d681bf228c1a740d781a63b7420e85150246054422180df084a16fc1d185470b6a1e6c3e083411742199c25580d70c322e2a2dfccc704c6365a06fc0d31dba107428a8151088610941d18419024610943118cc70f8205443ce834101be15bc224c5c50c322d643d587210e361a145098b9f118911165438263015e1112091c4230246111e3fa838b14fd11161c58a74824705442218123084a11145288263015e0f7c572444582a2048c21284430fee1f8c222844707be02bc52b8b19142a2c5c11286c700d23c7414689f110fa03dc5a9834e87bf1f042da854715a61e6c3d583a30682333c5d086a30955048e3fa8aef07be10943f180af08921fd43fb8423083a1064530870702462a8c03485d90d0616fc2d380f719ae1c5a2eccb19044a1762383c3df0fea1f8c2128a61015e111c2248cc10bb2071450f80690e0e169c38b80f713f51c5e642834e8e0f01a459289f30f0e2b6c07b8d5110f917662218a1517e62c5476080690b4e3c746cc89f0884b108c1c083f910510f7e2118419078a176431180af08860f7c0f38ec087bf05441ef8a610ffe10921efc3d907be291c52b80df13bd176621183811051037e3ce85d901bd048e50c8123140116fe3e089dd13ea16fc2e28ad28d0728e459183fd0c32) (ReplayFast.packedGroup 6 0x1c346034c63886a0d041dd4c5f88123b2a626c4091b85309e6008a5f078a1f7447387e117c62a6439383cd147d130e68184c309552fde2058bf70fb9306e3e083f30fb9305e15a83ab07fa1d7260ac32d07a20d42608c39f1685300e19683b2883b16bc034841c980317841c98b4291c70c444714bf78fc21c845f149058c3a183c5f18e49120903be0b880ee90b3128c42c88cb04b236ba02dc05b00592fa6307890483ab075469d4b458fda2d125f1c7bf0f7a24125e9c7f316812f363308255053a080a2f0c0d7156507ae1fd81eb03550c0e65c8cda837306e40b381bf01de15642f08b5a8263160c2c0813106052f0e0ee841c976b32cc12e88509753199c6264ba18d862ad243ccc1b1d810bbe0988ef283ff17b463c4025826e03fc195826311e623f45b688ff1146209c1348371197a0d540ad815902ce0bbc72c8025017601b404f849f10f207fa5c3c263065a36c25acc21d06220d5c5fb82c086db1edc1d888bf02de05c4687414186e20db40dd8140953f16fc1a8406f97c61b740378c1d0462118a39ac5df12562c9c39a8898953b04dc68341cf839e28aa43bc4f10036004400c846108ca15d227ec715058213f433e427b8ee61efc3de857b087a004424b41ff84f607fa40ac3c506a20d3c19680f7150a0ffc4f2456d80ce0e2618c828a838f071c5c38619062a1f642b687210e361a1c3eb8c191a8d071e5c38877154a2ad41c48a090d92283430c81c7153a0c545568cab0f562f3c1af8b590f3a2acc525872314d21cdc12e849f1d8d0e2643b8aa5156a0e2c5348bcf15661cdc5c386bd072e283430c81c707422a7452580e9155a1eac4df83c50656127c09b85a7153e396c40a88d303a211a41c4865890ef21dc3bb86690bde3baa43bc48711be21dc38d80dd0bde15f25c5ca2b1ba62e2610e82848ce3197423887850d8e19c46164b819cce28aa2c4c58909512c3e07b8ec88b171e1c5c041cf8e3e3c320a6c1cf0b160532137c3331bda09ba573c0fd1a092b7e3608f10901b17242e78e9e8d3f127c360825d0656098c1a88899113e2db44928821186a0dc434f8c2d086610c409d866510191f9e3f3894095a7098c32e86bb1d4e25fa551ccfd15092a56648889f16c6208436382250f0e19747618c2d096219fa509c38b14d120263c3880906ad0cf619e8bd287ef0fdc4f24a0d976618643b68a130f55261e46388ee92fb18cc2c346e1843a0cac12e8cc9184d09fe5e783870b8a09fa346c6111a391636196822b079a0d4221bc09b19c507ae1fd81eb055210da224c7710ee61ef46f385ef0e4215ec06e869487b718941ed424f9456374c6c7422f81f23b220a2c0170cde051206fc0ff01ee2aac31289e481bb2adc55a8845156a08bc55880dd1412037c1e28361149600ec0748211049e26fc038834f154a2264450889f14ce217441086e113ca048442f80db155e11242e286190629093e1178ab10b9a3b04127868d0d1220543d542cf930e2a92117c0dd06c200ec33980df04920b3c740822f1d8205a4127c5c50c321f643de87bf02ca31ec6a3422f8242104c0b440dd956e0374117823101be0f141b08a4b01d208441a7889f16c6163455785c5049d16361b08a4b071629a4195826301be037411783a1137e03a41e28211069e227c5b188a110ba22645b68a2b04622ac40fe827713022a9c55a8eaf156616344be84a7155a04dc13485a502b605641b882ef02ce02ec734826492fb037400b83610076292c06f83a1024203a41e28211069e227c5b1823115a62ac2127ca2b15622ad475783171565037606e816980e62ae206ecab701be00ec48a80dd059e2ad406f83c506c2292c108829112fa03a41a788a110ba043c4f2810b137e1f643b487ab0b6a17141c5816881bb2adc06f836100762454087824f082a2ad44be87c101ba1f643468a950ae9037e06f8ab482d32abc5348ec91559037e0b48aa5156e1fb455c80df1d25261e44e8ab2923f25ac3a08c2e82d32adc0b488448dc300ec1088113021e26fc48a8d57046a374a0b4c169141a15b63ee87db1dee184438d8d4682d312bc1b0803b04222ac45518249049a3a0410381690f4a1b843f68ab9113615b431086111752351a44dc7e10fba1efc48f416994121b0c5258787095e03a40b4811300ae26fc1d18a85065a0d5444f882116c6355c42286250e8a25fc33e8ab308d2226c1384169949603a40908169071a29a46488899124a261c3d54aa385222a8a569c361149600ec0878915045e28ac7578ab30b1a12a42da831695471fb455c8e93153b159c2e287690f552a562e28e92950f16d425441e181b2036c0f04a678f321e743cd8ab314d22ab409b87f6941b1ef43df8d470c421c843f0499786ae24743b18778930f1e643ce8ab304ce29a24bec6191d25251627184ef0e59239e3e087dc913712a444bc5b5177d21163f68ab890531f0c75e44db8b622efa0eac4db03a920563b686190ae9111e18884468fff171430c8b590ee615d23fbc92516da1cdc35f825d17110fd608883f48fe32ac4515822114110916122823708c91e8660f8237048a118a0dec1bd0f411f8e112828c88df017c23784c08c27184c75947df8e4e31ca3acc5130e5d1d263098dd88e6b2db413447078b8a15d237cc22b1d7d0d661ac8b608d4f08b473246a3826e2a72342c4b11979)) (q (ReplayFast.packedGroup 6 0x242445d857f1261010e4e180150016004c00e80150026002c4d6804f0e020e7c49888e50ace0144029804311760f8402681ad1d8a24242c883930c76134448584f10e361c7449988d906221b82026c0150026002c4d68701073e24c44728043117601a42b3836500a202ac05480a100a623a424b8393121635b45ec8ce7121204dc2d3827501d203dc2be861b11d5010e4d68701073e002c00a801311ca0144029804311d209fc336889d0935010e2b3800b002a004c4d6804d0e020e7c49880ab01520284029898f0086347c01786d912122f6426983930b421504234890b18961e24012427f8ace0054009800b135a274c13386fd124e02744bf8393121506b613f81ac8f432ea40d64145828a06b234cc7a10359131e34c84c686cf0d9c0d644258d32109218bc3170359269669781ac8297052c0d64205840a06b24d0cebb0359124e24981ac933339ac0d6427184e206b241fc83f0359262e34c8efe930b1a6477d498398e206b24bbccf7035925be6ba81ac92cf2f9c0d6485b90b606b244ec89d0359254e71081ac927f36940d6479f9bf206b2276c4ed03591e666b881ac8e7734e40d646e3987e06b236bcc1f03591b565ee81ac8da730e40d646d192a606b2367cbcf035909b613681ac84d709ac0d644a7894e06b2337c66f03591a9635281ac8d9b1b340d646b38f3e06b2357c79903591ab636881ac8d571b540d646a98dae06b2336c6d30359199e36781ac8bc31acc0d6456d8d5a06b2292c6ab0359133e35781ac89831aa40d644ad8cda06b2255c6670359100e34c84ac86e71a6425541638d321b8a028c0150016004c4e1896f00a215b42924051802a0dcc4d685d302c6004c00585c5127e035c4c185b9133215042b381370b36133c4c580510a2e144c03484c1134211c46b6878512ee2e4407480f911d607d420181ae8aff0054009800b127e035c4c189ad073a0e4c4b78977098215fa2b6c0130152138c1b980510a12144c4d6865903ea061c005801511d60744027839f02c6193c267898b0ace014c03486410f362eac583893f0ef61dcc1c9845308aa16b407c8977077a0cac3c4873b1511133e1b980510a12143c4d68053009a173c2674373802a002c00983731279130625789ad0ace0d9402982771d8a39ac4d243738fe626a2028c051138625ba028c0150016004c29289a909ca26b405580a90142014c02880150016004c39e89f9098215b44d287990d661b4c3668777131626842f08163130a259c1c989771ada2f6472a8372930b1ea44d64967802a002c0098a0c8adb26b44b389ad0ace0054005801313a6268436c898b1d8a266426885b9141913464d685671d8a26643cd825d00a626144c780150016013c0098bab127e16b41c9897701fe134443d8adf0ada0c2c69b44d18ace02ac05480a116da10ec3f68cb506d226c2260c9a90156139439e89f909c626b42b3805300a2005435681ad09a2262c2f081631d8a274c4cc89a10f361eac4d685671d8a26643cd80690152014c00a800b009e004c2cd85b9127a18fc29785990eee39b43488469042213046a2873489a302ac272873d00a6014435681ad135213444d089d38ace097474a8927013a24b45d289ad015602a4050843b196a0da44d88bff13a5134602989a9009a00540058013090a134429a8a0d8fe624f24fcc05300a21ad435f86ad1349270e00a800b0026270c29243e18d6a26b402980510d821b1c4d289a10f320f824e9c39312ed259e1cf896693870e744d649a38b162d94757497b8bee112a482c3cf1d49142e285853a8e6b01a4676441f81f6107a380c0150026002c292456792f6035c2b389828bc30e7c4d6457f9ada26822b3c3871359149606b89148133275450f8b29013229fa261c0d903fd113647d8562835b035c5598c11035a2d0a0dcc3e70c0e322a0d6cb41168a17845e98b3113a6300452f81ad16360e1c30c8a7d1836309c54c81b90eda1da464b8bb30ace04dc02c80e90812229c51f8b53069e08741ce8a1c83732f4c59881ad163617141ce8a1d13a611345768069070e18643d581b90afe2b0c53e813718362a646138c0114be10b467f873501d2283459c444d835a2f4c5988b1b070e18642e287ab037215fc256839d143a306c54c8c2714fa274c6008a5f005e10b439a8b3883732f4c5988b1b0b8a2c9c29284db0a8e130a0d6cbd316623004482839d070e287453e8b4113462c9c64b8d3f1a3e1c0435a8b39035a2f8c0dc84090899268e1c38a7d073a28744e98c0114be03fc3c48b05134616842a080251c2a17cc60d8c27153235ac5b04701920a2f4c598839d1682173c1c38a7d143a300462c87ab16723bec0d689c30372102462f8be90fb906e66008a5f0f12274c07f8c91113e2d8c6d4886d1042228442e889916da0cac5e98263160a2b444d18a3f18e61c34223831108ee11ec6c08dcd04b20a343ad876100c634340dc87010fca1d1a4e1c61d1dee1154609490593862f4c5988aed1802297c4e9839d143a35b459c890500d216b425580ff0f120cac63c8b27192e16e45b08c9f113222845b6885d02b604ac2ca853f11f6300452f8d6d167216b45828ad110c2312c2f9847318362fdc54c89f903b23492482cbd316620f144828c2698f3274c6008a5f01fe1e2458289a3004a397c70a85f3184d31ce6008a5f147e) (q (ReplayFast.packedGroup 6 0xd34339819b0f122c244d3803f191e2a5444c889f16da20845b1862900ad00fe50f898b069a19cc0cd8b09134e03cc03380751256226401f889e80cf097432e832b0f12098c47a84710ce219fc033891912462db4492888519a2252461781bb05ca33c40a04075820e287c12e898b0cba0cac1a6867303361e241318b09134e01d44108b63109630bc1b5805712fe19fc2ab896b057202f445386e909f6211c03587c9105a230c38c4075820e287c4c5865d06560d34339819b0f12098c58489a71156334402b887b10fa249404e896b0aae1f9a02bc25d0656098c1b88cd1037630bc1b582e5017a132a01fca1f16da3344492896b05e20974195826306e206ec4c5865d069a19cc0cd87891612269c56a882116c630bc1b5897f0cfe155c05e84fb0f66250201cc25d0cba0cac3c4826301fe23746478ec3199604dc0998899113e1284492882111a20b9c1b58063102d00d654d811f156a00d401c8cf5168d00e601c8b49007e070c5a38387073e0e7453f805700ea16d42e487a70f5212a404c866f12dd015e3c1834d002e1bf4074812116c2015c5aa87590e5e2544284850f0ace2ee42b48b9480eb01d42a48dd90a26143c2be4075887a15dc6ec872f055a136a01ccb49007e00e400e854b011607ac6ec87290e5e1f1412883c1077a29fc16282c70592106404d845307ea29845a3839f073a32bc038818500ea18340d041eb8a96144c287843d0aea03a408781110216166c4fd8a6113aa0f9c3c18b47070e225c2e28a7f16522ccc0ee83588397005c15680571d79070e1f383e513f6015c52041858f06293c00589fb07ce03dc5498137165218ec74d41838b96058a08fca9b156a00d401f84d0811700740c280d908cd00fe01c84ef0dea1bcc37b8ce3083200fc2d18ddd195e318c53f80ad14c2022c1f181c513f503962a386b30ef902b61c98b4681170cac2c5889916da09a40f5403f8072338c20c81230dee1bd46318a7f0de613bc5a48b47195e05441c98a610f0600fc00e8ebd00ae0e74520872b143e01c41f28aef00d22ee471281ac807f1e0c0bf80e513f61df407b83e70f362a4c09b8b2880730d1c1a4801c806b1bf455a82b1006a1bd46318a7f015a0f041dc877b0676298408f8b4901162d2455a8b470fde2ccc2e2857908a2124401f803905a61caa08fc0350dea0ac405683c10676298455a83b9087210646318a7f0f2213bc2d18ddd09121e1c321863f168e32bc0e289fb07c603dc5b08a93113204dc5b68b290b6a32da056cab5056200d4277800d023e1c7c1f48183030e02b405181c303960c9c5a34489966618644734327956a115c1ce83268307189408d818287d313bc08f8ddd0b461c6c00686fd08d212240e284ef13f620a4194833b14c21e1c11583e310d219f47808b4706430e7450f411f8dea318c53f86fd1692179c53087830656047c2348491007e00e42448b3b0e560b4c18f832113f6287c0cd83e71e020d445b2867c823f1bf437a8c6314fe2d242f38a610116003408f81830c362ee20f5cb290a8e2d1c3cd877c830725cc76f8436823f13bc414877b12e615e431685c5168d022e3c184ef001a046c01e89fb10520f9c3bd81eb16aa25442b38b46806b0ac455a84d101160ee424b80350076047c27181830ada1cba08fc2b1156a134404583b90b32179c5308497023600341598dd90a120bec5a4811b13f60f9c1f486fd023e2d1a2ccc5130b31125e1dc83e9092e1dec4b9843d0b3317a46ec449787761dcc24b408b8bce298420c809b086a16644fd811b01163b7c30985131bb1179e007800d067633e41b18f0f047e1caa2ccca7f07d22d2437e878307ce2d1c65780f716c22a4c5aa813712a22ca42a385668aff0e7c4ea456d89d60b4a158cab50dee0ac4268cc1b0c4218446ec42b18dee2ad417d82b109a2144c3a444d182361bdc1f48b491dbe25cc04d8ee11bb2145c3fe81ae87d31244287872885f70e1c5a342b193f62d2437b800f001a1bf455a8b4709a212442b68a410eb21cbc15883e9112e138c28480ad05f6061c320857f023f166408f8a608b33045c4ea8897165229fc3c181eb11422d5442e8951161e159c59985690c9d15fe74c8973077915b62488a7f0dee1bf439283931bb229842a4878307ce159c4aa88a303d615ec3068bb88acf1ebc3e78bb90be61c1a268cb4716921bdc39587290552144c2848bb90b8a134432c41eb81d22d82005c00b03d509160058244886f002c21b413f801604fa037c00b00dd052e005814a89e3002c45c418580160612275c00b10251186005846089c3002c27544658016119226dc00b0d610c7e005831e89af002c27044d3801628ba268c00b0dc9026e005809a8937002c5eb40b3801602ca24bc43d1bb21ca42f38ba688cf10f46ec436d87a60db220bc4ab0d9a1a4a1f0c61909b50c0e1f184d684ff01a4181815a815709ac2b640a9881618946068de50fc1029e023884c814303dc20b405387f2239a028c0f7009f0f9c5b04043814e165200ac00b0f6e10b4199846508ce118c5b689570876016461a8c8904a604ac2f089090b321ccc31787ea8027181c3c0810507ce004c1ab88a116aa23ec4a8874b0f9d004e3af87651035002e00a80130016007400a80130016010c506404d985a3aac43e4043935a00540058013008616e42e285cf0ba6) (ReplayFast.packedGroup 6 0x271c46d88d51146027464880e901ee15e44f68469032a2204588448189b6271c1708a1108462b840348a7106562afc26c898d0a3e147428d82630b4e04dc2c389071206209c5d2884902b60dc425c84bf01fe03b407d82550d8e2324240442394e2136c4e382e1142202bc357851f0a3a098c44e8af501fe1cec57c84230b4231dc026890718b2228c6488b008847136c4e385ab01fe1e2419582e11422098c57c8423026e191c4838355104e2e9472c44278b9e01321edc92b084e25aa057c0af0fda2c22057cb0d162202bc2cd83db06e62b8427189c70b5e16b42d3804d15ea2be43cd8547175a340c06b8387154d0f6e1ed84e3961a136e1cf849b81ae2a9a1edc0af0b362c3458889c707b6126c41e87ab01ae2be43ce8aa70b4229c41ce8af5142201c42718b0089372c34290851d04c61ad436f86d914222c2458087870cba2b4c112849b0dfa1c3449689271466228c04e878b0cfe2a34234832d0ffe0d5407f8af487b702bc5868b110a421474131804d0b56169457a8af903de20f468f8a110d6a2c0458487870cba2b4c112849b0dfa1c344968a3311460f6c3c589ed03ce2a32057cb1109b62bd40578a11161a0b8606b839d154d02be131851f09f60b844808b5f120e228c57c85410f122c340578aa7073e271c07f88610be6306c546832d1baa30f41aa83c5146608943f08723160113ee58682630a1213ec586851d070e0e7c68f8a71138e2c0407f8ec28a132c34290851d0a36098c57086c10a120e7c4e38069097e234c49286a104ba0e1c5384509961a098c27dc0af154d136e58884db009a1fcc58444e38656148428e8ad30a4e1bf421683690a29136e586851f0a42098c30c80d7154e306c1c38a8d14e21edc21687eb12c22e94668839d142113461d6819a89970f8c2c5449b8a3a148434d4497913a2a1c3d5432986520cb43be87c50a2911263df87bd091a1122248c15f02b606cc428447d890e172c24d400f802e003c09044678b4e357221cc89916da10ea210c893064d0fd627a847d130e14ca1f4c7330bc10ea636e8b68868704143038ca4863f12ac3be400b863e13ac161817d00150cfe3c18bfc864f20741ab42e78d5e19bc5cf81ca809b3a14026414b8d3204440a5404d8a7a2cd4026839314b50b961108d3a858f108463342b98b661b42026c04d16690ac62b580c684ff07cc1b6406f8b9601ba0f5c66f03d5099621d805904ca04bc6e441eb84960d0c3be41e7865a0f3c1a841c381360ef20d0c3e31c71066e1888b88809b066c58b8263015e01320a0c5d5134901360cd8b37155e013459781a10812050451d41a1809a2cbc0e1814184562c5c0268aaf073e273c0d08ae901fe2cbc131899b15922bf4563839d02820cac50c889916da23fc0f38b231d22150409b8c89016e237413a8cbd08660974031885883872c5c0268aaf073e273c0d08ae901fe2cbc3c4899b15fa0e7450c8225158e05040e181e78e7600e64c580388387228447d89cf162e266c57e8b231d2215046b58e150be61d720d0caaf095e0e743114185879e0d5a026caaf162e070c2f9804d0a2a1f041b483f31cce3bdc38d8b3314762d9c30a85e913ea09441588a7907c604143c48ac915fa3a94450889f10ba23ec4108e151646347c1ce8ae9075228645738ddf0d9209fa026cb1703862abc15c81e7073e2ba44e7804d0812102c3eb8a3b13ea061425581a0809b2abc0e18b33009a176c3df86150fb62fb44fa86fd03d628ea026c04d0fb63bdc38d8b66809b2abc15c81e7075203fc57481c30be61dc43de87d1073a2d9c50c850d00d21a3c34a86cd042201344c842b9878a0f341e78a3b13ea1c8c5f68eb10ff61ef45b341c3955e070c60d80e30fba1f6438d872116ce176c20589f5189a28ec59986fd056207ae4cd8ac915fa0e745bf8a1883cf347c1cf83871646273c53c842d05e9070e5578c1b01c61dc43df87bd16ce079c3908eb1147627d40d081bb890a0cfa0d0caaf05622ba41968789079a2abc1ce8a19043a04141ab88a110ba22645b6889f15922bf41d48069030a377c3668ac70d1e3494234807f0059066e59b80d7155e070c2b581e71476066c1cf89cf073a28640388ae903761dc43df8b67091a1c84758868f13ea068436641bb80d2087460689f5166603dc18886c91b260c0a0cdcb2f01ae2abc0cd80d7155e070c2b58c1b01c6079c51d83cd065a06ec15d870d166506ee06b8aaf038615ac0f38a3b1836038c44e839f15d206ec4e741e78812226c4328c510fba24f439381e6837701a43c3858d113e20840dd8ada8387035c55787bd18be303451d89f507c60ae457481eb0fb21c6c59782c714320e7c4e780f700d2070a163c0d7073a2aba15cc0d7155e1ef462f8a3b113a0e1c53c82c7165e0ae40cd42c78e3619a476742b98f0e38d459941eb83d62ba2158c39f139d07ae06b8aaf0f7a317c51d8c0d13ea0f8c1cf89cf01ee06841ce8a1900d2070c597871b0d9e1b342b88966838708ac1a7889f10421b1c3f181bb86222cca0d0c0d70309066e1ce8a18830b03dc557839d143208741818069113e20846168ac682832abc1c9839d158e296c6488a18823f00ec09040bd873a019a045c49f0f2632f47518c6880eb1e1c37c406781ae2ad201fc34d0ce6066c50f8b09134e262c01f8d6d007100fe50f898b0cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275a1eec5970ee21efc73d86950a1a0f741e287e087bb165c3b887bf1cf61a542428af10a1a11a42798291069a003c5fc836114422c7c3e085150f5a1f8401980d7156e26ac56c832d081610244fe8a43020a08741ab8899113e22c473a83af03e605cc0b882a116b601fc030802c86c30a44131834d0f82145400787bf0f5a1da43b9877106c20e7458f8e7b0b2e2b644d58bf9168e1a543488c4f0f4213cc282850d0e6e3ac43f089fd078a10240828a4307062a04216844912c21fac3f9862f07b91126019832d114622dc1ab8e75075e07cc114817302e234c21eecb1f009a15a40fb85d713ae131c095873886c3035c3df87bd0ee20d82148c0d70f7e1ef43b88291062a0e3c1b0cab71a8e1b6c623431594960e7453142918f82145406b800f0f7e1ef43d687730eea1dc414883151b0635245258a6314063ac434a84ed090a14342478a5118a21f845308a25078a0c441cf8a471406097419989b9024a2b7c088887a862b1efc3b88315080a0e4c73d8bc90b2d0c563e0851501ae1efc3de8771156e351c5048a69156a0e6439089bf0d2a1a4427684850a1a1ad412e8ea9154a22ac03488210fc20a2c2078dd28523035c14882b186fa0e0455b429181ae292c1c38a62841f1efc3de87c10ee2006400d8011151e11841e686950e4628d2104c59b0acd04464588b6d00b210b421d812b07620ebc129816d052a083c07384d681bb2a4408289e2819327c469e89b2801f1efc3de8771091a037406486950e42035c6a3800f1b060e4c73d40c98f7a1efc246877304120c54310857b01920a4411b811109ad0a4606e8a6301ae003c55b40c9862a18841588689052212bc06e80c90c3a11243f0800f080a380a18ac7bd0f7e123410482b10d12037400c801b01ae24540078d49080a1f841c984de856303743de87bf091a1dcc3b8868f0d26184c3e883610af50a4606e87bd0f7e12343b882b10d1e1a4c30987210fa2082411b8019062a22ec2e4859684131efc3de877300760044310857a82c7035c6a340dd8f7a1efc24687730ee20a443478693183a1c843e88209047600642bd8d8301ae03740b183dc8243062c09042918f7a1efc24687730ee20a4434a87210fa2006400d80110af6058c06b8915071e360c1eec12103160f720b1c7bd0f7e12343b983150af612040858dfe801f0f743de87bf091a0d343098163001d0f763de87bf091a1dc41a6861b0c26058c30f862308161ef43df848d07ba0d3430d86130d121f82315c3110cee0d3a311c7bd0f7e12341a6861b0c46184a30dc7bd0f7e12343b8861b18da1c84347862382c627f230dc7bd0f7e12343b8877307ba15ec30d868f0d261c84104839d18e9186e3de87bf091a1dcc1ee857b0ee2058c30d861f9cf61a5230dc23118e9003e1a6818b0cae108c00784810629003e3de87bf091a1dcc3b884230af6231400787210d2a1f8401d8409048d058e1588555069a1b6c366861d02c6186c77a42b185621b64711861c85632bc43de87bf0ee6195c158461b8c3a1f04071867300d2186c30f8e0501531fcc054461f8b5e01a41e78bc3043a2b5a30ec42305c20c5230dc7c101c61ef43df848d0ee21c8c628869507ba108c10883cf0b5e2f0a30bc61702a21efc3de87c10ee2253c5488a150e422c7c36c8b1d1d622b944f880691cfe0f3c30c8a3718a2143427186950b5e08445e146198622087433b83028c2f0d340b189cb073e2c7a0b1c7bd02c60e7c4ea868d062a060e3f982e082c7275c3de87bf091a184c0b187730306172c3ea8b4c8c271efc3de87710d1e1a4c39087230c1f006c5ae41838f7a137c3df87bd0fc21c844a78d23062a0e7c0c1460d94ce2ad224dc0d7145500ce58680330936294a2fec5471c79179e33384ab11bd032e2b580cb0ad1174e27187e089370e4c24d45cf96f615dc2b684228b8f02bc2e2c4230fb9170e2e881f70acd09fe1e9827e802b1e4400a413d8f2a04f22ddc42d16dd147628e8bb486870f9c1a145b98d821cd210cc21917990ac60d682b08b6f1e3c4be45b38e1a17f20b0c78d02c116c63c18c148b1b1e1c2c640af835a02ba2c3c42315f515c6321862a8a73190c29c456d8c8618fa026c655009915ae329804c8ad3193c02645678cb201320fcc1f9009907b60f6804c8aaf18ec026453d8c1e013229bc60d009907de0fb804c8a6b16c402645278b760132290c5b70099147e29b804c8a37193402645098c7a013227dc6170099138e30e804c89b714d402644d98c36013225dc61f009912062e3804c8847186402643e18ba60132193c5b900990b862e2804c83eb07d402641ad8b8601320d3c71b11bd0656390893e815f1dcc3de87bf056100f635984a7099d00ce24d82e11422136c4e380af070e29c4195842315c2065457a878901fe35b458084ab0d9a06b4026832711b6228c41383550446217c73c8211043a0f144f681d109da1a4c4c18a33007a00cc39181a6864f02bc17083870846284426d89c715c2065457a8d6d160206b4026851d1a322c220cac38709022be426d89c705c228442118ae100d229c419580af0d5e147428d85b50a8e1eac3678b090d6a2c043c38225032a346425d804d08d239541f088970af227b458885f301d21c241f38326832b0b8450880af09022be42da86cf1602089435787ab0d6a2c242a38a7109b6) (ReplayFast.packedGroup 6 0x276c1e6839f020a0d5c44c8b6d136a0e1c3d48a05008610b41348a1683fb1e2402d80cd0f82038c19682630f7a1efc107860f037613cc14882110f5a07f430d8a09140225b45058a0f1d620f344ed810506ae22644508b6d1162217447d839f070e26d450285ad085a37b407787bb075e0a6415086dd0c9e0764747461b841e1e24007805b019a1f04071832d0f7a1efc30781bb0522084430d8a2b1d6227741e7810506ae22644508b6d10ba1ba64ee810514620334515839f136e217c1c38a271d521b3c19389a08c37083c3c4805b0f82038c19682630f7a1efc30781bb09e60a4410887ad079a09fc758861b13d604141ab889911422db4458885d11f60e7c4e2838714de3aa42168c431bda1b3c1d78e750b360a840b98ddf0c9d1b963f983268c370a44007805b041e1e240dd87c101c608443b88c3d1142217426f86cd0d9e0e7c1c3868f134211a428683270fc21fcc30d8a0713a9137e3c48c3d113e208444c8b6d1d52137c4ca83111aae0e1c4dd44df819a131a13fc78900b603343e080e3065a083c1088ab51ba62a9431189bf19421b3c1c684c709be2a7a0ddc05b05221dc40dd405b80b610fa019c03304fd015e0198056807300cc01c469f80661a7a105c0330415009601980248dc300cc637426f806609ba1b6c03306d9182e019860a8cd700cc33546dd80662d6a09ec03302791ac60198b92804300cc010445f8066117a350c0330ead1a660198e288d2700cc4a5446d806611b2346c0331add1a260198e428cff00cc71b442b806610aa0f4c03303d119de0198d0c8ce300cc6df465980663742096c033025919560198bbc8ca700cc6dd464f806637da26ec03309b9193601988048c8700cc407463f806621aa1dfc033077d18f6019883a813f00cc04f448f8066208a242c0331ad5113e01988e087bf00cc40f437b806634921b0c03311790b6e0198c9280db00cc036405b8b2e016c247424785b62c7a0a6c42d0b520f3c0f381050c023ab444c88a1152613fc5b688b110ba23ec21d83b1140e157412a816f08e62fc202dc24704ee003c1b08bf90522083c10887bf0f7a1f043d683c50816102430784f30a2a2c7c5218a6313fa0cb408283571132227c5b688b1029a2a04754842d127e0ec4578817100b50536007836114c6083c20589fd163e04142048a430f7a1efc12382770c1e0a440a6893f15e20e144eb8619168d05361c2800f06c22fe453187c10a2a0cb41078211078a102c4fe8b1f020a0d5c44f8821114221742048a430f7a1efc12382770c1e00343ea844305221da43ba87710f8e275c227845507be12143478b470d6a0c440cd87f3051a094c26d805506f6053402643df806604144d58af11ce2186462a8069186620040e981d90512258c12d83be81bb0d441a7832d01b9091e1ef8a20801b003400b824687bf0d842cb848f0812102c1e284f3001e2fe4148820f04221efc3de87c10f5a1dc411e823109ae034431e8515163e290c53189fd15e20cb408283571132227c458805b085a0e0c540405b806626ac56c83b1075e07cc0b7817305320a841ef8b5b00f611cc02d463d890a3ada247c2910cae174a1b7cdc50a82243449b43618c7a123c1b086b5041e090411b823b0522084471d8a2114860e444eb806906fa2a041b7882b05190dbe1c889d70f82145421683330f22165c3d687730eea21ec5b688b106de04ac31f80e702da39d475889fc8c7f00cc441885d10f622c443e85ad13562b640748d411bbe204413f463d86c21ad41078241047608443e085151442290c5788667168e0c44309863b86fa2a02309c333085a0974693448f801e2c7a1eecbc50b710d86202820f046e0a443df87bd0ee21a3c09f8bc700310a463de87bf0ce6378c10787210032004400d87f5122a0a446c183931c750a4610787bf0f7a1c8400c8011003619cc6f187f5122a1c8c1a68247073a39ea107c7bf0f7a1f043b8867301ae1454148832d06c20f74309848f0e42378c3918019003600446a3820f1b6628d4230821d06221a4c36c88bb0c4618b61cf8d228c471e2407f867706ad123e00783dd091e1efc3de87710d2a1a443f086d90a1a385a309c48f001e1efc3de87711796253a247c3dd06c20a4406b800f0ee21f4c34884ed091e185c555448f87ba1dc43e986910db21ad427683610f821454148832d01ae1e242478aa5141e2bbc205840913d628c4082821d0622332c12e89c8891f0a441ee87710fa61a5423487d5078a0d843e08515065a035c3df87bd091e36cc5048a1f0a0a102c4ed87f30c26187e22a85668c2704143c48bd11b6d123e148878907ba1dc43e986910d2a11a427687d5078a1f0428a832d01ae1efc3de87ad0ee61dd4309861d073e351c4f285d7091e131c20980e91456044444c8cbe8c3b0f1430d8ab5137e27940c9841310fa093a30dc3c5081610244d989dd13f6064c10e831110fa355a309c6130f5204143c483c5065a0d4c44c88a116da2174754861b08120e1c5138a7f0c3226ea30dc1051a8e26fc2828a0718aa07442b34613820a1e241e285d7898e2d8426fca6d1d51131e1c6839f14d1124601981050b5a01a46028ddf066212421eec7c10a2a0f742168a810b2e1dc43df8e7b0d2a1214578850d06c2288406b8ab7001e2c7c1488b471d621f844fe8409020a290c30c8449870a)) (q (ReplayFast.packedGroup 6 0x28ac1f1807d0e421c6c6a38151029a2a940738a0907460c0c3ce88a118ae23ec2ce842681cf1e241c58a690446191c29e80e6829b16841f1878904c62ad44c0861914120e2c5348223004a397c09b8899180a23fc342414180b61554390871b1a8e05340a089be829b347c3cd8bdb071a03442e0837310f1050668f8aa50f36016c3918a2b00fa2ad430c8a090db61b943d540df949601f402d871b0e461bf44c0800f13ca2fac00287dd01c60f1406f8a090db60e2c1d08a69137e041c556879b0f563a0c193410784c61e24196835311322db46f6864719120f2472f842901e702ec0f440e7913223fc3c481ef155a250c32383c90c5e109c0e8856a81bf292c3c4832d06a6227c0bd8821114223ec42e855514562ad45508dd3043a2d6415e82a101be29a41c6879d137e188c5528d1f18ae109c556859b1ab2150470a8d91106e1a3206fc277156a292c1b283a301a21afc12e8b8a80fb15543c4805b0e421c6c6a385db0e4628ac37e8ab51542260400780f3020a041c07f89e5137e2fac0028bdb071a1f740718a0914d20f1461e8dd3043a226444f8b6d02f60af4160829d0542202c36e807d08563344068c1410dc6268202dcab5001e016c50480d115561e243ec87db078a039c36786bf029a037c08289bf13ca0e342098a69145632fc12e889f10422e2a0a6c05b14122ad406880e70d9e1afc00787db15561e240a689e508260ffc5158dd301c608741968c3d1996228444f825d11f620845348179051a0e3436c8d77137d053606880e70d9e003c3ec85f315561e2402d8a0904c62ad40c5814d1132228444f8b6d10ba23ec41081790db21e94552837303262ab466281b309c6351c33481bb0ac6157c23485ad096a31044df8211185a131a0ddc53f0eca1d842ca877d02560dd46158a688367064c55685a91866157c4df853f0eca131c2ca825d1999064e2a0859f0abd05e600787d90be61eac3b5879b0d1e2ab423489e881cf003c06887db078a1f642f98aab0f12016c504859b0f52039c5f589e5020a322c42b814d114223ec2af8541155a16f42e08327154a30cc4df414d93ca0c0c5c08b74828f1a3c3488469042234842ae40e78b36003c3ed83c50fb217cc55584e50cd2069468f85d5101a2ab44df83ff0a8203fc29180e281a3003c0e387a901a1016e00786db07160e8453489bf00b6071c068c7d9078e17ba02dc6db156a2a844c0800f15561e2407f87d90fb617cc1e28223114223ec70a8aad03de1e6c55287ab0b5a0c9c2ae84ff089611a4347869712ce19a4108869317d612c45e189e4801f1f1c3b887690f5a1f043de87bf001e083c108829100b6033407180d1047208ec1ce86db062a058c5558aa114561a3c196878909e60f34234850d07160e843d587e106a229a44df859b082a2264450842d0e7203fc0c588b111f604cc1d783b118961574150854302f2182c433868c81a3016c06680d101ce0e4c50440e7841e034411b81470482016c06682910422003c3b880e7029a2ad41cc8aa51ba61b244df80690b5a064c36684930d1e127423484bd06ba236a0c9c05b019a083c0688237028e05345528ab50d9209046e987c101c60844309838114d10536068839300b5039e068805b019a003c1c98aaa81a3016c066800f01a2295c50a8aab01ce185c36640e7801e0a4402d80cd15561ef43df894f1d6227c40dd8ae50ee21a3c286839f1a2e272c73f8a370c322c72068c7c100b6038c0668291041e08443df87bd0ed21dc40fe8235028e039c55a81631412292c552832d0f12034434787ab08d2143465083a30fc226fc40a8365078a1874311819311420c2c42b88fb09210346107824300b6033411a891501a22ad40a38aa50d921e243e080e3065a1ef43df816305220844366868b029a1f841e282cd082614644f2852b020a175c5ba89bf1142227c03485ad0c462a2c42e88711042056c14482e3063206cc233851d097d05363de87bf02c6033426f8ab481cf083c0fe8235028e0a443df87bd18a2039c6d984df143d051e02d8291041e1efc3de87710db206ec3478019027d039e0fe829118a2003c3b880e70d1e14340d240e78c361e243e0805b01c60cb40fe829118a2083c12182350422003c3df87bd0f5a1dcc3ba86b50d9a0dcc0a381cd0c5a15b41cf89311e1225944e081251366039c0a689ba8c5b138c316456d8ada3814313869f8fe637622b6c789065a0f3c0828357114223ec2ce8c98839b22ec57784df0031051e3c487c101c60cb42f980ff06aa2264450889f16da217447d88211d521a7c4e440e7828e376c07381cd0ad91a7e03485ad18aa056c144855f15ce06cc12b8dc08c3707f41488c511bae298426fc7f309c507f63e0805b01c60334148820f04221efc3de87690c1e06ec0fe8a51149628945018eb113be137c3d58387073e166c52389b900d203e467f8a61026e1fcc6c444df8d6a1b345308311019a292c309827f870e291a0fec7bd0f7e083c30781bb001a1f0402d80e3019a0a443b881fd027e1a3c26f8a0914560f3413f44df8376016c36683730d6a1e2400787c101c60a4410782110ed21dcc758861b073e0e1c3d4804301321a7c26f8a3114de0c44309469f938a25944e089b3137627341e7869e89bf03fc3c4832d06aa228442e889916da137c374461b8d9a0dcc3c4832d1402) (ReplayFast.packedGroup 6 0x17541708ab683ff18940c581f50b8a0fdc3b987bd0f7e07fc00d801910ee0044170892883ff18943f08507087a145c026810f03fe06aa256c771095a1f6c77b872c8c37003c3ed46198cf22d945b046178a8e14d42bb41b3835a06ca2f7c87507bd0cde2bd843d066e0d8a269c95b09a5091612283628bab17143f087730f7a3b4c2ba402b9bba1f82011c02300560a222e0c00f0fb90c7e007831e8a4714d45df444b8d52112a076c0ed0d1113b625584c112de081437884ec8937095c5ef42cb84ba0f1a057c79b0b6a151c1c38c3a81172b5c521849b011617042de80af039a0b84165838713310b2e52180af05c228dc24d808b0b8228042f785bd146228f46b6861a815f02bc521849b0c86291404585bd1462170450085ef0d9e0e4c51e8a25059635b451b84230b8a0edc3b987bd178221da057ca430936190c522808b0b7a28c42e08a010bde02bc3b9800f0f7a1efc51e8a3509c6174c2028a251ada28dc17085750a0a187a057ca430c86291424d83691452022c2e08a010bde1f6c3ec83a7078a10142f98a37144a03fc3c4832d1a7a228447d8e1514720c9c39d86cf160628c2045ca430c86291424d85ef015e166c19382e1147228dc2a0808b06d228a42ea87db0fb20f1420285f3144a03fc29145d59486190c522849b01160da451480af05c228dc2138a310bde003c3de87bf147a394c51a865d0d72174c75883c5080a277451280f7073a295419688088117290c05783271472109c518849f05c228dc3218a450dfa022c00787bf147a37746348b711901022e521808b0c32289a045c6fd148602bc1708a37084e28c41938a390b36190c52285ef026e3b1470c808b1402241c51e839711461a2c512853d04460f143ee40af9486126c2f78387144e18743b4879b147204dc34186fd0c2e28f42ea8a370b42022c0578a308bab190c522849b0846171461085d51449185e24d8a430c8629141c38a270c3a1da43cd8a390d0617bc345853d18361f746108a29078a289421682f5146e06cc30b865514611a0e3218a45093617bc1d383690fb628dc51483c5080a10b417a8a248c3b126c5218643148a0e1c51387950bde1eac35a839d07262804512825d0656187451e86d9001e28c41b98e2d00d228e43438a370b5a03fc2f2812b0b2216542ab853f0d160da43ed87d914520f14341468b8e362302343c00f074e185e39086168c3b290c24d839d140209742f78673015e28c41b98e2d0c3902be521849b073a28041c98a25044a19cc3218a450bde25c42578039146e02bc2e285d5074d1a1601280b08cff14142b346559486126c1c38a27073a28042f78ec51daa28e2321c7ed1481187651c849b095e28f42f7815114860e1c1c98ce7144a35b451b461b8726289230cc38709350ede30887bf0a920eda2f7c5ef136d185e38d8687146a182e3088c188bdf290c1cf849a8baf108c1db45d5859628042e0ca43073a126a165ca3d0f0e290c3eb86fd078a28b466982cb0bae1754450889f10ba20845b1849b08860fcc514839f136e03dc2f784690b821ad43368dcd1462394c520806908ea28dc6ab8289112e0b8c18c8a390cfe169c0ad45c188d2227c5b188a111f61abc51e89710f5636742cd860b0cf61d842e08485146e225c51c460b8d8a29022f7c9b70886227c5b186af0f0e25c476b8c070d021b1c3d58d9d0ec228c42cd873b090a28e22ebc9dd0816126a165ca3d0dfa0f144bf89231146175447689dd1452102c1658a2a8bab28f44958a2719a6290c1a780f7071a26da2e0ce531af216f621389a48b5301fc03d836d86660db22d2c38f1441160629a8baa82c3127c39b87eb12be257446b884b0b021d840b04583880a03122b7c4ad0df515b6450889f11f62d8c70343839442035c1c18ab68ac716740828bfa8a3b1c8438d8018850f1aec2b78221050d14360b9816f0ca9137e06b8aac897f1fb45794185865a061225ec7f31675124e3f68b3e86db07cc1b64491981e2c7a244c3f30911119e2a58464889f138c29e8dd8889719bc135803c885700f441f825302560f1a20dc65d16750fde3e085870fb902ee05d806c87db12042118b8c801727ec520800b15350ea61d483ed07ed0ea67158a84815712ac3568c1d0156138211ecbd5137e0e3c4da4159847a0ea2079c15901e6056a20ac6431a29040e081847b083618a2113c2271aa50f7636684ab0a490f1e1318c9c8713018c1c443a788461f621bac25302561b521aec1cd084e266218ac87b16da3aa2166c53d09c6253a148c4e30fb105c60b881730db908d61a68b1f01ae08d455542418fda2c72059c1ed03f202ca11dc0d71555087e12e80690b722b7c65c821f06120c3c16d4239864e1eaa11bc3dd19a108d61c98a56841f1ec45bc41fd8db20e1c53a81fd107a2c520fec9cb03ba39fc13185a5161e04dc42a88ff03fa2c8400786330b061d3c589835883fb1e0c1f38358839b109c19384a8837714f427181628367152429b8b4c81d705c40758196830708741888182832703dc30c41839aae351468c4179919e244a066c3a7019a28220a6c8c7089d050638f884e81cf0b843d5405b956a016c55580df8306071a03ec80b07bd016e525805b0e4628ac55a85550f1201f406f89bf17b60e340688a0914d21afc12e8dd3043a393206fca4b01be0504556805b0e46))) (q (q (ReplayFast.packedGroup 6 0x137a113cb0f01ee3bb210bc6c5026e2b1412e854d10f622641c4822706160b6c10b8ed105122ab40a98c9107262962185c1370a9a21ec12e830b1abe29641c984de8a9b09744928e9489e31e54719449b865a0f3c756400981fe035c1118009191d120e0078bec88ab0e644df43958cc61bba1b8c02914c509fe199842d117d09be1f985c68473199424d4029805229820ebc79b047100a60b584af01ae292c3f981d7073a00a43678387039a0b844cc402982d61fcc01441d78fe605ac0eb802994ba1fb401441d7872a26e40b584af06e6035c52587f304de295c1708387148e0e745018ec514b21e6c0eb85470a12340c2e7837084df0dc41ca89b902d61fcc06b8a4b04de0c9c52c848314063b1413f426f81ae292c1ce80d714961fcc1c38a47072a26e439b878d02d6280c7628a5904de18bc2ab8d8306d229241b7c7b7085a3aa445487ea84df1fcc06b816b072a26e45258387148e280c7628a5900d216b4257837308aa164425d812b13be1fdc07c85e284331abc36684ec82d705ac5288e03084d03461d0838d01a100a61b786c30ce62994014859b064e0b8452c8a5717e6150423882190be614f4271855b1bae352447c83f918be2d8c33e808b073a0884501421980520b8452b832714b215043398bf307c226e42cd8a6504323ae447c839d16c6280c1728d430115086607480f913be102c0fa81af0fba1f8428b8dd68053110c5328395070e26e452384f10846306c52482190052120c50142198846102462887271bae1712014c0690666108c2aa86c30ce629344ba808b00ea175438683110442277c1e28adb10f621f45b688b10432223c04e875309fa353415e82c10e7e19f4150802908d205c416d85750afa09bc29f80e901a913c61ca89b914ca295c27885630fba1f846eb84830e4e280c2a6808a8ac7299452b83951372102404584831406153603483111db113c61ca89b90b5a11c453285f3097614f427189df1bae352407c83f918be157404588f916c631a41728317140511562b585690196115424ac5070a750fbe1f7808a8907035c1ce8a4a872b035c1cf8a4a86e31fb4532416b82d60dbe06b8a4a866b1bf4386819d8f16022a0b5ca51149a25d45308387148e0e7c1ce89b9140605ac3ca825d0d7e0e5452e86d90e6e315c68f80710ed6246c52c8a57026e16843fb885510f623cc1c4819d115622b442588d717322e7424186650cc618bc319836f05be0c2c05982850fda15ac1088a650a7a360c348419d84ba1e541b8819d066a10c421986590d32373a1b7c6370b420dbc6da863c87771dec3b9854d0a9e0eec47b84f1055e17fc0084395873a280c530816b070e291c5a88a6504ba099c4968ba5110a3aa4223851501160e543e08c1b18be3bdc24a8d48890726e4017894314ad09b633384ef0956120c3cc8977007a09b439e4483801e1f6c20283c50956199c348821106d2184429e86150a2a1fcc24144958fe614f2241c9fb14fe298458e8b2906661e242b1446d8fda27fa20fc3c50812268c04543f98dfa1c343ed83e98812022a178c0f70341058e1d387bd0f7e058a13dc3f90b89075e29a8b96838b0bc434e411387a61edc73a81f302e102a6451809d19d101d6089801500ea2adc578840b0cae171a03ac0a902260054312808b038a102c60d839d070e30342e087e101c616fc3b987bd0f7e1bf41e6807503ae031e2e480c683af283c15d8aea80eb30343df87bd0c4a102c3f0889d00ea046c08788bb03ae006c254850f112d07161a68aa5156a016c55881c5078a0ffc542832d134622720e2c34d00b62ac41158aa50b922ad431281c5175e227454287730cba1adc1e681fa8153044c312801504f602a41f48a4b023a2b3c6d043e98c4a102c1c985c11c06175213dc1130c4a00545318af1023a09ec2bd84830b2e368213dc7731b4102a62e482e1154a102c05441778fe6171a089cb1d002a022c0898ae5163e04d63f985bc82272aac2058113163208d45f98135142a38d453a8387163d005600a8b1f002a022c09a8a151556102c4c98ac1095e062c1c98387073e044c58e8a5714ea272c58c8bf314aa3c04188832b1c6a01a46ab870d10fa220c4428b53013a217461e8d4f083e1de46d4843d1b9a038c236880b100e1d6c3b08c1b10c6232c2f984bb0b5e060c6fe84a502ee12520ffc4a907d104d658f839d1555044e00785c110fe1f6c30a8134802b022c00a83ff0822102c5428a4b03fe09ec55a89bf09021894089857d08d218742c6858a8c3b227c5b184d70b172ac40e38ab689af2e84386843c84f7022c00a81ff0816104452583ff150a0cb41e2827b156a0b840e38ab11346163418b889f14122084127427b88162ada0ffc40b1d05005625781ff0c3a0054054c075023a380a00ac61d095e005403ac6250b821f8413d8c0c802b18740ff8625095e022c32a8c1b01c617043f08c0d0dfa1da43de87bf002a006c28788970952075c03a889f0b1a12f203acb6300ea02a20ebc625181a1dcc3f087bd0f7e006c28785750ed21dc43d4896e802b1bf4196808b079a043c08d811301d2316c26b88e90b5e1e1c115858b073a2264450889f1b66005442e882116c63c1c03486c71cf235641448adb1b9a075c171820a8cab195c0ff464387062a0230ece8303fd10f6115867c83ff07fc5d78625001e) (ReplayFast.packedGroup 6 0x2d1c10c808b07c6015c0ee859d1652347c1ce8aef0a22287a02bcb470432022c1f180f70f8e269c0c88aef0b7a347c1c3839d165229fc50f85a10a82015c242822283232d1c10c808b07c6003c3c480f704920c9c5948c051c2a11ac2f987d90dfa064460d851483230c8419685f90b5a0f8c3c480f715aa269c034821d170a04b464f889f06120c3c0e9819102f635ec15082be84930e1c1ce86cf14fe287c0348e248433003c675411380ce1bf43898b4903fe044c4fd41ff88163ac43ed87bd0f7e3762089c6fd168e019c3898b4906d2145419683cd0e2a1c1456a89a7017a287c1cf83870b1a275453f8899113e10b45b688b1104210ec13f8113002e0adc6f741bf8552022a0dec1bf037907f6169808a83ab26cc09b89f280af2d2402b8a9a82bf10240af84d1011507363bb884308f905ae38e87251bb1008e12e896b044a24b44518ba5110a008c648405789120fcc58e803f16761704725844e8047008c02b415f878a10245c2808a82bb027c18d412581f2377c2af890d0bf2193a088c9d701ae0e1c4df40fb881e022a076c3130581039625385e081bb0ccc4a040418082275a068c5570ad5010602080d7137d02961c0811880ef16cc5b2858c808301dc4e880e507e626f420289b90812022c02082e113aa0e1c1ce89bb023203444da407780ee0294045840918a232ec3ee40a580ee010417089cb064e273421389c513aa029469180fb13aa08ac0ea80e9020a26cc75881f508163122052c9cb18421f744dc840b045626cc73f81d480ef010417089cb084e27142388785064e27342a0859b13aa17cc052862d0ab6317c47c808b16c60b941ce89b48083275406e80e513a203b42de8317138a0e4c4dc8cd9008212ec21180a50c5a26cc4e58c5f07f239fc633808b16ca0682020c387137603b42de80dd01ca0c5c1c989b90656274460d87e10fba26f43b887750ee61eb469185070a2e143c39385670aea022c12481f503f20f342c6812500ee2264020811081db037407289d1070e26ec4ea80ed18361f843ee89bd1a460ccc3938393011626e40a5c3cd134503b606e80e513a20e1c4dd89d50976108c052862d1366272c62f8785011603b407dc393137103b61958e7f04563abc1f18c7e81cb170472580a481bb1024045840513720e1c1f989bd137627541ce89b5043a0c4406885bd0d9e1abc4e28f0113a21c343c3858d113e20845b1886d0336328c2d98779087a094c25989cb0cb611a43a38423177e07fa068c25d0d7e0c540cd40a58a7a138c57b40978ed21dbc3b586af01ca2caa016c53d1579005e06e8017005a02261c98028805b025c068825d01ba1abc35a836504ee052c01680ff02d603ec56086cf09da1cec2cd849d014a2c52016c14b012e005c22180d102a2037401680890f12302c07d81fd13e2003c57180748113037412e802d0d9e166c339814b012e03440a8828304fa09640248c8f1142217447d815f02b637f46ac845d026e04bc344808901f61cec58a4089891e24bc04484730fe61b2a044c64b0ab900b60a5809701a20374141827d04ba09645f28c8f1142217443888fb005a2b3458c815d0b562c940af815b1bfa356439d812f19661a240768aea805b09f4647889f16c6228447d885d012e03440a8828304b201243628b1d0b5617d40af815b0bb211746fe8d5903ba04bc327863d0d12197c419847b0d0200b438280888297025c06880dd04fa09741b2827702322f940b5814b191d05ae0a8812701fe1b1458e414b9142217413b836504ba037404b811901a20a0c35a814b163205740eb8b2482bb04dc2d0815a8297228442e80d101ba0a0c363814b0b36109c1938ba302b5052e06e825d0d5e1ad43d5411986ba1b3a076cae708e6192425c409781ba097435786b507d6025c06e825d0d5e1ad412984a9099e12ac78040a586560a0c09b85b7120e209c72e80ec812f037412e889c802f019c068815104ba0374357828304a60d9413b86c50d9215341ee8219093a1e4406b8aa50da62ab409b814b15560c2c2a085a1106205ac2c280e901f2241c4f28827174a057402c81d1150a0ea419d84c91b16046400b817f05fa025c1dc80a50881052e2e4814b074503460e680d10a9a1b14033454d81ae2ac2068c0dd01a2097435786b506ca09dc274c4970431073606e825d06ca0e7c4ea86c50399034606e80d701a2275426fc39f1569034612e80dd06ca1b1406881cd8fe60e7c4e881cd0d9d034636280d704ba03744df80d11561073613b81cd084e0b844cc89c50d8e274206ec0dd167a1b145a3444d8a8204dc64485a11a0109b63bf8ee283c714f42718d1081bb0b4406e8b470d922bc40f18b1f0cae2d1c5a5800f01ae2adc56c825d00920d9429e826d1836313461087dd0dfa14540458a631b5a0f142058333085a30f44fe8899020a22c42d48b5883c72d1c3648af10cae06ca06ecb470fe619cc06b8ab704fa1ad412e825309be2c7c5a386c909d22bc42a0854d1a22078c5318dad0fda2d2c0078e7b12ce1f641b48e4b08d217cc25d83c513fa0374082844d1141078e06b8ab703c6160c3f6861b169515360ca80c489bf09745a386c915e2179c0f1ce7b018903ee58e86c915c903b6141815b03c603ec07640198036004400c846287130f8c756426d84da1f62185c13701fe168441842db8f36)) (q (ReplayFast.packedGroup 6 0xf1400484bb11cd001626180050a2a01d43f98163029612ec00483cf073e1cdc06b81a08297058c03a80050a2a052c39b80d7073e25341e281a1871a0e8453483db1411052e196814a800b01d43f9802302c61e1406b8151066a0ae411e892311460e6401482cf000a0682167c163073200a401184bb0343002408281a0847b1adc32e8e970456360411e8028857311040ce853d073e073a13ec6eb1a6907fe17b8aca80eb1fb403a416583fe102c13e85a2805b0fa422782b9005a1f720b1c0d709be1fb403a80d7073e0e6402d854c80eb035c03a402389860f6406b802300eb0e7c55c402389a2008c16786c7044a1e1c33984af04c613642e680d7071a0e7c5508981156a29a42888423076e058c37e81cf00ea10240858cbf056a002444c889f0fa623fc410817b16c6175c0cd8adb04e6353426b8da90a7e151c12c84b1096a2edc556416388460e9c0b18acf18fa14140b2451181ae0e7c74142cf89b217341ec82ce804713642e683d900460b3e1cf82ce89d70974085819b10f621f44928b53173a32fa167c0d71572071c2a6402389b2008c06b839f059d008e06b815109a2131c32e832b09d21cdc6158047004513a606b828289b3035c1cf8aaa89a3035c1cf83a11411130e06b815100520e7c22a43d98fda13aa18ac3150011034629e80d082170f64261406f890e01bc085854b19c9130e1f180750011120e26c800888db130c026442581ee0022210c3e70f06181c082842084e70c4410e827283eb07d400442b989c6120a159c515044a079a004c00913f9092620285c4843f151c15c41e98f7226720eac25d02bd0026004839f0b1503265b185b2801326cc2cc89db13f6035c4f28393070e00a44f08263065607a439b825d03aa27ac212837300d21e6c7028327049203fc3c485ad0bca04ac2ca85910ef614fc3b9854f0c5e0acc1b789e301920ef420c8009186903261e28e2507dd00262cc89db04c627ec39b836f136603fc195806904ba16b42f2812f0f12155435f89e712d2229c4558b5316be2084064855f043e1f340044249864e1e6c4fd89f10a8e340c2bb858708d9075606b89e5070e27840f489fb072600a4236859913b609744fd873701ae27944d98e05049227dc0388d1f011627c40ea821d11b90926257832b0b32276c4fd84d1083e171c4f841e981ae27941c389e1072600a419589b30b32276c27489f101fe1e240f489eb0b0627fc39d85bd13e60794323851113ee0d5410e824883d316644ed89fb1ada27dc36687f303d113a606b89e5070e0e4c01489b30b32276c4fd889d13d601a4274858313fe1fcc4fb878713d616644ed89fb05c2108c1db8c1b01c616bc1888c3d075a2b6a2d7c3f907d60c844f744e98d5e166436684e88b330e742c5c0d713c9160e3f689fa8aff19ec3bc857b8d86283a191c3230445158e21685de84eb03dc09b806904e9156e1958a7e8a4f108c60d4067870e019a289c467144507a635780e70231043612d81e881631c4c238878101fe08ac08680b10eca1d8461b8ea0821b08ac38988fd11f2228c5b1810d1d41041e07f8106883b087420e4511878a102c4a389e0883b07741f1841c8a1f1c4423b86031cc61a021eac3d107aa13b607d802889d70e7c03340238d76008a0b2c1650acd134635d803912ca008a025c5a70f0e1504342403981fe3b0c02582250071132639d8b28883702f44d28071083512e605e8a1e81f70e4c06b8e8301f503f623d80fd18c112ce4ac8aac867b25cc2bd823f867a08fc1b144679506119c4ec442593d610944d944ad89f63762233cb2d1d8a2bca11fc23f08cd123e2a0876685a71fb4169444f8f7a113a07dc0d707262ad442280fb037725340dd87bd07d61f6a10cc50f0a2615d2045c219011505ae0b5808a856b0ad42ea4489856a2512242c2b50959005615a801480eb0ad403a43bb8776022a0a0c1410115120e772808a85cf0b9c04541cb8396022a23ec2b50c1d003615a800c889f317c0454441982e022a0f0c1e1011510a615a8b6a849f0ad4127433d867a022a209c2b50fe1103e3ef808a85270ad4149440d91ee022a17cc2b505f1102615a8dd2880f13ac04544019a52022a17ec2b505f90ff666e808a87f70ad460343f998a2022a001c00301150236046808a85570aac04542c98592022a153c2a701150b0e161808a858b0b1404542af855e022a1f5c71f01150f7638e808a87470ad4396408f811e022a156c2ad01150d76209808a81270ad404942d985b2022a048c09101150d66392808a86431c9c04542d585aa022a16ec2dd01150c6e1fe808a847f08fc04542438486022a18ac40701150c3e1fd808a8617103404543098802022a169cb470726019a15bc0631bc10aa6293856a80db150407c8333079e0d6454e8e5f03b2074c214802700d902f605e8b46850706e44ea427d8f7e21ba124c483011506e66298ab480af035c55a8b47073a035c50f8b47156a06e45a480570afd06e608287890c0e137c4ea863116521e6c68f8aef0b5a01a42af81b90a7e215c619815b064e04ac36783730b29064647e88a301ae2ad407b8b4700ae2cec0c883c507c60f3c3ae808b0a2a1f043c58c5f0b32094453f8c91017a287a0c8c0d7156a2d1c47e88a30446265202bc0f7168e086404583e300ae23f4451822314fe0e2c1818a1e80af) (ReplayFast.packedGroup 6 0x15402d40738efa154c1de404b826a012c50480551496089455a86c50f122a844c080ff1ada2a9403987090e162ae419a8165150a0cb41aa889901fa16f432e8629124a1e245c382390b2503f60258a0900aa292c112878901fe01cc55a870915720cd4542832d06aa228447d889911fe05943868d6d0d8a2a844c085ab0bea045407e86e10cea233410d8d8d01fe1e2424d8e1506ba06aa10dcaa50e76128c259407380aa292c0258a091ada2a9407f8225156a1b143c48263154201cc55c816512fe1de433e8dcd0b7a1cec3b1876108f616ac55683551132228447f88fb0262191470a416581fe1e244918921114623ec1aa8583065a2a1447385f3191a16ac0dd8303097502962d08d6d01fe0894362878904c62264450889f11fe23ec5b1850d12fe1de432982ef08bd012e55a8055149602945588165154a11c45d08a1317b626fc07f85ad048a26040258aad06561e24550821b064e0a143848ab9066a06ec18b8a85078a0d7432e82230662202444c88a10d4e23ec1db86e0850b059455280551496284c0528ab117b626fc55a8471174203fc2d68245043615b411183c5050909163c48286843701545258165154a02945588ab50ff22ae4297898114262f6c4df804b05b616b407f832b174211c43c48263154209144a685f318ba3be447988fd11f22db4451884916c6323c25b821b05161bf419a87db150a379c2b78598851712742388c690cf21aac252865b1196133c403825305fd0a1e386822b0ada323a122c3c506ba088c5c78c64835717cc4a641659d06109c36f80a5156201545258005071626fc53480ff065605940d58244850b06ec42242458756015452580ff0f122ad44c087ab05b6009470a87ed0be62ae418d875c835701545258789156a08ac1aa889f16c63abc2de4165884e059432e85bc82cb2a1402a8a4b06561e243d582db0f6e10b42474135800a26fa052c055149605940b44055872e03ec50480a50826015455a845501f60b3c558870d058e04d455240a580aa155455a87f3014901567418399019a2ad435f80fb059e1cdc0d5842708aa0e04534825d1a122ac436c8c571236183443d8939050a0a2c1088055114a2e6c26a41ab872e28241c08aa508aa01a407d82cf156a1cdc35e85ad06e629a412e8ec5050e2b7c55682db156221ec43e888316da24943fb8b5f10ba3aa42b28b9d0abe04ac09987f3150a106421887610cc60494193833b075216542c887730a9e14241de8245184a1fb42e08ab881e710c4079418b831615c204ac18b0129024e0c58092830f062c0c34009835600220d4c1a900110c2e185800886bb0d7400444bb89760022046c08d0011023e04780088237046c00445a38c4a00221ffc3ff00110fc61f8800888231044004440b88160022087c10f0011024604880088b33189c0044181830200220bec17d001105fe0bf800887430f4c1d0406d8b4201b2098cd9b0261164e3b086a086db0f4c1b640f39b2a03ca2c5c3d30b51041e06b8106856b170415a41618f1a05822c3c7871b0d040e3c281028b07035c40a44cb8f12132a287c7810a1d0dbe3c6836e84eb169c13a444d8f2e1132173c34705cd0a1e1888286841f0f4410740258b420092127c0d7049d15be3c4890485ef003c17b404f8f06013a139c3e304e50ace3c382b2807335b401c41138e1a044a11cc78d047102961cb80a48abf1e545cc42458ef609121fbc55507ed00fe05e803e813302f404c454b8f123a92288c5eb09710b5e16b823a89e31f0c27841cb868e072a13dc7c104f5125e48d8496834f19a40d3450d8f0225ea1e3c53d078d03361cb80cc8a170ba478a450187d233ea27bc0fb06b5030e061850a833b1f640ce84e3111513d648b814105210736170861e81b71afc5408b1f06e22fe408280da80df073403742ed85da1bb2248c6090a0105263d181490a12164a1e3c7bf184109b611583e5192a2ddc13640db8656087418881088093081c2aa849101b5011e0238049078e25e2187c30f001113c6157856e89b313d427b867c89af001459e401581ee03fc00a8008867303dc181428186e22d8454042038442198414e83391b9a080c14082bc847f15dc6f5823e89a71dd41b141af835e0022268c34d0749132e21d8a6d12090d6e06b8391156d05961a6805a80af19cc0b280090322015a08fc9d70b56028206dc20718ea036c1ad811e887310e449544c784ee1b046958aee8987185400442f7874e1c8438d82f6896b0f9465f44418aae134c2f8442581d203dc241861682970ebc1d882a302e6052a1edc3d107b616c2154c5570551102607c80f714ad0f8614e82a10db90f6e44c88b104fd0f6632f87050cf50ede07c87ba859b108c16643a1875e39d414c850c861b0f14205842516c10bde211848110ed0b965328cef14450b3e1868409156906860d08a82857313c443d41a1926a288a08ec11d0011058e5108399019b0e041c980cc80eb1fb425c402381ae2822002c0d709be008c0b18075000a1fcc0d0423d914606120d0c6af0f0a035c1f089a507321eac263831700520e7c35a8791065628245508aa5044a11c403b82b90a2a1edc21681bb078a0d741a880091132227c0828b6d11622d8c4048c4304fe0ec46338da90cc20a8c0b9870b029713744464077844a1e1417280771246145445183510996)))) (q (q (q (ReplayFast.packedGroup 6 0xa6401080851bda20d21a3c7c7098a1f7219ec32d07c608ac3c383510ca2091444c88b516da0b3c2c7433787362fba192c9c514de03dc192433586e2190c1238c8e86631e1c71a42bf8b461f720c7c2bf031e0eca11fc321047d0c6e1ae87db0eaa1f7218bc03f14fd0c3e1ae87db0fba130c6ee430b897606bc236800885ff04d46d581ae85fb26ac5958371150200b458f42ef94422d1c1b8819315e10b6e3ed8ef70de20e8a16cc3691dee0e8a16ac4bb0126013428383a28433086471f42cf875e0ec414c850b02de17ba164c1f507e2115a161ca7f19122ca2141c1f5062a115a11dc283033f0894362870908410296000822b07ca1c4c614889f16aa2d8c4a8845918d6143c058838712f229fc39d819f014902c600087130456144405887630afd02c6000871304562e0c44f8b6308b220840c08511016228542b98ae4816308ac5c1889f16c61c4c1f2823b09f20f6421e882101fe02c42fb847b141e193415b87b516b10ab623880fc8553393c5a540a5814a29da150c1b5070e28846b68af0836b1d44502410784c603fc0da81068153241c054890084cf14f46d9423f87d636ca0cec3cb033908be02089d88263373409841f181ae062a0f7c0e9035d075600089851e021b142de8b46835710443ee418b81962ada0c0c0011e0215ec25c411582fa0452000cb3b092600042a641278de61bc44bb40cd868e0332084c181026a002404d82c907710006000839d1679020e302808308d6243429681f10a0500b607f87890315000625e8b3d06f2286c0168b3d16760c4426b89d1047e297466080010212108c0b28c1b08162a5c0c98aeb0b7a26143094109847e29741958b3b1436274458c8bf3024e188c57585bd130a0422063c53d03ee0aa2000cb3d16760f1450d8001088608fc52e80c7073e2744016820d0216122466083e30622012c3e080ff0be612ec2cc85ab157a3aac37b887d18c6355c53d8aeb0e7626140cdc25d033500b659d8001089e0c8455e87bf0fe600b2063cb3d078a0004221823f14ba267c59280c7041a042c24483e300961f042aa87890be6166455e86f718c629ec1cf89d1024e062e0128e14818f2cf41e28001047e29742278321157a1efc45787dd005a0ab458c8bf30bd204141e7859d0a2a23f412888a3104e29ec647822f073e3362049c4bb0355000659e8005047e297459e8369152e0cb400087bd0fb217cc3ed840b089e0f3459d84ef09ca27440638b1917e6062c049840b047e29744e880f7167616f41c38a7b0a96228447d8e15164a075c0f786b503aa286a063c0010f7a2cec3f983a6800308fc52e8267157a06ec0008b190c421f843ec83e90ee62cf400280c716762744049caeb03260e7450d400180020de459e400184ce2af400084bd0ba500061f48369152e10b43db823f14ba06ec1e7832d0f1204142798acd133e12f4271854b1526226445088b1117e39d42c581f3054205c41d0801f045202d40008093103211a4239851909b62baa133c4bd0f7e14f43ec423f85862cf208ec11d047e120c19e81ad04cd0b0e3988393156105962118164855b1f6c3ee8ef707d6130c55e409585b20b5401b809485172d1c59e86c315e10a1e17080d282b3153c0ac846483871404046808f01361034499834902fe070a06fc53501bd087e095821e850b1dd43b98336847f04741858483047d099e2a281ae849f10b41b68479074109165aa891d0b0d08ee1158cc284372d841818642841b14541e6837083f70be417e8524839f133474584d4838f19bc66a41bb881616643f041ab88161f82025cc1b009505a629e8c1b087d04d60468008822b002416183b881fb08944348ed681a714dc60440cd861e0ab40e581810781032e025816880b7169c656404b956a1fcc02d80cd1496012c11d8ab505c2108c0e38ab10f0e1adc32e80cb0eda1da43ce8c9b0aee0e9c2e28a6908d203a437e83c50c31032e025823b019a292c02d82e1038e2ac409a8a09000a26fc32e8ab50d6e108c39b87ab01a60e2c2948aa514d229cc1958aad19060834496862f114615a406581150929016e025823b0d5e016c74180e681bf151c10c85fc80b7016c55880cd1496012c11d8ab50d5619b45048aa5044a00144df80fd01be073c19086110a9238fc170894d078a3bbc1ae40fd8f0e064c3f980fd0b46059617082b481bf012c11d8005137e0334525805b15621aac50482250cda2a9435a8787156a3a0c1708423074e06ec3b985830aea227c234882116c6355c3a28ed680b7016c066c04b04762ad406f8ab101f60e64025823b156a0594552889d070229a40d58aad03de033420982cf04ce329c61741ab809608ec1c08a69113a197422a8ab5026e1fcc025823b070229a444e8399156a09ec5428333185603320b2cab101f6012c11d8ab502ca2ab42da87f308460ad41af8e6082cb11541cb8a0900d203ec167804b04762ad41c08adb0fe629a443d827b026e2a8a08ac3c50f0e346c08a41358f0e197455a86b7044a05941c68a691c6a1fcc09a4165937e3a0c025823b044a1e1c32e8ab50d6e0b8421181351d5e0ad449188a30b0504d6025823b08460b8409a81bb039e0f143ec877303f504d6025823b0c2215244a683c503f504561ae83ff0b1a2a1207ec21d049e0eb42c140558b5a01a47048c5480972ad4422804b1562) (ReplayFast.packedGroup 6 0x129c359808504a6178416d87731a06010c21484d2810b019c0008447178a10ea03dc0671a160002019c053169626ac56c804d095e035c0c58371010a155404f8a8101ba09bc28a803301ee0e141174033865a0f8c000878700ce1b1418882210e1a03940c28b59116a24ec44f807f00f600cc5b18ed70fca0fd43a3409f87c600043c380670d8a0c44110870d197e0cac035824501fa227c08080f1112220841398df110050216026837107c6019c0298311000208845a589ab15b212bc06b818b0e1a2c7c08280e511220af414a812700d62a0407984af009a2b644d5810500d60004033870d04420f8c18880e511220b0403f82bd1a9a22d43c3832d030a0a6414e8033113e10bc410820b1abd01ae00080670e1a08841f1831101ca2244160807f057a353413988b50f0e1b1465f832b1996194407e8899113e096412a8b6d10422d8c6518e0b010a0a94444888d110e20bc405809f09ba1964035813902ea074c0de81c0824f019c188800104421c341b883e3163e04140728891057a0a544d58ad901ae062c06d818f01e714541f987c118c503963c38b55132d014e06b818b0b4a014c3218b4b009a035c0c5806700020dc43c383e3065603741378515085a268c1a480f7153a2a4c10f8b2a80a7288406b818b071e014a05dc5a10a82000464488f1089a1d9c45386350946197c5af88cb121a18fa056c0010cba1cdc19987b70f2222c44928957015a0ec464087eb0a8605bc25081790c71014e5a58a2100ce00041b8804d07c6190c195822b1b3e2c7c0828357113e2d8c75786a911322db425780d703160d2406e80531656148425380bb0a2a0fcc242803d0856174c3f0851b039d02ee265837500b1014e19580010a820c8c17a8e5f0792168405b8637086202ea026c0670fda035c0c580dd009a014c0728b4a80a7102c2e3404d81ae062c06e804d00a6039604480d703160e742de80670002288c18880d703161c341c381a080a7109c0fa840b0976024c2b387dd09b61ef41d1404d81ae062c06e81f51696102c25d809301e601340d580530b2e136c06cc5170615013603380010d8a0c4411080d70316024c24484bb0816367c0fa870d06e2013409389d7048e059c54080e50a2a08341968c3d048a2d64665889f112201e44108b63057a06bc00482b71b9a0a6406c81890362082a072c24b08161214049848903ea1f0421a82510682318c1648ce302fa0bcc16a82f90e7a0394320416784ee0d941d2412781ae062c2e184db0b2e1f72026c06700021b14188822113562b6406b818b0e1a1cdc4bf83311232248c48e8a81124a228c442893b070a08e474a874713ae096c2958d4f056e37bc2b3804d100e148432081b10c7903ce06b818b16960374049840b163e367c033800114420c5c321837104562f6c4eb8247066a2264450889f16da21745b18eaf0d52121401e8b2b0b4209a409b816701e500f64bb81271ae600f2089c35d06bd03763f98066815b1edc06e40a587a60f8413f406781ae2ad40568066810b093c00040678002035c55a837115aa269c13187870456019c1f180850e261ebc5a384b9014a1abc00289d50672226444f8b550fde2db40bd8b6312a235343e7833f0bf6182458e80e7070e227435a83fb14fe2bbc7058475065619dc31f8658814b12e40008c6b1246228c002833913a90216033800106e21e1c06b8ab5169202945a384b9163a044c00289d50672227c5b18f070d5e021444e80e7070e108c57783fb14fe09d423488971651063e000822b0f0e25fc0c7823d1245063e0788101065a1edc1f18001045625fc48c89231162084c44a818f1016353414c8033085e0f7a058c56300010296033800106e21e1c06b8555168e12e426f811313aa0ce4288889f16c63c1c04285bc80cf00041b8822b0f0e098c56a80d7156a12e413b80670e260f940528b47163a00144ea87ef05c20e1c53f855b096a0aec44c889f134a2db44108b6315de060415b8ed700d211d456d837b0cee0c1c28a8419059102961b88067000212e413b878701ae2ad42aa8b47055a02c41b280a509d102c606b8ab50fde07d42aa800104ee1e1c53f84b504da226444f85f311fe2d8c1cf89d50162109c39d856b04f22ca2156c0d7156a2d1c2aa800104330e1c17241e585f629fa033cb4703ca019c53f41e5969212e413b800106e21e1c06b8ab506ca0cac10c81e5097607545a382e502262c7460d85bd041a0ab4577421986560d9406b8ab51692102c00087870aaa168c0858b470226306c65f80050576145444c82bf0fc2275444e842d16da1dcc10c85b50585079658e836501ae2ad425c837100022d1c172839f13aa0794264851086bf0e74502435d870e0e0a1a4c33717ea26d218bc38f02c50ae600083171c9d054e19586c5044a1e1c32e825d062e02741658153042e0dac2a385b50571027632e88a711560274410884b123e1de218bc25d0cba0cac36282250f0e32446658899113e24945b1896b0e821de2101ca2313b226bc5418039005a080a00bc3cf044a098c2c78c43002e095407e867b0ca211dc32f814a85cb2c7418b8a6084071cec596408593aa10741788aef1142227439d88fb163a167459440218d8a0c4438683cd04ee08ac3c3826313b216341228899113e22445b6882116c6080c16082bd09fa0b9422388e3056e)) (q (ReplayFast.packedGroup 6 0xe9444c889f0b7a106c5b6892510421aec668825d185e0714219836b00c60572004c01f000e00241b880fb05a1002601082fb004600844ea8aef00d2269c01581f5000e0c542418001044a098c780801f0f5e110c53f855b003a14541e885b1085a0f6c21c8899113e0ba45b688b1104237b41d887e302ba05b405a80bf001206a404880e90a760824643401d804229fc577802b03ea001c18a8483069a008c13b8001074a00d417080e90236043c04f8a95003a1dcc173403583ea0c54241808f05c20e92015c02105f6008c0008f01003e0f9c01089d515de01a407b8225069e227c41087e305120b8c129830716aa25445b188a1104a22644588b6d134e2b54131834d0f5e1dfc221800714fe0cac54a827504aa00ac28a842d1bda05740ec80b9092206640a587cb1b4d00ae04b8443004609dc00383ab07de0e9417080e7165200d42a38ce70d4a014c278809f0a6e12b2010c7ed003f001c03584ed000e01ac0158387010208bc01180010f0e089400f85bd013a0b2c0a9879b042d007e003806b00560e1c170801f004100ae5a483e9005501ae5a583e900fd007e11780f700463c04000878704c6001c0408c910656226444f88a316da22c45b18047003e14545358058803f000411780f70046001c0408c91113e2084112855507de01ac00f8b4b15e60a1c17082751aae0f0c596830709f6151c67380190af20724157854503f9020654183e90846028a02cc001044a1e1c6d483cf0f6e098c003842d00b210ec13f8c43025e095469a814b0e1611e427c84d901022102051ca8307f222bc0a0401f845e03dc0118001044a098c00383ef00d62b745a58af315060b8415c827519220cac3578b2d1132227c073854719ce2db441086a51d1a355c183831900a6027c22b853709f610646f486770146078400f846280a702cc229805281471f0c0e5409f8aea19fc71f402b884622bc0154089800e0c240fa811c8047022404f8022811f2b3c066808e813f0224003809f03450086241831503ea159c2b580c3004200242f68db8813f0fa421188af047e1f82047c1af0afa06a4047817f08c1022606b800700ea062c03e83e9073a01fe211840080fb0e745a5406b8846239a033ce770385014e0df8304809b113c18d87bf047e06ec6d9403381ae2f82010cbbf0a0a17f2003c0670fda001c06b818b0112008406b818b000e00cc1c38a6f00fa2a0a010c0d70316001c1c980d70316001c06e8067009a0c44000822100660dc4198806b000a0b84117805300fa064c6ab81f50906008443e85670a2a2d4c06183f103de3242029c06b0aaa0374026803315e6262455d809f00a501ae06b818b000e0374026806b00fa2bfc1cf822e80fb0374026800700ce014c0c9807e80d70374026803315e6262455d8ae500a60414035405b85360a7c03e404d809a035c0c58393000d013603387ed06e2001c01980d70316013402d800501ba08bc1c380a9073a028c50240a9800e035c042818a81470cac06b818b000e1554000822b0f0e098c01980670e1a0594211805302160fcc20f830d048a194428a839d113222d46de842d039a283c4b6833d0b1614ac0ec831300ca030202dc05b01ae062c089800680b70dc400380d70316037402d8085873a288a02dc00100ce035c0c58033000e08ac02d832b0f0e014c1f18351073a227c0648a1480ff0014117405381ae062c0fa84bb0816024c60d87dd0f7a014c1d1405b873a283a026c39d0301001e03387ed009a00cc57880d703162d2c00380dd0846016c202827b18421f8415a851501be0a142cd8481165603a44eb80691a2618ea02dc0d7031601345a580dd00ee108c00382770aaa26ac56c803306e20bbc085822f03ee120415a856b07e618bc28a8ce100020884033870d00f624aa003c04d169615540198af100ce0a2c06b818b00021c3451086430f2216941b880dd0f0e08ac085832b084601dc00389d701ee0d4405488a1113e21745b1867d0cf611a43b085231656169c09b805b0962161203dc42d0f6e1e4444c889f1162255c0bd858b0fd61d0c16040778aaa102c0fa8093068e0fdc2cb80538a0e0362026c0670fda2c7c026805306e2019c188800100662bc411080d703161c341c882c713ad014e0198af100ce000458f804d0fe62d2c6b6822f01ae062c670800100662bc403387f3065601da026c0d703160c5c06b818b1442367c58f803315e2019c0008371045616cc49188a307360cd2019c0670fda00cc06b818b000a0134033800100a60374117839306e23abc5b282f080a7014c44e803280a7019c3f6803301ba16f401980dd00f6019c00080530d8a0c44110804d095e1c3439b865d0f1a3c1c5b989191246247449288a3112a24ec5d8845b0e8e021419c807f045e0e3453a40858066035c044818a80ff0c441f1810504e6353416083570a6601fc19788ee80f700043c2823517e5014e019804d01ae062c033800101ba0e740b18a150b7a0dc45f9838704560f8c7578105140a248c195831c8067019c3f6806701ae062c5a58033080a05dc06b818b169600cc202805304ee013406e83c700f614543e0833b11ce0da416c84370246028c612818708520d8a03dcb4b01ae062c06e8033080a014c58f804d04ee0df4540807b090a367c56c84af0f6e10b4199839113ae03e405d8b2b0a42) (ReplayFast.packedGroup 6 0x1234000404d96fa0002025ce7b0001011642d80008007000c338403f9ac6000201dcd1f000100e61ee8000806b1c6c000403384620002015c48b0001008e001847e80430d64000401f8e420002008c68f0001002e34a80008013121c00040078db20002001c673000300040018011000e07c4001800907d2002c457844f0d3d005e3f78e4480231fcc58e400b83e2001c190862107f10026004801116910006004855501ae000c00380010316002c07d802900222d2400b800513aa14440c8859d1652086439d4017889e0c3c3df8ddd03763762008c7f30005002e32b800280131fbc001c0070012035c0c5800300162c8416b844f0599002e00180090481000e00580050005002e5a38011000e000c06b818b03ee002c06283ef0976024c084840e8017001c00184f70016035c1b88151000208ec00380d7031600445a58017089e078a00bc0d70316001c1f784008023053c00380d70316004418a801e8023001c00184f70a2a002c1b880d7031600041598899113e2db44588b6319c2002c003800309ee0dc41968ad900021e1406b842d002e01440dc400b8066000e06b818b000600441c3800b0fda29fa005c00901ae000c008818b000e002c07d802b004217cc01480010fda269c4ea8511007e008a010c1f5062a0084228809b011a04d417f81af076a00ec0fe402183ea0084141402b800e002406b818b001600441c380fb0052000c000851507aa1fb44ea851114fe00fc39d81071651008618a8115080d00461688003800e035c0c5800b062a08bc0158003070e0aa425d80930fba1efc0a04003800e035c0c5802101fe098c0fa80010f0a2b643218b4b000609dc1128d6d0126145415081d50dfa103c196801106aa2cac44c88a1113e15042d088ff11f62d8c05b81e90bba25fc098402b845e001c06b818b004203fc00581f500020d94015839d006a35b46488039113223fc0228af30406109c39d85f30ad609e45964045862a12ec04985bd0fba1efc1e54035809a288a015c00701ae062c00583151696007e25d840080231484068400b81ae062c00380010016004400f80fb073a00a41c38a05033e29fa00fc011001600043218a81003e0dc40cf8b46803f035c15840118016181c00480d7000e0004008801f01f600a411d819f0072269c2888023805a132200fc01104ee0d941d282d30015004603a800b81ae062c003800b0022000c1c38a8300961f04227853d09e9000e1f78b4b15021f04001843518c602cc22b83fd058a078c3f04011800208bc00380d70316008400580111ada09dc1a683650072007c35781d50046012c3e083690b7a14f41f5819c80470d9400080f9192222645b68047113e2d8c450885d007208946b6827716922b7457982030e7617e459686530b4209a46ef8658803f1344010401181ae062c0038011003e0e74511823f0a7a012a00fc007169605a4207401181ae062c008839d06d2288a008c0d703160da45a5400b80021e1406b818b0a2a007c005860707ae008c1b88105033e0acc1078ad511321c0c388801103c9008e169800a80230ccc21687910f6e001c5b688b1188610ec12a814a8017145400f82770f6e00043c280d70316001c11780f90042098c11282b3079e35b419688991142227c4518b6d116224946de885d104a23ec5b1801112fe008c1f481d501fa19ec6e6847708f61d8432f800b0056011470a88610b36014c59580d1081e2d1c094803480a7035c0c58001134a0e1c0da4045865a0f3c07c85f90ab213746ca888d02e20bac601402b800211ec23b80f90f6e1e1406b818b000e074405982df029610bc09285a10ab203ac0cb80a702e201140ab4023800e035c0c58021065a00045a48b4b135e1b1402c8e4e8023001c06b818b0042098c19687b700021e146de8925116235b41e7834d01f209dc37e802307d21f842e9812903aa17cc29e81031c2a00ac0088053168e1c2c37f803480a70e1c2278916806b1edc06b818b000e26ac5788b2b150214840a4840708ae10641bb83b10da208e40b8401181ae062c00381d103da02cc0fc8199080e025403c82a705560b74008824c8057098c19687b700021e146de88b116da0f3c00384cb186203bc621827f04aa09f2011c00701ae062c0108b4916960144727402186e203ec1848b4b089e078c200401f80021e1400f860700420dc4082820f0e1212e2010c0d7062e062a00fc7b700021e1406b818b045e03e400f8263079e0cb46ea88991142227c5b688b11b7a23ec5b18021097200d42f98e150056132c13f8c3105d20804028802304ca08b423d828e80a3000438586ff00170cb41e787b7000e10b4265827f05d2002a01ac4b9000e035c0c583e9079e375444f8b6304c60cb43db80010f0a22646de88b116da1f8401586fd085a132c13f82f51862008c17482010b760994439822d08f6221c340865f054500ae0898642804710b4000878518d202b2010c07d1445007e18b8370803b024403340038f82000a004c1f10012001400382d100d5002e100814a8013008c003801f001206b400e848303ea02241b88021168e159c1c3889d0a3e29fc005851507aa02c2005c3150756026c0058456803b007401082fa803b0084003801d06e203ec5a3401d800e008c01089d514fe1e444d38009035a000400f877f088609dc1a6822500a2))) (q (q (ReplayFast.packedGroup 6 0x5c0eb8427073a0e1c03883930052302c004800d135e27645418a23165a2c84195825d0b42009409b80ff18562374108804c801b001c0eb8427070e0e74038839300521fb4004c0011552100c0038b1d097227544d38a7f0ab62ca407f825d0b42009409b85e51ca23012000c00101960024000802b000a003c357807901260e741c383930f5602e4045808f0052166c00d8045012e14e424e85890032004405883290f12008c1f18e7f0c020d4c45088fb0aba11a403a800d040e118c1a581fb006e00c460d83f30bd20ee404d845308a2033a011c02b000201e4007808f0012006c0228387073a025c00c840b09861f7200dc0010d5e01e401587ab0b360e4c014808b00120e741c380b9000a024c257801b0e760f8c73f80330f1218040518c8b09fe1bf44538857008e00e402b81dd0142014c10e83110606356407a88a1113e209447d817b088a11742ae85f504e60af40db802280a70e4c0148113128e285a01cc9bb139a0cac1c44033800200ac1c9802901161abc1ce838700360f8c39d8009017200144e58b15142a29d410e82268047008c02d814c805700ac0008387019500ae00080090196005c1ce80b88023002457289cb163a060c50a4001887e00441be8000802310fc00083830072053c029801100ba09dc1778448802310fc031803900020e0c0a78b4706220dc40048b1f15b226ac030851500221bf402585db025a01944eb401180020e0c13b8039029e00cc0448053001e092c0048093011a1f64008853d005604fc585814504e1019e00787db016a14f40254061801e0d041f9806080c7014c0a7805d80de10fa029c43f00ca00e40008383168e0c441b8821d00122fe413b8b1f06ca024c4eb82470b56014c1f182ef067218040ee8bc30112228444f80a300c6017442e882511f605ec37e811f088a35e42ce82bd036e370414b86b080a7053c20580530169004e1f28c29114223ec30380130c6213fc3358853028501961c2800080c310d4049824b0efa02240048c6300e625dc03e8293016500ce1258345001a02c40468551016d00065408ad91356195c0048093087e053c007808b00de2d1c00f803d06e22fe419583e300662bc4000804b1a221f6c1b480670dce145435a8095085a1edc5108311043a2e140af8899113e0954458882102f639d4146827300c205c2000c03315e2195c21f814f011601bc01e837100122c7c0828a8100022fe45a3800f15b226ac2ed853d018e306c3ec8b2b0a2a1bf42a0859f010610b42cf854107c604142a58a931132228409d88b111f638c405240338cae10fc0a7803d000207dc045806f06e20f8c0048b1f020a2a041958bf9168e2b644d580890ba20e6c510821d170a019401988a10be614f459588fb00961504789809080cb01bc045800f18361f642b585150dfa18bc03d403d801e0f1c0258b568003275c32b814f087e007c5a3806f01162a040048b1f15b226ac049837106560f8c1118899113e22c4410800115e20bbc064809500ce012c29e8c1b0a2a10b43db84cb0b160b3c0ec80650a620c4c41c400186e2275c32b814f001e0024049803d0be60bf435980330896129c290800100861df201ec0890cae10fc0a7808b00de0f8c0078a8100122c7c0498c1b0fb2145401e842d05ea2caa03fc62f1ce5007e007801f052101de1f1854a80df003c25d840b0fb901663b9854f019a1192029c0ab1889006e04e8089001e102c05587dd0986006400d8052806700cc0498089007901260ed82dc80871654070804280671acc0498089094e08140464009809200140a7800f001201bc0258657074d0026024814f00fe195c211848100b200241b88b4707da00e42aa810b15022b644d5800f087e0e9c0fb80770186031c60d86fd0ad6034c25485150c5e03a40198a21043a01ec181407f86b60122037c24b001e01242a4861103d602c41a284e1022e0302004c04900de0022019c0950092120427780d309c2029c135803303fd002601c814f009200242e5808900fe027404f860b08f900e621f808b029d008601080391bd1014e04984cf06021302024c1f1015a003c02486af00f2024c1ce83870f56125c1028953099e014c0e340ad809201e4357801701cd0126056824b06ca15540a781110c86035c21f804906fa2bc41b88b4701160054085821d0c5502b656c80d080930024056807f009615246118049016103460a7800f01a22a044d580d7087e275c32b842301ca0e9c2e2807701d62bc402583f306e2005406e8515165610b409b85a704d21a8c67f88a703b2017c459836c81d7003c12440e5884602b405481ad013a037e01a887681bb152429a844081b32bbc25c841d14c10346045843e8197035c06540c9843a15ca000c1590001030e17b800081833b9c000405780ae0002037c06f000102fe12180008117022c00040bb82d6000205cc119000102de28e8000816b170400040b387760002058c31f000102b62f380008157392c000400f801e0002054c1b30001029e05580008147051c000409f834e000204ec1950001025e4cc8000812b1ab4000409389560002048c9670001023e1b38000811b1e7c00040898cce000203fc6d7000101f6369800080f31b340004075882e0002038c071000101ae1bf800080cf0694000402f805e000202cc4990001014e5dd800080a3) (ReplayFast.packedGroup 5 0xa4006808b16921e0c25c8003098e2b544d3801706e60e1c170809914fe1e6c5a78547015e155c0218d030aee0144241806b0022038a00bc009070e000400480290006003400b801915ca1e245778a6f0fda2bcc0378325113e208400d8d2b0336283a00dc39d00110066000800900062bbc39b80290aaa0e1c537839d1a56283c3f684eb15e5005e0018aef011612fa006c7f3001a000c4ea801701b20062006c08b002d002600483850002195c0018af106e22a040068b470e6e1af400d87ed1696008c275855501b5008e19b80088037022c062401180020f9c3d7832b1d5210b44538b531166013c11981e704fe0ec408080f112220854176816f02e60dbc6e3849f0c710036037814e8013000c57883710cae275c004838305a22d2c045806f03262d1a004c00113ae0dc4131800315e2195c1b98443150200245a5800f011601bc00a8067168e0fcc39b86bd0a2a10b4006874d17f2108c1d3804b01ba2cac24f82691c821a6a006c001085a1edc35e873707c60cac1318ad91356086c54e8a93113222845aa8b2b025604cc09788b112ae21c41ca8e7503e61fac0b9862f0c7210542c889110a5a166c237880a80130e943f680bc800f07646fa400380060e4c0008003001200ec201808b000e0e1c1cf8029001a01040378011084e0e74204801b0e6e00ac3c48025043a0c4435f83390046228444f8a7711f620842d085410ac2394414640258002000c0148009070e022c0068011073a006c39b802b0f1201bc1f1839f0082102401d8aa9022625b450b832b00ee16841e481370a8200b472f832305ea009444c818d121a17e401387e9128203541b0402b800229d450a86bf09d50036001800d0051008e0ef8000801b0004001839f0076100c00687f30037000c004839f163a015c4ea400380060e4400183850002002432b8b47002201bc045801b01b6288200dc39b00050066007840b0fba1f6c261803e8007002432b803d0002195c008800900de022c020800f095e2fe420489ab15b20dc45a38067163e0f8c1f98515065a00641c1821d0d7e0c44181815f1132228444f8b5504b6095c492882511f620840bd839511c60adc14682730b2605c40018e130be617e43ec86fd0259000e001863d02aa0354403401980020dc4004865700ce0fcc28a832d00de022c1f1826300222c7c5a38ad9135601042048bf9095e2a0406d828100da226444f8b5516da22c44ab80ef02f60e5421d8ded0e6e1edc216826104be1fac2c583b102e618e4488890f1226202c31f83bf04521c3c07640118012007c00780a9035a108c06f83a6801b0e740174009829e0014000814f000e)) (q (ReplayFast.packedGroup 4 0x1cdc00c801d00de064c00f800f00060b8421183a70a4e0e7401a80e3140a21dc3db842d050e152406e84e7142e04842d3807f02c1007600086bd001200a4001801d0192087443d887d124a2d4c1c3800104ee2a0c2898b9d191e03fc2128b20803b02140044011801600340098001001200341ce801d0022022c00180191642021c51181d7070e119a00ec00b001a004c0008009001a0c541ce83870022022c0058737002e00a4131800306e600641548b210a26288c195825d0b5a03fc3cd832700d2179409585910b2a18bc284855706de101c01080e3003a016405f82dc80331fb400540138fda08ba008c00100120034170839d070e022c005873700060dcc3f680810a26288c3cd8b4f0a8e02bc2ab862f008601441b7806b01c5002e0008017001a00240148003088612e44ea89a715aa131c034800b043a004458e87890b5a03fc02b8b4907ca389438b8c291142227c42e88fb104201540ad850d056e0a24009810c8023000400489d5097200a40018373070e026453f879b0b0216e4095887b16da0b2a005c009002e003400883870002002401489d5163a03fc2d6808b169212e4034826300060dcc04c8a7f0f360c9c195825d0bca04ac2c885950aae14243bb853f0176101c1a18283062a106411b82110092002a008c0010012) (q (ReplayFast.packedGroup 2 0x2d1c1c98001800200140044001801a002c0098009070e0004001800b002e00240148011001a1cdc00c801d00de064c221801500362854502896d141616b403b832b1132228444f8b6d11622174003800f01c610b409e858b0452017c6a5400f803e0fcc60d80ab04cd000e000800b002e00240148011001a) (ReplayFast.packedGroup 0 0xf88003000a00043f98007072600f2003c00107262d2a002c7ed0007)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h120 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R Z3290 u60 60) 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z3980,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1537,Z2342⟩,⟨⟨Z265,Z3512,Z265,Z265⟩,⟨Z977,(R Z4047 u60 60),Z977,Z977⟩,Z1737,Z2566⟩,⟨⟨Z457,Z3718,Z457,Z457⟩,⟨(R u71 Z1174 71),Z4120,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u37 Z1915 37),Z2757⟩,⟨⟨Z635,Z3909,Z635,Z635⟩,(R u92 Z1424 92),Z2191,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,(R Z3996 u60 60),Z877,Z877⟩,Z1559,Z2372⟩,⟨⟨(R u71 Z319 71),Z3569,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z4065,Z1032,Z1032⟩,Z1787,Z2619⟩,⟨⟨Z487,Z3782,Z487,Z487⟩,⟨Z1219,Z4138,Z1219,Z1219⟩,(R u37 (R u7 Z1974 7) 37),Z2796⟩,⟨⟨Z685,Z3928,Z685,Z685⟩,(R u92 Z1440 92),Z2227,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨Z908,(R Z4013 u120 120),Z908,Z908⟩,(R Z1604 u127 127),(R Z2434 u127 127)⟩,⟨⟨Z360,Z3616,Z360,Z360⟩,⟨Z1102,Z4085,Z1102,Z1102⟩,Z1844,Z2657⟩,⟨⟨Z515,Z3833,Z515,Z515⟩,⟨(R u121 Z1274 121),(R Z4158 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2067 57),Z2863⟩,⟨⟨Z728,Z3946,Z728,Z728⟩,Z1498,Z2259,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z157,Z3443,Z157,Z157⟩,⟨Z935,(R Z4030 u120 120),Z935,Z935⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z427 65),Z3665,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z4103,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1890 101),(R Z2696 u120 120)⟩,⟨⟨(R u92 Z575 92),Z3886,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1328 92),Z2141,(R u57 Z2926 57)⟩,⟨⟨Z775,Z3963,Z775,Z775⟩,Z1515,Z2299,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3320,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z847 65),Z3984,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1541,Z2349⟩,⟨⟨(R Z271 u5 5),Z3521,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z994 u28 28),Z4052,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1753,Z2580⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨Z1183,(R Z4124 u120 120),Z1183,Z1183⟩,(R u101 Z1934 101),Z2764⟩,⟨⟨(R Z651 u69 69),Z3915,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1428 92),Z2198,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,Z4001,Z881,Z881⟩,Z1564,Z2376⟩,⟨⟨(R u71 Z327 71),Z3575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,Z4069,Z1051,Z1051⟩,Z1813,Z2641⟩,⟨⟨Z492,Z3789,Z492,Z492⟩,⟨Z1235,(R Z4143 u120 120),Z1235,Z1235⟩,(R u101 (R u71 Z2000 71) 101),(R Z2800 u120 120)⟩,⟨⟨Z701,(R Z3932 u120 120),Z701,Z701⟩,(R u92 Z1446 92),Z2234,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3401,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z912,Z4018,Z912,Z912⟩,(R u64 Z1616 64),Z2450⟩,⟨⟨(R u71 Z368 71),Z3641,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1112,Z4089,Z1112,Z1112⟩,Z1854,Z2666⟩,⟨⟨Z538,Z3861,Z538,Z538⟩,⟨(R u121 Z1280 121),(R Z4163 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2096 121),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z742 71),Z3950,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1502,Z2263,Z3167⟩⟩,⟨⟨⟨Z161,Z3454,Z161,Z161⟩,⟨Z944,Z4035,Z944,Z944⟩,Z1712,(R u121 Z2519 121)⟩,⟨⟨Z440,Z3674,Z440,Z440⟩,⟨(R u7 Z1141 7),Z4107,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1896 101),(R u37 Z2703 37)⟩,⟨⟨(R u92 Z588 92),Z3897,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1358,Z2147,(R u121 Z2935 121)⟩,⟨⟨Z782,Z3967,Z782,Z782⟩,Z1520,(R u101 Z2311 101),(R u63 Z3227 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z3988,Z864,Z864⟩,Z1545,Z2361⟩,⟨⟨Z293,Z3530,Z293,Z293⟩,⟨(R u92 Z1011 92),Z4056,(R u92 Z1011 92),(R u92 Z1011 92)⟩,Z1758,(R Z2589 u122 122)⟩,⟨⟨Z476,Z3753,Z476,Z476⟩,⟨Z1195,Z4128,Z1195,Z1195⟩,(R u101 Z1938 101),Z2770⟩,⟨⟨Z667,Z3920,Z667,Z667⟩,(R u92 Z1432 92),Z2218,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4005,Z894,Z894⟩,(R u63 Z1571 63),Z2383⟩,⟨⟨(R u71 Z332 71),Z3589,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u69 69),Z4073,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1822,Z2645⟩,⟨⟨Z497,Z3805,Z497,Z497⟩,⟨(R u57 Z1245 57),Z4148,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2030,(R Z2805 u120 120)⟩,⟨⟨Z705,Z3936,Z705,Z705⟩,Z1470,Z2250,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4022,Z916,Z916⟩,(R u92 Z1637 92),Z2483⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,⟨Z1121,Z4093,Z1121,Z1121⟩,Z1867,Z2677⟩,⟨⟨Z546,Z3876,Z546,Z546⟩,(R Z1310 u28 28),(R u121 Z2109 121),(R u57 Z2918 57)⟩,⟨⟨Z758,Z3954,Z758,Z758⟩,Z1507,Z2267,Z3192⟩⟩,⟨⟨⟨Z188,Z3477,Z188,Z188⟩,⟨Z958,Z4039,Z958,Z958⟩,Z1726,(R u121 Z2532 121)⟩,⟨⟨Z446,Z3696,Z446,Z446⟩,⟨(R u7 Z1149 7),(R Z4111 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨Z605,Z3901,Z605,Z605⟩,(R Z1365 u28 28),Z2154,(R u121 Z2939 121)⟩,⟨⟨Z797,Z3971,Z797,Z797⟩,Z1529,Z2325,(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z3992,Z871,Z871⟩,Z1553,Z2367⟩,⟨⟨(R u7 Z304 7),Z3563,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,Z4060,Z1025,Z1025⟩,Z1762,Z2594⟩,⟨⟨Z483,Z3775,Z483,Z483⟩,⟨Z1201,Z4134,Z1201,Z1201⟩,Z1957,Z2777⟩,⟨⟨Z678,Z3924,Z678,Z678⟩,(R u92 Z1436 92),Z2222,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4009,Z903,Z903⟩,Z1582,Z2404⟩,⟨⟨(R u7 Z337 7),Z3603,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1091,Z4077,Z1091,Z1091⟩,Z1840,Z2650⟩,⟨⟨Z505,Z3826,Z505,Z505⟩,⟨(R u57 Z1253 57),Z4153,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2058 u120 120),Z2813⟩,⟨⟨(R u7 Z719 7),Z3942,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1494,Z2255,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z153,Z3434,Z153,Z153⟩,⟨Z922,Z4026,Z922,Z922⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128)⟩,⟨⟨(R u65 Z418 65),Z3658,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1126,(R Z4097 u60 60),Z1126,Z1126⟩,(R u37 Z1873 37),Z2687⟩,⟨⟨(R Z569 u28 28),Z3881,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1314 u28 28),Z2128,(R u57 Z2922 57)⟩,⟨⟨Z769,Z3958,Z769,Z769⟩,Z1511,Z2274,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z247,Z3505,Z247,Z247⟩,⟨Z971,Z4043,Z971,Z971⟩,Z1731,Z2562⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,⟨(R u71 Z1167 71),Z4116,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨(R Z621 u5 5),Z3905,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1375 92),(R Z2167 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z804,Z3975,Z804,Z804⟩,Z1533,Z2336,(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z833,Z3981,Z833,Z833⟩,Z1538,Z2346⟩,⟨⟨Z267,Z3514,Z267,Z267⟩,⟨Z980,Z4048,Z980,Z980⟩,Z1749,Z2567⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,⟨(R u71 Z1175 71),Z4121,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1931,Z2758⟩,⟨⟨Z641,Z3910,Z641,Z641⟩,(R u92 Z1425 92),Z2193,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3336,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z878,Z3997,Z878,Z878⟩,(R u63 Z1560 63),Z2373⟩,⟨⟨(R u71 Z320 71),Z3570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1046 u5 5),Z4066,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1788,Z2623⟩,⟨⟨Z488,Z3783,Z488,Z488⟩,⟨Z1220,Z4140,Z1220,Z1220⟩,(R u101 (R u71 Z1988 71) 101),Z2797⟩,⟨⟨Z687,Z3929,Z687,Z687⟩,(R u92 Z1441 92),Z2228,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z909,(R Z4014 u60 60),Z909,Z909⟩,Z1606,Z2435⟩,⟨⟨(R u71 Z364 71),Z3620,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z4086,Z1105,Z1105⟩,Z1847,Z2659⟩,⟨⟨Z519,Z3835,Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z4159 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2070 57),(R u64 Z2868 64)⟩,⟨⟨(R u71 Z733 71),Z3947,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1499,Z2260,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z158,Z3445,Z158,Z158⟩,⟨Z938,(R Z4031 u60 60),Z938,Z938⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z430 65),Z3666,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z4104,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1891 101),(R Z2698 u120 120)⟩,⟨⟨(R u92 Z578 92),Z3890,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1339 u122 122),Z2142,(R u57 Z2927 57)⟩,⟨⟨Z776,Z3964,Z776,Z776⟩,Z1517,(R u101 Z2304 101),(R u64 (R u63 Z3218 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z3985,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1542,Z2353⟩,⟨⟨Z284,Z3522,Z284,Z284⟩,⟨(R Z995 u28 28),Z4053,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1754,Z2583⟩,⟨⟨Z470,Z3741,Z470,Z470⟩,⟨Z1189,(R Z4125 u120 120),Z1189,Z1189⟩,(R u101 Z1935 101),Z2765⟩,⟨⟨Z652,Z3916,Z652,Z652⟩,(R u92 Z1429 92),Z2203,Z2999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z4002,Z882,Z882⟩,Z1565,Z2377⟩,⟨⟨(R u71 Z328 71),Z3577,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1053,Z4070,Z1053,Z1053⟩,Z1814,Z2642⟩,⟨⟨Z493,Z3791,Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z4144 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2011,(R Z2801 u120 120)⟩,⟨⟨Z702,(R Z3933 u60 60),Z702,Z702⟩,Z1447,Z2236,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z4019,Z913,Z913⟩,(R u64 Z1626 64),(R u64 Z2451 64)⟩,⟨⟨(R u71 Z369 71),Z3644,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1115,Z4090,Z1115,Z1115⟩,Z1856,(R Z2668 u60 60)⟩,⟨⟨Z540,Z3866,Z540,Z540⟩,⟨Z1282,(R Z4165 u60 60),Z1282,Z1282⟩,(R u121 Z2100 121),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z745 71),Z3951,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1503,Z2264,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z163,Z3456,Z163,Z163⟩,⟨Z947,Z4036,Z947,Z947⟩,Z1723,(R u121 Z2523 121)⟩,⟨⟨Z441,Z3679,Z441,Z441⟩,⟨(R u7 Z1143 7),Z4108,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u101 Z1898 101),(R u37 Z2710 37)⟩,⟨⟨Z594,Z3898,Z594,Z594⟩,(R Z1362 u28 28),Z2148,(R u121 Z2936 121)⟩,⟨⟨Z787,Z3968,Z787,Z787⟩,Z1524,(R u101 Z2316 101),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z865,Z3989,Z865,Z865⟩,Z1546,Z2362⟩,⟨⟨(R Z294 u69 69),Z3531,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1019,Z4057,Z1019,Z1019⟩,Z1759,(R Z2591 u122 122)⟩,⟨⟨Z479,Z3754,Z479,Z479⟩,⟨Z1198,Z4129,Z1198,Z1198⟩,(R u101 Z1939 101),Z2771⟩,⟨⟨Z668,Z3921,Z668,Z668⟩,(R u92 Z1433 92),Z2219,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z4006,Z895,Z895⟩,(R u63 Z1572 63),(R u63 Z2388 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3591,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),Z4074,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1831,Z2646⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,⟨(R u57 Z1248 57),(R Z4149 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2033,Z2806⟩,⟨⟨(R u7 Z710 7),Z3939,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1472,Z2251,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3430,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4023,Z917,Z917⟩,(R u92 Z1638 92),(R Z2484 u128 128)⟩,⟨⟨(R u1 Z398 1),Z3652,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,Z4094,Z1123,Z1123⟩,Z1868,Z2681⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,(R Z1311 u28 28),Z2112,(R u57 Z2919 57)⟩,⟨⟨Z759,Z3955,Z759,Z759⟩,Z1508,Z2268,Z3193⟩⟩,⟨⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z961,Z4040,Z961,Z961⟩,Z1727,Z2541⟩,⟨⟨Z450,Z3707,Z450,Z450⟩,⟨(R u71 Z1158 71),Z4112,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1905,(R u101 Z2732 101)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,(R Z1366 u28 28),Z2158,(R u121 Z2940 121)⟩,⟨⟨Z798,Z3972,Z798,Z798⟩,Z1530,Z2329,(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3993,Z873,Z873⟩,Z1554,Z2368⟩,⟨⟨(R u7 Z305 7),Z3564,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1027,(R Z4061 u120 120),Z1027,Z1027⟩,Z1763,Z2615⟩,⟨⟨Z484,Z3776,Z484,Z484⟩,⟨Z1206,Z4135,Z1206,Z1206⟩,(R u37 (R u7 Z1962 7) 37),Z2784⟩,⟨⟨Z679,Z3925,Z679,Z679⟩,(R u92 Z1437 92),Z2223,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,Z4010,Z905,Z905⟩,Z1590,Z2409⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1097,Z4079,Z1097,Z1097⟩,Z1841,Z2651⟩,⟨⟨Z509,Z3828,Z509,Z509⟩,⟨(R u121 Z1268 121),(R Z4154 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2060 u120 120),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z722 7),Z3943,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1495,Z2256,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z154,Z3436,Z154,Z154⟩,⟨Z924,Z4027,Z924,Z924⟩,(R u37 (R u1 Z1672 1) 37),Z2488⟩,⟨⟨(R u65 Z421 65),Z3660,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1127,(R Z4098 u60 60),Z1127,Z1127⟩,(R u37 Z1885 37),Z2688⟩,⟨⟨(R Z570 u28 28),Z3883,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1322,Z2138,(R u57 Z2923 57)⟩,⟨⟨Z770,Z3960,Z770,Z770⟩,Z1512,Z2276,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z261,Z3508,Z261,Z261⟩,⟨Z973,Z4044,Z973,Z973⟩,Z1732,Z2563⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,⟨(R u71 Z1169 71),Z4117,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u37 Z1911 37),Z2748⟩,⟨⟨(R Z625 u5 5),Z3906,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1393,(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z805,(R Z3976 u120 120),Z805,Z805⟩,Z1534,Z2339,(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z3982,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1539,Z2347⟩,⟨⟨(R Z269 u5 5),Z3515,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z992 u28 28),Z4050,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1750,Z2568⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨Z1177,Z4122,Z1177,Z1177⟩,(R u101 Z1932 101),Z2760⟩,⟨⟨Z644,Z3913,Z644,Z644⟩,(R u92 Z1426 92),Z2194,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,Z3999,Z879,Z879⟩,(R u63 Z1562 63),Z2374⟩,⟨⟨(R u71 Z321 71),Z3572,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1049 u5 5),Z4067,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1791,Z2626⟩,⟨⟨Z489,Z3784,Z489,Z489⟩,⟨Z1222,Z4141,Z1222,Z1222⟩,(R u101 (R u71 Z1997 71) 101),Z2798⟩,⟨⟨Z690,Z3930,Z690,Z690⟩,(R u92 Z1444 92),Z2230,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3394,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z4015,Z910,Z910⟩,(R u64 Z1610 64),(R u64 Z2438 64)⟩,⟨⟨(R u71 Z366 71),Z3632,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1106,Z4087,Z1106,Z1106⟩,Z1850,Z2660⟩,⟨⟨Z529,Z3841,Z529,Z529⟩,⟨(R u121 Z1277 121),Z4160,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2074 57),(R u64 Z2874 64)⟩,⟨⟨(R u71 Z739 71),Z3948,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1500,Z2261,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z159,Z3446,Z159,Z159⟩,⟨Z940,Z4032,Z940,Z940⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z431 65),Z3668,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z4105,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 Z1892 101),(R Z2699 u120 120)⟩,⟨⟨(R u92 Z584 92),Z3895,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1341,Z2143,(R u57 Z2928 57)⟩,⟨⟨Z777,Z3965,Z777,Z777⟩,Z1518,(R u101 Z2307 101),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z3986,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1543,Z2356⟩,⟨⟨Z287,Z3524,Z287,Z287⟩,⟨(R Z996 u28 28),Z4054,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1755,Z2586⟩,⟨⟨Z472,Z3746,Z472,Z472⟩,⟨Z1193,(R Z4126 u60 60),Z1193,Z1193⟩,(R u101 Z1936 101),Z2766⟩,⟨⟨Z656,Z3917,Z656,Z656⟩,(R u92 Z1430 92),Z2214,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨Z61,Z3352,Z61,Z61⟩,⟨Z884,Z4003,Z884,Z884⟩,(R u63 Z1566 63),Z2379⟩,⟨⟨(R u71 Z330 71),Z3578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,Z4071,Z1054,Z1054⟩,Z1817,Z2643⟩,⟨⟨Z494,Z3792,Z494,Z494⟩,⟨(R u57 Z1242 57),Z4145,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2023,(R Z2802 u120 120)⟩,⟨⟨Z703,(R Z3934 u60 60),Z703,Z703⟩,Z1461,Z2238,Z3105⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z914,Z4020,Z914,Z914⟩,(R Z1627 u28 28),Z2463⟩,⟨⟨(R u71 Z370 71),Z3645,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1119,Z4091,Z1119,Z1119⟩,Z1865,Z2675⟩,⟨⟨Z541,Z3868,Z541,Z541⟩,Z1288,(R u121 Z2102 121),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z746 71),Z3952,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1505,Z2265,(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z164,Z3463,Z164,Z164⟩,⟨Z950,Z4037,Z950,Z950⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨Z443,Z3689,Z443,Z443⟩,⟨(R u7 Z1145 7),Z4109,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1899 101),(R u37 Z2716 37)⟩,⟨⟨Z599,Z3899,Z599,Z599⟩,(R Z1363 u28 28),Z2150,(R u121 Z2937 121)⟩,⟨⟨Z794,Z3969,Z794,Z794⟩,Z1527,(R u101 Z2317 101),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3990,Z866,Z866⟩,Z1547,Z2365⟩,⟨⟨(R Z295 u69 69),Z3534,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z4058,Z1023,Z1023⟩,Z1760,(R Z2592 u122 122)⟩,⟨⟨Z480,Z3756,Z480,Z480⟩,⟨Z1199,Z4132,Z1199,Z1199⟩,(R u101 Z1940 101),Z2772⟩,⟨⟨Z673,Z3922,Z673,Z673⟩,(R u92 Z1434 92),Z2220,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4007,Z897,Z897⟩,Z1580,(R u63 Z2394 63)⟩,⟨⟨Z334,Z3593,Z334,Z334⟩,⟨Z1076,(R Z4075 u120 120),Z1076,Z1076⟩,Z1833,Z2647⟩,⟨⟨Z500,Z3816,Z500,Z500⟩,⟨(R u57 Z1250 57),(R Z4150 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2048,Z2807⟩,⟨⟨(R u7 Z713 7),Z3940,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1487,Z2252,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z919,Z4024,Z919,Z919⟩,(R u92 Z1644 92),(R Z2485 u128 128)⟩,⟨⟨Z410,Z3653,Z410,Z410⟩,⟨Z1124,(R Z4095 u120 120),Z1124,Z1124⟩,Z1869,Z2682⟩,⟨⟨Z555,Z3879,Z555,Z555⟩,(R Z1312 u28 28),Z2117,(R u57 Z2920 57)⟩,⟨⟨Z764,(R Z3956 u120 120),Z764,Z764⟩,Z1509,Z2269,Z3194⟩⟩,⟨⟨⟨Z191,Z3501,Z191,Z191⟩,⟨Z964,Z4041,Z964,Z964⟩,Z1728,Z2547⟩,⟨⟨Z451,Z3708,Z451,Z451⟩,⟨(R u71 Z1163 71),Z4114,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 Z1906 37),(R u101 Z2734 101)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,(R u92 Z1370 92),(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z800,Z3973,Z800,Z800⟩,Z1531,Z2330,(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3333,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3994,Z875,Z875⟩,(R u63 Z1557 63),Z2369⟩,⟨⟨(R u7 Z306 7),Z3566,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1028,(R Z4062 u60 60),Z1028,Z1028⟩,Z1765,Z2616⟩,⟨⟨Z485,Z3778,Z485,Z485⟩,⟨Z1209,(R Z4136 u120 120),Z1209,Z1209⟩,(R u37 (R u7 Z1971 7) 37),Z2786⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,(R u92 Z1438 92),Z2224,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,Z4011,Z906,Z906⟩,Z1591,Z2415⟩,⟨⟨(R u7 Z340 7),Z3614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1098,Z4080,Z1098,Z1098⟩,Z1842,Z2653⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R u121 Z1270 121),(R Z4155 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2061 u120 120),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u7 Z723 7),Z3944,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1496,Z2257,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z155,Z3437,Z155,Z155⟩,⟨Z926,Z4028,Z926,Z926⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z422 65),Z3661,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1128,Z4099,Z1128,Z1128⟩,(R u37 (R Z1888 u5 5) 37),Z2689⟩,⟨⟨(R Z571 u28 28),Z3884,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1325 92),Z2139,(R u57 Z2924 57)⟩,⟨⟨Z771,Z3961,Z771,Z771⟩,Z1513,(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z263,Z3509,Z263,Z263⟩,⟨Z974,Z4045,Z974,Z974⟩,Z1734,Z2564⟩,⟨⟨Z455,Z3715,Z455,Z455⟩,⟨(R u71 Z1171 71),Z4118,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u37 Z1912 37),Z2753⟩,⟨⟨Z628,Z3907,Z628,Z628⟩,(R u92 Z1421 92),(R Z2169 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z811,(R Z3977 u60 60),Z811,Z811⟩,Z1535,Z2340,(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z3983,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1540,Z2348⟩,⟨⟨(R Z270 u5 5),Z3519,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z993,Z4051,Z993,Z993⟩,Z1752,Z2579⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,⟨Z1182,Z4123,Z1182,Z1182⟩,(R u101 Z1933 101),Z2762⟩,⟨⟨(R Z647 u69 69),Z3914,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1427 92),Z2195,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,Z4000,Z880,Z880⟩,(R u63 Z1563 63),Z2375⟩,⟨⟨(R u71 Z322 71),Z3574,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1050,Z4068,Z1050,Z1050⟩,Z1799,Z2630⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,⟨(R Z1231 u120 120),Z4142,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u101 (R u71 Z1999 71) 101),Z2799⟩,⟨⟨Z699,(R Z3931 u120 120),Z699,Z699⟩,(R u92 Z1445 92),Z2232,(R u92 Z3088 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3395,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4017,Z911,Z911⟩,(R u64 Z1615 64),Z2439⟩,⟨⟨(R u71 Z367 71),Z3635,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1109,Z4088,Z1109,Z1109⟩,Z1852,Z2663⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨(R u121 Z1279 121),(R (R Z4162 u60 60) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2093 121),Z2882⟩,⟨⟨(R u71 Z740 71),Z3949,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1501,Z2262,Z3158⟩⟩,⟨⟨⟨Z160,Z3449,Z160,Z160⟩,⟨Z943,Z4034,Z943,Z943⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z436,Z3670,Z436,Z436⟩,⟨(R u7 Z1139 7),Z4106,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1895 101),Z2700⟩,⟨⟨(R u92 Z586 92),Z3896,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1355,Z2145,(R u57 Z2929 57)⟩,⟨⟨Z780,Z3966,Z780,Z780⟩,Z1519,(R u101 Z2310 101),(R u63 Z3226 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z3987,Z859,Z859⟩,Z1544,Z2358⟩,⟨⟨Z290,Z3528,Z290,Z290⟩,⟨(R u92 Z998 92),Z4055,(R u92 Z998 92),(R u92 Z998 92)⟩,Z1757,(R Z2588 u122 122)⟩,⟨⟨Z473,Z3752,Z473,Z473⟩,⟨Z1194,(R Z4127 u60 60),Z1194,Z1194⟩,(R u101 Z1937 101),Z2769⟩,⟨⟨Z657,Z3919,Z657,Z657⟩,(R u92 Z1431 92),Z2217,(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z891,Z4004,Z891,Z891⟩,(R u63 Z1569 63),Z2382⟩,⟨⟨(R u71 Z331 71),Z3579,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1058,Z4072,Z1058,Z1058⟩,Z1818,Z2644⟩,⟨⟨Z496,Z3793,Z496,Z496⟩,⟨(R u57 Z1244 57),Z4147,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2028,(R Z2803 u120 120)⟩,⟨⟨Z704,Z3935,Z704,Z704⟩,Z1469,Z2241,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4021,Z915,Z915⟩,(R u92 Z1633 92),(R Z2482 u128 128)⟩,⟨⟨Z386,Z3647,Z386,Z386⟩,⟨Z1120,Z4092,Z1120,Z1120⟩,Z1866,Z2676⟩,⟨⟨Z545,Z3875,Z545,Z545⟩,(R Z1309 u28 28),(R u121 Z2106 121),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z749 71),Z3953,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1506,Z2266,Z3183⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨Z956,Z4038,Z956,Z956⟩,Z1725,(R u121 Z2529 121)⟩,⟨⟨Z444,Z3691,Z444,Z444⟩,⟨(R u7 Z1146 7),(R Z4110 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 Z1901 101),Z2722⟩,⟨⟨Z602,Z3900,Z602,Z602⟩,(R Z1364 u28 28),Z2152,(R u121 Z2938 121)⟩,⟨⟨Z795,Z3970,Z795,Z795⟩,Z1528,(R u101 Z2320 101),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3991,Z868,Z868⟩,Z1550,Z2366⟩,⟨⟨(R Z296 u69 69),Z3550,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1024,Z4059,Z1024,Z1024⟩,Z1761,(R Z2593 u122 122)⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,(R u101 Z1941 101),Z2773⟩,⟨⟨Z675,Z3923,Z675,Z675⟩,(R u92 Z1435 92),Z2221,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z4008,Z899,Z899⟩,Z1581,(R u63 Z2401 63)⟩,⟨⟨(R u7 Z335 7),Z3596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1080,(R Z4076 u60 60),Z1080,Z1080⟩,Z1839,Z2648⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨(R u57 Z1251 57),Z4151,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2055,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z716 7),Z3941,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1489,Z2254,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z152,Z3433,Z152,Z152⟩,⟨Z921,Z4025,Z921,Z921⟩,(R Z1656 u128 128),(R Z2486 u128 128)⟩,⟨⟨(R u65 Z415 65),Z3656,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1125,(R Z4096 u120 120),Z1125,Z1125⟩,Z1870,Z2683⟩,⟨⟨(R Z567 u28 28),Z3880,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1313,Z2126,(R u57 Z2921 57)⟩,⟨⟨Z765,(R Z3957 u60 60),Z765,Z765⟩,Z1510,Z2273,Z3204⟩⟩,⟨⟨⟨Z192,Z3503,Z192,Z192⟩,⟨Z970,Z4042,Z970,Z970⟩,Z1729,Z2560⟩,⟨⟨Z452,Z3710,Z452,Z452⟩,⟨(R u71 Z1165 71),Z4115,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨⟨(R Z620 u5 5),Z3904,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 Z1373 92),(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z803,Z3974,Z803,Z803⟩,Z1532,Z2335,(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3334,Z35,Z35⟩,⟨Z876,(R Z3995 u120 120),Z876,Z876⟩,Z1558,Z2371⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3568,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1030,Z4063,Z1030,Z1030⟩,Z1773,Z2618⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨Z1210,(R Z4137 u60 60),Z1210,Z1210⟩,(R u37 (R u7 Z1973 7) 37),Z2788⟩,⟨⟨Z683,Z3927,Z683,Z683⟩,(R u92 Z1439 92),Z2225,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4012,Z907,Z907⟩,(R Z1603 u127 127),(R Z2432 u127 127)⟩,⟨⟨(R u7 Z342 7),Z3615,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1101,Z4081,Z1101,Z1101⟩,Z1843,Z2654⟩,⟨⟨Z514,Z3830,Z514,Z514⟩,⟨(R u121 Z1271 121),Z4156,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2064,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z725 7),Z3945,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1497,Z2258,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z156,Z3439,Z156,Z156⟩,⟨Z932,Z4029,Z932,Z932⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z424 65),Z3663,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z4100,Z1129,Z1129⟩,(R u101 Z1889 101),Z2693⟩,⟨⟨(R Z572 u28 28),Z3885,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1326 92),Z2140,(R u57 Z2925 57)⟩,⟨⟨Z774,Z3962,Z774,Z774⟩,Z1514,(R u37 Z2285 37),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z264,Z3510,Z264,Z264⟩,⟨Z976,(R Z4046 u120 120),Z976,Z976⟩,Z1735,Z2565⟩,⟨⟨Z456,Z3716,Z456,Z456⟩,⟨(R u71 Z1172 71),Z4119,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u37 Z1913 37),Z2754⟩,⟨⟨Z631,Z3908,Z631,Z631⟩,(R u92 Z1423 92),Z2170,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z814 1),Z3978,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1536,Z2341,(R u64 Z3284 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
