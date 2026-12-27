import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2255487 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1613893) (lf 1490998) (lf 141839281831940)) (node (lf 51131384602653) (lf 1603340847951921188) (lf 51131384602653) (lf 51131384602653)) (node (lf 8560118005452542083208) (lf 974947) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104465886920854) (lf 3522871) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1384585) (lf 7315529805) (lf 1384585) (lf 1384585)) (node (lf 35736342749213) (lf 925801) (lf 35736342749213) (lf 35736342749213)) (node (lf 3288719399) (lf 8523833435) (lf 3288719399) (lf 3288719399)) (node (lf 106115557187757) (lf 3162463) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 11879587985) (lf 1818774) (lf 11879587985) (lf 11879587985)) (node (lf 2617548835) (lf 15906726061) (lf 2617548835) (lf 2617548835)) (node (lf 62126769446953) (lf 8658083905) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823216705583) (lf 3441009) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 12282224791) (lf 2089183) (lf 12282224791) (lf 12282224791)) (node (lf 56628540153895) (lf 132507192058031) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855301943827497287824) (lf 3162383) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9371806279240076607646) (lf 3408255) (lf 9371806279240076607646) (lf 9371806279240076607646)))) (node (node (node (lf 10872832132) (lf 1630279) (lf 1966192) (lf 10872832132)) (node (lf 8117414157133615939724) (lf 108203214782563847118798886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102815948431523) (lf 1007667) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953526441) (lf 3326269) (lf 12953526441) (lf 12953526441))) (node (node (lf 112711552835717) (lf 184723389906960) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953329823) (lf 16175145191) (lf 12953329823) (lf 12953329823)) (node (lf 12819226795) (lf 2089087) (lf 12819226795) (lf 12819226795)) (node (lf 12685107357) (lf 3342687) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403094675) (lf 122060556427418) (lf 10403094675) (lf 10403094675)) (node (lf 2751766563) (lf 15906480301) (lf 2751766563) (lf 2751766563)) (node (lf 132503030849709) (lf 17249067249) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115691372719) (lf 3252619) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 87970997764232) (lf 140752388325584) (lf 87970997764232) (lf 87970997764232)) (node (lf 100616656707747) (lf 1144046262788341934) (lf 100616656707747) (lf 100616656707747)) (node (lf 3959840787) (lf 3326223) (lf 3959840787) (lf 3959840787)) (node (lf 11806492703664705601568) (lf 1277980) (lf 11806492703664705601568) (lf 11806492703664705601568)))) (node (node (node (lf 10000375941) (lf 127556637982856) (lf 139650191573046) (lf 10000375941)) (node (lf 6375612447) (lf 130857387475110) (lf 6375612447) (lf 6375612447)) (node (lf 1417261) (lf 1040503) (lf 1417261) (lf 1417261)) (node (lf 104466222637210) (lf 3547567) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 11678236816) (lf 16174948497) (lf 11678236816) (lf 11678236816)) (node (lf 1319069) (lf 16040943787) (lf 1319069) (lf 1319069)) (node (lf 35737416622125) (lf 115457138711701987074490430) (lf 35737416622125) (lf 35737416622125)) (node (lf 12684992669) (lf 3424615) (lf 12684992669) (lf 12684992669))) (node (node (lf 10537312403) (lf 1810637) (lf 10537312403) (lf 10537312403)) (node (lf 95119098552483) (lf 69826572574823) (lf 95119098552483) (lf 95119098552483)) (node (lf 106114751766697) (lf 3187075) (lf 106114751766697) (lf 106114751766697)) (node (lf 105015911309487) (lf 3449251) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 102815008792731) (lf 140752388227232) (lf 102815008792731) (lf 102815008792731)) (node (lf 127005875314855) (lf 111225898279995991999184944) (lf 127005875314855) (lf 127005875314855)) (node (lf 11437512784544503578646) (lf 3277089) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106115691421873) (lf 131951865233436) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 145136608681988) (lf 1925325) (lf 145136608681988) (lf 145136608681988)) (node (lf 12819095707) (lf 7047274537) (lf 12819095707) (lf 12819095707)) (node (lf 8707709976289488486564) (lf 8523800631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 35738222026797) (lf 3342667) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 5435957257) (lf 1531274456344330260) (lf 5435957257) (lf 5435957257)) (node (lf 1319057) (lf 7584194605) (lf 1319057) (lf 1319057)) (node (lf 62125695672361) (lf 140754603065534) (lf 62125695672361) (lf 62125695672361)) (node (lf 69823350956087) (lf 3285391) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 30238650327059) (lf 69825364451359) (lf 30238650327059) (lf 30238650327059)) (node (lf 1368103) (lf 132507192090855) (lf 1368103) (lf 1368103)) (node (lf 132503030833297) (lf 3350935) (lf 132503030833297) (lf 132503030833297)) (node (lf 140200551833775) (lf 3219847) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 120409073901723) (lf 811043) (lf 120409073901723) (lf 120409073901723)) (node (lf 10920940892388331913224) (lf 9445818464107209818288) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 104465954168998) (lf 3522857) (lf 104465954168998) (lf 104465954168998)) (node (lf 9445602264933595545760) (lf 131952670539816) (lf 9445602264933595545760) (lf 9445602264933595545760))))) (node (node (node (node (lf 1204357) (lf 630853) (lf 1523770) (lf 1204357)) (node (lf 121506572230805) (lf 1603338648525766692) (lf 121506572230805) (lf 121506572230805)) (node (lf 8560118009301034123400) (lf 974931) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288719529) (lf 3178813) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 95118293082253) (lf 15906611405) (lf 95118293082253) (lf 95118293082253)) (node (lf 35736342732817) (lf 7584161833) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449485359) (lf 8523833403) (lf 7449485359) (lf 7449485359)) (node (lf 12953559227) (lf 3211615) (lf 12953559227) (lf 12953559227))) (node (node (lf 14027071633) (lf 1622166) (lf 14027071633) (lf 14027071633)) (node (lf 11208532131) (lf 16175177933) (lf 11208532131) (lf 11208532131)) (node (lf 62126769446929) (lf 70927023743041) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115691405487) (lf 3457393) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1302679) (lf 1826975) (lf 1302679) (lf 1302679)) (node (lf 56628540137507) (lf 140203907735727) (lf 56628540137507) (lf 56628540137507)) (node (lf 3959873587) (lf 3211535) (lf 3959873587) (lf 3959873587)) (node (lf 1581121) (lf 3441023) (lf 1581121) (lf 1581121)))) (node (node (node (lf 2483101701) (lf 2670663) (lf 2080894) (lf 2483101701)) (node (lf 8117414157133615890572) (lf 130857454854342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 811091) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963))) (node (node (lf 112711552966797) (lf 16174948557) (lf 112711552966797) (lf 112711552966797)) (node (lf 1319071) (lf 15638257833) (lf 1319071) (lf 1319071)) (node (lf 12819226791) (lf 115457138711704186634747966) (lf 12819226791) (lf 12819226791)) (node (lf 106115557073053) (lf 3391845) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10403111059) (lf 6241755165) (lf 10403111059) (lf 10403111059)) (node (lf 3020234789) (lf 1957999) (lf 3020234789) (lf 3020234789)) (node (lf 106114751783081) (lf 141304358904001) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691372703) (lf 3375481) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 101165137297544) (lf 122060556337312) (lf 101165137297544) (lf 101165137297544)) (node (lf 127004935774371) (lf 1144045712696983726) (lf 127004935774371) (lf 127004935774371)) (node (lf 1499191) (lf 3211543) (lf 1499191) (lf 1499191)) (node (lf 96718788228421268288176160) (lf 100066027552796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 13221601413) (lf 127557309087880) (lf 131956831289446) (lf 13221601413)) (node (lf 6375596055) (lf 1908841) (lf 6375596055) (lf 6375596055)) (node (lf 130303739125901) (lf 974951) (lf 130303739125901) (lf 130303739125901)) (node (lf 855787295844155546) (lf 3342663) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1187857) (lf 16174948497) (lf 1187857) (lf 1187857)) (node (lf 106113677893777) (lf 130857723322538) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737416622121) (lf 115457101795695841518534718) (lf 35737416622121) (lf 35737416622121)) (node (lf 1564735) (lf 3457383) (lf 1564735) (lf 1564735))) (node (node (lf 10537312389) (lf 1810589) (lf 10537312389) (lf 10537312389)) (node (lf 95119098552453) (lf 69826572574767) (lf 95119098552453) (lf 95119098552453)) (node (lf 97318390276241) (lf 3195139) (lf 97318390276241) (lf 97318390276241)) (node (lf 105015911309471) (lf 3473785) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 102814874558611) (lf 140752254009504) (lf 102814874558611) (lf 102814874558611)) (node (lf 1384489) (lf 111225898279995991730552880) (lf 1384489) (lf 1384489)) (node (lf 11437512784544503480342) (lf 3309861) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 141300197744817) (lf 139648446742556) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 92918464454789) (lf 1925339) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819095703) (lf 7584161895) (lf 12819095703) (lf 12819095703)) (node (lf 8707709976289488486540) (lf 7986798647) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35738222026781) (lf 3178833) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 3288604689) (lf 14966907031) (lf 3288604689) (lf 3288604689)) (node (lf 1581217) (lf 7315497005) (lf 1581217) (lf 1581217)) (node (lf 35737416605713) (lf 140754602934462) (lf 35737416605713) (lf 35737416605713)) (node (lf 69823350956079) (lf 3309935) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 152834129715218) (lf 192420910940190) (lf 152834129715218) (lf 152834129715218)) (node (lf 30239321546787) (lf 140203907735787) (lf 30239321546787) (lf 30239321546787)) (node (lf 106114751733905) (lf 3547567) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551833759) (lf 3416479) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 981871590655615122) (lf 7315677253) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97318121824421) (lf 9445818464106941382832) (lf 97318121824421) (lf 97318121824421)) (node (lf 104465954168982) (lf 3178801) (lf 104465954168982) (lf 104465954168982)) (node (lf 9445602264933595480224) (lf 1409068) (lf 9445602264933595480224) (lf 9445602264933595480224))))) (node (node (node (node (lf 1335429) (lf 565253) (lf 1572928) (lf 1335429)) (node (lf 6936696433977169445004) (lf 1603340847951675428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8560118009301034107016) (lf 974899) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526455) (lf 3195197) (lf 12953526455) (lf 12953526455))) (node (node (lf 95118293049477) (lf 8707854109071898083468) (lf 95118293049477) (lf 95118293049477)) (node (lf 1297054836638056464) (lf 860201) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11879702695) (lf 2105533) (lf 11879702695) (lf 11879702695)) (node (lf 103916399599773) (lf 3277151) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14027202705) (lf 14899789974) (lf 14027202705) (lf 14027202705)) (node (lf 93469629776035) (lf 16175177901) (lf 93469629776035) (lf 93469629776035)) (node (lf 91882494582086001678942224) (lf 8657969217) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 106115691405471) (lf 3482023) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1499287) (lf 17114587295) (lf 1499287) (lf 1499287)) (node (lf 10847144907794660253730) (lf 140203773485287) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 3691405347) (lf 3244303) (lf 3691405347) (lf 3691405347)) (node (lf 35738356260913) (lf 3473791) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 4630585349) (lf 1892551) (lf 105565330604086) (lf 4630585349)) (node (lf 2214846487) (lf 127558852591782) (lf 2214846487) (lf 2214846487)) (node (lf 102816082649251) (lf 811059) (lf 102816082649251) (lf 102816082649251)) (node (lf 855787295844155546) (lf 3440961) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 918828892453707908) (lf 1974481) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953329823) (lf 16175145129) (lf 12953329823) (lf 12953329823)) (node (lf 16040583343) (lf 115457138711704186634616894) (lf 16040583343) (lf 16040583343)) (node (lf 12953559213) (lf 3424613) (lf 12953559213) (lf 12953559213))) (node (node (lf 1946329107) (lf 1810651) (lf 1946329107) (lf 1946329107)) (node (lf 2751766533) (lf 62129856929895) (lf 2751766533) (lf 2751766533)) (node (lf 132503030849705) (lf 2105585) (lf 132503030849705) (lf 132503030849705)) (node (lf 140200686117039) (lf 3408249) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 101165808402568) (lf 140752388325536) (lf 101165808402568) (lf 101165808402568)) (node (lf 100617059377319) (lf 1974385) (lf 100617059377319) (lf 100617059377319)) (node (lf 11437260579116744491030) (lf 3277079) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 11806492703664705503264) (lf 105563585773596) (lf 11806492703664705503264) (lf 11806492703664705503264)))) (node (node (node (lf 13221666949) (lf 127557309071496) (lf 139653412798566) (lf 13221666949)) (node (lf 10805829783) (lf 7584161895) (lf 10805829783) (lf 10805829783)) (node (lf 130304007577765) (lf 974903) (lf 130304007577765) (lf 130304007577765)) (node (lf 103366643761306) (lf 3162443) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 2214731785) (lf 745555) (lf 2214731785) (lf 2214731785)) (node (lf 12953329821) (lf 7584194667) (lf 12953329821) (lf 12953329821)) (node (lf 62126769446959) (lf 141304358756543) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738356244535) (lf 3539303) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 85771907383428) (lf 14832738461) (lf 85771907383428) (lf 85771907383428)) (node (lf 92370051022980) (lf 69826438291503) (lf 92370051022980) (lf 92370051022980)) (node (lf 132503030833321) (lf 3293443) (lf 132503030833321) (lf 132503030833321)) (node (lf 140200551866543) (lf 3539321) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 120409073885339) (lf 843875) (lf 120409073885339) (lf 120409073885339)) (node (lf 10920940892388331929636) (lf 111225898279994892218925104) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 105015642742935) (lf 3211559) (lf 105015642742935) (lf 105015642742935)) (node (lf 7121298999747529801888) (lf 1376296) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 11342585993) (lf 15705260236) (lf 11342585993) (lf 11342585993)) (node (lf 14966841503) (lf 62129454243881) (lf 14966841503) (lf 14966841503)) (node (lf 8707709974640019669132) (lf 206716776923240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 35738221912093) (lf 3342673) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 5436088337) (lf 1818822) (lf 5436088337) (lf 5436088337)) (node (lf 12953329809) (lf 16175177963) (lf 12953329809) (lf 12953329809)) (node (lf 62126769446957) (lf 2105473) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823350956063) (lf 3342703) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 12282159251) (lf 1827035) (lf 12282159251) (lf 12282159251)) (node (lf 30239724216359) (lf 132507192090799) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030800529) (lf 3227913) (lf 132503030800529) (lf 132503030800529)) (node (lf 7084410014100092207262) (lf 3359103) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1286173) (lf 7315677221) (lf 1286173) (lf 1286173)) (node (lf 128104447402149) (lf 9445818463007429755056) (lf 128104447402149) (lf 128104447402149)) (node (lf 101167352037526) (lf 3260721) (lf 101167352037526) (lf 101167352037526)) (node (lf 9445602264933327044768) (lf 126455380754476) (lf 9445602264933327044768) (lf 9445602264933327044768))))) (node (node (node (node (lf 1335443) (lf 13691822212) (lf 1884262) (lf 1335443)) (node (lf 8117414157133615939732) (lf 108203214782563847118798918) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 1007715) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639145) (lf 3277117) (lf 12416639145) (lf 12416639145))) (node (node (lf 112710479093893) (lf 1712209) (lf 112710479093893) (lf 112710479093893)) (node (lf 106113677910173) (lf 7584161833) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819243183) (lf 140753327849660) (lf 12819243183) (lf 12819243183)) (node (lf 12685107373) (lf 3318163) (lf 12685107373) (lf 12685107373))) (node (node (lf 7674638256168252833928) (lf 14832853147) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351717) (lf 132507057627309) (lf 1351717) (lf 1351717)) (node (lf 106114751783085) (lf 2105599) (lf 106114751783085) (lf 106114751783085)) (node (lf 140200686117051) (lf 3391859) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 10805764233) (lf 14832771233) (lf 10805764233) (lf 10805764233)) (node (lf 10847144912193109418018) (lf 140203773485231) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 3691405331) (lf 3260687) (lf 3691405331) (lf 3691405331)) (node (lf 11806492703664705601584) (lf 92369446043676) (lf 11806492703664705601584) (lf 11806492703664705601584)))) (node (node (node (lf 9463472261) (lf 114362498449544) (lf 131953610063926) (lf 9463472261)) (node (lf 4228128799) (lf 1071984270166769830) (lf 4228128799) (lf 4228128799)) (node (lf 129205167055019) (lf 13651140118577370775602) (lf 129205167055019) (lf 129205167055019)) (node (lf 104466222637226) (lf 3522881) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 148437157003280) (lf 1712273) (lf 148437157003280) (lf 148437157003280)) (node (lf 10805813393) (lf 16040960235) (lf 10805813393) (lf 10805813393)) (node (lf 1450033) (lf 115457138711704186097745982) (lf 1450033) (lf 1450033)) (node (lf 12953559197) (lf 3359079) (lf 12953559197) (lf 12953559197))) (node (node (lf 1946329093) (lf 14832853149) (lf 1946329093) (lf 1946329093)) (node (lf 10773096719422698307588) (lf 69826572574827) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 132504104607919) (lf 2105537) (lf 132504104607919) (lf 132504104607919)) (node (lf 140200686117023) (lf 3424633) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 101165808386184) (lf 1153043565163184288) (lf 101165808386184) (lf 101165808386184)) (node (lf 127005338443943) (lf 62129856946225) (lf 127005338443943) (lf 127005338443943)) (node (lf 11437512784544503578662) (lf 3178785) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 11806492703664571285536) (lf 126454307012636) (lf 11806492703664571285536) (lf 11806492703664571285536)))) (node (node (node (lf 13221798021) (lf 181426532859980) (lf 13221798021) (lf 13221798021)) (node (lf 12819112095) (lf 860263) (lf 12819112095) (lf 12819112095)) (node (lf 130303739076749) (lf 8523800679) (lf 130303739076749) (lf 130303739076749)) (node (lf 1548349) (lf 3195211) (lf 1548349) (lf 1548349))) (node (node (lf 3288473609) (lf 679955) (lf 3288473609) (lf 3288473609)) (node (lf 12953329809) (lf 7584194637) (lf 12953329809) (lf 12953329809)) (node (lf 35737416605737) (lf 140754603065566) (lf 35737416605737) (lf 35737416605737)) (node (lf 69823350956091) (lf 3211631) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1237015) (lf 1826911) (lf 1237015) (lf 1237015)) (node (lf 94569074278532) (lf 13503521126143666995246) (lf 94569074278532) (lf 94569074278532)) (node (lf 106114751766673) (lf 3326211) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200551866527) (lf 3187075) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 102815008776339) (lf 876643) (lf 102815008776339) (lf 102815008776339)) (node (lf 10920940892388331929608) (lf 9445818464107210014928) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 855785096552431766) (lf 3227943) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9445602264933595545776) (lf 126455112319016) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 1187977) (lf 5436448837) (lf 1187977) (lf 1187977)) (node (lf 1318945) (lf 7047274537) (lf 1318945) (lf 1318945)) (node (lf 8707709976289488437388) (lf 8523833451) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1423171021246398492) (lf 3391829) (lf 1423171021246398492) (lf 1423171021246398492))) (node (node (lf 11879456905) (lf 14899789974) (lf 11879456905) (lf 11879456905)) (node (lf 1335331) (lf 132507057873069) (lf 1335331) (lf 1335331)) (node (lf 35737416572945) (lf 8658083953) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823216705591) (lf 3408241) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1237139) (lf 17114587355) (lf 1237139) (lf 1237139)) (node (lf 56628003282983) (lf 140203907735783) (lf 56628003282983) (lf 56628003282983)) (node (lf 132504104607889) (lf 3326217) (lf 132504104607889) (lf 132504104607889)) (node (lf 9371810785588483047582) (lf 3383707) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 33537319477269) (lf 1603340847951921220) (lf 33537319477269) (lf 33537319477269)) (node (lf 6789194545579406164104) (lf 1007735) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 3359031) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9445602263833815416992) (lf 131952938975276) (lf 9445602263833815416992) (lf 9445602263833815416992))))))
set_option maxRecDepth 524288 in
private def p2255487 : Prog := (q (q (ReplayFast.packedGroup 6 0x954112820106d20cc418e83ab082902fe0d280bf03660df205fc44b054e04bc08e80c7086a0e541ea836501f203d41c781e7065e09dc16982d102120694088818b017e01f40c7819501320f440b580e7070a0dd213bc39507a60d5c1e6842d04ee0f2c1ee831105e20aa419582b706420d441cd444b823a03441fa411d834a0ec408480c5078a047221ac40500e306941d88109018a01c4219c3c5023503160d280c506f90eae1d58434858f102415fc14107e9045e08481a5031e065404c80c50762052415f40c582120ec40d2802b004608740e181d5032a02641c581df018a04b408b82b2857f046c16382be885310241d0840687a3049c03881de834306fc0d043b1834a01d421943a385a20ec21c9c2bd064d0d8603a819086970d840524339888a091a19ac0d108950b360ca809d0671092603a824885530a841e8831c851f0c6c22c4153862a0c7200dc153003508de1a5828e84170f1419a4039855200e20bdc235046e05ec1c9839904160b3219cc12903bd034e08581948037034c00d4317855610a2185c38107c60e9a0bcc0ed03a205e216cc17d013605e2147c1cd0671035613a82950501001e18b83a28007000c00380d48097086c1588195009601ea095c2ab041a0a3a062c1290256031211dc30b04fd05fe030817e82ab083411d4095830e0184036406b80de025403540bd869a055201cc2d9017900de01b803905e9116e189829f0639116612380e1061a0a2222bc3e1085a09fa1efc2d3059e0f7a1d1c29507450a1e1d08307050d115618f832107bd0e161c2819e88a70ae4178415d80e606420a6c15d02990856116821488a30c24195444382ca059c0ac444185ba0be20b4c169046e0c3a16dc2db066d04ce09981bb03cd10c60b1824687370e6c11440c984f20322166c2cd050d0f6e07c80c101ed0f6607380f687af039c07a43c984ae0cb21e3c3fb078b0b24160821c81930324140400b81ea002c07b408f811e024419641c186460704169832a878706b41df42b586ee039a13bc2b504ee0a021dfc1ff03f2072c20843b9837606f401743b381960a021d8c3bf05e10e9e19183a1862e0b441954397858a0c9a19ac3ff04d70b0c10e420f841a083a118c13905e9068618c816e82af09cc19a826a81d3042406880e90189011e00f8231008d01c60d0814702ae070c0388030857f046c15f821c87170694220417b871605ea1c4c38b07110d7e1c5835e80030e9c000437787920dda1c8c3d9072d05661ec8158870b0f641c2437987ae0e821b2c39106f10c3e1ed830e86af0f141e14355878a0eca187c3c7061d00be1b2802e80030d54000417b86ae0002008c18702f5003e007801086d30c441b4408382c6110a024c08300910e8e168835384ea0a220c6c20d03190abe157802e842f085c1d883a282b30d4c000401b803603fa020c041086105260ac814900610df6084818e86e30df41dc8370889f019411f442b854e0e521b7c10b031d0d861b0802e85230b2c148436186c20f5c1b7436780c6098c11f42af87720d9a0bdc17b02f20184215422385f60bf411182af043911360e581c9006110be0ad842e83b307640ed80308897042406240af804602bc0454449824205ba21bc0f10833008408143d185e60f3e1e783d107810d761e4835c82ef060c0bb43998732085a108c17d02f604ac20c418d80420842038c071031910460ab814700610dee1bd802e86c70d8c01743f384ea0a1a1f8c0d901e90fbe032817a87db01941f3c18702f5019e03380fe86d30c4c18a841506621042171c0ab06d10b7e032817c848f0c6c070816e80930124123807a851702dc0ad818903f9015603182408027004c1498055041a0a841f8822d04260a9401083e6847b097411e414d829a00c211dc0f1051902f6106828a80ab0a5c1f7401380260c4c1f7831107e610dc13083f106920b7c19b4013863a0cf405e83f306820cfc1f683f1045a0b8c05d8273083a094415e8263029e0be417e82b105ba0ab4018801f008e00440168207035a083c08c823b01aa01a400380548023004400980690476083a05ec0bd06390b8e11680bb04e1053e0af814f006102f619e826105c60fc41a283ed066e0cec09681cf006202f4223c22f04e10b8e19e833706760b8c16d841d04da09a404b8233006110de1ca83f3062a0fac130806504810e5619f831106390d461a88395042d0cc60328436865f00dc01a81ec85ff0cc417f832e888b0c14184832c88870c640df81708883075c018843f80e2074c0c841d7820e075a122c20d04890e5e1cb821683af07440c741d583aa075c018443d84c20cea219c1090329070e0e1843286730b8c19c443b845a02c41298272887307340e780308187040c0618104885703b4018415582aa10aa21bc20d048510d613a8297050510ce0e2803082ef03b40bb4431824e106604b803082ef07240bb43ab88320eaa217c14b00610efe1df842d87b60eaa215c2c505f910a6106828c884f0624202442585360c72211c22d04e50eb61e883ac884306fc19643df805e085c1b183b187b20e5a1c0c3d107610d6e1ad838087bb0f7c1ee441f87a20f3a1b4c0b900610d66017835906d10ebe1ef83ae86ff0f7c1bf438f86b60e3a1cfc3db073d1076126841b84a2087220cc3db07990dee1b083d706f5105e15082970825) (q (ReplayFast.packedGroup 6 0x504150839507960dfc00d813506860144125807680a305041508395079a10b41cf83cb06fe04d41a1805100ef10041fa8041088a0bfc0b782cb05a20364095840680830964049817100820c240b2832b07420b3c0724073808a0014176800b068607b403f808101420a841ca807307a60b4c1ab807680e70e541e98357079a10b41cf805108020d8c1ac820f07520e74039407785fe0cac17882f3063e0c84110821704b501ce216839f00a2096c11a8321047208a410282f5088609ec187405184060adc0804045800a0bb4005834303ce07a4050801b005301dc1f1401b826a050c1a1840105420e541e6842d00360cb417f820f060e0bbc084401b84ae0e541e583590752006c0648406804f0d641d4825a80370b4411d83a0800b001401382ed0016100c15083430646061c176831d07960f740228428800b009c0c383ed03a60744018801d000a0a4c14d840701e205b40814005804e006c002818706860c741e983570052101c022c0f105bd00a61a182d102e500161fd812707d200141c5825300a202ba013c34301fa0bb40058343057e07b41fa82a705da006c013840306460afc0b5800b06860c741e583d5079a0f4c1d783dd06ca0d5c02281c1011e00f401a82f501f20f6c0398375019a09f40b48158804f0bb415080288037006c1c6841f00f1006e08282ed00360664005834303ce04bc0138343072a0f2c1ee82ed08060c8c21480f1062d0416176801b0332002c1a182bf03ce03f61c68077883e01da063c0fd018d024618d809081ef0aac0c640e9868a0452070c30302f5032618c81de818f03c40824025834a0092048c29901c1017605c84468067069c08c40298036002c1a1831d07960f541e683d307ba0e3c2168357006600a2022c18b012100ce0cb803307f60fa412980b1000a0144012403387ea0d0c09e81ed027a0d0c0f58173011e0b4c063402986860c741ea838f057e079a00dc2a10035009e0c38293086e105a00dc00b0686009c00d805d063a101c1e582d1047e0f7417f820904ae113a00dc00b004e0d0c18e83d5071e079c0f4813d028604d405083fb063a0f2c1ee80e9030e00a4078801a80530abc1d2840708520b4411d402786860c741e583d5079a0f741c7842d058e0fd40f681a1014201941208257065a083c18382b70211002e0dc8401005206dc201800b06860a8418e83d5079a0d9421680f70366065c0c783e907ea094c058836102ba10fc02280330062043408780510012009c10e404583ca06f40dd81b9036e0d0c1dc82af06ee0e1c0cf80450572032406583d681ef002c0de81bb068601e41ea83d3071e0d5c16383f503de0a9c063c3e9069600f401982f507160ae41fd400b8372002c2004079868601de150831c8017002c014c1b307d9002e0db840303660d0c0f183f5058e0a9c18e83d5071e0d940058033014603140f783fb032e0dbc0eb837d03220584018806100ee01e4004821d059200a408f80c707e20602005c1b307720d0c1fa835d054e0c741ea836500ca060406c80f700160062127c0a303dd08ee17f832104b5037e1d0827508ad0246168828905fe0bcc06f8091007907ae0f582b7057209520f5c30707660bd413f821f04a903961c8837501c906c600c824f0451049612882c9064d022e12981b1064d021e126821c80e70f6c1ec4025800a022c043802500e60022022c29d0089041607680fb05f60bf415e82ea820308ec11c4063855a00840808105024a0534171806300d905ce09e845280a301440b9413b833a028c09d81ea808b032c15c804484ab0c8c18f8321033e0e241cc424f86be0e7208cc2c102160462123c37b028908fe16883af07ba0a1a112c29707e500ae002802b0011016e1a0829f08b60f2c1ea836500b5041e0c781070329083e17f832d06420f7a083c09900f503561848246810b018c11f402b83520144039815d032a042c08380d5010a021c015824f0439081e15e820a81c303841a940d181c20342090c121024611440b74201819a081a0efc3dd06fe08341228057008205c406c830905220caa0d0c13f014607b20b3c137033a079a06ac09703bd00f601e834a80b70ebc1bf81b901c2091c10080d5051e05940b3809305aa016c1b5836d03420562103c205050508061bf83dd06710686157813f0015066e0a68102824f069c1fd402f826600bc0f4812703dd06660cd8402818b0674062418b860e0e820bec1e903ce00ec098834a82f3079c0f4813f069500d601a834a818b04dc0f7405d830e03c40ce819b07f6100c19a801b82fa031402e801b001105ce029800882db061c07882d9029a055e1508408824f04fc1dc402f8142028c017411d880606641fd4027804e022a08dc0b7015200c204ec01f0061026e04e809b0481045e18082b905460eca067c00106e6033a08ac2a102a50426101827e81cf094c0d4832681ab038402040d182c60682062c2d902f200c205fc2a507f101c615283f4808b0e8c06a404182e60c140b640058762001419e81a5078a094c1934005800a045c2044005800a04240d2818f03aa03141d883c502360104022825302ad00160d283b1021203140028432807f0ad41dc400588960a9c0d2800507620424062811d022a0344063807105da02fc0c78195024e02640b083d1007e01140738207043a0acc10782e881cf) (ReplayFast.packedGroup 6 0xe2013c25f049a09ba00ec065030e00741088042803b007405c806c802300440c382df00a205d40c3802701f603b408d81f5064a07f2028c0ed0236061c0364043804201b2013c02700b2061c021805f0899010e1f38027804e03b40288060804f014402c8027030e010c21781f102fd01860308175051600c202cc08700cd014602880ed0236061c010806500d901460c3805101fe004600e844d0021010e0c380ff00ce007402c403f845e00c2001c04304da0cdc19d81d903aa04b40014039807e00e2043c14b02350206056826304e101fe0328185017601b400f844d07dd01de115827280b70d3c03b405380b6014a021c26d008609a203cc26105b501de128832680e702ec13940678312019a02dc18500b500a618c8028804f060c0134035828200d201cc0330071019e08d80ed00ce05da038c2370061018e0c4841880b7016c054814e804b00cc012405f803a01b202dc05303ee072408d402b834600aa02cc44d03f9014e0c281f903fe057c2264051831207cc0bf842e809f03dc2034045848a101a020c0ef080d00fe0758406807b0b94203403b8556101a01cc28d080d00d615082f2803706240d1801b03f2056c0e1402f80ba0752015c189003500a61918420804f07fc0fc81cb085d009602f8242803707fc0fb80b70385006609482b2802f0a8c1d6841f022e0c72009c1b50861002e1898424800b0f1410582bd07fd000e04b81dc8003000c0028329003200040058409069a0fa400d83fa8017065c0f1811108120d341f4811d04a6039c1c982c3009e087403a82cd0491000600c80170016000c000802500a2004c188800506820f2c1ea837f07ba0e3c0f381e9007600a4020830908920d2a012c019002e002c028802700270094009402786220d041e583d506fe0f741c781e9008205f200cc00b000600040028019033a10241fa83fb045a011200cc0170016000c0008311000a0d040288019004e0c741498297005608b401080bd042608341fe402787960f541bf83dd071e009a00cc0510016000c0008019005e08b41568021042600ce1068406805f0d341888341052e0c741ea838f03ce07a4097809f045a0ab40174019869a08b400c8293052e00ae01583f6805f108c1268222805708b41a68039041a0d9c11e8213043a027416182e105ed00661888341063a0f2c1ea83cd07ba0e3c21681e703d204ec098809f014209c400c83c8805300ec195808f024600aa013c3410622079c0f480a3014204841234019860e115410182bb04fd005e001840080030c441a082a5063a0f2c1ea837f07ba0e3c1b280010032005c013802906560bfc1848321064605c40cf809307060de412d4029862200141a082a5063a0f2c000837f07ba0f541c783650032009c02d801700520c2418f832302de037416b8385076d00a61a08311054a0c741e583dd065a095c165837f07aa0e3c1b280010032009c00280290811009e1a082a50622032c09b80f503da03e406e804100690066002840f004a0faa000c34106220a9418e83cb07ba0f541c7837f0342100402d800106560bfc184832102e205bc04980dd004d000600c834106220a9418e83cb06fe0f541c781a1079a10b40028309060e0c7c0b8816f0402037406d82d7077a0eec1ac805900010066165834106220a9418e83cb07aa0e3c0b383dd000a0cb412b801900530d34116827104d2027c12681ed025e014a00cc3410192104a00bc341062204cc0f4804102f1000e188800500160d04194802f00a2000c1fa8187045a0ab40108029017a00f410a803f002e035a001c003004a0fa2001c0f3069a0f541c783cb07ba00141a0807d02ce0fec1628063032e066409283270032074c1268149043a042c0198003020d018e116834d0682079c0f4812f013e108c138824d04ae0bfc1658053840e0be2028c005081100be18e8297054a00bc028833107ed01461a68293030e08b40108029007a031c0cd402f852602fc0aa8416805705141b880a4801706e420081b7080606cc002800b009d00961a6843a801706cc002840907da0fd40388019033a002a00cc34d0049002e1a08311063a0f541c7802f06ba00ac1b2800b019604dc102801901f1013e20483e9069a094c0d480e706c20e4c135402587f6049c012812506de021a005c34106220c741ea838f005600bc1ae800a804b0fec093839680170d04188831d079a10b41ea83650372032c09b800b050603d413c8024809b0a5406f4045855a02f201fc2ad029a030a01ec0ab012900ae09f824e8053061c0314025837600fa00dc2c50115002e22d83cd085a0a7c13a820107aa0d941c780cb026e031407c80a30031001618882a106860bb4005800500520e541e583dd06fe100c1918083065a015c12b8240800b00a4002838d083e03a2002c2a105da002c00d8029007a00ac00d8329000a02c40f1802480570e541e583d306ae0f741a1813d03da0ae401582d305e100f600d83e880570e541e583d306fe0d5c020803d05e900961f483fb04a600ac029802480830234047830902e100a6002840080370d0c07e83430052011400282ed00160d0c00d81ed014601ca00dc19d068604d40a0801b05420e541e583cd06fe10b4028804d009e10040208445065a0bfc0b7830705de0a0406080ce8083024c0208171056e080c186827e80a3))) (q (ReplayFast.packedGroup 5 0x58c001832306320ae41d38007009a0f841f280e3061e0d5402c401d854a054a009c3dd06fe00a40228082801700ac005400f804200ec037806b085e0102001c003069e015c001834f0096003c02e400b830a01a2001c00b003a000c2048405002603a42004013804e003c0288067025a0b2c1e583af00ba00c402a820900da00ca005c3f5004e004c007802d007e0144033834504a20934096821d05c600f401a83cf0015004e009803f804e003c028826d012a019a009c027083a003c0288067059600f4029801305c610341388049007d00d6007827100a2089c1658034804701c40118087038602340c94073849a02ec0394069812601dc03a808f00f1015602a808480af003c03340418082046a028c00f00d1012e028804b0061008e0118086808b095c02b804480cb019410d8091031e026403e807a810f02241f4408184a60fa203bc0a707d1008e01183e880eb02cc1f4407180ea0fa2034c3370815019e19d840a80ab0994205403d807a102a029c2e7081501460e7840a80970734205404983b6102a01ac3450069011e1518086805b000c2044027868e102a00fc21f04420a12007c2610815000e1a6800f049a019c001400f801e000e001840b00330004202400f8176009c028801900be0af410c834d045a0204138814f05f20b740188047001e00b200cc049057a0d34193807103f600640288003003d01260a7826300a9007e029801f0136078200fc07103f6070c0e2823305f20ac40258195003e0124034401985ba0062038c11b04ce1102028c34d04a606bc1c94027843a0d3412880bb00ed000e0388003017601441a6802708360d34033800280e3000c1198439069a0cec13280708007022c12882610005022e028808b0439000e1a6800281170d3412f824d00050186030805f03fd00ae01583e8807302d41f44009807200940044063830a017c031811b0392022c0fb4095825a0b8a02cc20500b1024e1df83fa8123034c1fd408f88220fea011c02307f5023608983fa8117051c1fd402d822200b2032c10b07f501860a883fa805706ac1fd40078616001a00dc01b005500be1688013862a024403283b507020cf41ad83e30026102c19f834101a2102420284030176068c11682710102095c0a781fb03660354199401381220ed41ad8065067a09840308405002600bc2014061887a06cc0e3806080cb0a7c04883af00c9021e15c823080f311340fb407384ba09b2036c3130449019e116807280cb0f2c0a9406387860fea030c431080500be017833a80bf06b41fd405984ea080c070401b810e006a020c04100c501461a4807880870d3c19340398076) (q (ReplayFast.packedGroup 3 0x95c136400f807200ac0218023078d00260018009001d001619380730009003e00082a5001a000c1888007063a0f2c1a7802d00c61004017834f000e018c200805f000601cc0128013078e100c02d80650439002619f802c800300340018001000e02ec1fa84270011003600c800280130d3c0304007800600042028007001201fc2004009805a04e40658003067e0bb40ab82b9003a005c1ea83cd07820d94216804701f20a1400f800c800f0fd40018001080a003c001800107ea10141a7802d00060cfc00d8403000e0022006c037001a06c2007c01108010026213804f001200540074007800606fc016829504ea) (ReplayFast.packedGroup 1 0xd00020024003802b069e020400240018012000400380030102003a001c00308560f2c1ee833f001200e4003834f0102002c20084030052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2255487 : (runProg 5 (evenMask 217) (s2255487,get4 s2255487 0) p2255487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h60 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u76 := (R (R (R Z3942 u12 12) u26 26) u90 90)
  have u100 := (R (R (R Z4022 u26 26) u36 36) u90 90)
  have u107 := (R (R (R Z4026 u26 26) u43 43) u90 90)
  have u112 := (R (R (R Z4027 u26 26) u48 48) u90 90)
  have good : Claims4 f s2255487 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1712,(R (R Z4017 u26 26) u90 90),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z668,(R (R u50 Z2563 50) u58 58),Z668,Z668⟩,⟨Z1020,(R u57 Z2920 57),Z1020,Z1020⟩,⟨(R (R Z1393 u89 89) u123 123),Z3579,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u37 Z1908 37),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z761,(R u60 (R u50 Z2658 50) 60),Z761,Z761⟩,⟨(R u7 Z1135 7),(R u57 Z3117 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1528,Z3750,Z1528,Z1528⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z814 1),(R u126 Z2788 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1200,(R u60 Z3271 60),Z1200,Z1200⟩,⟨Z1568,Z3828,Z1568,Z1568⟩⟩,⟨⟨(R u76 Z525 76),(R u112 (R u107 Z2414 107) 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z926,Z2839,Z926,Z926⟩,⟨Z1233,Z3382,Z1233,Z1233⟩,⟨Z1605,Z3882,Z1605,Z1605⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1765,(R (R Z4030 u26 26) u90 90),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z702,Z2616,Z702,Z702⟩,⟨Z1054,(R u57 Z2925 57),Z1054,Z1054⟩,⟨(R u76 Z1437 76),Z3604,(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨Z292,(R (R (R Z2033 u36 36) u39 39) u48 48),Z292,Z292⟩,⟨(R u76 Z790 76),(R u100 Z2679 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z1169 71),Z3211,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z1536 126),Z3757,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2325 u105 105) u125 125),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u50 Z868 50),(R u126 Z2799 126),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1212,(R u112 Z3298 112),Z1212,Z1212⟩,⟨Z1584,Z3854,Z1584,Z1584⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R u112 (R Z2482 u108 108) 112),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z945,(R Z2857 u103 103),Z945,Z945⟩,⟨(R u57 Z1254 57),Z3390,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z1629 u28 28),(R (R Z3962 u26 26) u90 90),(R Z1629 u28 28),(R Z1629 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u100 Z1868 100) u108 108),Z4049,(R u65 Z66 65)⟩,⟨(R u7 Z714 7),(R (R Z2646 u113 113) u123 123),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1076,(R u60 (R u57 Z3000 57) 60),Z1076,Z1076⟩,⟨(R (R Z1496 u89 89) u125 125),Z3620,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u100 Z2056 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u112 (R u76 Z797 76) 112),(R u101 Z2742 101),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1184,Z3236,Z1184,Z1184⟩,⟨(R u126 Z1546 126),Z3787,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u76 Z467 76),(R u126 (R u112 Z2369 112) 126),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z891,Z2811,Z891,Z891⟩,⟨Z1219,Z3318,Z1219,Z1219⟩,⟨Z1590,Z3861,Z1590,Z1590⟩⟩,⟨⟨Z628,(R u112 (R Z2486 u108 108) 112),Z628,Z628⟩,⟨Z952,Z2881,Z952,Z952⟩,⟨(R Z1364 u28 28),Z3472,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z1634,Z3976,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u101 Z1892 101),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u71 Z745 71),(R u50 Z2651 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1124,(R u57 Z3012 57),Z1124,Z1124⟩,⟨Z1502,Z3670,Z1502,Z1502⟩⟩,⟨⟨(R u7 Z341 7),(R (R u42 Z2142 42) u58 58),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u112 (R u76 Z802 76) 112),(R u50 Z2766 50),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1195,(R (R Z3259 u123 123) u125 125),Z1195,Z1195⟩,⟨Z1560,Z3823,Z1560,Z1560⟩⟩,⟨⟨Z505,Z2398,Z505,Z505⟩,⟨Z917,Z2833,Z917,Z917⟩,⟨Z1224,Z3328,Z1224,Z1224⟩,⟨Z1597,Z3868,Z1597,Z1597⟩⟩,⟨⟨Z641,(R u57 (R u50 Z2497 50) 57),Z641,Z641⟩,⟨(R Z996 u28 28),Z2909,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3515,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1655,Z3995,Z1655,Z1655⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 (R u42 Z1729 42) 50),(R (R Z4018 u26 26) u90 90),(R u65 Z21 65)⟩,⟨Z685,(R (R u50 Z2565 50) u58 58),Z685,Z685⟩,⟨Z1021,(R u57 Z2921 57),Z1021,Z1021⟩,⟨Z1425,Z3598,Z1425,Z1425⟩⟩,⟨⟨Z287,(R u101 Z1939 101),Z287,Z287⟩,⟨Z772,(R u50 Z2660 50),Z772,Z772⟩,⟨(R u7 Z1139 7),(R u57 Z3118 57),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z1530 126),Z3752,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z840 65),(R u126 Z2793 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1202,Z3273,Z1202,Z1202⟩,⟨Z1581,Z3829,Z1581,Z1581⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R u112 (R u107 Z2415 107) 112),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z932,Z2841,Z932,Z932⟩,⟨(R u57 Z1248 57),Z3384,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1606,Z3883,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R (R Z4033 u26 26) u90 90),(R u1 Z38 1)⟩,⟨Z704,(R (R Z2641 u113 113) u123 123),Z704,Z704⟩,⟨Z1058,(R u57 Z2926 57),Z1058,Z1058⟩,⟨Z1447,Z3613,Z1447,Z1447⟩⟩,⟨⟨Z293,(R u112 Z2051 112),Z293,Z293⟩,⟨(R u112 (R u76 Z791 76) 112),(R u100 Z2683 100),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u71 Z1172 71),Z3233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1540,Z3776,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z424 65),(R u42 Z2347 42),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u50 Z877 50),Z2806,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1213,Z3299,Z1213,Z1213⟩,⟨Z1585,Z3858,Z1585,Z1585⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R u112 (R Z2483 u108 108) 112),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z947,(R Z2858 u103 103),Z947,Z947⟩,⟨Z1341,Z3424,Z1341,Z1341⟩,⟨Z1630,Z3963,Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u100 Z1869 100) u108 108),Z4158,(R u65 Z68 65)⟩,⟨(R u7 Z723 7),Z2647,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1112,(R u60 (R u57 Z3001 57) 60),Z1112,Z1112⟩,⟨(R Z1497 u125 125),Z3651,(R Z1497 u125 125),(R Z1497 u125 125)⟩⟩,⟨⟨Z334,(R u112 Z2057 112),Z334,Z334⟩,⟨Z798,(R (R Z2748 u113 113) u125 125),Z798,Z798⟩,⟨Z1187,Z3237,Z1187,Z1187⟩,⟨Z1553,Z3789,Z1553,Z1553⟩⟩,⟨⟨(R u76 Z477 76),(R u126 (R u112 Z2371 112) 126),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z902,Z2815,Z902,Z902⟩,⟨Z1220,Z3319,Z1220,Z1220⟩,⟨Z1591,Z3862,Z1591,Z1591⟩⟩,⟨⟨Z631,(R u112 (R Z2487 u108 108) 112),Z631,Z631⟩,⟨Z970,Z2884,Z970,Z970⟩,⟨(R Z1366 u28 28),Z3495,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z1641,Z3979,Z1641,Z1641⟩⟩⟩,⟨⟨⟨Z179,(R u101 Z1901 101),Z179,Z179⟩,⟨(R u71 Z748 71),(R u60 Z2652 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1126,(R u57 Z3014 57),Z1126,Z1126⟩,⟨Z1503,Z3689,Z1503,Z1503⟩⟩,⟨⟨(R u7 Z342 7),(R u107 Z2214 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u112 (R u76 Z803 76) 112),(R u50 Z2772 50),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1196,(R (R Z3260 u123 123) u125 125),Z1196,Z1196⟩,⟨Z1562,Z3824,Z1562,Z1562⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z2404 u39 39) u43 43) u48 48),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z919,Z2834,Z919,Z919⟩,⟨Z1225,Z3339,Z1225,Z1225⟩,⟨Z1598,Z3875,Z1598,Z1598⟩⟩,⟨⟨(R Z647 u69 69),(R u50 Z2547 50),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z997,Z2910,Z997,Z997⟩,⟨(R (R Z1390 u89 89) u123 123),Z3545,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1656,(R (R Z3999 u26 26) u90 90),Z1656,Z1656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u50 (R u42 Z1732 42) 50),(R (R Z4019 u26 26) u90 90),(R u65 Z22 65)⟩,⟨Z699,(R (R u50 Z2567 50) u58 58),Z699,Z699⟩,⟨Z1022,(R u57 Z2922 57),Z1022,Z1022⟩,⟨(R u76 Z1426 76),Z3599,(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨Z290,Z1957,Z290,Z290⟩,⟨(R (R Z780 u12 12) u48 48),(R u60 (R u50 Z2662 50) 60),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u71 Z1161 71),(R u126 (R u122 Z3197 122) 126),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1534,Z3754,Z1534,Z1534⟩⟩,⟨⟨(R u71 Z370 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z859 u89 89) u113 113),(R u126 Z2794 126),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1205,(R u60 Z3282 60),Z1205,Z1205⟩,⟨Z1582,Z3830,Z1582,Z1582⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R u112 Z2418 112),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z940 u3 3),Z2843,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u57 Z1250 57),Z3385,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1608,Z3884,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 (R u100 Z1799 100) 107),Z4035,(R u1 Z39 1)⟩,⟨(R u7 Z710 7),(R (R Z2644 u113 113) u123 123),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1060,(R u57 Z2927 57),Z1060,Z1060⟩,⟨(R Z1494 u89 89),Z3616,(R Z1494 u89 89),(R Z1494 u89 89)⟩⟩,⟨⟨(R Z298 u69 69),(R u112 (R u100 Z2054 100) 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u112 Z794 112),(R u100 Z2692 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u71 Z1175 71),Z3234,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z1541 126),Z3778,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u42 Z447 42),(R u126 (R u112 Z2358 112) 126),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u50 Z880 50),Z2807,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1215,(R u126 (R u112 Z3304 112) 126),Z1215,Z1215⟩,⟨Z1588,Z3859,Z1588,Z1588⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R u112 (R Z2484 u108 108) 112),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z948,Z2859,Z948,Z948⟩,⟨(R Z1362 u28 28),Z3427,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z1631 u28 28),Z3965,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u100 Z1870 100) u108 108),Z4161,(R u65 Z70 65)⟩,⟨(R u71 Z736 71),(R u50 Z2648 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1115,(R u60 (R u57 Z3003 57) 60),Z1115,Z1115⟩,⟨(R (R Z1498 u89 89) u125 125),Z3661,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u42 Z2070 42) 57),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u112 Z800 112),(R u50 Z2754 50),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1191,Z3247,Z1191,Z1191⟩,⟨Z1554,Z3792,Z1554,Z1554⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R u126 Z2375 126),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),Z2824,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1221,Z3325,Z1221,Z1221⟩,⟨Z1594,Z3864,Z1594,Z1594⟩⟩,⟨⟨Z635,(R u57 (R u50 Z2490 50) 57),Z635,Z635⟩,⟨(R Z992 u28 28),Z2885,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1384,Z3500,Z1384,Z1384⟩,⟨Z1653,(R (R Z3981 u26 26) u90 90),Z1653,Z1653⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u71 Z751 71),Z2654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1127,(R u60 (R (R Z3074 u28 28) u58 58) 60),Z1127,Z1127⟩,⟨Z1514,Z3696,Z1514,Z1514⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u112 Z804 112),(R u126 Z2781 126),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1197,Z3264,Z1197,Z1197⟩,⟨Z1563,Z3825,Z1563,Z1563⟩⟩,⟨⟨(R u76 Z522 76),(R u112 (R u107 Z2409 107) 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z922,Z2836,Z922,Z922⟩,⟨Z1227,Z3353,Z1227,Z1227⟩,⟨Z1600,Z3880,Z1600,Z1600⟩⟩,⟨⟨Z652,(R u50 Z2548 50),Z652,Z652⟩,⟨Z1000,Z2911,Z1000,Z1000⟩,⟨(R (R Z1391 u89 89) u123 123),Z3548,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z1657,Z4012,Z1657,Z1657⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R Z4029 u26 26) u90 90),(R u65 Z31 65)⟩,⟨Z701,Z2615,Z701,Z701⟩,⟨Z1051,(R u57 Z2923 57),Z1051,Z1051⟩,⟨(R u76 Z1428 76),Z3602,(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨Z291,Z2011,Z291,Z291⟩,⟨Z787,(R u60 Z2665 60),Z787,Z787⟩,⟨(R u71 Z1163 71),(R u126 (R Z3208 u125 125) 126),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z1535 126),Z3756,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z386,(R u101 Z2311 101),Z386,Z386⟩,⟨Z864,Z2795,Z864,Z864⟩,⟨Z1210,(R u126 (R u112 Z3293 112) 126),Z1210,Z1210⟩,⟨Z1583,Z3835,Z1583,Z1583⟩⟩,⟨⟨(R u76 Z577 76),(R u112 Z2476 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z943 u3 3),Z2847,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u57 Z1251 57),Z3386,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1628 u28 28),Z3960,(R Z1628 u28 28),(R Z1628 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u100 Z1866 100) u108 108),Z4046,(R u65 Z62 65)⟩,⟨(R u7 Z713 7),(R Z2645 u123 123),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1064,(R (R u57 Z2929 57) u58 58),Z1064,Z1064⟩,⟨(R (R Z1495 u89 89) u125 125),Z3619,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u112 (R u100 Z2055 100) 112),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u76 Z795 76),(R u101 Z2729 101),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1182,Z3235,Z1182,Z1182⟩,⟨(R u126 Z1542 126),Z3784,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u42 Z458 42),(R u126 Z2365 126),(R u42 Z458 42),(R u42 Z458 42)⟩,⟨(R Z885 u26 26),Z2808,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1217,(R u126 (R u112 Z3306 112) 126),Z1217,Z1217⟩,⟨Z1589,Z3860,Z1589,Z1589⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R u112 Z2485 112),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z950,Z2863,Z950,Z950⟩,⟨(R Z1363 u28 28),Z3469,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z1632 u28 28),Z3975,(R Z1632 u28 28),(R Z1632 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z739 71),(R u60 (R u50 Z2649 50) 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1121,(R u57 Z3010 57),Z1121,Z1121⟩,⟨Z1500,Z3663,Z1500,Z1500⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u42 Z2074 42) 57),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z801 76),(R u50 Z2765 50),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1193,(R (R Z3258 u123 123) u125 125),Z1193,Z1193⟩,⟨Z1557,Z3820,Z1557,Z1557⟩⟩,⟨⟨Z493,Z2382,Z493,Z493⟩,⟨(R (R Z915 u90 90) u114 114),(R Z2829 u39 39),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1222,Z3327,Z1222,Z1222⟩,⟨Z1595,Z3866,Z1595,Z1595⟩⟩,⟨⟨Z637,(R u57 (R u50 Z2493 50) 57),Z637,Z637⟩,⟨(R Z995 u28 28),Z2906,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1388 u89 89),Z3501,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z1654,Z3994,Z1654,Z1654⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R u37 Z1906 37),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z758,(R u60 Z2656 60),Z758,Z758⟩,⟨Z1128,(R u57 Z3116 57),Z1128,Z1128⟩,⟨(R (R Z1525 u26 26) u62 62),Z3708,(R (R Z1525 u26 26) u62 62),(R (R Z1525 u26 26) u62 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z811,Z2783,Z811,Z811⟩,⟨Z1199,(R u60 Z3269 60),Z1199,Z1199⟩,⟨Z1566,Z3827,Z1566,Z1566⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R u112 Z2411 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z924,Z2837,Z924,Z924⟩,⟨Z1228,Z3359,Z1228,Z1228⟩,⟨Z1604,Z3881,Z1604,Z1604⟩⟩,⟨⟨Z664,(R (R u50 Z2562 50) u58 58),Z664,Z664⟩,⟨Z1017,(R u57 Z2919 57),Z1017,Z1017⟩,⟨(R Z1392 u123 123),Z3572,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1658,Z4013,Z1658,Z1658⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2255487 ok2255487)
