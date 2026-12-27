import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 125355600674856) (lf 141841429446662) (lf 141841429446662)) (lf 106114751783081) (lf 1794139) (lf 16980345020)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105016045559979) (lf 107598382910851810972958756) (lf 3178789)) (node (node (lf 93469629776035) (lf 138552827412566) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171377) (lf 7449960547) (lf 3490135)) (node (lf 10994736881380318601250) (lf 1053962173398220994) (lf 7584210993) (lf 11274616839))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 417827) (lf 139103322218709) (lf 8523817057)) (node (node (lf 87971199107208) (lf 16107724912) (lf 87971199107208) (lf 87971199107208)) (lf 8389140541) (lf 131407143297191) (lf 3309873)) (node (node (lf 125905692598437) (lf 139653412798566) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 62129722466349) (lf 3457381)) (node (lf 90671650296583557193433100) (lf 647239) (lf 1085498367919390896) (lf 1736711))) (node (node (node (lf 110512261177481) (lf 123157516910646) (lf 110512261177481) (lf 110512261177481)) (lf 11437260579116744491030) (lf 123710025195735) (lf 14167666968140198969408)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 66527500738633) (lf 3506491)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 139104396091565) (lf 3342703)) (node (lf 1433647) (lf 123709085524113) (lf 991349) (lf 17046757502))) (node (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 106115288719513) (lf 123709890896033) (lf 3211529)) (node (node (lf 6509830161) (lf 16913129596) (lf 6509830161) (lf 6509830161)) (lf 140200551866551) (lf 136905372803301) (lf 3424585)) (node (lf 128105521160359) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 3539321)) (node (lf 16040452267) (lf 52232775721031) (lf 13872496542763149099064) (lf 16107372656)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 14832853147) (lf 8523735135)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 130307766132933) (lf 3506473)) (node (node (lf 55528088969251) (lf 131956428636256) (lf 55528088969251) (lf 55528088969251)) (lf 869299194305118368) (lf 16040960235) (lf 3277145)) (node (lf 129204227498147) (lf 7315497029) (lf 132507192107217) (lf 12214255623))) (node (node (node (lf 1122439) (lf 136350985551916) (lf 1122439) (lf 1122439)) (lf 466981) (lf 1135028616763703500) (lf 8523620417)) (node (node (lf 101165808427144) (lf 16913031292) (lf 101165808427144) (lf 101165808427144)) (lf 8389107757) (lf 66527500755045) (lf 3473717)) (node (node (lf 1026915284114751620) (lf 138555109113976) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125907840344261) (lf 68726792233005) (lf 3408231)) (node (lf 103915728511147) (lf 1695943) (lf 958563) (lf 15033171975))) (node (node (node (lf 7379454313395251101828) (lf 136351656640566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 855785096552431766) (lf 123710025162911) (lf 3227907)) (node (node (lf 10805829783) (lf 14362001487) (lf 10805829783) (lf 10805829783)) (lf 69823216672815) (lf 66528037642281) (lf 3522881)) (node (lf 8486322024707295297670) (lf 48933166964805) (lf 130307497500845) (lf 3506545)) (node (lf 3154468903) (lf 8855378520966094717072) (lf 2089209) (lf 12483493946))) (node (node (node (lf 2214731785) (lf 139650460008506) (lf 2214731785) (lf 2214731785)) (lf 106115288604825) (lf 123709957996704) (lf 3244303)) (node (node (lf 123708011454623) (lf 15034122336) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 136904835899561) (lf 3195211)) (node (lf 128104984289417) (lf 745549) (lf 132507192090799) (lf 3391869)) (node (lf 8781505959783715651750) (lf 12617996333166656897094) (lf 8389615723) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 105564659515436) (lf 1597587) (lf 1597587)) (lf 106114751733905) (lf 8389369947) (lf 17114587327)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 4094124077) (lf 129757943210148) (lf 3391789)) (node (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 1941613) (lf 3342687)) (node (lf 129205167022243) (lf 14832771277) (lf 132507191877809) (lf 12885426183))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 34638441930791) (lf 53332690034719) (lf 8389533793)) (node (node (lf 102815008776339) (lf 13893173320) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 62129454243913) (lf 3408183)) (node (lf 30239724216359) (lf 125908377182341) (lf 132507057873069) (lf 3539303)) (node (lf 103915728511141) (lf 53331750395977) (lf 1007699) (lf 15436144742))) (node (node (node (lf 112159850864772) (lf 13087752250) (lf 112159850864772) (lf 112159850864772)) (lf 8120639543) (lf 9371954918371161129118) (lf 3326211)) (node (node (lf 12819095707) (lf 15301640271) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 136904835916005) (lf 3227973)) (node (lf 89464347826477860678582308) (lf 48933166948361) (lf 9298226494919463764140) (lf 3473779)) (node (lf 7449468967) (lf 14765695172) (lf 2089191) (lf 13423018056))) (node (node (node (lf 9731940489) (lf 12885549120) (lf 9731940489) (lf 9731940489)) (lf 1116998273120780456) (lf 6778806307) (lf 3490065)) (node (node (lf 123708011454609) (lf 16644735096) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 132506789159081) (lf 3440973)) (node (lf 8560081976655523119240) (lf 1679555) (lf 140203773485287) (lf 3359103)) (node (lf 35737416605737) (lf 14967038103) (lf 8255266875) (lf 11274838056)))) (node (node (node (node (lf 11074084997) (lf 11543371820) (lf 11074084997) (lf 11074084997)) (lf 7084346957107568115856) (lf 123709890978005) (lf 8523849841)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570860077) (lf 13208364209916567371846) (lf 3522861)) (node (node (lf 95119098552483) (lf 139653278580836) (lf 95119098552483) (lf 95119098552483)) (lf 811075) (lf 59930565189677) (lf 3539297)) (node (lf 1053944579064422562) (lf 15906611405) (lf 132506789224625) (lf 13422362631))) (node (node (node (lf 92919001325701) (lf 12214460470) (lf 92919001325701) (lf 92919001325701)) (lf 11437260579666835947558) (lf 52232909938719) (lf 8121098305)) (node (node (lf 221197) (lf 125357748158536) (lf 221197) (lf 221197)) (lf 35738356244535) (lf 57731273269289) (lf 3522871)) (node (lf 56628540203047) (lf 1630279) (lf 139104396091621) (lf 3211631)) (node (lf 8707709976289488486564) (lf 123709085556937) (lf 679987) (lf 16644104312))) (node (node (node (lf 1433745) (lf 14228602938) (lf 1433745) (lf 1433745)) (lf 4362543145) (lf 106389051217826615441096736) (lf 3482023)) (node (node (lf 14966841503) (lf 16107823216) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 132506789404873) (lf 3260743)) (node (lf 92919941079177) (lf 99135754527527676485861384) (lf 69826572574823) (lf 3424633)) (node (lf 12819243183) (lf 14765695172) (lf 1892535) (lf 14362542166))) (node (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 94905178124558541550665770) (lf 59930162520133) (lf 3473693)) (node (node (lf 87650737709102135901454371) (lf 125358687682646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421873) (lf 9150666052579047833768) (lf 3342675)) (node (lf 32438747504683) (lf 1925327) (lf 9372022478413690945710) (lf 3211649)) (node (lf 62126769446953) (lf 66526426882121) (lf 114852565098911132447113276) (lf 13892911144))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 6241869851) (lf 139104060407996)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 104466222637226) (lf 107598678058756990325784612) (lf 3375401)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (lf 106115557171361) (lf 8255299691) (lf 3539287)) (node (lf 102816082665643) (lf 1679437) (lf 7584194609) (lf 11275395112))) (node (node (node (lf 188423) (lf 125355869110316) (lf 188423) (lf 188423)) (lf 3959873587) (lf 139103322218701) (lf 8523817025)) (node (node (lf 101165808427158) (lf 16643981379) (lf 101165808427158) (lf 101165808427158)) (lf 499757) (lf 1071984270166769830) (lf 3375413)) (node (node (lf 125905424130181) (lf 136355548954736) (lf 125905424130181) (lf 125905424130181)) (lf 1459208065542299714) (lf 68726792429645) (lf 3506533)) (node (lf 90673421238059478307651620) (lf 778319) (lf 1085498367650955440) (lf 1736839))) (node (node (node (lf 110512261243017) (lf 125356540198966) (lf 110512261243017) (lf 110512261243017)) (lf 12819308727) (lf 140202833862875) (lf 3162371)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 66527500738601) (lf 3522875)) (node (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 132507057627309) (lf 3375473)) (node (lf 3288719399) (lf 132505178546321) (lf 8389566565) (lf 11275534376))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 136902151184567) (lf 123709958095056) (lf 3227913)) (node (node (lf 6510092321) (lf 17046683727) (lf 6510092321) (lf 6510092321)) (lf 140200551866543) (lf 132506789388489) (lf 3457353)) (node (lf 101716705222821) (lf 1044945627757707400) (lf 110621361578709332567638062) (lf 3187075)) (node (lf 12819226791) (lf 48934106488855) (lf 16712016057) (lf 16644243576)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 106114751766673) (lf 14967070875) (lf 8523735103)) (node (node (lf 1252047977422446598) (lf 1597519) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 4362575931) (lf 128108474179749) (lf 3522857)) (node (node (lf 3020202019) (lf 136354475212896) (lf 3020202019) (lf 3020202019)) (lf 869299194305052832) (lf 15906726059) (lf 3211615)) (node (lf 129205167038635) (lf 7315628109) (lf 132507192107185) (lf 12214919222))) (node (node (node (lf 1237127) (lf 138550008840236) (lf 1237127) (lf 1237127)) (lf 499749) (lf 1826911) (lf 8389599345)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 106115557187757) (lf 57731273498697) (lf 3506485)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 110016382146554406048989228) (lf 3424615)) (node (lf 130304007577771) (lf 1827023) (lf 958547) (lf 15033491552))) (node (node (node (lf 3020038157) (lf 138550679928886) (lf 3020038157) (lf 3020038157)) (lf 1515577) (lf 140202833862815) (lf 3252619)) (node (node (lf 12819112095) (lf 14362992726) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 62129453998121) (lf 3547567)) (node (lf 1384489) (lf 40136939708425) (lf 139104127393965) (lf 3359091)) (node (lf 4228243499) (lf 8855446076609906966672) (lf 2040039) (lf 12886147136))) (node (node (node (lf 3288473609) (lf 12885450816) (lf 3288473609) (lf 3288473609)) (lf 136902151184553) (lf 123709823778976) (lf 3260687)) (node (node (lf 106113677861009) (lf 15302557796) (lf 106113677861009) (lf 106113677861009)) (lf 7084410014100092207262) (lf 128108474212521) (lf 3244363)) (node (lf 128105521160329) (lf 876635) (lf 140203907735783) (lf 3416479)) (node (lf 1450033) (lf 12617969311018801217558) (lf 8389615707) (lf 100066832859176)))) (node (node (node (node (lf 1597603) (lf 11543273516) (lf 1597603) (lf 1597603)) (lf 132504104607913) (lf 6510321741) (lf 140203773386943)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 499771) (lf 127558718357668) (lf 3440941)) (node (node (lf 6778331173) (lf 131956697071716) (lf 6778331173) (lf 6778331173)) (lf 565315) (lf 62129722712165) (lf 3375457)) (node (lf 837765199746654370) (lf 15906513101) (lf 132507057856721) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 12214362166) (lf 40134926016521) (lf 40134926016521)) (lf 31339772698647) (lf 69825498701911) (lf 8389533761)) (node (node (lf 120409073868947) (lf 14228717640) (lf 120409073868947) (lf 120409073868947)) (lf 105565801365676) (lf 62129454243881) (lf 3424567)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 139104127639781) (lf 3441003)) (node (lf 130304812884133) (lf 62128917192777) (lf 1007667) (lf 16107044871))) (node (node (node (lf 112161729912964) (lf 109963645616186) (lf 112161729912964) (lf 112161729912964)) (lf 35737953558569) (lf 9371950412022486253726) (lf 3350935)) (node (node (lf 14966579355) (lf 15302516836) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 128108608659657) (lf 3342661)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877828) (lf 9298240007367613317292) (lf 3252619)) (node (lf 7449600047) (lf 14765695172) (lf 2089175) (lf 1245263))) (node (node (node (lf 14026940557) (lf 13893107776) (lf 14026940557) (lf 14026940557)) (lf 1116994424628641944) (lf 7181492323) (lf 3211543)) (node (node (lf 1335331) (lf 16913170556) (lf 1335331) (lf 1335331)) (lf 35738356260913) (lf 136904835670185) (lf 3457357)) (node (lf 8560118009301034123400) (lf 1794253) (lf 140203773485231) (lf 3383707)) (node (lf 26941055115281) (lf 122060220711062) (lf 2072701) (lf 13087604776)))) (node (node (node (node (lf 13221568645) (lf 13892943916) (lf 13221568645) (lf 13221568645)) (lf 8855234388183685070992) (lf 139103322218715) (lf 8523849825)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 8389107771) (lf 13208364209916567371814) (lf 3359023)) (node (node (lf 125905424130211) (lf 131956831289446) (lf 125905424130211) (lf 125905424130211)) (lf 1614019) (lf 68726792478765) (lf 3375461)) (node (lf 1417261) (lf 15906480269) (lf 1085498367919587536) (lf 13422878792))) (node (node (node (lf 110511187370117) (lf 13893025846) (lf 110511187370117) (lf 110511187370117)) (lf 11437260579666835947542) (lf 105784551419033653416149022) (lf 8120967233)) (node (node (lf 761883) (lf 126457259802696) (lf 761883) (lf 761883)) (lf 35738356211759) (lf 66528037642341) (lf 3359035)) (node (lf 100616656707747) (lf 56630687899719) (lf 132507057823949) (lf 3244399)) (node (lf 8707655931444491223180) (lf 132506252353741) (lf 13651140117477859147826) (lf 16912449543))) (node (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 8120705081) (lf 123710025212113) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 16643981391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117047) (lf 132506789404841) (lf 3342663)) (node (lf 101716705222823) (lf 114912455614661) (lf 62129856897071) (lf 3449251)) (node (lf 16040468655) (lf 14765695172) (lf 1761463) (lf 15033630816))) (node (node (node (lf 11879587985) (lf 125357211287616) (lf 11879587985) (lf 11879587985)) (lf 94905178124558541550665754) (lf 59930162520101) (lf 3440927)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 106115691421857) (lf 1925227) (lf 3359063)) (node (lf 32438613270563) (lf 1794243) (lf 1974385) (lf 3342721)) (node (lf 91882494649641645491191824) (lf 66526963769417) (lf 139104127525053) (lf 14228455464))))) (node (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 132504104607919) (lf 8255168603) (lf 2089087)) (node (node (lf 10335994003) (lf 139650862661696) (lf 10335994003) (lf 10335994003)) (lf 104466222637210) (lf 107598678076771388835266596) (lf 3408169)) (node (node (lf 24741763391523) (lf 125359358771296) (lf 24741763391523) (lf 24741763391523)) (lf 106115557105825) (lf 7449960491) (lf 3178841)) (node (lf 129204361732267) (lf 7315529805) (lf 111225344864161882050265136) (lf 11543085063))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 3691405347) (lf 139103053717709) (lf 8523751521)) (node (node (lf 101165338640520) (lf 16644595832) (lf 101165338640520) (lf 101165338640520)) (lf 8389107757) (lf 1908841) (lf 3391797)) (node (node (lf 125905692565637) (lf 138554572243056) (lf 125905692565637) (lf 125905692565637)) (lf 1459221259950268482) (lf 68726792429613) (lf 3539301)) (node (lf 90673421238057828838834188) (lf 909391) (lf 1085497268139327664) (lf 14362001415))) (node (node (node (lf 6198790635083801870468) (lf 126456051843126) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 105015642742935) (lf 123710025195679) (lf 3195139)) (node (node (lf 86441664369572614550798358) (lf 1736783) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705583) (lf 57731139051561) (lf 3277119)) (node (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 139104127590605) (lf 3408241)) (node (lf 4228259887) (lf 132506252353681) (lf 1024117) (lf 11543969836))) (node (node (node (lf 927837191354318982) (lf 136351925076026) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107875993) (lf 123709958095008) (lf 3162383)) (node (node (lf 106113677910169) (lf 17047347326) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 132506789388457) (lf 3490121)) (node (lf 97318121808009) (lf 1044949476249747592) (lf 132507192090855) (lf 3219847)) (node (lf 16040452263) (lf 52232641470535) (lf 16712007864) (lf 16912679036)))) (node (node (node (node (lf 1335431) (lf 100067101294636) (lf 1335431) (lf 1335431)) (lf 132504104607917) (lf 1810525) (lf 69827243663423)) (node (node (lf 87421443301523) (lf 1736771) (lf 87421443301523) (lf 87421443301523)) (lf 35738222026797) (lf 130307497435301) (lf 3244331)) (node (node (lf 6778298403) (lf 138553498501216) (lf 6778298403) (lf 6778298403)) (lf 869299194036617376) (lf 16040943787) (lf 3244383)) (node (lf 129204361715875) (lf 100344827939109294114897932) (lf 132507192074449) (lf 12482723847))) (node (node (node (lf 1368199) (lf 139649520484396) (lf 1368199) (lf 1368199)) (lf 11363716799950966112292) (lf 53332690034775) (lf 8389599329)) (node (node (lf 3959676955) (lf 17047249022) (lf 3959676955) (lf 3959676955)) (lf 139101174472891) (lf 57731273498665) (lf 3522869)) (node (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 117111478853765) (lf 132507057873125) (lf 3457383)) (node (lf 103915460059301) (lf 1958095) (lf 958515) (lf 15301640199))) (node (node (node (lf 5167751181) (lf 139650191573046) (lf 5167751181) (lf 5167751181)) (lf 4362543159) (lf 140202699612375) (lf 3260675)) (node (node (lf 14966595743) (lf 15033172047) (lf 14966595743) (lf 14966595743)) (lf 96114251527134608856825886) (lf 66527500509225) (lf 3178821)) (node (lf 22542605918217) (lf 44535120453641) (lf 9298240007368016167084) (lf 3391859)) (node (lf 7449468971) (lf 6107619411) (lf 2040023) (lf 1245251))) (node (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 136902151184537) (lf 6913040483) (lf 3293455)) (node (node (lf 123705863905425) (lf 15436775526) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588483047582) (lf 136905372803273) (lf 3293515)) (node (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 132507192058031) (lf 3441021)) (node (lf 26941189365801) (lf 12617996333166656798742) (lf 8389615675) (lf 102265856147496)))) (node (node (node (node (lf 873787397950718084) (lf 13087637548) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030800529) (lf 8389402717) (lf 140203706269886)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 8389107771) (lf 129757741613220) (lf 3457325)) (node (node (lf 6778363941) (lf 136354743648356) (lf 6778363941) (lf 6778363941)) (lf 581699) (lf 62129722712109) (lf 3440993)) (node (lf 1053937981860438178) (lf 14832738501) (lf 132507057856689) (lf 1105987))) (node (node (node (lf 1188972292932182022) (lf 13087719478) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 30239992635415) (lf 53332690001951) (lf 8389402689)) (node (node (lf 119857371898002) (lf 117661166649416) (lf 119857371898002) (lf 119857371898002)) (lf 138551150198956) (lf 66527500755017) (lf 3473719)) (node (lf 56628540153895) (lf 8412634141899923931268) (lf 130307900350637) (lf 3539307)) (node (lf 130304812884109) (lf 53331750363153) (lf 811091) (lf 16107233392))) (node (node (node (lf 9961593105864873607174) (lf 12482895930) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524816023607) (lf 1843297) (lf 3416479)) (node (node (lf 12819095703) (lf 15436734566) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 128108608659625) (lf 3211591)) (node (lf 89464347826477860678582280) (lf 99135754527523827993837576) (lf 1957999) (lf 3375481)) (node (lf 91277957943850287122169894) (lf 1802453) (lf 2089143) (lf 1695896))) (node (node (node (lf 10805715081) (lf 14228652096) (lf 10805715081) (lf 10805715081)) (lf 1531963) (lf 6913024035) (lf 3277079)) (node (node (lf 2617548835) (lf 17047388286) (lf 2617548835) (lf 2617548835)) (lf 96716463925156082222497824) (lf 8855486620552901755048) (lf 3178833)) (node (lf 8560118009301034107016) (lf 1925325) (lf 8855513644349823500462) (lf 3441023)) (node (lf 62125695672361) (lf 53332287348809) (lf 8389615725) (lf 109962437656616)))) (node (node (node (node (lf 13221601413) (lf 14228488236) (lf 13221601413) (lf 13221601413)) (lf 450611) (lf 139103053766869) (lf 8523849793)) (node (node (lf 101715631349897) (lf 15436636262) (lf 101715631349897) (lf 101715631349897)) (lf 4362575917) (lf 13208337187768711561254) (lf 3457327)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (lf 1630403) (lf 68727060930661) (lf 3391845)) (node (lf 26941055131685) (lf 8707854109071898083468) (lf 1085498367919587504) (lf 1105999))) (node (node (node (lf 92919001391241) (lf 14228570166) (lf 92919001391241) (lf 92919001391241)) (lf 11437233557518980268054) (lf 105785658228184424664121374) (lf 7584096321)) (node (node (lf 10478164998020239933452) (lf 131954818023496) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 69823350956087) (lf 62129454227529) (lf 3391803)) (node (lf 127004935774371) (lf 98530627489893313900199942) (lf 132507057823917) (lf 3285391)) (node (lf 8707709976289488486540) (lf 132505178579089) (lf 8389599349) (lf 16912539772))) (node (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 8120639529) (lf 123710025212065) (lf 3383707)) (node (node (lf 1318945) (lf 16644694136) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 136904835915977) (lf 3375433)) (node (lf 97318121824393) (lf 128106595131529) (lf 69826438324327) (lf 3473785)) (node (lf 11745452199) (lf 1761367) (lf 2039929) (lf 15302066276))) (node (node (node (lf 14027071633) (lf 126456722931776) (lf 14027071633) (lf 14027071633)) (lf 94905178124558541550600218) (lf 107598678076773038304280644) (lf 3359011)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 106115691389105) (lf 7449976939) (lf 3424599)) (node (lf 58827831877675) (lf 1925315) (lf 62129856946225) (lf 1245191)) (node (lf 106114751783085) (lf 1549291054346977352) (lf 16980476124) (lf 117659019165736))))) (node (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 106114751766697) (lf 14967087323) (lf 8523833407)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 107598678076773038304034852) (lf 3457321)) (node (node (lf 2751766563) (lf 126458870415456) (lf 2751766563) (lf 2751766563)) (lf 869299194305118384) (lf 109412288176133265261609002) (lf 3211609)) (node (lf 102815948431523) (lf 6241755205) (lf 132507192107241) (lf 11543830572))) (node (node (node (lf 581639) (lf 131952938975276) (lf 581639) (lf 581639)) (lf 3959840803) (lf 1135030266232520908) (lf 8523751489)) (node (node (lf 828750302635278472) (lf 16912449603) (lf 828750302635278472) (lf 828750302635278472)) (lf 1024061) (lf 62129454243941) (lf 3424565)) (node (node (lf 774711505958748292) (lf 139654083887216) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747322053) (lf 59930162339885) (lf 3359079)) (node (lf 90673421238059478307602444) (lf 1712335) (lf 1007733) (lf 14362402902))) (node (node (node (lf 7379382255801213173892) (lf 131953610063926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819292311) (lf 140202833862871) (lf 3219847)) (node (node (lf 10805829787) (lf 1736911) (lf 10805829787) (lf 10805829787)) (lf 69823216705567) (lf 66528037642313) (lf 3350935)) (node (lf 8486322021408760414342) (lf 1646665) (lf 139104127590573) (lf 3482023)) (node (lf 7449485359) (lf 8265082710607389065360) (lf 958565) (lf 12215058486))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 136901614297241) (lf 1013431976714698912) (lf 3211535)) (node (node (lf 123705863954585) (lf 14363033686) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 136904835899593) (lf 3539273)) (node (lf 128104984289445) (lf 1044949476249731208) (lf 140203907735787) (lf 3375485)) (node (lf 16040583343) (lf 47834326425623) (lf 8523849851) (lf 17046896766)))) (node (node (node (node (lf 1335443) (lf 102266124582956) (lf 1335443) (lf 1335443)) (lf 132503030833297) (lf 6510321755) (lf 14093884496544365527102)) (node (node (lf 100615582834835) (lf 1736899) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311931) (lf 129757943210180) (lf 3309867)) (node (node (lf 3020234789) (lf 139653010145376) (lf 3020234789) (lf 3020234789)) (lf 869298094524989600) (lf 130857723322538) (lf 3318163)) (node (lf 129205167055019) (lf 14027432133) (lf 132507192074417) (lf 12483354682))) (node (node (node (lf 1630343) (lf 102266795671606) (lf 1630343) (lf 1630343)) (lf 1499191) (lf 69825498701915) (lf 8389599297)) (node (node (lf 6107389979) (lf 13422420040) (lf 6107389979) (lf 6107389979)) (lf 139100906021037) (lf 66528037642343) (lf 3359031)) (node (lf 56627600613411) (lf 125908377247941) (lf 139104396091627) (lf 3506535)) (node (lf 130304812884139) (lf 1712209) (lf 1007715) (lf 15301927012))) (node (node (node (lf 112711552868493) (lf 105565599039546) (lf 112711552868493) (lf 112711552868493)) (lf 3825655849) (lf 8265145767599913156766) (lf 3293443)) (node (node (lf 10671579287) (lf 15034081376) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 132506789404901) (lf 3195205)) (node (lf 89462576903014139050622984) (lf 48933166964745) (lf 9298240007368015970476) (lf 3424627)) (node (lf 4228243495) (lf 1522266157846519874) (lf 2039991) (lf 1597592))) (node (node (node (lf 82209907429036952849055752) (lf 109964048269376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136901614182553) (lf 7181475939) (lf 3326223)) (node (node (lf 123708011454617) (lf 16107864176) (lf 123708011454617) (lf 123708011454617)) (lf 9371806279240076607646) (lf 136905372803241) (lf 3342667)) (node (lf 8560118009301034123428) (lf 1695949) (lf 140203907735727) (lf 3473789)) (node (lf 62125695688749) (lf 122609976533143) (lf 8523833403) (lf 105564391079976)))) (node (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (lf 132504104607889) (lf 8389369933) (lf 8523849849)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 4094124077) (lf 1892455) (lf 3506477)) (node (node (lf 10773348923201055662114) (lf 138553766936676) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 680003) (lf 68726792478821) (lf 3514795)) (node (lf 1053944579064430763) (lf 15906480325) (lf 132507057660081) (lf 1597575))) (node (node (node (lf 1188989885118226438) (lf 109963377180726) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 34638307581975) (lf 69825498701855) (lf 8121098337)) (node (node (lf 270363) (lf 123158724870216) (lf 270363) (lf 270363)) (lf 1564735) (lf 66527500754985) (lf 3506487)) (node (lf 56628540137507) (lf 8412670172895966150788) (lf 139104127639725) (lf 3244397)) (node (lf 6936768500368374268044) (lf 101553901350691461298487312) (lf 811059) (lf 16643981319))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 66524279136297) (lf 6510338141) (lf 3449251)) (node (node (lf 14966579351) (lf 16107044943) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 136905372803303) (lf 3227975)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 62129856929895) (lf 3408249)) (node (lf 11879702699) (lf 1745092) (lf 1892567) (lf 1736856))) (node (node (node (lf 11879456905) (lf 117660629778496) (lf 11879456905) (lf 11879456905)) (lf 94902964506261946789871642) (lf 1876069) (lf 3326231)) (node (node (lf 2886000675) (lf 123159664394326) (lf 2886000675) (lf 2886000675)) (lf 106115691421881) (lf 9150634525732254580904) (lf 3195219)) (node (lf 1400875) (lf 1794255) (lf 9372026984762097385646) (lf 3473791)) (node (lf 62125695672337) (lf 66526963769431) (lf 8389500989) (lf 11274936360)))) (node (node (node (node (lf 13221798021) (lf 117659287601196) (lf 13221798021) (lf 13221798021)) (lf 483379) (lf 123709890928845) (lf 8523817073)) (node (node (lf 828750302635278472) (lf 16107044931) (lf 828750302635278472) (lf 828750302635278472)) (lf 532541) (lf 13208364209916567142438) (lf 3178801)) (node (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (lf 1613893) (lf 62129722662957) (lf 3424613)) (node (lf 59926403964965) (lf 663631) (lf 8892402629997261095088) (lf 1695879))) (node (node (node (lf 110511187435657) (lf 117659958689846) (lf 110511187435657) (lf 110511187435657)) (lf 11437260579666835849238) (lf 105785658223678075989245982) (lf 14167666970339222224960)) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 62129454227497) (lf 3440955)) (node (lf 100617059377319) (lf 98531217785703672605851654) (lf 139104396091597) (lf 3309935)) (node (lf 8707709976289488437388) (lf 132506252353737) (lf 8121131109) (lf 17046683655))) (node (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 106115288719529) (lf 123710025113761) (lf 3178761)) (node (node (lf 6509830175) (lf 16912449615) (lf 6509830175) (lf 6509830175)) (lf 140200686117023) (lf 136904835915945) (lf 3408201)) (node (lf 101716168335497) (lf 1044949476249747652) (lf 69826438291503) (lf 3506553)) (node (lf 12819226795) (lf 48934106587159) (lf 8121131097) (lf 15436284006))) (node (node (node (lf 14027202705) (lf 131954281152576) (lf 14027202705) (lf 14027202705)) (lf 94905178115550791936065562) (lf 107598678076773038304280612) (lf 3522851)) (node (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (lf 106115691323553) (lf 7315742763) (lf 3473751)) (node (lf 10994736874783114616866) (lf 1925339) (lf 7584211025) (lf 1245319)) (node (lf 132503030849709) (lf 1549304248956297288) (lf 16980476092) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199e3338054944b0cec511c46d0931288618f83d0943f0adc18649458b8225142f04a1d84de1f9a50dc885125618ec4874a1984460ae43b0865b140d26ce4d986868cb31964343493f927e178250bc4cf09211bae375836c942b267c3424a138562180a508c4b50bc1283e04d816c941b13c42d24a0b82620afc11c46a783ba03fc0cc46578d4e1aa432b86590eda1c842fc85af08fd2826148821f12c1281e09a8238940b09441fd85e09407016410582ef061928060118025047927fe256813502a127f609a84b902a525164a2822c93f710741e843db88420f6a37dc7730df527e6167828493ef1714152822c93eb102405a46c581d60844134830c8cd719ac39e86c493e7033403d806493e3048c198849293df159c4f549ed81d203c44da49eb8a5e166a4f4c1030459279e101806493cb14b4247403b80760cb41b143ef803a02841f7836093c7085c102806493c30f1423449df80f6076c03249dd8b820a2e10f828b0459276e2df89d988da11fa4a0c94104711146069840b08a101b61aa806d06a5275e2f7827893ab256411649d3822624524e8c2c30475273e077830e939b078c0b949cb8656123a4e4c6e906d9271e43d853910fd269e16889a6834309bc27985e4830306840d384ff0301271631d86391211270e16e82df00c927060b980fb02e926fe2e288f2937b0a74150882a937714e424849b9841215042d249b7872e0e542fe49b58ade01921e5c74506c60d9419483ca8db31cf436c49b38cb21d724d7c5cb0b9a0d1219bc9af066d1dbe3a3876e93630cac24949af86ca0d8c19383ca935b11b42548482935700544d4c31b063a0d8a1cdc1b703720e6c02849a785a601924d2c13f1349032e0ec80cb00c9269616b82489347080409f8172927b19643544745874e0ea41b246958e8e1a52348c6910e891c7649e871c93430804032499f8ed61c724cec17502e603ec094499b85520a5c43349998a8217fa19bc36506c60e3c19b499781de028233cc6950e8e19e2348c76b0d2126564ca8207041221fa4cac8110426209a4c9c5470bfd223e447801493230efc1b2498f84de09a4440498d877e11aa4c5c6930e3f1d6c38f485190a21e3c00a498990f603bc4824987842616724c2c2130b45260e06980b4930301541b686670eca1ba24bfc31f07ad1cae21083d48d731d6c395465b8cb61ae23b8c7730ee11d663ad875892fb1c9c3aa497b8eea1ace3ad86b292f31dd437ec75b0df925de2d48975826a126a356c65b0d59253e16d894e8e971d2c2dd497383d6163c2c58151020612424b7c21301ca0c32337c49b0b6e08f2329c0550ca619ba4b0c10f0459250e08a822c8cbb03fc0a446558b9222fc32e88c10caa159c2b789430f3622c44b7896112e303a4078806492df22fc31688b692c322cc458888912c211924a7c26905be084c032803d129d25b6270853d092125ae10a803d02e525a610e823892cf044c116496592961db24b1c0ed08d106fe0df81bd01fa06624b0c419083e0e023b4c76b0ed1257e1e28466927f192c3aa465d8caa15ac45d85670cba17242ea88bf106e170410e8251127d25762368111026a11fc24d89558e361c9e3b987268c971dcc35746498002192c324493f927e17f430085110a72255414488b9045a11b44adc47f12b31aa44abc7470e4124fe4588889127d25562a08539102e045445c465d8cba172445f493f927e22ca364c65b0d9124fe20e84250701197625286550ad622ec25488b90a7217f432e8395091d197644488b10caa159c29c85fd070210744594655916222242e485d1117e22ec32a88c10cba129425484b711721fd429c8491091e17f42ce859b02460e3c10a833308420f1a32ec5c9117e1974437893f0c7622da4a9c05700b20baa49fc655118222c4444893f0a5e14fc1c0841b07aa22ca4a6c11508fd24fe32a893f1181252621085fc8cbb174445d85d5106e174c2e488bf0c2a0adc3cd88b105be0b7416a806510a6253411182510b8217843aa865d0d5e08e411d8135010e1fd43e8893b84d203ac01e809e8cab24ec40b85d5106e172445f85d30c2a1e6c45885bd0c5e18b443788b705be0b7416a80651292214c10b894d01e216842d185ed0532119c28884a5081a17e43b486550eae09442f0495186fe10a24a6c937078a25324a7c17302ea03ec0a4494b8cae1a9a4a3c36d0dde194600086530ca124ee30a85c9117e24ec2a088c1128e22c43cd894b0c5e18b443788b705be01944a6c0f108d1252e45f85411182251c4a4c79b116218bc316886f116e0b7c1e28064928f0b744a1c62f10dd24f63b587569277172445f8615127a07fc0ef82dd0b4224ec43788b1111218bc31d88c1116e17f41dd841b070124f62e488bf0ba222ec2ea883704a218542e9879b1162087449e806505be250c43749458eae1a963b586a4928718bc31d88c1116e24fe2fe8421116524f641b88b5056e015c033820f0b4216741e28937127e24f44604941827204dc323493f8bfe0ac415782ea927b129445788870f3216f42f087550cba1abc11c823b027204dc044864780aa199c322c6470c8a000249dc5670a1d0df61be8014927304e42ad849a926f24dc1fb83fb116924de47b83f9116d24d61fb87d892670cac1e84931926224442578912926312ec254891a925f1e2c3c982550f71) (q (ReplayFast.packedGroup 6 0x26be09a84ad129d26a609a894f88da1272428c00910a1222615885410c0510de0048888885f10bc21b89808cd305ec23a8668915b07cc02581a69153206c413853f1117002444548a580221c02450c01300220024396489d8d161b9a44dc5f104f1225e019864691271414447c0010d1e05fa445c01100261bca428c013002221423adc0130eb5222600980110e6921b60bc8646876b04444ec406f80960ed40374835920a130c3ff40cf819e020c04c4815878a11aa3f9c3c50b49057e095823d010e02840af80a28f9f021c05047a391620fec467479f926a1f6a3cec6a50d611e5e3e883f90fb11e563ed83fb0fa11dce1f985d706850ee601f83c301010e7619383b9083e0e723b5c2210c911d961cc839707b102ce05982848163023405880848ec7087411d40b381660dea3adc0110ea10f2e18d83d8866f0f2c19b475385ba253a00ac7b500291d363d5874c8e8f1ef43a3473d8efe1cf239ac7b90e691cce3c587328e5b1e4c39647518f46223a38bc7a70e2d1c3e3d8870e8e031ebc38046f98f821be237bc7830ded1bce3c386f28de31e6c37843818f3e0e02363c79d0d8d0c76017831c86231e54188474f875226ba32ec02d0cb90d161d4834486830ea41a0434387520d0a19fc3a1067d0cf61d0833c867f0c5419f433d862a0cf21c0c7970701004e0098380801300241c0401180220e0200ac8a100291d3644b80148e8f22a400a473d8f9e005239ac8a500291cce41a80148e5b21b400a471791260052387c89d00291c0644d80148df322b400a46f78fe60052379c81500291bc644480148d8f222c00a437b86f6005218ec31d00290c46188801486e30dc400a431b8636005233bc6c70ced0db6387836c80ab1c3c02a40018e1e0002326c73d0c991b5e3a986d68cf71d9433d46cf8eca2722365c7650d9d19963b1866481f31b2c07c468b8d961a2a34cc6cb0d311a6e3ad869a8dc31d6c370467f8ed619fa35ec76b0d7901be38b806e8ddb1c5c38046e58e2e1b92338c7470ce119b63a3866c8dc71d1c396469d8e8e1b8a0eac77303a919a63b986688b771d442dd469b8e9e16ea33fc74d0b75141e39985068cfb1cd428343cf8df20f3a33dc6f7079d0e36378838c8ce31bcc1c6436d8dda0db20eac69b03a919b634e81d481f319fc07c46698cfa03e2062c67b018901be338806e80ab19b402a46658cca0152327c66900a9000632780008c9b1934000433793520cda532c3ab14c9298652a8a6087df005c1f74a038416280a2b0c3a50ac128c618c8a308caf170c32b495d895a2572502c5c114092afe13685e492df09a44b74abd81de26324edc4a913b5277612d89dc93a3088c4e849a384be268a4d6c5bf13590f3e18b83ce8ac70e942b1443f874610fa21dc3a3087510f61d1843c864b0c4c1924037804200da01ac02100690cfe013833e867b009c19e43b7873e0eda045c0230115277e1d689de93e70eac4f949af863a26ba199c31b066501260148048808b00a402240478052011a1e4c3a707910f1e1d383c6813300ac04c465d83ba19720a2c02d028915d61d68574828700b40a14149805a052219ac31b066915de1d6857688a70eac229444f8756113a1a2c31d06890d0618e83408af30eb42bc4147805a051a1a1c31d068511461d58450957711b424d4ab990c212d44294ab785b60c3255ac4c30992244a361c55509351aee36586c28d0309ec35180cb8ee61aea03dc07b0195190e2db847e822f000408b86430ec61a02559c4cd0bc11d2e3b9874a9563083c0ff80648dd3061c141456186da158437487650e712abe01e80a8955b18ac30b8926955715bc2d04aa984ba1f0a553c04301512a961c883990b412a8e08989129543142c1414a9f842e0f142d04a9d816a0a1254dc2d50c292a660958172952f15ac2ce4a9587560e9c2344a93826a156424f466b810e00c405042cd859a19ac02a4a918226208a547c21d140d2a3642e88690866216a53bc5430b41280e02b80f114060aac1874a6194c229da545c2510f8d2a2615582d506152a1e26c856b0b452a162b385310b412a0e22e80f112e2270c2b78614950309a41874a7f843a09442618113128929f6018836494f71a1c0a84a7984ba258253bc5a30b4a0e64284838094eb03540324a73872a0e441af4a7185b20b5c0324a6f84a209743f54a6d875a0eac41d87f911aa1854535c2b7140d29a651986570459299e08a810f1001299622d844b13c61682531c21d12c1297e52f84cd096a200a530c31b063a0d7a52fc7f5096e22ea52ec9c3089618524d0c21113410ba617382e900c9296e37d875494b311a41d5844b00ca00ac01480a694af00f4040495186ea254252ac3ad074e168a529c03102a52946271848e949f084c18646cd879a10b41f4432386461b343b1864300011b463a986d0949b09444184a4b808605ca331c7530cc5292629f85fc934b097c4d24a478e4e1a0a522c4ef0bc9290e14f88848ddf1bbc1b64a418a12168a51fc113097e055a50ac46d095a27fc50a847e8d5f1dcc357823c947b09ac2f24a3b843a08f251cc63b110928de2e085e0946b0ed41ab4a338b8616cc2db85f90e4211fa518c47308ea251a517c4ed0bc924f610e89f68d0f24f43434a2d82262462515c4b914530cec24e4a27841607f4032476f8aaa1682390c76f0e41) (ReplayFast.packedGroup 6 0x276c541c71d0bc1184623c88650c56218c316885d077e21643c788570c5e213c30b88690ba6216c037840d083e1064541885108d2159c2258a6513c614b44f48a6110be203c25284f108da1fb40888af514661c6c4cf864b0e4e1d5c30885d5061a20bc12581350bc208f41f1849c96931d543ab87270ed212642d785f894bb25f424f49e990ae2a144f4458f842e278c2c78a5c93db0c344f68614966f08741164b3384121672385c70b08792c9e16e8970964304c40968646963f2c0424e4b158e061bfc32d86e3047a16dc24e498d877e0d7c1b2801b008a01d403b898d08d2101c53049e98a862142112c225047911e64f4886708f2213c2e4861d10d111e65998b150fda11e442985cf105e27a4433806f1642129427684e709ba218c42f88610a3a04d42ac846d09362c9c3944b19822a203a58acb1f08f31f2423c87ed0b922c5236fc47d0dbe0d4a58ac26f10d227a443386191632179223cc7c9169209b4427824b13d2219c150847910be2c542708b4e962b09b44f48867109e0a84125847910be172c4308b37021e203c0818b15092214f44314b37849601bc2e7882f043a27a4433826d109e0a8411686a30c96281c15e8b3288f3173c41789e910ce01bc262811312ce1a8c35487270cb2255c42c8b4d16a2195c23c8b3716a704d44fe834b09392d465a6831f081a0f425a7c63310c52d36037848308da2cda5a4c7c91692173442d4b4b89c217925a4cb3313d2219c5a4861d109d2d261a388591692172442e89e910ce186c4344b4987ba052c07785c907aa106405483d70036012402b807908a611a2573cae70ac5190e321822c968f1a745a04b45897e044c0a84b438d5a08b25a0c4b106760d5a511c4a70ab2288a512c55914492cd659a848e967f0c7c2474b3d80620d5a59dc08707e52ce61f48b2b8b6a126258bc3d700360292589c32d07ad27a64f487c8961f1c9c24c4ac589c2123c1c785a50b36076c2bc4a8d82262b124f4cb1310c62a34427806f161e214c27681a10bca1fb42e5824b04ce1724430882f10d22cac10e82bd140e2c5c358885f0d4a14e44f48490961f2c3c59bc5cb10c12c3e5898863151a213c58d8b37148a173c3f6882f04a62c3a59bca8d109e2c6c125826f04ce1fb44178b0f90ba17242e68b0f10d12cd600f8332966717244344b3186761262595ca8d053e213a4b3c21d12cd2c4e546884f16362c4a594c41d0c012c9e4cf8b32927317fc29789390c012a362e68b21163621742e7882f0b92172c4348a8d10c22cac5938b290fd92c9e5908b1b10ba2cc442f84e1164d2cc609a85cd10b62c842528b1b10ba01bc2368b3110c613b4429833b07ea127439887290e5e1ab44cf86ed07d216e459a85110bfe0a244b34b3580de2cce089847e966301bc5788b2f901e0ac4596cb0d10b12cae58d85c910d2173c4178b2110ba2ca412787ec965313bc593c62510c52c96108830e9647044c2414b218bca09b43e44b1f90a606843e44b1d8f3a08f258dc72b10b12c662778862962f092c037826f0fda044c09a821d04721e741164b1584b212cc2e485cf0b9a21a4417885b0ab2087415e8b1186762c0a586c5ff0c0214dc49c4a77896604d42ac823d1602126a49cc857083a2c32037c06f10b11e3629c85fe8d131bb4397406f80de171c42f406f8b8a219c03784d1883a0f52037c3d70b8a219c588832b10a6170443285ad0b521e3442a872b10ba29dc24884d1094a1384274886110c61fb4589884f0b9e17fc41782b1049e04d4407810f03ea054434186890c961c9c503823d12ee24e40608559059a0384019806e962718f442e4a778b8221942e288670e560f5c245832b10a621742e585e510c2092c2e485cf0b9a21a4546882f10b60fd419d87c904da09bc4278a770fd92c4642b85330a8a2142587c85b151a0fd419d8a77857a29da586c42510a126ee27289ba961702d41434b09847a08e432680c10cea022a583c2590ded2c160ee80ff0329279e10a89e6960704d4503849f16031b8c35a4aff883e0eec2354afd85120c2a57dc41908861192574c51915d12be61e6894688730fb432486eb0872193a578c11103ea147c50a4225844a1912365c6cb0cc129de25c8a770b6e16d45038af107d129de09a8253093a1cc4397865b0dda281c2dc83e8877b083c1de8a7695ef258408786a90cb227f257ac52515852bce27385e495e31bb435b4aef8a021d2a576c2c1057e193a575c53b0a5a2142574c46f15852b9e0e881c702a1282e1118a0a95cb16d424e44718dd611c43244ae3820e1912570c223140d1a8635081fa95bf28043c4410988e2042256ec8e10026002400887468eb7231c3ad4adb8a7217f2452cad511492b66450853f10fd2b5e2a0854b00292b5629c8545002b2364009800900220052452c91311a614fc009800911492b3e2a08ace95a7209c29c882295a30b2c16486668213042423f4acf8a8e244a566c31706321d2a37bc7f90ded1dde3bb86e309311bde004801300221bda565c2b11595144e289846f08fd0ca619484d3091d1d6e004875a95970c3c18482d9144d228643988a0959317242e7884c9523043c5484ac78dc61aa2562c46d095a11fa36fc99f0dbd2b0e088847e958314242ba47339076004c00480110e651346268849093b30c7c241497992f20fa24e4c1db0ae9))) (q (q (ReplayFast.packedGroup 6 0xf5a521c419083e004a4b1c963143b290c5ae85c909e628742f24a439486172448c880b0b92172c4908ac9026a12b423687c10e9e1734481821d049e044c2e3872b045a24b435186a90e4e19644ab849d02a62d3c241833b0062249c18f88c3077e0d82521c5c905120a9c4f6892c92c7172437c8b7d170e258c5214b878b921be45c3888512c717242e683d707aa0cac20c87e704da03bc05480a30092023403c845312c52e1e2e4880b0df22e1c03a8ac904a617242e58921026a087411e86b10d4a2b2410e82530b9223941eb83d50e560cbc20c892d002217145c184e10c66249a03ac5c9010e1f9c05183d7014a01d41958048970f2b242e4880b04a6172c49081350b9a240c47287bf1156178c1eb83d50e560874195832f083224b446180110b8a0cec25c84fb170b2dfc5c1c961045a20b40818b818a6a12425bfc6a30c961c9c11c849f093a0aec23a86510c661d042b14b7d8b9228745bdc4e90bc92de6472801300221be25bbc46d095611fa5bac3f516e7176c47f4b7189620cec595c6fb0e4e2cac1f54b6f865613ac2474b6d855a0c225b5c5330bfd2da64d1813f04022da400c816e868300bc1a04b6980b2011c4d14b498b8e045428f8b4896cf20041278842929f12ac4a74a29895611b45144b65846612725b1c321128d2d862ce85a3072601f41e34b1f92aa1262283c55702fa141a120cb1f04812d7e19d87d896bb0f5c1ea83950669047e08f817496b72b941f54b59821619225abc12302e92d562798a3c96a30b3c1834b4f8b8614745a4c46d094e11fa59fc04302e92cde59b87ef049a1faa59bc259049e20c2597c90f121a18644844b2d8c7a2492593c2a7053e220a58dc5c50d4a1da411685b30bf12bae31b89b58c3e243a340c21f0bda1a044fb497191ba14cc2a2843692bf237429f852f086d203e14b827a8e3b043c3f5439d843a25120a6c5b70e3a1782037c47910ca0e7442e862110d225c423c8865073a21743108869101e01bc4da8861095217843ab814d10b1203e23c886504a22baa0a6c14d10ce11e4432839d10ba203c31088690d4a2bac10e847910ca09440a6886712be213c037822d022a2cba3f9c251043a0a8c3f9447188de11c258cc251166d2c3604980a2957309a41588207139d26d64da8ab8829b0a9c0a649b382a226cc2f049b588f2219442c86210c2e2174395886692e30fdc4b8480f85120a8c586880e8e3b1c7423f439d936a0a2415182a7073a203a55cc5d110d12aae03b80a8936b053458d886692bf257c42c40c981520324052495f88f221944af82f108f2219431789b510ce0acc4f6c4210c0127860a68866936b11e4432862f0c72219c4318541129125c62e9885a92bf18ec42e4939845a16dc24147f3822a25123c7c54105651846267848e8b1f24e442c439d965a219a0a6c47910ca215c3c7862d0c5618bc30b885d10c6213c434814d0a2218441ce824b13c2084c12e87ec873b11e4432862f0c5a217431588630c2e21a40a68611109e215c3c7895f0fda0e744f180e90896163a1cec7ed0c22144442b878f12e210ac2258443088e216c1ce87f3136a16721cec78f10ae144425289ed10a60efc27185a110be159c2b7852510a20194407804f073a21624f6c47910ca01bc1fc85e10eaa1bec39385d10baa2184417833b026a27a657283e892e3213c3c7885712e21fb42c7c6150ace27a42c7846693d311e443286150ad6218425b855500de0efc42985d310b6175419d83f9105e178409a8a5c92bf11e4432861710d218ac431878f10ae18b442e814d0a2218bc308884f0426257c4f0497192e215bc2d0845f0c29278618689ed12e2117c555495f84d21f22308c511109e215c3c782df05ba270c4f18971078a16842b3861312be163e2c788588b23281c09a85b70935163e42b841f083221420a6c47910ca185c434814d0ba221820a6c47910ca185c434862f109e18ac431862d10ba215c3c7814d0496163c308856f12e20c344f18591089611a2308c58f0c2a163c12588570f1e112c4f1830d01de1f222c7c47910ca0b6c128882e829b11e4432862d10ba18ac431862f109e185c4348859092e174c42d861110a60cec1fc8ab900de17843aa87570ebe1bec3b486e5029a2c9c4f0842b08860fa42d885f9081a163c1d78a2106a5163e2e9885b08f221941fc806f0bc21fb41098757133e163c2d0885f13d22c644ed49e188f2219430b88690c5e213c31588630c5a217442b878f0c2a0b744e1897113c12c9e42c8611029a1fb43af86e50eaa1c9c37d878f10ae11e4432862d10ba18ac431862f109e185c43484970ba6216c429833b07f22ae403785550ade12645a489710b6a11b420683e910be10ac2728467075e162459f8352829b1d54393847910ca185c43484970ba6216c429833b157205342aa849f026a2bae2ea882e829b1d7c372878f10ae11e4432862d10ba18ac431862f109e185c43484970ba6216c429833b07f22ae40a6885f0b1e0ebc1e2835313860c7c30a845b07a1163e42b878f164e2bac2cd858f0b412bae42b8aea964f110c20c8615164e119a0a6c14b0ebe1b943ab899f0eaa1c9c24b847910ca2ae4429862f109e18ac431806f08ee11b44ed84f715ea12740a6880f06ae08341d785a28c2311e4432862d10ba18ac431862f109e184455e87c8969b) (ReplayFast.packedGroup 6 0x11e29e88e111a6170c288821f052a2e8c4ea87f9008e2e9e13487d49747092c02387f9049e0974213c83b0b9e2372023c37700b60dbc0b6816f09e20cd4023830f01de109c1e988c6851f14f44698ba3051e23525d2c2790d7a1ac2147c511051e2e84277816f04de1f52147c857051e170c1bb837906de1fe4583821f13ab044c4ea8a8c9747154c26b8ba18c5e23725cfc21d049a08b25cec805156a248a5cdca6f049e21225ccc99f15192e5e2db823895472a8c4024b95922a248c28e8928972721e443f862511092e465c884bf099622e25c8c913098a22f25c7c51d090d2e362ff83990c0128d60198a3497170b0c11c4b89809202825c3c2d505052e162d183930b392e0e4ab89da96ff159c30a4b7b80aa1cfa5bcc30f0612085c4e1498d945e09b44c64b698a5a12425b1c52f0e6529d629785fe83b300a4187830903b201dc53a4b53820e1922590c53b0a5a2b7258bc5bf08da2a0c5614b15849e044c2e3846d043a04d411e86b10d6a267c32c86e315a72b4c2414af98cb61c9257bc56f0b392bd62a1853115b92b960c585310aca143a571c26f14892b5e285828695ab10742fe4ac58a762b12567c24f159d2a362e38a8c92cf093c4b3455387520eb4251454d8a9a0dd42a942f389720bca569c4b916a52b3e10e8af695930c4c5b145ad804a2c82217c3a3085d05362d6814c86470c4c1914a43862e2be2516c25f16d10e76128839c944b129c51249678b8e259a4c6c4ed131922a62e18af48cd3089c334489d911622a2308c5390c21222e29b8ad690cb14cc56a4851959e2b4a3a7c81b11151abe42b8850886f237421b469d805e1d3a1a2c02f06890d0e01783428d2b11e4432467983be079c28745e391ca00245bc457781fe051203ac5c900ea23d20fcc4b303f2054219bc1510d0e08b2179c9fd113a0d5a15dc087006202920c0c7310d16054203ac5c90302202c03a87e703f700142e685cf007209bc58b81cb819202620c0c5c9030224642e385cb124211b403a85cd12062b2409a84ad02260f5c18f832d0906230c38d833b030f1c9c4a7418180ea038e19883d680fb170c256846d026a0874127811309061c6c392864b0e4e1ab4345823d12d2126c116815102a602240e982f3052a01ac16640758b9201d403e892709de038c079c26f0bc9038e2e487e680fb17243f3857b00ea17242bb87c10e9e2394137807d16f62d7203ec26f09e6010c054833700fa0d9205ec5370bfd02ce1d984b106a501d605986b50dc61a7435886a50b9201d44968ac90b9624842e689031016093c09a821d0bc615dc48783d70d2a0c7c05e8961045a259c4168103123214dc248832b094a1384461892706760fd41d98352817b16a42e38919065628ac46140b38b9201d44968ac90b9624842e689031016093c09a821d0bc615dc48788e30f7e22ac4b4823d056e02240fd80e305760ae423c8187105a043c0f881cb01660f5434a840d0bf602f409384911232171c4b3868713fd02f607986450c920644333868d050e012c05581810cf202f2059c5c91592172c49085cd1206178c405824f00ea24b409a8969056e07ec15c8479050602cc0c8869587ae0f541ca841d16f102ce14185c90f8202cc1eb83d5072a2de428585fe830f1f041578283030e062c0598b79084a0f520fdc24f026a1f9c4b482b70f822394442826d0bca072c41682b1060e0c240728a26839712941278135043a043c0e5891909c2139c49388c303ea0cec0a886830d0a1c9c352849d0b5208b20e5c4a5049e04d423685c712ce2bc435189270e4e13b424e833b118501d62e48ac90b9624842e689031016093c09a821d0bc615dc48788e30f7e171420a8635110a1abc51686a30d52252c32586590d2a1db44b4823d0fce09b40448075021e072c16685ed0bf218c429285e5124e138448c41cb826a07b40e5815113fe068c25284b9123214444e588c280eb2b242e4880b049e172c4908135145a1a8c3258969056e087411e86af0aee243c31a88850b9a240c416807503f6282c43440758b921f9c13687c105560a0c0c3818b016601d45bc83d7064e2d72516c5c90aee243c2f1880b0c6a22142e28ac90b9624842e68903049e04d410e896712320f5c3f3832b04da230c19d83f509721a7c04380a3014a03ac024469f847a2c5435a83eb0dc62b920fdc885049e087447187bf0d461aa43258659047a022433287e70d3e09b431885e5124e07ec25284e1145a0542357c5c90aee243c4058635110a2b24127821d0b96248409a86af0d46192c11e87e704da021c03383d7014a01241ae85e48d5f019c2e48577121e178c4058635110a171456485cb12421734481824f026a08744b3891907ae1f9c18f832b04da230c024833b07ea12e4052806d010e1abc36e4a1d95c608b24b1c7210bf1178e14485c9054e0a8c496882d0c0217fc29b841d084a2de22bbc9630b9228745a788c30fce2b2410e85c911ca172c1eb83d50e56290c49684fb0b8a0a9c2f18b7f16f6202c1278b8312c213842458489105a0624287810103ca15da5bfc5c90b9624842e6890306762b245bf8b7b10152dfe351864b043a1efc4558135049e12e411e8b7f010e22145bec0ef0145178e2e284fb0b92172c49085cd12060cec564821d0f7e22ac12585e304de09b44058885026a12e45c24b4f8656)) (q (ReplayFast.packedGroup 6 0x2384317887304ba0e9c1d586170c5a065447288cf1756058442b86b10bda0a643b485f9081a118a031c047073621cc21380631035109e02388dd073621cc46c8377111618bc57a406391ba0de41b7819b0aa2018c1d4c63b119d0e6e02388dd002e14441bb83790752227421381570735109e469811111ba052c41d82570736174446a816115f2276a1d4c04711ba23843168349836e233a0b0c83b175629b4111885682af0eac1d6816080b7011c46e80b5002e23641a4805b11a6130c2888379074e0dbc1d685a303d6083440d855102220ea446a89db0e4a267c345875704ba17840ab806300621d143d143a98ba20e6e4728621119e018e1d383ab118e1084231405b808e237400b814b11b20ddc031805b074e0eb4439862f0b46238444582188693011c46e88d906ee21944708427074e0eac1d6861711ca168c30a82ff0c5a0d220dbc7d5035703bc54a4047802e052c46c83a906ee0de41d383ad008e234c452853d164213842e5881b11aa173c41d81350b92239430e88730b8a043c152824f043a168c11681eb0d5219640a884b90c3622c44c688ce808f005c28888d9008e06dc0d54349952a233a0dbc4d709da22c446a84a5175a2a320d5c81b022214441d383ad0b4607ac2e7883b0b9623540ccc5c7049e2852023c01711b20ddc4458af5008e172c46a40478a22011a0cbcb990e51056e089824f02a5011e153804680c3093c5474047951a1c9435689670345005e46c87f900c2082400b88dd09de295200bc8d900c214f4469837711162bd42e187f9008e14440ad819911aa065441d81970356094400b810313b61c9410e8b4283570e9c1d583ad0c5e185c316887311ca233c30a82fb08d1005e3fc8427041206dc02d839b002e2e9c0b6419791b201841bb888b054e2bd20adc8d900c214f4469837711162bd43fc851102b606561d583ad0c5e185c43988e502c30b6c30a415b84120eb41d385a309e222c426d88d5094a056c09585c306ee0de41d5836f1076094410e816112d20adc30a88e50c3a2e2c43986af05560c1a0b0c46d0d621ad4325899f0dc61d5423e894f06921782030c0610ff102d61bb83790b7a16fc45288e080c3065446e81970256206c28888d906f20e9c1b783ad00c221cc10981ab0b46234c2a884a509b613c42df88d5116211b405a8857022a087c14889db0e361c9439386ad093a08b419d82511196176c41d406191b2065446e837706f2018446988a50c5e2c82030c2f110360de41b784770aa2188c030415b82c2056c52a406180c601841d583ad11ca18542ea85d105d602d446a41959036144446c837706f20e9c1d684ef0aa62384452898510e6172c46a80b5032a215a2a9c37906de17cc2a881ab10e6172430e88e4832f206c46c819711c20de41b7855103562e8a213c62f10e50bb630a88e4851f187403a419791b2066446a851106ee0de445280b510ae065c0ca8872851b2e0c3544195851a11b42e38115032a11fc39286ad13ba2e7c21341a38b9e20ea0cbc19911aa14441d383ad130a084c25284ef11ba065c2fd83d5118d065e42b85bf08da087c08a829108fe1c94356822d0496094441d87d50baa273c4728621119d02d62888197074e0eac1d680b510e6261454d84ef11ca23743108552816b11b408a85c7032a11fc39286ad053a2e7c05a883a832b12a42558194832f144414482ad10e6171c08a80b510762e7c354895713b62ddc0cac8dd116206843ea40b58baa173c472862311b9011e28888d906ee018c1bc83a7075a05dc023888b113a22940cb8195160a003c14787f90332235405a898514aa21cc0f581a305da262c46e42ed86ee018c03080750b9e18141768a9c834705dc28883ab075a0a2414086150b8e045447281a30c461a4c46e894b0b9e2e7c41d40b587560eb427788dd016a0ab414088730c2a188c47240b589de237405a8873131718ec2a9c98b119d02d62df800f06ee018408a89db0e4a1ab405a82a313f22c6441d428f851e23542a984d70ba2237447286210c46233c43982ad13172ecc300428f8222052c031805b13162ebc439821903e20a3c5d888dd00ea180431488cf176710844634bb18c4616fc4728a150baa20ea5d7c4ad08da04441d4837700c20eac5d788dd13b61c6c3258727016a0a144fc82b71076095c09a8b17047e127404383e307e6232a5d7c3ad07562a6c47285cf107604d412785c7151a257438d860b0c9625a25d6c46d0e361c9c2e7883b026a2eb24c5c289055a21cc546898b1761066626d8552808f23641bc836f11c2011c0cc8551175e2e8a5d8c1f1021e068a5d7cbab11ca185c46e84e1157e1f525d4c2a516a3093c53141ab89ca084c52a419991b206ac52a88e111b2011c0cc8b51174721cc317861d00ea23725a8c511035614f40d78b5110762eac4728ba309de2ea25d1c4a511a611b43fc8135174613b44588a8d0e361c9c5d6c49d067617344654ba397462eae1d583ad15352d462ea88e50c3a21cc5a882631753185c46e428f8ff20a3c127883a851f092c1bb837906de2d4458388728333236446a828f06f20dbc2a881ab0332135c52a419983322372147c3790a7a133c58285528333235447086170ba22392023c8e100c60de442b8199032e001c07e80ff035606bc1478873008e23542a984d70ba22e8e46e861711c9) (ReplayFast.packedGroup 6 0x1ad43528659164620842a0829f12ce241460184e10b9a12440d889cb11ee167445b855509722c42591c13504a607c408789ff02a2241425c853913eb0c8c45b49e9818e2f6a4d4c0c711d103f614e8960818f18a45f78bd30b9618a43f78be9106221f409a8beb17a630544f482c3109e0adc10e8b3710ee0f5c18f80c710f6171c08984ad08da120c38d864b0e4e305c11e83e71351031e1ea841d084a22841eb87ef10fa04d4071832b0a6621bc5c983f509720cec270869f0e7e1244043812701fa003c14389f500ae031c5c449e990621fbc59b85cb10ee10cc43e81350c4a2a3c35886b50d6e267c37186ed090e21bc1eb8be7063e171c591448787ea12e419d89e8890312042d48486982f12b423687270e96183455d4c158b9a2f4a609c9ad10f9304627389ca80ff01fc2ce4c0f883a269a606c5c50b8224a2605c52f0eb52cee09a84b7093e19bc19c8b3a957704d455d4c09826a0582603c01f06c529b620e8a6c980b04d45144c038f1a2422344c689093930060118025047d2ffe52f891d097222fa2b0c5470e7d04c6098856097fb2d7400f83d697d3173c5f48a1a97f7189c4844bf997c221ea5fbc03916b92fd6021832b09d60d8a5f9c02901492fb62788bec8e8b171c2d985af0e892fc6523849e97df186c441428b8b8e0a2a5f6c3c306c92fa62e78be8919f10744674beb8c5221d25f4cbd317b52f9e43f887b17cb271c1914be388da12b44544be18656138c1af4a51865614e45284b2388da12b4591432389c6272a110c22107120c8a5efc69b0d7d2f7627484ef120a28944844bdb90f2188c4854bd98b7a16fc48b4bd38c5218844404a5591aa2954124457783ba15da5e8cbd30c762f4256cc02915b12f5e29c84e309212f56037885e97a72214310887897a3188c4874bcf872a2f3630885390666007c50b4bcb86aa01b401a4bc9884a2d0a5e3c62d10952f1631687e4978718dc3f04bc18562264a5a1c00900262d0a5dfc62f0c7624325dec31f00d92eee317863912492ee63168882976f00cc1ab4bb58c5e1f925d9c09701452ec6317892c950f0f0c5434baf8c6224a25d6c521009a069a198c331024a12525d5c0eb01ca01925d3c44f0c292e8e00d8b5c9667136c5994ba19052150c2988436971714ec296843680ff01fc1e34b838c7a22025bcc5490a6a10da5a1c0110e792c6605180a9012a00f403247018012004400987008e7f0abc2ff400180021cfa583c07f0b392c1631a892895f318f43f04ad9807e0192565c61d12512ac631487da953b1fe430a4a9b8c66248a54ac901052a216a538c533092929b621289ce94ab04fc0324a27934e124a4fcc42513cf10742f149e3801200440098716939f004400480130e99270e26684c31171269e198832f07022686008801306352636008801300121c3a4c5c4250a8a17f24adc21707862982472c601171a107421b48e1865a0f4a378c0130de10eae35683aa91bb21fc2978ad891b3133426488bc91ab00ac016824891a723044c98816828703ec0a148cf884a2282465c8cb0fea12ac40148cb898a12b445d48c794ce2a443f441d9891217f200bc01703b122c600b89a090e7005c5bc4857802e279a428c0171595002600b80088023005c008483b802e289a009c0170025206e00b8a7080f7005c03d42e9802e0ba23fcc01713851f5600b8ab08f47005c4f1476b802e269a3a9c0170ea5019600b80648e8b256c11646d785462042357c82d054a24b22a9c2910d29109e20e8425086d0eb603c807f02e50eae144822c875312fc23f43a790a220ac29e892486f3247c4158ae512490dde47c8547103d06ae48e84ef1235055e4cf8b48808f0ab42ff4017802e06ac46e8075008e055c43941ab802e06ac31c887281670cec059436f8dae0cf20d5c7d50356233c31b80168693094449e42ff86760fa2176cb53051f1dac11641b7854625820d1c2230471011e02388dd0c72005a0c3c0ff0285011e02388cf00ea189400b4047808e06dc43941578c4a0d2206ec0bb0bf1011e00b862700e9005e06e88730692236402383ad074e005c2cd84ed1162135c46a84ef0ff20bfc469815711c217342ff88cb0676068c09a81c3030e1a8a0abc8d9008e0eb41d3801701ba21cc2cd84ef0ff20bfc46985a1041a206c08884d711aa07ac2928157033220ea0abc0dd10e6055c30d88e481bb011c00b88d9074e0eb406e84ef0b35037602381a311b2011c14788e1075a0e9c00b859b09ae235427688b10b4207ac3fc836f05fe234c1d582ed026a0ddc46785cd11960cec4a7873108d21b2406e85ff05120bd21bbc0470b9218a4472428f851e011a1b7c04711b20ddc1bc836f075213bc58343a9802e23641d383ad0b350bfe00b88d9074e0eb402384e10b3506560b280a8808f0bfc4708047002e0652023c8dd0752011a1cdc0370cc6193a17fcba1008d0bb61d583ad056e0af417640b584261682023c87311ba005c46c83a7075a02d446785a105fe23845d9804685ff0eac1d6861711ca185417f8a94832b252446340b591ba21cc05a88e1032a188447241c38512259a0cac3a7002e0eb446c85a10756185417c85fe82c3088c5c540b58c5a2372031c10f02a1016e0e18152808f0e9c1d58603060a119a00bc8d906ee144400b814b008e237405a805b00c614f443284cf1036)))) (q (q (q (ReplayFast.packedGroup 6 0x172c43e887f10de0274270887b0b9a21dc2e787ef022612e44188b37026a30143e581b10e61031621a80ad07da1bf40624333897228a45238152857721fc276809c83b7171c4a141b1843a196c345823d0576054a092c4c30bc1027643f879110e221ac2f2824b0f96099c13788310fde31342e488850dae0f9c43d85cd0b961a7443b887d158a06c444185c5024a076c0a7886f077e0d942d2809d0a5a11a423584071141076e081810f12da20420a7c33b097204d410e822d0d461aa432587270cb2281c24e89fd05960b2423a8896824b1f2c0d888830b8a1794133883104de1fbc1f3887b0b9621f409a8c4d0dae0874125887f03d604941df859710de124425c8103066d04960f581b111060f9c43d85cb10fa313443f869d0bca1f2c13787ef04ce20c41258793029e20444b687d5023a0494073872d08d202340698084829f04d410e810f13ee2dfc35484b90cb221bc53e814e8363172443f83e710f6172c5628c4d0d3a17943e5826f0e5628ac56d89c70f1a0ccc4508491077e29841b289eb036201dc0ed43e78f961b5c2e488850bca099c418821d04de1fbc12585c712ce1a8c32587270b9a172c43b887d026a281c23689af157608f41f3860d0e951b5e36b8b26989b1f2c625c5c9018d2c7e23684ad163e2a32624c0c70f95072e00d81ca988f0f0c2d14c45979218025bfc10f043a093c09a8a7b13ed086e02b844b16fe086a5e4c41d1791155e08787c289d7155c2754c43843e0454148822c98830a040ef81928c4f1a743134c3f87c608f22bec57d13fd25565a4895514490dfe1b9837f0aa130f61fc85e09623139458841cb839602925f9c02b17e52b8615c8ae09827304c43d4c3b8e42120261cc33b096a127261bc3f90b7e25f45144b7b874a2dec2b14317862a0c5c1f54b398a761692445c2af0e7e180420e888a8e071c0c3988b38986b181403a48e5817a2392619c08708560fb230ec9a70c3930c608d816e985b29d44724c2b8732153a612c5c7022a2e7a60dc525022a2dda44ec88b113a14bc413497d92fa1782506c3c3141920be10e821f105d30664e7852f12112fee43288a50a5e244a5f8c4e313dd2fa61df844708d12a6e3178a9a9603281c58089ae96f310dc2988828936f26dc2a2848e829b05344a24b3590ba0ae44204b0f8572212a0f0c50d03c215d2082c105025e19a2565cb791051260e205898288e311c42414227844e05ec4eb4ab1966a1242515c41b15b50de61bc8adc8f1f13c42d146f58016000c39e46ef8c4603ca346cb0f0ea9189e273804586560d8c1af8079008a00644d8428b82260a2a294c68d02fd146e294851b0ddd0ede33286f5076d187629d848e89d711cc24c42bd89d626c2079c61d057a03cc30282f10fc6031c6128627124518760798aca803f007c18d42bd91e203ce558878f01e61e3c60d8ab1057a0bc430280c71456172c30e891f17cf108456d4a2b8b96189c48d42bd9562306c30282f1018e1cac60d878f05e218745f388090b9e212c15e821d026a018431386b10d6a249435286e317e22fec593822d0b520f5c1958a2b11811e3e5588c1b0f1e181417880c70c3a245c3138c19129214bc26888a48f1f2ac460d860505e2031c3c7872b15c62fa23c7cab1183618743c7860505e2031c2e58c1d8e56247a3c7c61d1562306c30282f1018e11b42e786271856201440487eb053e108460e89490f1e180260ec4210b8e30744638949173e1444354895714421212615c2f10c0a031c616829f185e30aa5b1c53f16c530be4b3879d00c130b615e8c2b8e56212a614c0390151306e17886051562031c615861d11e6306c079c4e901e5306e1788c1b185130ae2e7883d11d60a7c61587fb15c630a2615c2bd12ce1a8c32580610b9623b2614c62711dd309e31287e0956318743f28ab10e561f5a612c4d112be25225fbc04317ed308e25a84a911713086013802509393006021899095b3148c23e451595b20d82283c5150a0d250660089409677095c59d4b17895a2c5a238c31908e127562e389d48a0f17c4283468185321a0207ec25901f907e612981f8957712b455d41998226066258ac4b916292e3e2e18b8e97db01045f64b7587f62dd25ffc14b17fd29b62108a6c9737052c5cd43a788ee0e9a57ac54115e92c8629c8b20830f07740c34c1f8a821cfa60dc4e10a7212443c6869d06660efc60d4c1d855e1cfc60a85370c02106c37b4c1b86ca166c2d2803f0362076e0ed82189833189c4894c178a8a1d3a378c01100121bc260ac4230a96180a199c4e10a721244247801f0666300e2118a4897f7040c087896d10552fc62e68900958b0dd45624bef86260c6423e4beb8e1a10ea010c027004200945f8815497d31874313892497cf09644044bdb8092027a4c8c4f113212f4e25a84b9100d2f3e18a831909312e4e12c825b100d2c8e23684ad15852c4629e85a4837f07840df4a1b8a7213942cf41cf839e126a36bc28910fe266436b462995b62f3c308438b8b8223c21c3c38707161202063c0c700ea18a20fcc13503f118a650d80c78c5221e40638b1104de29145fd4b118c522f6a547ca75121118a631480c717a609bc5228b9293d3189442349a982421242063c0c710f226a430e890c93532fa40638841043a26a443c87ff04a60af44f486271212172c4838a8f0d62) (ReplayFast.packedGroup 6 0x9a40b64803842613942d247df821e12dc1ce478b86160c2410382728eff00a401589970efd0e064d9806b02a5090e212838084371e2c10d824306bb00345f986f484371e2c46a85cf0f7217543e0800d0006002c3bf82610c461cb201dcad310fa086c412803b1806247a01dc35d123a086c4128ad310fa00ec48387b10c2e18ac490891b0fbe23b420c841f131a159c2988a65153e2a723efc8ed06ba2474315891b0c2e248410d88250076241c3ef8ad310fa03bc3d88afb15fe316c40a898d00ca159c29883db830a143a1aecad310fa086c412803b120e1f7c13680ef06ba15ec106830d056e1b5a1aecad310fa086c41287b10076241c3ef8c570562247c48d861918a5086e476803b120e30741ae891d0076241c0cd86170c56248448d85d3068a23ec422821b189e2bdc401435d8fbe00ec4838ad310fa03bc1368abf07b617342e780a907ae0d740e54845922200ec483872b0fbe00ec483811515a621f4077891f15b2149430b862b1242246c5f485d5108a0d241ce865707f2103455e88ba95ef0fe445d421b87b624743ef803b120e2b4c43e80ef0f62185c315892112362bec57f898d0a5a159c54f859d0ff2084c3d182050435200e1ed891d094a2bdc48f8ad90c2e18ac490891b09ca200c08785d5073a2112244c48907a10f6e3ef803b120e2b4c43e80ef04da2afc2e48b4b15e6248448d861901c6247c21083db08d60e3c0ec833498b7112c2324c5784da03bc184830f1076314606a80a2980309a41568979061208443b54be98fbe00ec48384c1180222ec5f48344982b14942e2865714662582569cc15123e18bc5694c1591da2bde01d872b120d07fe0ff8af6980700ec48382b1017a30546018600817b0ac405e403b98a2247401d891b0c4a314a628c03b0c6e246a5ffc04304d205d2465c30f0612082c3b54861855a1802387c21f052a08b201dc70f0076200c08988cb10c2087c1498bff18a2130c4a283f70c4223ec2e9892098a32474465886118a221f42bd87df0dae17242e78921058621125ffc03b1006093c12e88450b9e24725cbc26d145d232e628887d172e0a2415682ab123e2094465861b1241232e3878525082a00ec401811317fe232c32b89670baa21125ffcbff145e18b448e4bff98a221f4316891d04da1f7a5cbcc5b17fe315c5cb892097ff314443e87b10f460b4c1028bff0611316e628887d0f622e5c4908c5712f21f7a62bc7df18a221f4136862112392e5e47685c9123a18b448f8601171a2e5c2ff4c3184d225e20d5c41d113900ee628887d0af600ec48e81ab14792ffe5d587de80771f7c310892118a221f410987b104d200ec183830f01d61fe201dc62d123e2ffc42282510e1e171c628887d055a0ac4430882518861a943ab803b094a13c450288ba8077314443e821304d21884490870f08ee11543d88753061a2eac2b785d316c20d14021899d007623b25ffc7df18a221f42bd85d51242188448e81ab157d1c3e628887d1222315c5ff824b0e1e2d2c48e470f84961ec4128825d108a200c3ef821309ca24ec09d870f16af00e45ab413b827630c249dc213011e26945d5830d1276206a62bcc5110fa0a9c48f8539008e0a4c4304c55843e09fa5ffc91111da2ffc5a788ba97ff314443e8bff1006139451e891d0c422ffc40184e5123a18b448f853918a221f4109859d0b4a248456d85670722263456a88ec97ff0d1c628887d18aa24745ff85c107f617843b086ad18ae25844128c590c5a247a62cc2b10f19315e628887d043e18b4430891f0a72011a62acc5110fa138455f87de98a730d44904c518c762b4a600c4c30982200c60088ba989f0efc5f04c4d880e10a2601c41b13192e5e20e852f13192cde187830905b222c256cc2a7123d2b4e48e8ac581e601d2551c52d0a760022323c4d90aca167221ac4cd026a0cec2438c39093e10d423a8b9703a6191a25ec4c1097a29f604e88809457087c2f7874a8c8f28d432348978b86225c5f1424785f6091c0514979861e0c1c075876a87cf0f9c30785b512f121b62f7827b13ae02b443646d78c1a1b5c4a18a2b11d6138455f4a2b8ff609b451788b30b9e20f4127821d157e135c47689d90b9a239a501c61b11e5276619d8b00934303ac187496387220f1a4a1c26d0b9a173c2f284e109da072a44bc52512c5072e5ae83d7000a072a36bc8ef0b96201448d86d700c21dde2e788468daf1b5c48d826d0d62267c2f284a509ce244c55183d708da171c4ec46d78b92249c402826d117a1b5c2f285cd0b9e23f42e58847123613d409a80610dfa24244a4848907b51bf621986b50d6e1b8c37684868daf172413689250b9a173c2f288fd0b9613d448d80e3108e22f449388050f66235c44f85c5054e093c0a7810f104e186c48480ef14061a7e02480a88c1b07ec306469d879a290c5648ad88c1b09b452288ee87cf1ddc30741fb834228f40fd84e916b90f2e15885fe811708f411c80c101150cb6417822c864f0cb419389a0866f10844a48c030a5e134415dc3810026002400883ca84cf17243958c4883630cec34f409d90fe06c443d84e1013906c60d885c70576099c3e542bb8dae0aec3f781b1049621fc418809d094a138426b84ed10f621f4437811312ce11b435186a90e4e19644ab8ad2857706c42ee898f0f9506c643f8a450576)) (q (ReplayFast.packedGroup 6 0x2636109852f0aca16724c5c22706e1260e60c85fc920f1f5405340b180fe21e448680b111d11eae158899881630ac405885fe8e7f087c149822c816314dc536860080ff23a40ab890d00fe242c4e280b10a5e2352058c90b0ffe02c44cb42eb8ba2243a058c623121e175448780b10e7e217414f84b704b617044208907166a1ac43258c2f0d4a1d5448289dd0bc2040c5eb81918ba624da058c4b704b61704410829d03e2043c058890f0baa21045a8813514f502c61788605130501fe0ab890b11d224344c8899705d60bc403f82b30c0229d4536407f8fb6235417880c70c0a01fc48284a905d6208408a829d0a5e02c42e989370baa0e7442040b18ace13c4021859d0f6a02c42878b1303221eaa03fc90f0a72139456d898b14da27bc2b38b6f00fd0bae2bd888b04121504178898d0bfa2b545368425150a159c2ce84f1078e016402b85d3089e17541758614932f17444c6499182ae2714485498d85e2260e06387da92f3129425485d89277247418382d70fa924c61568824925f1e9c186492184c22ada48fc511008d24761308309061e085c3d3406383ea018a48dc09304912446049806482af055c474490790822cd403041f98d0e07e247dc24f15e123b6119849e82af24340ab807483b32afc0ec83d082af055c46aca6d07a911e62e7824f1081055e0ab85dd01e621e405e8821054615e42e7884111aa241423c8b550ffd23562998c1088f3093c2ee80f310f2171c6178af105862a3c156869482af17740798879017a208415187a9112a233445b85cf0af2173442088f706761f6c55f826d094a055c3ff824f021e04d40a785a90b8e127448287310a66196c023816108f1055e2ee80f310f221f45228bdd02ae241243ec4e91479055e48481570e510f9e13787e0858b17bc162855f07cd215e37d872716b50e6e09a824f043a08f403080c113fe056c0e2806b07351fe641d87f901ca1eba108c21114ad15360cd854c8107218c43f808310fa215a465c2a303b521f64938aa1056e232c43e8aa0919721cc31088bb93da2422458c617124521f615b886d10e7248c36b87e090db2ab449248578c022146212841d0029102e55689228107218c041840a8007000c59b48458006300241dc003119520960018c309037000c49d432780060c9a00fc003003d1fe600189788fab000c5d547c180062c623dec00311611ee600188728f6b000c42b47b1800621423d7c00310750c6e001831a8f57000c4d5437d80060df23b9c0030ee51e9e001881a80f7000c03d42e980060ba23d1c0030ff11dae00187d48ecb000c4ef475180061e8a396c00313e5191e001876a8aeb000c2ba406580060192205c87f170e21fc16a840b0c2a07842e8440b90fe0b5447786471542102c3b280148c8f0b54142408390fe218c156892505aa175442382ab104e0a242e885d30b9223f449187e10c5a242407788ef010622f41fc87df100a09a4362830d04021d941e48a58810721fc43182d5055a24942e489230fc218b448480ef0556153457d89331856020c56b437b87f22842041c87f10c60b542ea85090c2a034c4c1808306f621fc2e9844f16fa1f821bdc87f10c60ab449285c5108e087415588270512092c18185d10b92248c3f08269100a043c4b084b7026a1aa432c8a5301410dc614b886c812f025c13080a2805b04f4251402b922623bc18f832513f629c41c180148053000c39e82f106e20dec1be8605018e1d4422a800d94da0aea005c56f05ba1852001c64700ea003400580030e7a00340058003005a03cc3968647005200ac13680a48f3707d45bf479389ea15e2323c02d0f71125e24b89c883c3125c0f0403b8c8e00ea3c3c49718251e0e24b8ac08c5318a401d477f979a00ea3a9ca8700751bd6599803a8aef125c2bb46f395ca00ea32eca1700751846308803a86530ca401d45d9952e00ea2ebc49714bd05060a0803a8943128401d413d827a00ea2b6c56d007515c62b8803a8acb159401d44f5892e13d22e8c5d10075172e2eb803a8af3172c01d4575892e1d4a26dc4db0075135626a803a89bf137c01d44f7892e13da2b5c5d90075137626e803a89a7134c01d44d989b200ea27cc4970cb9051624b814489af125c2ba4149892e0522251c4a30075133e24b893086bb15ac01d4345892e0d121a1c4970af1051e24b8146851b125c1a14243899e00ea10dc4d70075017624b84f8805b00b43de862d0f5618bc3bf8792805f087412881db022a0a32016c0030016003410d802d043a094402e87b50c3e1be42e8803b005e14dc29987870f5e0a8c094c1db12b22d22017c02f0bf90176017802d0a5e17f2017c0030016003401787ab08421d42017c02d00ba0034001800b0c7618dc31087930f6a1be42978567017a011c0c9850e805b00340058003005a1d4420e8242805b00b43e086230c4200bc3c9402d805a1ed431c87930c6e00be3bf87aa805b00b410d822f0bba00bc138835c805f000c005800d005a1cb431d87ab043608bc2ee892f15b61ebc01786f30a8225243a8402f853e18ec3d585bf043630943528757005e1e6c26085e107f2174c3d3402f805e00a44c8402d95b6000c006888902521ec43c1802d0de91ec610d825115b61ebc444878705461ec428885fc8f63086c10e89d50ba21ec240ac10f128900b601680290426) (ReplayFast.packedGroup 6 0x25bc3ea800b0ade113c2d08373078d01ce0b886a7120a136c236879510f2067c103877b12f21f6c13485d50d8a00f442082b702da04ac27c896903761ad403986e30d8616820b8c77b0f2a21e44c1819f040e07fc2ce85a50ace05c43d1806512de1f6a353c19f024214f4272849082e301cc03c81bb0d4e05c23bdc9b1121e01fc3ca88790c2e242c277877a8f3f1e7c48749b180fe17cc59749838f2a21e40cf82ab040e20943ed48958196192c111823904f204ac0bb81e8800300042b14835825630dc47b41a390ba210459a81a2904307940a447b989e22cfa3cac07f0fb60bc406385c90c5e242a3a9c4e313611c1625284a9098212ec45b89090086084c0b9875302821e8c4b78064848f1ee418380eb0f45067e03f82471216067c432460d8c5624220cfc19f0baa2102175c5c51835091e0cf85cf1081067e410824705d61c1441a819f0fb6183448587ff11d21394128807f054a171444a87a90f2a23dc1a28bf5116e0dec25a833b0ebe0e743728103021619143308bcb063e124a4b1c1d30ac51e564c1807e833f23a412382eb0ffe1c14410819f0c1a242c4d98795126e0f541eb82b712c6174c063496389ca084c134896f0d8a0c344b1806516c216940f2848d02dd26ce5a78704906b2084123860d121a242a3cfc61700fd1c1641082470c1a1c1448542eb9042091c306890b05d61c163cf890485d720840cf82470c1a242c41a807f0e0a0baa4d5cb4f11d11c1603f82a50b8a2d4435486590d46192c0878251043a23343d484b7026a1f7c5bf8153047a07cc0f680310182199438288e913160d1c19583fd06c60f741a2483580fe0a942e28b510d4a1d5c12884a50bc21e7c48284e313151e7e03f8617121e26442e8460d80fe0a942e2860d0ffe2d4435489570f3e1dec270821b17c624123cfcc4b0fb51dee55f87da8c1b2b8c3ed424780fe24243bd8246833f067c128890b0c1a1dee03f89090c321dea306c2511216093c3ff87db049a21e41cbc57b0c19067e03f88210be6067c1cb88350f3e040c315890913562efc43c49ab80fe25a44868991120a04ac10984e502de265e13487da8f3f01fc4108397033e25a441a890d1322241409585c506921a943ab862f10f218ac484821309ca1e7c2f084b5116e24ec3ed4991854a1494017479f80fe18ac48484e500fe18ac4848213131624ec4c1879e931701fc49b89838ba6219249dc26914952436175807e90cb185c4874835872e067c10e807f0ffe281c175c61705d50e5e4858ac510f201fc48588350c320e5a41ac90b0ef71724487463f84da1f6a0cfc19f10f218fc562890a8c7f01fc0cf88790be62efa0cfc19f10ba087403f85c510420a9435886a512c21ffc4fb810303b6241417d890909ca1f6c109826917fe05bc0ba803d0c8e0c345b081e50fa90e5e36b87da85f701fc30c8075048f18ac485419f80fe2084152821d0b8a1ac435289f70ed21af42f6827904f6067c06e41b79276055e0728750816b136c251407f921a23a4268807e81632884240407f8fb602c4410807f10f2243447481571216170405a87ff04ba043c0db82fb1212091c35486a512ae1d5c31f83968e470a444c5463f9212176c49b863f120a0f5c18f89ad0ad518fe4328322872f1ffc2f08ab3096e20d445b832b0c210bee48585d515d5091e504885d055a0b3c0238601154229b20dbc0b1104224340ab88e900fe02d43ff890b04ba1704420821d036e24340ab88e900fe02c405a87ff048e0e5c48482fb0a7e306217dc90902ae242c12e86a30c96243403f8879048e0bec42e80b110420a44065821d0f52225446682eb02c20b0c2f7812d13ae09ec0bb817d0afe273c1c180af128d15fe2b2850e872f260c48542fb855a011c5c689b31831091e10e80b11042043c0ab890b04ba01fc43c890d0b821ea446684b7026a091c031815103e607b40db86a30c961c9c503823d0182194c3bd863f02c2182c42e8abb17f6011a123c25d0b821a1435281b6816b208443c890b0b820f5c18f8247139e269c1938397071e241408a80b51082094417d89090426169402384db10ba26b44ac873e816b22dc260831f0ad611b44d685db0e361c8c47b89370e4e1b9419d849906a615542bf80b51211091e4858247138a21e24c1c5d113690c16151822c85f7087412881150976147c24087250d5a232a123c3d71042242c12388410546265a123c879130626ac13485ff048e2fdc17d80a9014a1f54182808f027e063400f816c848f176c1a2826917ea175412386c512c62644575890885f709a45fb80a90faa0bec182813f13da07a448785690c3e24224d5c2690a66142428585fb17ee000c06487d50f7a0b5c09f81e893070dd44c185d51369265e410890b135617f44858821135621e44ef8997056e27724efc90b104226ac117887904d2277c36289631322242457589ed0faa174c054830d039605944f7c169092127b602f85730ba62e9a4c8c6c5042625bc4c885a093bf08bc13480470bfe0be417d80a9014600f45fb80d512c61e8c1778aeb03ce286c48449dd843a0944134804316de24140ed802f0d46147c325890912d2084c2788a98939303ac55749c5931a24244d9c5d115d5263626d898c93571444299802f1209265e1518a6d16de2414017851f1212084c278859d12b625bc4c8c56900c9))) (q (q (ReplayFast.packedGroup 6 0x2064387807f0d290eae00f88db0fa60ccc47180f310e209b406386191696235a199c01f0b92236a0c8c7d3018e007c46d833303210e8e43880f3073f1724471433792ce2b1c55d4333803e236c1d283a109da139c46b88d10a3a2c7a0c8c075157e03cc43840c7818e231209dc46d09560642063c01f11b601d446f872b00da181431280c711ae007c46d85cf1072068c3fb81350276234429c80470b9a215419188c902c21bf445741a389de28f209dc21d003e0e941d08b1f1602144416180470d29007e09d846d11a20ccc09d801f11c6068c2da85c1074622bc174839e85f7198401a42e9833e296c1bd420f8d0e018a0d1c01f11c60944174401f85f604ec23688d1003e113429c83370fee068c438804710aa083c2e087610d5a282462c8818866f04ec23688d10b6e17041db89bb0ec2040c1d5878c803f113412d887104a220e43e9825d0fee092c09d846d11a2007c17dc61f11ad007e4dd84e5103614e408d801f091d04ee09d88710c5e18ec46f806d0e56231209dc2fb11ae04ec46884a903221ae43ba83a3074a0cdc125825d04a21fdc3e9883904261754471844d0c4224c4036885501de17bc18682b70c1d0cde17d88d7066e113422887ab1031114609d88d1095206442e08729133e1cc43568115188611444ed43378276234425481910b820bec46b8729133e1cc435688e3066e237c316806d08f22064292894c88f3083417482a712ce1fdc3e9826901de27243d1830c866f04ec46884a903221c9c3aa82fb11ae17042f088e3118a0cdc03683f7073f174c46442fb8276234425481910e52267c398868b074a0e845a488190fa618ac30f86390c6e237c471887100da2ae42ea87f714de20e40898b1f0b0627fa09dc13b11ae0bec31c887085f704ec46b84af03221c9c3a187310d5a17041d2839f05f61fdc12e862b11be2f0440c81f514121614228c91f10a90bee3e9813b11ae12bc0c887270eaa170413482fb1072094431b861f00da238c07780a90086174c457837b11910bee2ea861f11c504ee17d87f709ca1144125825104b61f4c41c8871042604ec5ab881b0d8d114617d87f7076e1d543938191096a0ccc457444d8c2e237a21ec21312750ede27287d3076e01b431d862d0c4221c446f88e3042609a42ba8539061a16742b787d4876f170419988af06f6231446485d311c6185c5f388de86672d3c46242fb896e064439887270d5a1d5410785390a7a237c40c8617021e0d2447182e98baa20e2107c4b704ba17042f088c5041e23241fc8323115d083e0d1887104ba12dc1d283a10bb620e410e8b03041e174c471420f8c2e0b0c46f804710a9068e31c88d70c5e18ec46f806d0a722524462419f87f20bfa0c8c3a1074a1262099c0f30fcd031e5e88c4901e6031c3f3411d971a180429b89e680e7096c3e5406d80da243403940a586b60f5a03fc2ab0ff101ce0368579121501b6052819f05f6242429e88e913ea0d1c3ed88e900da23dc05282fb1212067c07180730e9a04742e9896d0c7d01ce04885d3010a11443b9406d814a064403987ff00fe0f7419985bd096e26ac45b893706f61d54393806d020604cc61c85b7054e2512099c0730ffe01fc09a88410baa2192036c191066601fc2de80a507ba01cc3ff84b7135622dc1bd875f0dca0cec49b81a3041e0c7c1a9806d0265083e052819f05f6242429e8494826701cc3ff8135108204cc3ed80a507ba0ccc25b89ab116e24dc0cf82fb121214f40c8807f119a1ea41d782e90aaa083c2d042e98b7a0dec3aa87270df60cec24c8b2b0b6a0bfc06183b70ca60da438886170879083e17d8909033e08342ea80c683471f6c0c8833300fe16f405283dd00e61ffc25b89ab116e0dec3af86e50eaa1c9c37d864b067624dc0cf82fb121214f461c849f0b6a155424a82ff063e10ac1a983af0b420834107876b10f2031c30a82e505d2068a199c2fb1212029448584e108f201d2052c19100e61ffc03f89050b86176445b860d1216044c2268841026a087458a80870d4e301419987db0e6200c435680a5045a09b415088788d4f173447b444d889a183603987ff032224142ec88b7022618343aa87270ec21a2c256846d00fe170c3ab899f09061c1442085dd0d4d1c164fe834b135d1b0e0438b148c1b01cc3ff84ad00fe170c0c8898b0bc1176630685d90d4f175431fc79f12151836482884100e61ffc1a3846d095a01fc2e188cd0f52044c31f831f09061c6c30687248c7f0f5c474460d8c961a2c1cd45d985f624242ee807509da11e607985e50c7e21e20c8c19100e611e43ff419180e61ffc12e890a80e701cc0c8844d8b9e242a123c03d125d064603f88650baa01ca0b8c7d5027e283c4d2407380e621040b88251121505c642085c900e6093443c807f0fb617cc1cb8b2e80e701cc48585c90ef501ce03f860d00fe16f43bd898310ba067c3ca8879040e1a9c48280730206046438786a50eae1f6c13482470e0a06cc2f081910baa081c278893b0bb207fc0a440738f2a21e44cb817100e61dec3ca8879033e1f6c103824701d600f40da81750b2602020b8c77b033e01cc2988543139e1a9c482879510f2081c3d185d109521f6c13482470f7225bc0d788b700ca002c2b7844d106a07a2039c79510f2265c0cf879510f21dec03985d3040e1f6c3d1830d0f72) (ReplayFast.packedGroup 6 0x172447a85cf107a0b0c42c807f103a2e5c4598a450ff612e415b81eb0ea22dfc0728b6d11e507264ac82ea81b70a9c47940ab83fe1e8c0e48065084218541ae820d01b60c2c15889bf11e60c3412583bf1166174c61a88e711e202ac1bd41ff8392019421080db00d90726106856f00160eec06e85a107560f6c3ad40dd8a8614c43ad40db841a03a4032856f00160eec2238a850b42150c3ad40ab8ebe1b943b086ad0eaa1e8c106819b0b7a1e844468a89061a0c2c42c84ef051217b43fd821f045a0bb43eb8113020e2484475883d0a7a037441a80ab00ca002c0ff83b709c6239c45983f9039102ae3258a0b043e1c9c06584210c2a15541ae8135047a126c043847301b6223c0558c54839314f42b781ff0b42138c12183af11660cec5db40dd8eae1da43aa80cb0c96066c14d85ed044616f43d0823b047209ec13c80bf02ee072407b86c900ce0154347817f09fe0372364c12b041a1e8c27787fb026a0d7430a81e908420192277c2690fad0bd61e2806c80d308242ce84ef11e2139447585bf09e222cc37a85a1075e12944468615056e174c47383f90676175441e825506f61d543b0875f0c961b243728357043a18bc3b188f3011217fc3ff828900d601a417a46d98b7e0fe419d837b08c21d7c09586e5167a05b2357c4f108f114363da85a283f307e45cf4465855620ec18380f10c8d0ff620d875a831b03bc04b40718c5a1f9c2de884d04ae119445b862f110a03bc0388919031a230c47a8b15010e02845d183d6831b095c2de818d07e311b409a821d02260a9c4ea822d0bea1a8c325874b07be08f20c6c34704ae16f41fe87090db2087408982a7067a08b456389ae80e318b43f384650c5e2214077862b124e01c41df84e3089601b42038a610ea2108c1a28be111e901c631687e7109a095c232862f110a16f4315892711860dec47a890301c61abc0388593075616341e283d50832110c2f187730122025437c8065031a143a038c3d7110a03bc036842308960e9420c85e3124e1d4429685a10ad20194286884d09160fc4050803100e206ec41682a7159d0fc644280ef07e201b2357c0ef0d5e112c03683a50832108c2f187510a5a1692357c0ef078a236c22883d10882108c4d3875100ca14b435748db878a0eac20c84430bc61dcc29680950ea20194357c5690b39119642682570b7a119446186af1565235e228887988860f52357c8c307f2172c4814465909a095c31589270c5a1f9c2f983bf09b218bc44280ef089601b4206840714c2083441688791232130c357846490f30efc22584d910f223d2233c0f101d2119a468cb69144d233620c893291930aa423248c58c2e23d245bc4b70bc122be29789f890f30e944e584190a5a178a199c32b066627ec00848718da21baa432c3a508321cca42ec26d0fad1c8e3778874827704ec391439b82760e6a21ac13b0869037e09d80de818b04ec062437182760dc228dc13b0a35215609d894688e304ec238484182762b222d6c13b0b5920e609d8a42887304ec21c42cd82760b3241ac13b15d9209609d8ad0903704ec4c0436d82760db2367c13b0d9d194e09d86528ccf04ec333405582760152332c13b0cc91bae09d86ea8c9f04ec3274819827628c23ffc13b12811fe61d5844a8f531ea411647f7898e1fd23edc257127e1f4e12b8c088f57094441e47a9843e21623cfc62101dd1e560f285a08ef705843e4402991420044009800900511d3630f88ee8e5718841d0471194de25120dbc1b7123908d62db823509391c3e07480648d8f010c07780a7061a02543de46a7878203c4036469d85be18fe21086148c3b0efc1af460d8b46057425145d981de028a2bac3c50f45134e26989ca88f30efc2d2446b87421802234c44d08960334078846780ca1d442b685a2829f03bc22540df849e053a062c5c30d3901f606f80c4803f007c03e4465821e3052231c5c712710dce1b9861c82e309a40b841b784c206da230c4ab186d10f6278843c88bf09a44e4421181d6084222ec5c50e1d000e12f800288ab171c621429d853a3092145c25905150f1e22a83c6889f1154227406d88d201b222dc46700d91146232806c889b118c036444b88d601b2076c0ed00d903c6078806c81cf039c03640e981d201b2220c44100d9106e20d806c8833106403640ef81de01b2224c46100d90f161e2806c888f117c03643c1878201b21dfc3bf00d9111622e806c8887116c0364423889201b2210c44b00d9107e222806c8777110c03643b7888e01b21d5c3bb00d90e9620f806c8747108c03643a1884201b21cfc56513d50e5e395806c866714cc4e543298a8a0ca210dc2ad042620920c8c213061504ee00f813b0ba2238a09dc13b00da0644462413b8276236c31088e3003e17420c8c13b11b61cac226413b803e15e2063c21b0bc9007e00f88db018e04ec438824d032104ee00f88db073e1f4c09d88d1018e007c46d83a1066620e412787f7072e235c5118729133e2d2440c862500da2ae430c88de8667007c2e788da82771f4c00f88db0746031c00f88db02761fdc12781918b9e20e209dc01f11b613a455f40c7818e007c46d813b11ae18641cf413b803e236c3e9813b15c61fda09dc7d3018e171400f88db074a0e840c888af0666238c079887104da0eac468813b163e044c39885250d5a)) (q (ReplayFast.packedGroup 6 0x138c1958425083a27943a74385918e271c41388c7070a1d443e288c701ca2c321c2c26f118e0c343cf87c486b30e241c2835893bf20b44eec61704dd273e2ea882d1393187c13749c784c21f124e2c00b09de116a4dfc7510b4126ce44e874f08c710942fe4221845a118c1108642918f231c40849a58c5e20aa0d5c601035617fa4d1c3bf0899231e13786230baa20b2259c4b3152520a609a8a3a89e714cc60b426f84de2072276c477118e0e6a244c6fb0e4e1b3440c849c84df1f1441485cf134a09bc41384ed09c21224408826d13651226562882884df1f14279882b137e204431e89a504de1fa41d0876b08d612244d149bf905209bc3f485c9105a18941d0876b08d607644d144f39052172430c882c84df20a413785c9105909be41489a509d213cc0798811103a000c13789b38b9a072a4d2c82900ea03cc55f88109347268c2bc88289347208c2888289151a1c94356882312ce20342e7882882bb088c0ae467d8aba05f433e86bb13ad1c3e4d1870f0619268e078830c93030ad4183492f89e20efc35785a306be0dfc2848326803300643f140f982f603e2182c4f10609246e10487b88033201c00c881b910203cc2ea892a8e1703b455745b38d9e1c2a182c043060909f605780ad103509de13b85b304f9091e2ed8246920f00f407680a6848f175400188770dde240a0accc39145211d408b411f800621bc2ea86231185023e01c811e8007099404781590006059404d82468df3114c20382458f4e027e1e2844a811f023c4d18265013e024c12246df85b2246a122c7bd00ca05cc12286c4811f023c27886df0baa00642ee89828dbf09940b843718baa1d3447a408f8032099404785d511ea18840b8408f811e0dc436f89070baa1be2483c00302362d7236fc0190c421b7a39ac0ef12120bd43d346df81de000c0b3826512122abc3d343718006048c5fe42498642149c36f417181de02a2047c08f013d00662e78019117e099455389b301de04fc21e85d51305027e13289a5120d00662e7801902e21f544d180ef00060d1c2ea892b0c4a23c449184e517f9006604f808f068e000c00c85cf0e6a046c5ae88f082e30994054409f934a1f54132809f02b3000c1328159007a1e9c124400384ca05c44c08003013d057611383708007000c0b88265007a057449749b58086029a4c0c003027e26d2001c171000609944c087bd05f2246a4dac093048a1b140324171926605c24d9c7d504ca117c48880a29363101c22749ab81d602a24c5c98b1256265e30c89289317187c556892c9307260c31b86251255260e4918621124d2606132816d02e2091a45dc2ad117525e607680e700c90ace0cd82b292df0f040324959977618ec4a6c39711dd25261d1841b0029251e07683c100d9250608784cd1289133e5a784ce927f0efc2254939877e166a49bc20504d2136c0a0816e926708043ea491d82060e72487c87f10f6271c32e490d855a1f5c3f080470c0214bc5e4490b8b3a010c410c9c110412426077830c920b1354078846701d20efc032856d028223de25188e98b960d02471c65712cd047608e85fe91bf0adc03048db89e20efc1b348c581ae028245bc62f125a18ec42ec39711e920ee47a876b874217f231fc365071e0d8a06dc511107a036c479876b066e13f431f476b851217fa06dc5f30a2e036c31fc4ad022620f41278135043a23d43d0833712ce30bc35186a903a6174c32586590ac6239c11e89ff02b61d04044806b0ca511e6276847880d301a42e886ef11e901a6034862f11e618ec31f857b05e20acc1fe468d822a0e720d6c4b5035901a631f862f11e6150431d862311ea01a42b3828b8e1217f20d6c37b06761a32034c63f0c5e23cc2a081ad0c76188c47a85fd041215042d0844300d106b631188f50c5e23cc31d863f04b60bc42e088590ff60a2c29c8adb0ba61c242ff88e70ace0acc28781ad17ae22cc2ea837b143220f2145c8590c461fec47a825b11d60a2c351864b15c2175441e463f8c7223ba24bc4970c7e1ef2384c41b07461d6a36bc0e9084601b20ebc1d70a1d1b261d185fc8d87095c09a84608ac305445238a2888531ef41864395815e21520dfc395085106f60df81bc89ff1dac2d044ef81d203c403243fd91de17fc3008b8d0a5e0ff21edc11506910c161df83648157031c4788257026a12dc0a588b3051a02ac47584f70b7e0c141ed8ab30eaa1d843ab87270d16267c55d855509de16740f5820d02a2044440e44ef8a221504591881c87b722cc06388f107f61f5c07784ef084611043a883db089616941d18c0a87b70eac1e283da89df03bc1f9806d08a202541d583c508361d441edc0650eb615a4297859c860b031c47880ab11d60a3445988f3118a18b41db86c307e502ae1ed87550d4622cc06388f104ae12dc1c58a050fae03bc182881d0a7a02ac47a8617079623ca055c3b705ea02aa1edc64b018e23c412b8135147622cc393864b018e23c412b8135096e15ec3d085c100c203041ed881d021e0c1435486a50cb21d5c0a889fd0bc207140f9834f0ca6127424f874108e6182c2b14305821e087418243db818e0f6c24dc5d311e90f6e4788257181221642b081ff8c2e23ca063c85d018e172447a857b0fae1b5c15b85cf107a0b0c42c81ff060e0c341568a0301dd07fe3eb857b0dae) (ReplayFast.packedGroup 6 0x283c31d887a941f283c4b987550e4e2aec3258257096e164415b879f0b6e25dc3b086ad0f9201145088637026a12dc12b89130ba6285c18581eb041a2a440a84a178faa039400589b10c01284614482b112c2045a507c9730eaa1c9c55d8621123125ce25b8257146d1a863ea830c80ab015435049358a72138c1df859b12e616923e4c4b704ae1a0c32c87270eba25dc2f04753874a2b7207ec4191141011602280fd0fba016c19b40fd808a1f9431587e1008a016c3f285c1043a12dc12b86170fce03f4351875514f217843eb81170ba614f4191879681fb01143f286170fce016c10e8135096e095c0a5822f0c961c9c11e849f01fa1c4408187d70ea6174c5af87d081fb174c1f187d880b70a9c3f24045826a12dc0a589dd00b61ad432586e30eaa2aec24f8a050c6e1f7419c87d70fa21f84271804480b727742e0821d04ae24d43aa87610e4e1ab455d87dd141e1f2402d80fd022e307c57c405b84ae170449a87610d5a1d543938abb0fba283c3e487cb055a016a507ca0915c2045c5e087ca926b095c4ee85c1096e178431089350ba61f9a463c257118d280e15880bd1889271e37787ca84930ec4124405b938e1f5a01bc661006e199c02d8a3e93eb18ec4ee49f3888211424f6c6ef00e90a46148812888cf0efc26c846693bb27741ea87d693d7139455849cb93ba272c23587d69397272c29f852f16860eec226853f0a5e2d0c1dd86050af60f142c4861500ea17543d187e30f8e1f2c37787e70fc214e43ee8541022e1444144802f0ba1279e5e487d693bb0e843eb49cb8ed61f5a1dec3bd022d271e3008b6b1791270619d8a34937716944d9c53d022d13a648b84e91011213e1df884e935313944d44353864a0d4a155c20d05560c2a314c14f080e01b2308c61115b6303c31449a5818e23ba4bec92701e602724bdc61b0fc925be562809c929f30b4478414f877e053a499c565086d24be2e185e70a4a17e247bc4670b4a116c20f875089972e2c4e5848f134e12ce2b288f6837b22cc26588ee8103082c0408303037902fe05f85ac863b004c0048011063906060fa810f096604d40c0490f89c222f431280748243048408b43ad8b462e1402cc3c7075a016403c814993820522438c2691211141e2398506909f25e4036484584460b0c4eb47b18f62045a416c5ef05863024415c97b0c1d07661d081d8844b0b2c41285ad0449209e106811690471094524481f8556045a40ec0e501ae028a40bc36f0c9d204e4ae81168fb709a43ed87d505ba0804183481185120ac409481168fd30ac408b47db86120c3c16f87bc8e73000c3f3440585560ac44334313862621c419243cd8df60f343a5840505fd10c632480890c9d073e0e981ce885f11b4610894f09320744217856316f61ce421886ce8f0b12dc3ed44c7852e17bc40782270729122e14484c7169e21bc3c283a107f6122c15787e9020604841ce84cd0fdd1fa612885c1109e087c43783a107f6124425285e10eaa1d843af864b0df61c9c35686e50fd20f7431b886b0f2211dc43f890f09ca1fbc09a880d943a19cc04547e990de0fec435879108ee21dc31b887f121e139421a87ee8f0b17f4263c5fb07a9122e43782890ed60fec2458495091e040c252839c891717f4467842510de1dac1fd82890f0a040c245880d0fd221fc263839c901b040c4378289096a0e723f4c39f0aca1f1658383c68f0b21bc3b58289022e0fec128821d12821fbc4dd863710fd046e08d82bc8e9f087c4a0472b95521f8a29dca8b0fc50fc61fd87e287130064424426f822a120208bc81d071220ac08b828904de11ac31b8117051206aa1ecc93310890e261538117903a09bc1f88117104e18dc1cb438589de1144225842112dd045e395882d07e2045c1c48823134a0e14406826f0af60e5c1ec8ad51366159c27987e914fe0fdc4be44f38af62654278859c87b31cac41681170712208c1f885d108da27742bd81ab070a20341378251043a170428885fb13aa1fa41ec831f08fa1c94356822d02061e121f8c72b105a17444d2811704de20ac316862b104e1cac41685d3103e0e244118385101a0d141f887e9132a24ba1f8c2510b820fc453f438984de0cac1c4882b0c5a18ac466882709c627943a7853b06450e261378389104e18dc3b588cd09e51e164d28811104e26542788bff0f89045e395882d0ba22694408872b105a0e14406826f04a2205c4e384b50b8217843af86e50eaa1bec08b85d30f8a207c077833b12fe0d4c1aa83af006201b461980a08db316d4062411784de045c316882a822f205c4e3872b105a0e14406826f04a208742e089e70bc225143aa875f0c961bec39386e50f8a0f5420e83a1084a1d3c27d85d113d625f408189a5102209bc1c2880d10261e1421a815906761fa407a86cd132a09a408b885507621b624f5c63704dd279e416826f096a17424eec26f095e12a4413838910451cae1ea89dd10561cac13745038a062bba4d2c26f134a09bc31d83971039153e2548a831359124e24984950486153a4efc5dd04e1273e268889d0c05272621582e8938f0f5413783fb074220ac4ef826f07f225f62e9881e918f12dc4be879f896e25d21c2c81d0baa0e1441688c70f4e0b5c137879f1392209c31083a109de027a3cfc26f0c2e20aa1c2c9cf0baa0e14416438995b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1217ec257096e04d40aa85c10936065c17e836482ab05540a5822f13bd082e245846a82ab12dc12b83c1032e18e40d58045026a082c43b80ef07c6055401880a887c701140d581970c7221dc07781bf096e095c34186850f92192c39386a50bbe1e7c2c885b7056e2844184420b832e06fc25b8257078218e40d58045026a082c0aa8031015203bc1e5c39710e9082e09a84b704ae082a0dfc197041a24040df8385822e0bf609a84b704ae018c105c68307c61f220dfc0450356065c31c820d110603bc30f892d120212dc12b83c1004215ec1a281350336170424d83e111820d9448b820b037e0c2a105c0ef041607f43d782fd070a108430a84d7169e2542105c30f0612082c3d143c1832e18e410681ab026a12dc12b81f507820f2c48085c109350f2e08b84b70b82126c43b82b108d6239a1e0c19703ea045c31c820d035612dc1e0879111060f8443d85470ed621d21e0c19703ea045c0f5861f041a0d140d58045096e03bc1b2830b056e06fc4c9846b096e095c10e8b03004e0dde1f088ea837f1eec460892d0f460b741f083c10d4e00fc1c2891707760d8419581be86cb045c10684b705621eec46083e1122e2d3c479432f822e240443b8377079508363158197832e16f42f983450356011412b822f065e1e9447e8365022e14d435187550c5e185c038887701de08345448a95065a0cdc08188f90a7a239c24a84910c0e0f142c687a30cdd14d60cb8345065e1e94448813504ae192c393879f08ea0874584436f877e138c2d24365843a16f409a84b704ae0a945bf810f0fbe25840f681f103e61a8c354864b0e4e196451d8061093e054c30b80c1059a20d41a7836e865f08742de8135096e095c1978117054a14d43ef432f808a06ac1b2854904ae12dc09a85bd0936087411785bb0f320f8445c853d0c5e21bc077820d0bee1a8c3aa861700e22a2442985ed08ba0a54081867700c21ac435e827902ee0cc424a81bb065e181c1e280508cef083402281ab01de12dc3cc83e1117214f415b84950922181c2c6866f90f21852303c06d08962a1420389a68bef01140d58257096e04d42de849b0c5e21bc07785490f320f8445c853d110e066c0a5864b07c628ec03087c9010e030415b8a0f16a60aac1988853106a019c5c445bb83560efc5f085f70c961c9c0308abb056e18bc0d5804510f626242dd82ab12321f4c42f45f783560114117871b0eaa18bc30b80710b760cdc2fb8a8c8b770efc43d814f041a10641d28a850e010d962a48257096e04d42de849b0b761e841f0836507c61a0a2ddc5490b7a1f24463846d06c915264778257096e04d42de849b0f660f844898b4f117914d64b086a307c7192c3938a3b07c6127a1fec5350a9200521b2c8eb04ae12dc09a85bd093606ac45983bf09c60d94018815302aa043c0f589ba832f0d140d58135096e095c0cb87bb120224942e0849b11820efc1f0891717c223ca1f0cabb02261cc432d868b07350cf64bc87f8832f065c47e81ab008a08742e0895910fe03bc1158863067a249c47783a108d61dac228828907760cdc5fd422b917623ba0e2cb6b1291065e0d5813504ae065c2e0862304560f840b083fd038a21dc023885a87fb170425b849b10de214c156846b11650f862e0821d035604d425b82570d621ad435286e315760f8424d88b910de214445943e18b8221dc47c8a1110a20ff2115c1ab008a08ac43b814f0742239a115c1ab077e170410e8345026a12dc12b822b07c21ad43ae8a3b00c217841ef86070b7621d42368bf887c304d432c86e3126a2aec43d433d896e095c3c287d3058617bc3598b030eea0f84307422b83560efc022860501de053c03683a1083610ac22980d901a608ac42c87d3058617bc415422b855a0a120cbc1970b8206ac41d85110a7215044098918832f08ac0cb85c10a82045c29c8511035604d425b82570936257445c8bfb08360eec4d14197835604d425b82570ed6065c19e8adb0b821c2424d88b3077e2fc224dc33b14ba0dea19ec1ab0ed623aa0cbc22f032d08ae0d5839711cd071628885390a82204c47c41ab838a0fec1fb862d0bbe18dc11588e7116a240447e81ab05120cdc52888f8835723f42ff878d035614444ae88f8845708ac3108637038a177c316863b07ee0fec09a84b704ae19bc398849f067a1b6c33b849b142e25cc10e813504ae2144351864b0115285e23b886f142e220a337c21d08ee1ab4337897310a221bc50bcbe510fd25ce2e9892c90a328442ff8b6b0c0214e4428466f90ea23cc4778a110f19065e55d80db032d10d62e98918845718840e283f707f604d425b82570456127c398865b0d16174c48c87bf0703044c1cd422b826a0cf436d85d30cee246455d87310cb6087404541c58c7618844b987550c96095c25b87270b2204d43e4843502a207144bb8381045619bc06080230ec21ab450482cc886b043c115c43512e61d54393864b04ae12dc2c881350cde030401189770f9218dc09a84b704ae08ac507c1510702071402a4435941e25cc3aa87270f3e11d42db813504ae12dc325866f004625dc5e7875f0dca1d8435686fb12c208b408b81030c8a19cc04584350c5a18dc1d38a17124a2f0443f4a17942e230419188f2942f31645eb886e941f25cc3aa87271576283c3168916941f25cc3aa87271576) (ReplayFast.packedGroup 6 0x16462728b688b1f0ddc467458d80a206ea08bcbc1022d05560aa811687fb0ff408b45839406045a2a8c9a9022d0aae15581168103020408b408f811e045a0cdc19b130113b60cd84ec880b101408b44938336124a2a5c91b022d13fe27f811681bb037408b446588ca045a198c331022d047608e81168a93307c08b40bd817a045a2a3c6f3022d150e4cc81168a831bd408b453d8f16045a29bc19b18810dfe0cd837e8a6b2c4408b453191ca045a26bc88b022d133e5c08116893725b408b4497833626f2220caf5022d10d637481168817066c54843e78f5e045a1f1c889022d0f665098116878326e408b4385833626720c2c185022d06a60d4811683fb07f408b40538336014a0c5c18b022d06260c48116836b06d408b41af835e045a1bbc537022d0d960cd8550840f081c08b41278336049a10cc19b0431064e0cd8192837706ec08b404f809e045a1a8c54b022d06e60dc8116856b066c15a434f8a62045a18ac543022d0af62a08116855f151c08b41b38366045a104c2af022d046608c81168057082408b40178fc200ac00b89250ba20bf4205402b805624943f0801785fa248c4ac887f047a005a015c7e105fa248c4ac887f0006211c15e82a7062a00bc48980170056249c16a862d0ba61b140778871068a1ef424b88ef17ea10841ba83c900d90c563f082fd1246256443f826900fe005a15ec7e105fa248c4ac887f04d2005c015892705aa0af4292862d132a242215ec913002e0bf4491895910fe00ac49382d50fc209a4288862d02e224240b2801705aa1f84134817113de2422015c2fd1161005e1a7831505fa248c00b802b056318b4492402b86ca0bf400b898311de0af401582b0857b0bf449184cf06a10ac617e892304a2170400b85e107ee0dda015c34f0fc21f6c158811711de0bf449182510b82005c431814b113e1ecc3b0875f0d5a1b9439f84550206042c48986510c8a0af43698661117a00ac1fd84b517960cec1bbc5d311f90d9617e80170ba2260a00bc34f11de1f84077826902e20e5c2ec845f05fa248c00b82b5040e0c343d1886c86a312d445e434f85fa248c197c95910fd0bf617e85dd0b9225f217ec2fd07ce26942e687e10633068443e81ca862b211c17ec0030fc10b2e03682c988a20e441e4427584d2017c07287c08307060c08b423d87b224c2115c1d103a625a2107c21d0eaa192c50087610d160e02106c3f7107e174c310884c80ff01fc08b420b9062091c3f741bf862a0c6424e41ab93ba1f920aac92d11ea284408e404583ea07cc5bd40218042055402286230ba622da0aac5c1043a04d425b8257045e11b455d8113118e1cc4394865b0d16267c56f815b135a0d441f0404582aa06ac010804510fe21ec0df88830c2e174c44241bf95b60e8443a40458b82087402281ab00420f7409a84b704ae03bc10581bf04561ac435a86b30d4a1af43718775179e1e7c24f85af004e0ce410682c31412183c08b842b07e602543d7820f06160a2413d82ed015e02b45f5420f8042011425b8135041606fc11586b50dc6127c19c86b30eea1e7c2d7820d0586183c21583f3012a1ac435282570b82282413a802708e611d45e786bd043a08bc17781c103be083c14489d705da14a2107c20b037e08ac35886a504ae17041068a09022e185c0aa820f1226264c492420f841606fc11586b10d4a095c2e0820d1412045c0108045035612dc09a86b50dc6127c19c86b30eea1e7c2d782c30c1e10ac1f980950f5e03bc03684510c961d5432c8617077e083c46988b8841f12dc2e082570bc200840d58135069e02ac0a9841902062bd40dc420d896e04d411586b50dc6127c19c86b10d4a185c02281ab01de05542e08021041a083c03683f3078a02540328751047a0c2c168858f10cd08f6144840516a2045a107c1ab02aa185c10684b7026a08ac35a86e3093e009c3cf85af0d661dd402280ef004210ac211860f0ea20adc16482cb041e0c2a115c617008a06ac0778155043a008409a8257045e2b7c11e8a070fa6021c06082b705920834107830b0ea20814211884f051a0fca107c5c100420f7409a84b704ae0a242028117021e2d443ef86a30d521c9c32c849f02a2054c035834f102d0836492822b10c5082e2e98020837f01140d580ef02aa170410e8021026a095c1178919124e06fc03683bf051a0fcc043823d0d62192c352875500e224b442888f4837f055449385c1043a00840d58257045e108c2208751037e1ac432586a50eaa01c44968b21142217fa0dfc155124e22ac3df8045035603bc2e0821d00420f7409a84b704ae08bc50382b706160a240cb86a30d521a9439386590eae127c2f08071125a0ac449a811711860d3c5674197843a20320aac639032e04d412b815515762d14394858317310556315861f026a095c25b819700c6045c2e0821d004206ac0aa888310f6082c43a415592e605544c98434832f15ec2e0821d0356008409a84b704ae1774341864b0e4e187c59d8abb076e11044c58885123205545b58b8d0bc500860d58135096e095c0cb820d0c720f040df802110ee08742e08155041e1a0c3938abb11f218045b58b8d0836278a107c063168a0cba0aac2b11422083c08b4021832e06fc0d58155004211ac1588384804312dc12b83c1004204d42e0849b06ee065c0df82fd1326)) (q (ReplayFast.packedGroup 6 0x7ae235805b0b76189403841e584da01c402d85bb0bba07942f287e9055a173c2e685790d2a15642f781fb0fd61ff416181eb09ce20042e3846d16921c6c39387711456288c1f2860e83d7016c2dd80710c4a05c20f2c26d0386202400185cd0631076e404857900b616ec2e68abf0342240427489551181070e2fb80710c32070a0b8c57904da17342f2805b09ea038c077817107aa012420c805700f2114c03641c38bba03cc02d85bb10fe21cc2e7826d157e03bc15b88470af2129418682c303d61a545bf807e82ab016c477887d09be2d24475407180e201d449540718fce01c447a411d883627ca038c1db1016070c3df81551232130c08e82a314fe259c35186a90d4a192c32c875700e228141fb890309da172a058c5fd0a2202c2038c1c303b6202c0aa8919098601c4496811d0546259c354895707421dac2888a2104dd0476038892d116e04743f4888482ab01c449681550512181a0aac071125a076c40581c304a2170410e815516a21a943ab81e5118613344a08a0507f222dc1d089030ed622141e8853301de27cc4d341e583b6202c0e185c102aa2d44354865900e224b419589fb03ca14cc2a285e283cb070c12884d3064604d425b8063124d05560aa8b4f11850556038892d055e076c40581c3099a05543b586a50eae28120aac07103b6202c45b8885038609442e0821d02a901c60ed880b038609442e0821d045e22ac3df8071054e1d543b0864b0e4e1ab44b38b51045a24640818aad0c5622dc31689b3110a209c1b788c304be0d2a0edc1e5125a2ab40ed83cf01de189a1e7c1db079e010c27883bf00da112c2038a61118a1ed21edc4c10d190f3e1e7888503ca2ec21e7c1c304a209a4109830d056e0f3c48c84e50ca609a40f2892d054e070c12885c1043a08bc116810302de028c22f81e301aa191c17743cf84d2084c18682b71186079449682a7038609442e0821d045e22ac3df86e907b608b403f8103021a21a405185ed010e0354328876305de1ac432589370d7a1d54236837b04f619fc05783ce8dd30adc13481c304a2194e351864b0ec609de04380a283cb23d41cb81db8296070c128862d125a076c48c86370b762b6c13b86a50d6228e4272853904d2084c401859d07220794109826912d624ec1e341e5825607944b487d5143d09de3c6828915b6070c12885c1043a08b447a81030b2227e20cec1ef03ee067441a8667015a09da0edc8f50c5a24b42ee8983116e221432987e90bba260c45b8885042609a423b862d125a076c25284a90982263446189f9008623841c241db83860874316892d116e221411e8869052609440ed86a50eae17744c1821304d211dc50288c30db7010c2788b130709194e2ff88af0c01163627c858c8c4f22dc44245b392f202a4051803d1221070e0e1880b109a16cc39c88848b67070c42688b713da00620e1c84d00ea24ac45b88850c4e16cc0e1892d155a1b6c3f346278b66189c02d85f7124e24b431e81c31109189e49588b70c5a221449681c383861f9a2d9c627110a1f9c32989270b661b6e13085db0ced16ce329892700b624ac12e87e70c4e22140db82a3021e18b449685b3055a21a410f894507ee176c48146538af6194c42e85cf13051ace3ab837a8ca715ec2e7898a8c4f22dc4f6892a806f191401b40b387ea02ca303c60116d627e22d9c4c3099a24644618539064623d22bec1f5021e2eb22b0c467127d146e03781130e7d140607882f489c313c4623449b8b822822061c0c307d50d2e4d9865c84c700ac35740c3818616ca12fcb53004204d4030873b032e258c2808c3883fb008412b857d13b5070e13087e90f621f5416b81fd060d009e01389af0f59068e1d58b388267084c272825f145a1c3a063c1830371027620c83d480b715ec2ee85c90d66016c099809c80b7068c35982630f8e070c06385cd034609ac35986270dd2016c12585c90af61f9c2bc87d90fa204d437e877b121a25ea0e1c0c70dd2016c35985c90bba15ec2bc807506961f740e18583121a0a8c34a8479858630ba1a5c1a30d66181a0e1c97b0fcd037e329851a80b7068c35985c90bba15ec3f3877d0f9a277407987e5013a098c13587c70f8617143eb857900b61f7431385cd0fa21f640e182a5021e037a0e1c6b30fae15e40d1857b0bba17243f380f3013a09ac02d87dd0c4e1f442e687d90f86098c3e389dd0fca17143e6877d0936040c15380de80b71acc2bc81a30af617742e487e701e6027413187c7043a09ac3e189dd0fca092c02d89d50ac21acc0d1857b0bba17243f380f3013a09ac3e18579095a11b408982630f8e04d410e89dd0fca1714125896713aa1a8c35485110e4e19644ab8479093a056c241834b0fa1016e35989dd00b5068e2e686b303461f0c3ec86f30af61b6c04e85790b9e17943e384e103861f720d1c57b0db6068c04e46f3945e1acc3e846e98d66068c3e146db8d6617242ee81328d671acc4a180c70d6717742bd896e8d3f001434f46a781de1d442cc881d00d919de0778b0d0ea2242437c87348cdf091c41f4623907a087406d89d487c312b41f044b989722cc22b0c525104d070e09a824f043a13140898c0513b2158439882b703d61ab40e183068c0f098c3e34149829205ca2fbc61b00e9177e3be87890f22000c3c045bb802e20120c4c1890a1d) (ReplayFast.packedGroup 6 0x1a743a8860505e2016c01489290b86228c2bd85a10b46144425280ab056e0b6c16a88490d2a0a5406d80c507060c5408a893d0d021904354865708061de44ab834b0d9d031602d80c516f1036e02d83bb023a2712062c05b005224a414a8511003e0bc423b88a30af604541b2893d0d0213ec32086a90cae100c3bc8957070e1b3a055c05b003e1a743a885a10fc6016c288801f01de21c4490830b100e2124144821d13aa174200fc05b04ce01c42e9805b04ce01c400f85d51091007e055805b018a10dc47f817b005224a444082a104ce1edc2bd822f043a0b5c1a2833d117e0c14403801f13aa0c7c06d83a507a10cf616b80ab00b6031421b83ab02f6099c03880291252072418a833d00be15bc27f433d80b60cf41d288f0839304540e4893c85af016c1338170818b016c3db80291252099c44082a102f623fc16b88490602201c03885670b8617441a28305117e03140868137173e2b1c51440c5895611b410e84fb0b86016c3db839b0d461aa44ab82eb018a0d3c3a5850f0bda062c34a439b843a13ec15085c300b61edc14e834f0a1e05dc0c586950bda0ae413c86bf0e3e031434d430180e2044c4b386a30d52192c39386590ba212b4602839a85af016c40d41878baa01c20bdc05b0fc5047620c88f08157016c04e88f0805300a44ee40498ada1672014c0290836180402d802908362b6c02483e3015603bc0a7811d11e20e2c14482ad02f623ac08a87a90d4a1d5c45988e7098230f20bdc05b0052106c02480ab01de114420f875108960f1447880650496242416b87aa8157134401440a1877e168a043c4db077e0c1402185a3094205ca034c17b02fa2152024c02909a20122016c8e900590126034872300e100a6034807100920284014853f010d028603480710a5e021e3b5872280ef12a425b88008093277403b80ab0b9601a42748301078a0f3c1a083750a5e1dac3bf857f02ee15944c680ef14ea1fa4156828900b60e2c0348071030e20f42518599009214dc484824b14ce1ea435180cb108a2f52024c0070092028405480870496299c3d486a30c9627445ea430194ea14bc2b2839f0b420c0435340ab81de01dc2058a750fd20ab4144852f0ed60dd4034807109ba02ac1df86d700da1d442d0856900ca0ee41f780528157025c05543e584ba2502055c4fb0f42223442c821f107a02ac12882c30ff60f94475802f08aa149c35180cb098d137603b840b00d21374274c2610ced137e12e874e89bb14bc3b5883d00d201c4297876b00b60e2c53a8289055a1fa426e852f0ed61fec47383a307ca22cc47583f907b5137641e885916a21e743e944cd81de2a02205c0770a5e1dac02d88f087cb14bc1ba89ea879f0efc26c839e87971a8c06588448747084c357434b88de146423f427d84f2203c0bc827c8517052c205882f0e2101de1e783a30ff203bc4ee406980b615ec034834b051614fc15e83cb00ee0edc21083bb13c61d444af88a513ba03bc0a789210de22d8c1fc82a307b501de1e5834b138a15d403b43cb80d20dbe1d08708851701a43b5828a86970d2c1d18a4886970dbc1a5876b00d21d6a1b7c34b083617f21a5c36f06960f2a1b7c05b06db0e5c478434b84b60dbc1a582bd022a0db21b7c53f00d20dbc1f283970e12268a1f2c3bb079f23543ad436f8a7e01a41b783b70776278c1fc86f086df0e5c32a83f90ba6239a1b6c5d10a220d2c0ebc4a903ad0d2e29c8319872e23aa0ebc5bf169901de30a85890bf901a62b380770c2a01a428087a280d314bc2b380770c2a17fc28782810ed6016c478806910e901de2ea84210ace14bc18c85a10ea21ed40eb806500ee016c138872d0152272a18cc52f088617f2133c0f31101097e30b861903f7201c0edc05b0b7507663a8890881bf17b435f876d04f209ec2fc8179015e02b406f41c38bba2e4a0dec4190ded0606317880882e3174403841258b8e0974092415586da1a3a041c1550296070c03885dd01e6016c0de8347010611dc0b888830f262afa0b8c08308ee06f41a3818102aa052c03885dd01e6016c2bc84f50bca09b41cb862514f9020e0de8347030205540a581c300b601c40ed826d02e207642f285cf094a15e44f481fb049e020c08b855903c907660de8347030205540a581c303b605c402d80710c4a24920dec18102aa070c03881bd03b609b40ec88c115e6245a0ecc26d00b617942e78579094a07ec0ec84e7121d07ee0a5891310862d9c2ac81e50fd202f43008b8d083a1c020f2c1350546018c34186850e4e1a944bb8b5083b701c42ee80f304ce220a0dec579030205540e18071037a076c02d877683b701c40e18155030206f40c081c300e207942e7884a837b11b4127821d0106156453b802307c1020e2ee80f300b621fc439892505861a5402382ad010506060aa80710bba03cc02d87a111de21d40c08347157e137427385cf0ab223ac1f0883c8303070c03888f302aa15e402d81bd1166177407988750b9a239c13688ef02960cec2f285cf09ea20f408b824f030105560e180710bba03cc02d85bb03b623cc43a87fb0b9a09b42bc81a111ce22cc31280ef0bca21f44758a250e52267c0aa81eb840e1fa418741db80b616ec0e180710bba03cc0ed888303cb18941cb41db80e2070c02d85bb04da07940f5880903b6081c187862501dd))) (q (q (ReplayFast.packedGroup 6 0x6e0b880ff003600a41cc83650056136c039824b00b604f40b7814101fa1194277870f05de0354051853a82e70944432413f84a2212a09ec07301fe0e6402d81b30a76100c07ec267010b05cc12d80fc803703fc26d824b0052016c4d98171003612340428213120a0c3c18680d18b460f1404dc6470569021613383d702e5006e1cc80ff0a5a26cc039813f0496136c0b7813d028205d40b880290b46026c22483c5061a019406a80d10926006c042831a827f14b407f80730732084c0b8809b80b6099c09f873304aa2282039c05b0136089c07f814b00e60062113c0ff0496084c11382db061a1c3c22282478ace01c2113c0ff0136052c02d80190052185c3f2409b813603fc001814b00b60064014825b1106099430b82e682e7096c43a409b81fe099407f8003013604fe20c8454813703fc09f82470296016c00c82270f6a0e6404d802900da162403881e90a16185c56e409b81fe04fc125822705b21ed4001814b00b600641cc809b02e6161c12d81e90a162282123c0ff044e091c1ee840708a6061a16cc90714a9089e07f805f04c903fe1258399005203fc113832701de0b6453781b70ff6106437b8097069e142c48481d9056a165c14380d300d90b6612e8226812f03bc16d87a705b20f1404b806c864f089c0e1825d0fdd089e02d8807044e0964440422780b6201c07f824f01de016c125884903ba1e9c1e2806d03ba0b6c16c80ef012f101c04b845283bb03bc0c9cb0d03b103fe02d872a814b05c405283d5078101261028048814b02941eb83c0814b0f0420e84710bf61fa4156822709b20c9c2b2852f073e0774052819301fe128a32dc3f711cd1206183830b0faa09ca238c3c1005218842e743c38a4e104c02683210ce1089e30883c100b60f0c113833d08e1089e1e1805b0782184448a88bf044e15ac42442278b9e0ab434a821f0fd2045414485c700b61edc1138b5108e3201c4c6842707a9089e16185ef0d461aa40658957101e089c1a580af1082120429384708c2300a43088539048626dc2b283ce8b9b000c42143c38c4200a21e0c02900b60d9e31088f085c321fc0148882816b0d7405a4215895605c2020c2e500b60b8c03282e1078608542e683c106ba144429c8915022a11b402083c31092171c14e86a912ae121418f83668caf136449c42218ec21d5c356899f0441195631688808ca7130c46446438c262ee444046278c4e190c44186131102185c0b8464390fe184c44080290c5318840b8462788aa184c44086370c2622041cb862b1105185608988e28b1f18042c785fe8c27020c3e5460d8aaa01c2303c7b50f1d18161a784fe8ba710e42d045738aaa0d7423681ac819b0efc49f84f1089a03341dd87b514820c9a177c60505dd0d0e302834288a7181422940718c2a01c2210c42100e115c62b880708adf15cc03842e385c601c2172c2e500e10b7e16f807085bb0b7403842e785ce01c216ac2d500e10b6e16d80708acf15bc03844398ace01c21aec35d00e110be309807085c30b8403843178ba601c214cc4ab085d0a5e18b843884fb0a5c13e40df8532037a0cbc24f032d067614b819c82bb0a5c0ae42218b8e08820f2c24f03c917962f8867c841f093c10745e38b8e190a0e4c25d039104ce0018132808b071c022454f8b7e153a0fcc29f03f1175613486c68b67136c3064291843e0a4215cc2230571099613285b28afb0a8c2be451b8b8e146a2e8c5c114f1071601481c48937097424d44e1849e20a210ac21509c1094e1298ae08a6b00ac29a45cf80b630b22e6c2151419172614f8b9e8b3f016c5d042d788ee0b5a2a1c7e90a85166602d8b8a8aa326cc2a843fd93660ff22bfc2610dbd14be297857e8aeb005c5ce433d93860cf22b6c9a508a90bf602d82fc88ab115443a453f863e236c43f453d8a66143a29bc60108d617fc1bb8708832f1ab432d8196839b0734449452b80b618f42dd4501917e016c45e44f58f6e016c3d943bb877601c2276c9dd13ea13a631e84df8fc6137602d87e0899b228c02d889e89930454152893d12ca24ba1e8c24b04c209a442483d1100d12861df80ef0c510dce1ba8372804b008c0128a3b0f110ae615c823888ab27b447882f108aa18ec317845d805223ca22ac639065d0da61b4836b0a5510a6466832b077e138c5f089e506e60c7220fc5c50bda087c56643b7876e01c2041c5c90105102e30b89148807084c26643ef87f60f9201cc8b900b624541fd83ef0072137c40043ef90460cd41eb43e387c618ec014863912250f8e317891687a30a9453143cf8f8a166a1e5c92300ae01c41e284ff0b4a13dc1ae42f98f4e0be41e285a48737107456d43878c3624a21adc48f0ada159427789a7083223dc1e28065083e114219ecb9100b622fc262891485af2fec5908924838b0ab40e2886083bb08140ee859f06b6128a150c029118100363b585450a66003214ac18309de14f20e4c4c9102905fe135842882f7220406d8a9a82ab09e413d817f015e055206dc05b1102093400f40ab852a0f2c22e400b80b6212410e801f104e002c03887b71146111c186830b05560a2434a82c30fc609a440389670d46192c06589691416275c096888e8017007c02d802912521a7405583ab078a0efc03288bf00160eec21b85d50ba221240e4834f018b061428740ab803e) (ReplayFast.packedGroup 6 0x1eec35f88a700f6278415a81b710960b0c0ae407b807e00a40088399077e03bc036801308820a8c56e850b0af60b5c48b80ff0a2201ec068875101a60a1a068c01100261104014803f05460efc2bd82d7122e03fc2888a6112121364130802f109501ee16786471096256c01784d8807f00a400880130882002401f807b04261f9413480c38806242415a870b0c8d01ee01480538dde220a01fc0290a22006c07f80110af6004c16b8917118213045ec8441101200fc3b087570d5a267c56185b7119500fe22080290af60b5c48b8809118213042888bd90bc20fe448082a3007e1aa44ab8b230b9500fe4b385db109500764a5871f0bc5004e004861701fd004600480ff0c2e106422e400f856a014c32383c50421002600485670002003c203884f08321f5a007c0090b16161c00083bf14c1002618b8009083211540008009080e0efc009806c801303fc01480091202003c3178876801f0e6400489e3069e030c47c80291202000407f801b081a029c32987fc8013030c00083bf0012003c2d18011042e1d44073842100e100461a780ff00522f6400d8511002205c400e89171106061c068401d81fe12dc00d840d0c5e232443d401182e200041df85a301fe00a41a28011060a036a008c3bf0f86181c210807100f601b2007c00f0002136427884a500120d3c07f80290186006c288840d0022007406d8187007d036e404862f0fdd00fe5ec803f02222b0c38d864b0e4e03444418831055204d44d78a33187d0346088862f03e22854425403f87c621ea00ec46d122e18bc43d401197b217843ab899f0ed2004448b83b51011004615485f90c5e16bc43d88a90fdd003e00084d9068a13c42ca80090a160d3c01483bf0732016c009801101ba108401f830d0616098400e81e9028e003c58582b4803b0074032403f80260efc07382dd003b0ee428a801d00a5004e27782dd01f9004600882db05aa09cc15a830e80230c340c38272801303fc01480c317b2000400d83990a22103438080090026004406884a50b2a13c437b80db0e7a004c008800906360c740148add077e03bc1b0803f0226039c57e8a6881b70e6456e862f11410346009801100120c6c18e861c818700041df83990a5a138c551831d0026004418d835e80030004014857b0186036c068800081b703fc2de8399000214b409180db1366006c2068407083205c40388187062e22343d08455056e0b5407388e710b220bc033837b0eb2037a06dc0010a5a0e64014857b0aaa161c2c5835d0186036c091c8b308321bc206dc0ff0b8214b44d9801b0732144420682a501b61d6c46883170206278c58d86b281b703fc20c8455030e20f401087fb0fae09a404689088187036c16b4001800223ac07f80c3184605c2061c001018622ca06ec0ef01b9030e01480ff000223cc5ec80c307f21f5c473845501de0edc06ec06d0b120f140738070818703fc00d8511081a17843ab899f0ed22fbc09183210f42030c23f8115021a037420082a70bf217a442a40c38a22103406141238ed2267c288840d08fa030e2d782a70bf1000620c80ff00522f6400d83990a221034000834f08821c04004801300221bc418b83110e2e13041fc85e10eaa1d5c37d899f0ed20a9c2fc85af0b6217a42f5847d018605c208ec4c107f217843aa86fb0b6217a42f580c2800303fc0148bd900360e64288840d06ca1424000891711720aa40b8831711f20dec3ab862f0ed221ec2fc85b10bda0ba44f0842b05aa01c2000c02907320d9427d80ff17b2006c288840d00020aa40b88c2301eb045453440c387f20cec19080c305d1000607f801b0a2200a42bd87bb114e23040b8846d062e24041fc8461035a075c07a81d1000103fe091802900b624a407f8599122a170c2cf801b0a22103400f82a5022a04745348215117d048e014805b125203fc2cc89150b86167c00d8511081a099c08e88bf054a04542648a69098a0e2208ec05b023a10a4478411d80b6047402d89150af6137c1df839900b610dc284840d0a22006c01489290b3e0a942e2811514d212942d18751040a213c06c84210992212413081dc81ff016c08e40fd888a091c27740db883223ca068c52d07320024009801106360f5c3ad408597b21e5c2f0407390120084425401b803616242c585090b0e01cc07f824b073200a402d853b010a100c48480d1042200f40da817506ca048c02940d183ce03bc2c4806501b201b204dc1e70686052401e80e6803701cc00d809b02e61eaa04dc05b0732006c08e8436811b100c01482d501ce0ad41e281b5042102160428849049a220200dc07300b614ec29680ff00e6026c1a7801b01a216542c9807301fe092c206802900b6023420189090512036a073c2df05ba019206dc0ef049601b438580d900ca0b740738617027d034607f834f049600a406d82130806034448440e7925222fc48a892f0e420baa06dc0730a5a023602d808d01ab096c526409b8496016c27880a7013600b455340a789e20efc4c2409b8f961f1c12a87e2811b212406d8914805b039c224850c8037006c1a780ff09b6092c0148171014e165c22483c5077e00b4187809b061900b6016824b138e0234614837c811b092c051808d012201941a081410945029e26d824b0b46084c10187b5138e25e403680d7084626d405383410b65)) (q (ReplayFast.packedGroup 6 0x4c10081aa810f007c0a580390106006404341f99096125c31c83db0d1a005c46084a905b105ee1df826e81db03b417a40b180560efc17486ae810f24a40bd884880271f2c0c38455003e004c01c81f9016220c40ba8397110618ac4c8887f051a1ed404340b183f205d4309801f007202c425d84a90aea0b661df835d04df0a3430340b18072092c00f801308aa07e4418821d11961aa44ab8115008609bc44183a1016109be0ba85250c5614fc13741f99062004c0ba803910de130406a811d87f21fca06ac31710ed004e16c87cb02ea004c050c18701a9004e22a8175003e18ac43f80a1002621ba050c17500721e44435862b10fe007c4ca80a108aa0c5c43b824d0b7e0fe42f087570ed2267c153821d073a043408e85170bea11ec36c867e823b0f542df840d002217e40fc85af023a11f2050c175094a12a425e835d014221ba0fcc35d0a81007e00f87ef03f2202401485bb0c72098e03a880683f3007c3f781f90c5e201a0fcc63303b501ee1bb86f6803f098c00f807a838714142b1407b835618bc100401f803e098c17d84550c720cbc014829f00f60c0209ec0290872159c1738979118204f449f407b8072044c26181c30326259c1ce86a90cb207e40f889ff00f60f520fcc029062e24041fc88c1077e0a34175401f84c609640fc801f007107e6131845505f607e41cb8301830e212a0fcc0390226171c0fc817085f7098c317826304b2098c01c8633003f007c17cc07512450bae27f82e9801211041dd844c84c7098c01c42e78b7e15ca16ec4390842110c302428d80be0a32131c26305b3220c13ac27507aa115213ac3a108a9098e1538791062e21dc180824d830e20c2100c63309bd05d630988808073093401c40d1961a0b3c0ec40cd98520cd41e94039819a00e448b820108150336066887b00ea03440ba821304c505d648a803902ea245a131c87b01a21f74134898904230c340c6c45f01cd033603a83e31229004e13180430026033446d40d1830e034206ec2611211034613a88010072245c4218201122a23ac06e862b1226064c1df818d01a21f720a0c3bf09b2195c009846881a30efc01c814f00da10640a083a501a21c020c6c039122e209c2d08013069e0c54108844c81bb210c4008039122e080448a821d054e22e43ee80dd07ca0fe40c640dd9086200401c89170402245447582750c56244c0c9882702e213dc2ce85a310f20372146c421109d09d643d8039122e18cc489805b0c5e2452126c039122e18b42fb8914807300e443d83e3007221ec3778075122908461dd870080730c64108803911d609342bd84d117f5093631b8912848f039c18641e38c42061a0efc13502e101de20d80ef13e500e60ef82110b8223ac3b58047017a217c01c880104ba126c352875700ee17841fb8621031901de55a8077014900e63ee88eb008e217c10f81df017a0a8c3b5821106ea078c1348637122602941098247049a23e436d88b907f6251408182750072117c0b68065078e1e52126c14b0b820dd444c87ad07ee18842f0894508721d7c081810b0b421b943dc83af11720f1c19d80670c8a0bec1ab4247894a01dc6118213000609a4485843c844f20842ce421588721672108c9150403020c3ee41df91d6077c231870083c7097412885cd1001077e2fe841d11d507763a889a08133026422541d1885e116a0ddc45b002616820dac30b088e16820c9c55500420d720c6c31711f105d6315891282e703c4592410185c604020b4c61704cd01b6077806c82cb03bc01e80e7061a084c3de820102d2059421080710f0612420aec3b107850506008854c827b10643a94123961e219a08cc637124904060c1828281ff000c3f2405182460142048c0ef04d2084c1868011074602446288050812309d4014800301de09a4109830d080600441d180ff08860f14032864703ce078c0ef859d1852136c14683f301221d1c08082b50231048e00881d9014603fc1e2806500520eac47984190cf22b7207fc1d90ea203bc014805b1252004403685a50b420edc2aa81e700ca0bbc232870b00e6035c1218916814703bc5d9405181de1d4418680290132014404b884a8133004403685a1080e114c2174051845e03bc1e2805101461a7c04c40518ea20044077830d078a01940f3859d094a00a40ef83ab00b624a4460890107f20c3c14484e5185203fc028891d037503fe48b88c107f20a241ed40d78052016c494880904ba037c077847700b6004403d80d709ee03f40db826105f2064a07ec47700b613dc01488c1101224a4008884b00e61b0c2aa89010b3616742218751012a1dca06bc07b01be00a402d892900220d1c1df80d70dae06343a8876f00e5037e01487e481af00a446088f3074a106456e83bf00f6016c49480110fca03bc03682a301a2114c06b80db04c2176206dc809109601cc3058c2e81a310e421089be80f700a4479817100520e9420c8add0aca0044377888301a200a402d892900220e9420c8add0aca195c46084c10b7e01ec3b085e101a70fe42e5890080f70a8c356807a81a3202426d898680f700a402d89290b7e15ac5a8884a807f09842bf81d880371674008c01300520024029801300521f9400980290732004456e8509007e029c404851108820a8c2bd82d7122e044400d80ff0986007434988ad0012) (ReplayFast.packedGroup 6 0x7c077830d0612084c00b8289109604fc10e812902e1020602f80370026002c0048207061a03bc3f2405f8026002c00480e7009f117c0d540378012004c00582690fc9007e03a89288013061c00f80cf0016004c01c808d002e084c0ad80090e1e2424186805f0ace01c4223819b0426168403883bb0c0a00da004c0390026033c005808d002e05c400f824b04d2002402784ef0ace029c03883b702fd013e0ad82b50321002600982690426002427783030ace01c40da83bb069e00de18a8b428013004c01c815b00de0a6c2f685c3006e0c5c0098213049609a4027807101021abc1df800908b5013e00981710072084c08e824b0bc21d54134806f0856013c2b380a70e4e1bec3ec87c70fa2225419d8a29046e0fb2027c421002600e40278064810300e43ec82e70fa1013e1e283bb084205c41a2824b0426112c5f6801105ba13fc2d2816b0102013c4f182e70de100de134803700220e8c0bec3170f2d056e10981710bba056c0be870f1212029c29d831702ff1e5c0bf415b82e21774134815b13221f1a0bfc525022a075a0bec20708c9056e40f82950505023631580ce803f007c00980e701e20bd4067815b0015007e00980e700160b5400f8173056a002c21783bb019e004c0ad82df0f7a039c1e285a1077a18140468b4282b718ac00b401f819e004c005803905ee09a416d842f01ce03c43e3862b002e05c44c8801e81d30c2418380e90ec9033e0be800b0296004c0ad807500321f8c13480ef061a0534103821302fe03bc1848071056a05c40f08287019e17620bfc26901de0c3410986c50dae175416440a78ace029a0adc4210016004c0ad817d8026002c073815101e205ee1348aae82b70534077815180ea1f8a0a6c7bd02fe0c3413487e2823b12a40b84015878a0eec21783bd0c0a1cca005c01506020054005811c806f112c22883bf076e1e5a005c015025a004c01b8015001600e431582a90222130c07785250b7e09740c38a69029a103422883b7108e20fc0a783f9106d00de00a812d006e0c02096c1870fd500de00a8037023b061c3e340378016004c01c80370c5603bc2618113054e0474096807108a2061c09ec84708722192096c0ef08420edc1dd83e706160c3440f8261105e211c388883f010e0fe4399883705ba24fa08ec83d11de209c06e403785b618ac05a8846802b002c0098039002a00dc40481ab098604b409e892501ae064c0a7807111820edc08e8900827b005401b800b0072202412b85bf15e205c2096c0370356004c09680b5124904b601b801305aa219c11180e700ce00544cd82b7001600e440484c304ae229c3dd851f022200743a286bf0d2609e42be817d04f900de01c8015006e002a05ac2df0ea2021201bc99102e1005600580130072005440481ab01de00dc05a830b07ce10840388555004205c205ac1130986095c1788289080a259c35186a90c9619644ab8a0b02e204d40fe8054806f06ac08984c304ae229c3dd82b705aa0b7c07388670a360f9c03382930d461aa453f864b0cb225a43b18085025a249418b890107f2022401b401f904e0c2c16f801f01cd00560058013016a00543e1862b01de16ec41380850247021c091807108a210e40de4123810e0eec37b80bf85ba0f52043c3a50ff1021607782df010e039a00ac0b5045e002c5378013007218ac05f808507ce209c07484210029021601c80130016130c315822f14de0a9c4b386a50eae1aa432c86a30c96044c2ee82f1024603bc27782730fc20704232831700de021402a813508cd048e315822f14de02fc185881f09860bc4089851b00de1a8c354864b0cb2042650581df00ab08bc012896902a2054c1608054802b01c42288555074a10640108571002902fe15b82d501ce019c153821d0a3601bc35185ed083e192c065827b12d202fc3b140b58ff6002c0098039016a18ac0918109104e23ba091c0ef0fad0426315822f14de0c2c144862302e102d600982df01ce0f9c078862b0fae23bc043c3c501da0edc04c401f878a0ef430281bb07762d0a005c00b00ea24a403582a900721494403811100260bc410e824f13ee021c4ea86a912460d744ab8141067a007a058c419086d002e03a800b00d7061c424400b80ea24a4153880713a61edc00982f1007208bc12789670d461aa432587270cb202c4288851d0a2e2e54005846d026a30bc25684e113fe073c0ad80c100ab01ac02a400b8026209c01c835d028216841e580e7001601c2058c80700720a9c4b386a912ae2a340b84087900e00e415389670d52255c54686a30df6004c3f180ef0b86228c25f8b8f0752144c30a81090b6a1034208841708a21b3c21583b70daa1c1c47f8087068e0cfc1ff83e8810f1edc01c8841117d007e2668113054e171c30a847f0c82104420b846f0d9e1de2009c01f0026021c05880290c72005a058c013010e2ed40588201060102c6009808704aa08bc22a801f007202c431c80170c5e07e418b890107f204f40bd88c0816311540438013003e00e41008639002e02c418b88c109821eec4538639002e087414f8255045e16fc480834107f20b9c2f0839d0eaa043432580cb0ca21d04137886702460ae409580b508da04e40d685630386226a137c26f05c60b9403283c505d509be038842107aa110c1754201802618bc043c275010e)))) (q (q (q (ReplayFast.packedGroup 6 0x84c3e387f3005e0fec3eb85110fa2208c56a84f1042a2d0a01bc00502a1007e01b830702ae0c22002c0050032002401c804100d2007c088825d0c5a23041fd81250a9e1d543b087270d161c14180401f803e18b4404401f800612a400f83fb0fe62f1a00fc8c11322007a034c041001218dc0208069004f061c004803904ba12a41518019004e0fec58b891f051501a600480410072001425480b907f61fcc09680390012006400280410b7612a405c83fb0fe6000c1348213107a208c034851115aa1ccc21c80798b420f1c03c89aa80d3006400185bb043620bc01c8009000a0104254806f01720fec3f9883305e2177c15181150b7e11b423f871b0e4a032c37d87270d320c5c337833b079a092403481a500be012c2d885f10532067a05cc4a90fea007c3f9808d87ee0c5c45a4041801200e40468041095a171c04189290a4a0a940c38415173603d2020c039011a001400c80750172010403540b98a0213d449182a311e2173c156806f00d6087c2e3824f185e0cdc56789d503a60b04019851916f50236004808d0c6202e404189288173098c00c808d054600e45a487250d5a1c6c08a85c7000608f4037832d017201d401c84a708da1c9c61080050012228c45f831711fe0fd408f40b981060e22046c005003207ec0ed800304d223c418b81ca806f0b7c0ee80e6800b00e400280370172061c1a38a6f004f00e408884a90b7e00241518027041a1e2407840278072259c04686a30e4e009a05cc039000a00dc0c38039095200243f587f307ee029e18b87fc806f029c1318041030e00da053c2a3068e13d40fd808d030e004a046c115043a259c12783e1185e1a8c35489d50c96196428c84e113fe030402240418b8e23ea01bc07510910016004814b000a16ec31b814b000a16ec00480190342010c1348631125223c4553845f07aa03243ea80e7084e15bc08e4005807200640218269000611b410984f1087a00dc3dc808d029204ac27c80e50206159c2ce8511000a12a44ed871b0e4e127419c8043180e0e12002c0190342159c10984f10b3a09a41838043070a001402082b506fe2c2a020c5fb11c223c201bc21309e202341864019801201040538009008205d43168883001201040ba803710de0fec01c84c10032115405c8080823f1c9c51486fb019611b419d824904460f34119823107d616c4034827881730a240ba8115073a0932050c04d07620e3202fc1a5017209fa01bc0410f9605c40208175014201040ba8039095200641518115006e052c1a385bf0f22002402f820b07ee03c611085e080bf00e400c804102ea045410e88cb0d52017c22a40cf8bfa2b54074842700ae254c21c80ce81d317f42128427078e174a046c9cd02910106004863b001213a400c8037001200e4020863d05fa2c12020c63d08aa005c2e782b302e2005c2e781150b8e052c04183890b921aa44ab86a30e4e1bec3db80410a0212ac5bb815d069614442fe842708720c5c28788ff05020fd45148071026e10ac41c82fe808311b4041804309e20c5c020834506c618fc18f84850a222b5421b84390b3a01c410187b50e5a231200fc11f106d006601b8009003e0234074863b002e0af401582fd02960064078820908aa17f42128427087216742d084f1078e015c4a9811d80e20c5c4d840f1802e173c22a40e9811a18f4004408d803e00dc004808d049a005c15e8995045e115426b8ad50bfa1094467843909e616841e3805712a6033e0388317089d029e31b8174811b05d431b8008806f00dc3f780090c7600dc40387ef0a56002203dc35100f502062ff8b2911b900de01b8081001218ec12c8039022207c403a818710920a74354865913fe05c2040c037001218ec12c801f08aa002401c863d09ae146c351864b05f2061c02d86951092094c0b84037801200e4040824d02ea130c01b87f28103007c01c817504ba044c22a858f0412189c28d86a900bf255c4bf8786806f0fdc06a401f803e00dc004863b1252016c5964037803e18d4004401f8c860022009c84900b6211a004c037003e0024014801313ba03bc02f876b0742112c1c98aa702f60f2202fc013006e00244ee8003003e017c01c80810052005c07781eb051205c428f802f107902064ee80ef010623c41d08451084205340bd80e680bf05cc073805e806f061c00483970026002401b80a714de00a401c883d02e20ab40378223102223ba01bc01f0012004c01b805f861203a403884450c0100de00980e701e2007c187800913ba004c0788aab003f0024009801f04d2277200fc0090026007c13089dc803f002400f8013014e023401c824b005205c40408289055a01bc01b8291108d00de1258029006e088c02f876b0b7614444ea408188d618042ff836f15420202053c00900ea02340148039100e248c42481f50a3e06640b8408d8012004c3f48536803f002400f89dc810320f401bc5bf049600a401b88ef00bf092c148403790c62bc43f6401f80260024014801f00be0bdc23580e705aa092c01c806f006e251c41e831708d6088c3fd88e71166044c14983f90e2100de23582b7076e00dc41e405f8bba00e425d8574806f11ac037822300ce1fec473888d0a361a8c325823b047202242d6401f8026002417b846b001701d44784009830e00e4009800b001200dc02f80810fca) (ReplayFast.packedGroup 6 0x192c10e8b9b1246021c00285e7054e171c45189d3067a22fc01b8091081a106453484370a2e028434a82c30156058450580f702a9028615588df0a8d024601c80510d461dc4065864b043a00142f382a7003a1144225842b078a01bc34a82c301560584505860f01ee14140aa40378a4600da037c647055500ee00286170075014615389668077010404f80ef0056052c00e80a10052209c0438051029e0efc20c801115ba168401d855500e609840484051803a01040508827013e03bc0378261161a0374028824480df010403d801d014200a401580390226130c002814b109603240378293073a036c06940c9803a028404f80ef010e00a4015814b00720aac32383c50896106407e8378813f027c26f803d0355028649287e9014102c649487e908d50296112823e81430e844e7409f800a025630b81aa80f70a8445e402b800a025401586ef0fdd00ae0158095000a007403d8619101101ee3f483a1165201ec301409781e605d204ac02b012a025c04180050082099a04bc02b012a020c00e800501de09a40f58997008200aa04ac1ab007a00aa048c097121100ae015809104be001203fc9090f4e025c04f402b8122076c0028169003a16ec04881db014203bc134808700be02ec26684f50712140401580a501620332015c039003a09a403f806f0446017c05d802b01de0c3415b84030512001404385e70b8611b4255809511fe0cec0648767019a10342fc85170a46034413b824081a3088c09c813702aa20e45ef40c9867600e4255846d0446001400e80cb0e4e275c5148499026e073204ac05f01de021c134801d00560c3403f8003000a02742cf843707aa03243b98679012a0bba064c01d000a036422182ef03ce13fa05dc617000902961a780a48143076c05087e2814b15942a040a1800a185c048c5bb0052001437782e11012037c07782690122021c0a780cc80bf03bc1348aa68083187c002401d800a007430f8040809f0e5413d4041800a007430c804f010601040d5404f803a001430c892911e20e5c020c0050c4a007201ec619000900de2e18417064230ec2fc401d803a001430b803d006e06aa01ec01d000a185c01b80050dde0b8401e8041129a2492020c0ef007200a406b88f311ae112a01ec0170806084c1348029056a24240278646806f007400fc6210009007601b84df000a03cc53e8923003e017c020803d09ea133401c80ef0ad6004c5cd84c9081a158419e80050bce00e429282a3022a171c1278ba90c2a007435186a9081a104420b86930eea192c4ab8451115a2ba421586cf104a25a4098860e80d303bc04384a11266050201ec923000a179c01c85250546171c27a84cd01e629f45f18897007a1c9420a86950d5a2ea43f1801301de0f44068405f803e00140fd892301e629f426f82130be609a406180418c36001200fc01f006f020c26f401f80820a8c27a84cd000a03cc53e8923001602941568695003e00dc0098039095a001423688f1022a171c01e85270a3225fc241871b020a28ac41c8b72807b087c00285ef054600e408a8a8d0e361c9406581050d32017c32488ad02f204ec163864e806f001423c8038803f010400280f314fa002c156869511e2137c0028389058603cc53e892303f6084c10f8039014a11b401482a3022a171c27a84cd04d21b6c28084ab003e149c28c84c70d7e1c7c4bf8482803f00142f7803908da17945bb871b0e3e032c13d84c701760c84050400b929e248a004c56d11e1001600580090c5a001200cc81f05aa17740a5882702021202002c01f0016002401e800b001218c40418037030e21240a580050032248c41380690d2a0b5440f843502e202e624081470306159c0f4406980d20064002803900160a9c4b386a90cb21a8c325811305e20422034c039095a05c200fc009001618b40058009003e00f62fb87e2803f00640058005001200e400f80090c62002a00fc06903b616ec0fd84cd09ea0e244788827003e01fc34a80b901d61f542b380c9094a136c2788501007a1444078403d88da17b415384150b8617e43b6871f08fe040c0868229082a17b415385c30bf21d9c393864b043a00f4326812b0cea28a404540c98b3a168c5c281b30a960f1a05cc827042101a601787c304d61f8a005c0050032002401c800b00d202e406487e50226097426180e51096098403f8867043e0a4c4a283f70bb62402072c17101ea1b0c07240f58986083c09283f701cb0c5c48040c98172002c03480191012032407f813e81930064002800b00d202e401c80090fca03240b888090fca09a408681030006212c10e88a70f7612a40728637118216ec50287550c961c9c3228673007a04ac0ac808a807b09a400f820702da00f4073830d0faa159c0f481af01e316841e3838f154a0f4a072c54b023103260058069003202e401c800500122024001884b04d2081c2e382f100fe219c39f86a90d4a255c3ab86370b7605c425489db140a14444608043087a13cc27888208173002c034892901061f92034c0050032160c00280190fd22ca42ff889d0012020c31b8530801723cc00580090c6e0064002854311dd0106494805b124900de0c38b9a800b00140b8402f84d209b440340278a0e1ae42754005800a002401b8bc5006e009c00c80370072001400486370b760a8c25487c3030e)) (q (ReplayFast.packedGroup 6 0x207c21a80b88027004400c8923104e010400589290b8a01e40c38039100e007c45f8bd3054e2e6c424821d11461edc176822d0206041c50e80430ce61a5403f801301370fd4045c31711fd01fe008864b14d6022a009c0110bda1cdc3868415043a1b7438987670bf2004c03f8033106a018435886bd04f209ec0e680ad016e2c0c19d834d087e116203fc0110ca21b4c09a835910aa01fc40c84fd06aa25d419d81970e61022e00881350c961bec393808b090e0cec215860d093d01e63f180198016061c5e2800b003e0ac401c8019054618b4460884b101208741f740198022002c5e285c1003e00e42eb8a6f0c5a1eec45388c1109620241fd8a05043a04d400c87550ec21d7c433864b0d5a1b941498a0705da065c4e0883480bf00445a980210e7608ac2b1404385aa207c06384808073004400f8269007a084c01c83ad0ace1f5201cc011003e09a401e8213061a0eb421c809a806f09a401c400b86ce004401b8043045e007c06d80030bb618843db88a3117e0e2447f8b7517a6189419d84331246002c05882ad0fd2109c34a810f043e0b1402f85550e061aec03486dd146a01e410f813b0c8a0b1c3334079802204bc23a80f880d3004437d872705fe16d425c405f8022208c01d82610006007c0a085770afe1d4403c4059803e1f42021c625002200dc06d8043003e18843db88a3117e2124403800b043a2e6c15687e90d2a043c1618c090d621ad435e865913fa00cc09d404384d2189401cc011003e005c01e803b0162084c2d2839100b100de3108386803f007c01b809f11e200dc04f806900520dc401b809f007203bc034811701ea010c151805f00db0044257883d043a1fec09a806c80bf00e401b805e808700a44774037806e078c01c80f30c6e010a048c4090509010e3108043002201a408b82a3107a1fec18b865b0fbd010e00b8011012201a401d82690086084c113843c807301a401c89dc813f01a402480ff0742027c3b540398fae1f8c5e1803900d2024406840db8c421f8a068c03b017901a600f806901c901b603186870ba101a60758069006e03cc036857b01a101b6008831700d901a6034861711e2054406d40f584962a9c537406d868a23bc034814f077e02445398c4d00d903ae3eb806902a21f8431587e280d301a400fc0eb003e2afa075c0f30fad01a603480e581e623ca034c62d006f03cc47840118af2004401b88f0809301a4364403782e203940248011006d01260248170801f09a4109812d0806242407a800e81cb004431488f081a318ac477404983fe0046024808300220e5c0b880d101e600440ac86251245038e04c800c81a305c40088621072d02ae1288b1d06910046008817081330eec20c845080a7015c02940118ad60042029c3c5042e0262024c5790ad61f8c07d89dd00a601243e385c10a76087405587c301ca056406885e10ec21ab4071811709da1f2a072c10d0202049415181c8815702ac0ac8bc28157039405580eb022203dc39e4101807204344fd814681f7014c3f2409f813e0aea071c2a30ba10326080883080a717cc029403d807a005a061c9ed0c25014e0088170809303cc00ec3f10fa1004600880530022185c04b4011981a057406189290c42007400881031096087409f82a3045a1a8c325861f124a038c04e80ef1096055c0a880c915ba0124259815f0285004600880fa82270a8c5a840fd813a03f200ec621003a03ee30f89248187030c30b80db8c32248a068c8d902b616ea061c15d0c2e186c07180ef02a2004400e80c30b960d04068812701f6044c2518419029a162422540c385e2263c10980c28023036c00883d482bb1f9430b87e282b723643fb400582ca00120acc6110009055e1b98004801b00340024155873600120a8c429000905361ad800482930714002401380260da20a3c2d70009050629e80048267200c00241318b220012096c1a3000904ae09980048243048400241298b320012092c2af0009045e08b8004823f2b2c002411d80260d4a08dc551000904661988004822b0ff4002411389960012088c11b0009043626980048213004c18941018916001207fc8cd000903f6468800481ef0ccc00240f596ae0012079cb4f000903c6191800481d70ca400240e589aa0012071c2430009036e32e800481b314d400240d7899e0012069ca71000903460718004819b269c00240cb874e0012064cb21000902f62478004817725c400240b195b60012055c9f1000902862968004813f14cc002409189c6001203fc013064901a62a2800480a3125400240419366001201ec4e5000900ee29c800480730cac002401f89ce001200ec005048626cc413835b0b39004e23b8005803a007c00280130c4a002200ec01f000a025c00e8039010600ec002897b002500ee3f48b29017a2d0c002801f012e00741a8842507b100e6002801f0072025c009801d12521fa4312800a8073001430d8012803f007c009c0130fae00e4009808311e100e600280130c2e23cc01bc0290e99004e0028013012e02ec00980050dde01041704013813e020c077801d007602c401e8923104e004c015c26100fd004e01d809f010600ac00e80b1007a248c3db80390026014435186a90c96196401b834700d212b41c04037807200ac00e809f010600ec05880ef007a004c02886a30196) (ReplayFast.packedGroup 6 0x1af4371832d04f206fc08381cd016a1eca015c0850b75009e008801f01de009c0158837108e209c0198555006e10ac1db883f06f60fe40348754806f20f409e84508067010403885a1077610841e283ab0e660314032402b802204d4010855500e20eec1db8421022a00ac45e802511f900ae27f83c5075601940158025018a278a015c0c50de1009e00080ef0b76048c3fd4017887202fc038400181de00f413480170002293a012c011096a0dec19d83f90eaa215c3258727046a08e461c82b70b6a27240384019801606ac3158013030e00442e2801f0016004c0be801902962aa425b85e10ec21ab4139802517521f1a012c011003e05f425b85e10eaa192c01287610d5a1c9c3e682a70fc2209c232832d0fa21f1c02f8317026a11cc61c87d880331f0c2dd80130016009c29d8018804f007c16d812a803316ec109800b002600f409680190b8a007c0be8059062e004425a85e10eaa192c01287c7002212d42f0875f0dca0a941ce810302161f343eb87d906761914098866116862f2c20c8a208003084c00f80e7078a04cc2d1800103a100662dd811b0f85004e00580130066185c30f801f00f60064015892502920a8c431821f07ca0fe447e802711dd00ae008825d0b8200a40158261014606dc480828906f60fe43aa83e50df61c9c2db85b9097218240cf402b802217040a580731096182c03086b10d4a044a00cc0ef022e032c49288270056006200ec0dd00a61e9a00cc011104e045c45387bb04ba17040a58073109615542af855d0c16168403083c50d6201bc35286bd10ce1cfc149810705da14a442240138016004c30f801d0c3e045c2dd8019006b00444138041007a036400182690242023c09683c50b1a05ba019c00b0129004e30f8012804f01dc006401d8b7600a400c800f805200f400740198c2e2022009c00b0c2e037c2dd400b803e002c00980190f6e228c45f83b30086045c00e8695004e00d447f83f500d6004419d810f043e12c4127813505e600e403181b100661a0c0828430806b002c18b40278032010c0058013003a045c2a98037008e004400e8695022e007c45f84b10676009c1fa83890766228c3db8079011200d403380e101ce012c22c807f0e25012e00881f709620cec013821f076610ac21680710aaa012c39786c10e92126424f85850b5e11d41188521009d012e008804b03ee0ecc25886e5016608a40848521034e1a442c24035802212c41d9833b07ea0154045808d0e5e1d2434b804d0a42024401a4079802223c400e8695022e007c45f84b10676009c1fa8389043e0ecc45187b7013601e438987190e2a1bec34c86e10d9a2d04059831f00fa04240fb804b070614840d3810301a627ec21b409b80220fd419d8055043e0adc073806701161adc3ff40558582015201ac0110cca193c32f803516821b7404d858116b2069a04dc011067612c44768b70812300440f7855b0b09023600884b10676009c008833b07ea0ecc258808d0dba2d0408e86cb0069023600886fb091204e409b8233052d022e00884b10676009c1fa83b30dca1bb45a080b30d9a00d4084865f0cc6148441a80550cca07bc0bc855b027207543a185848113004419d83f5081e104c22b86eb0da2047436e807f8df61c9c1f483ed0b6a2d9203cc011003a1a5408b801f117e12c419d802707ea0e2410f83b311461edc03c807f0d6e1cbc36087490d5602242d485ab09321554038842b08b20bfc07086ff00fa2d1a044c011004e087c45187b7045a042c3248645033a02240708459085610b403888550aaa14842c24089802220d402a87fe80ff0044478801d0d2a045c00f88bf09620cec01383f5005e0e2440383b311461edc37286ed168202cc366831f02120e0c03e80e108b210ac03889fb017610dc02880bd0ade059c350407d802200d4331883500aa193c3ff81ef02f2156c09c866d0d6901e6008833b07ea228c3db840f0826115c37586d1023a1b7437386fb0d5a0bfc2d5828f0216215202ac08900f9011e00c800b0115010e0098019175d00e600882bf0ab62c0a01bc0190fc5007615682d5008e180404880ba803318dc009c00b030e004400c800b0026248c01d80470d2a087c05881170546007c45f88490fc600dc4038bd3173604d400e85a70b5216ac1c58427087205040bb8039056e2e94030403981360044038842b062e23fc19d868905fd0076008821f0546228c3db8b510d46041403f40198016061c0088013022e007c00c85bb117a211c15183fb0fbd00660098019006e002c08b801f0076011c2ff8289105e007441b83ef0fd50076008803b008e20bc2ff8289003e175c08b801d07f628141f787110ebe1e043f887fb0206042c3728ad510461bdc0698645063e19845e5833b014d007600887f5011a1f7a00cc00b030e0044009800b022e1f8401d85ff0512011c00f801d105e00642eb85570e21006601d80b1007a084c2ce843913cd004e008800b003e0bc400c87b7114624a445f89230b8a01e40c38849007208744038bd3054e2e6c09a8013021e2ea45678b7f0d4600cc0f6864b09c2281c06082cd0c9e19a4324401380220064005892300f2061c01c8807003e22fc5e98849026a2e6c10e88a30f6e0bc400986a30d52192c32c8a07056e010c34a8a0b00aa041c03fc6450ce601fa021c011104e))) (q (q (ReplayFast.packedGroup 5 0x61c000857b01920202000c00100ea00040418005000618640d5400589ba0002001c00100b6309a000c003030e00540018013001623c40088009003e22fc00084b1109203bc0718929000e201c0178005015100264788011022e24a41538c0d003e22fc00084b10af6212410e80ef0132047c004814b173604d402e80bd019a035c081822d0d461aa4325865909c219ac0a9400981de201c017845f040e091a000c0111092007c45f88a30f6e0004491880717a600a409a8929181a002418b800f11fe2ea45bf833b0d4607cc0f6864b0e4e138424e84750861003e07780b50132021c00b8436800f1e6c00840038026002c001836d132d000e0088015001e0984001800b01de004c00f8923005206dc00c82b5059e037401f81d9040a085c0a28093000e2f6a00cc261014603bc413801c801f004400f8013117e21240078559096200640f2800b002600540078619125215ec40388f1009203bc00f83a108be0f242254019822e265a007c0110016004c00a884901de007c45f88a30f6e248c0148929181a0a9c00c800f100e2f4c5cd813516fe2ea456781f30d4600c432587cf014900660088923005224a41538c0d10920874077801f117e228c3db80350082209c4038bd31736006434a82ab00de207c15b82d105a60f1403084ff0d620d0c352818b045a040c0dc401980220a9c2f3821d18120b0c35886a50d7a0bb439f884504f61c3408381cd015a02bc4168b03067610ea00ac7e30027004c0c3800b0032004c00a8023006629bc01c8317006d00e60058013003203bc00a884b01c620f201bc5c101de007c01b81170546038c03640378022230403988091202155409a80248067002c0098019002a063413480230af603bc00f86c5061a1ef421082ca8047007c03d80010b8229bc011802b109600a4423402b802204d40108555004a009e18b8901005223f2011c5bb0052202200ac00b0032004c2e2862b002203bc00f80010bae29bc00a8023106e1fac38e8317107e004442388330f120a941bd83f90ec220f41f286ad0d16021c04c85b705da1ccc0d6873b09f62b9a011c011000229bc00a801f0bae008c2dd80b50022007c2eb80230fe21e043fa82a501de1fec18b808701321ff437b837b06760fe405084390eaa1d7c1ce8071004a1bec3728103021610ac09c805107da2ef42184023802208741528ba916fe04d4010810f0fbe1a8c0e381f30156192c011806101820114333836b0a060f7c33d401581de009c16f80e707ce00ac4238015078a00dc0dd402b8022009c16f83e705aa20bc15b82a7003e00042eb85f3005604d4010806113c21ac435a85ed0d4a) (ReplayFast.packedGroup 4 0x25c13883d5074a10dc21c850f05ba06240c280ed06fa25e434f400780020014001809d0012002c4918129012e00f400380bd019a0f5421c801b005a058c0ca40098006027400680090c7200042e080130006002412d832f02a2003c03d86ef00560c02009c003013a0034004863900120604000800500060cbc04e8009007a004c08183d507ae033400b862f1096099410185690035005e000801100060cbc0a885c10012096c2e486a50eae003c03d837b0dde009a007c62f0013000c1cb8001110618ac0008883065e003c0088001000605444378883001209742e08021026a155430b8317004a21da004c009002b000c1cb40098002220c3f780090c56004e000832f007a001a004c00111060024007c8310c2e061a004c0110002040c5938883001212d41ce861707f20352003c0fd00070004003800b00062e0a003c0010016001c0018929012e248c2e780b1007605542138425087203c428783cf007a003c1598281031e01c418b844f00ae0864074400f8002002c00180071252025c49180b1084e00ec21c850f01e2173c2a481a9030e033a001c6370c760004197800b000e220c3108002801700040614009800203cc43740078c6a000432a4005800e001431781ab000a18ec003c00513da1f8a002c0010f95000e00086131102)) (q (ReplayFast.packedGroup 1 0x4400180090016220404b892302a222fc003880717a600140f88b7f00d500160008009012e061c000800500060274004800b124604a408c800702a2) (ReplayFast.packedGroup 0 0xc0008454800700540008009001624a444086330002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h14 h26 h64 h108 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3993,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1213,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z386,Z4076,Z386,Z386⟩,Z1475,Z2564,Z3488⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4145,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1643,(R u37 Z2712 37),Z3722⟩,⟨(R Z1049 u5 5),(R u101 (R Z1904 u69 69) 101),(R u64 Z2868 64),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2367,(R u64 Z3270 64)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4096,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R u26 Z1513 26),Z2639,Z3550⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,Z1724,Z2769,Z3780⟩,⟨Z1097,(R u37 (R u7 Z1971 7) 37),(R Z2909 u128 128),(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z186,Z4043,Z186,Z186⟩,(R Z1367 u59 59),Z2409,(R u64 Z3289 64)⟩,⟨⟨(R u7 Z722 7),Z4112,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1565,Z2661,Z3595⟩,⟨Z950,Z1813,Z2794,Z3825⟩,⟨Z1129,Z2055,(R u57 (R u26 Z2950 26) 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1426,Z2476,Z3352⟩,⟨⟨(R u14 Z773 14),Z4129,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1592,Z2684,Z3654⟩,⟨Z1005,(R Z1866 u108 108),Z2829,Z3864⟩,⟨(R u71 Z1171 71),Z2175,(R Z3076 u59 59),(R Z3956 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,(R u101 Z2311 101),(R u64 Z3219 64)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1500,Z2579,Z3514⟩,⟨⟨Z868,Z4149,Z868,Z868⟩,(R Z1655 u128 128),(R u101 Z2729 101),Z3729⟩,⟨Z1056,(R u37 Z1911 37),Z2888,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 (R u10 Z1302 10) 26),(R Z2380 u78 78),(R u64 Z3274 64)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4100,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R u14 Z1520 14),Z2649,Z3568⟩,⟨⟨(R Z915 u90 90),Z4165,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1750,Z2773,Z3786⟩,⟨Z1104,(R u101 (R u71 Z1997 71) 101),(R u57 Z2916 57),Z3925⟩⟩,⟨⟨⟨Z190,Z4047,Z190,Z190⟩,(R Z1388 u89 89),Z2415,Z3321⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1571,Z2665,Z3619⟩,⟨Z969,Z1820,Z2798,Z3831⟩,⟨(R u7 Z1141 7),Z2060,(R u123 (R u121 Z3026 121) 123),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4064,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1437,(R (R Z2486 u108 108) u128 128),Z3385⟩,⟨⟨Z794,(R Z4133 u42 42),Z794,Z794⟩,Z1598,Z2688,Z3663⟩,⟨Z1015,(R u37 Z1875 37),Z2836,Z3874⟩,⟨Z1177,(R Z2191 u59 59),(R u57 Z3110 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1225,(R u14 Z2339 14),(R u123 Z3256 123)⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,(R u26 Z1505 26),(R (R Z2589 u113 113) u122 122),Z3528⟩,⟨⟨Z877,Z4153,Z877,Z877⟩,Z1659,Z2753,Z3757⟩,⟨Z1067,(R u101 Z1933 101),Z2895,Z3909⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,Z1346,Z2386,(R u64 Z3278 64)⟩,⟨⟨Z637,Z4104,Z637,Z637⟩,Z1541,Z2653,Z3574⟩,⟨Z922,Z1758,Z2783,Z3792⟩,⟨Z1113,Z2022,(R u57 Z2924 57),Z3930⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4052,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u26 Z1398 26),Z2432,Z3327⟩,⟨⟨(R u71 Z745 71),Z4120,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,Z2675,Z3635⟩,⟨Z992,Z1833,Z2804,Z3839⟩,⟨(R u7 Z1148 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u123 (R u121 Z3036 121) 123),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4068,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1442 u90 90),(R u57 Z2497 57),Z3397⟩,⟨⟨Z804,(R Z4137 u42 42),Z804,Z804⟩,Z1606,Z2692,Z3674⟩,⟨Z1019,(R u101 Z1890 101),Z2843,Z3880⟩,⟨Z1193,(R u123 Z2215 123),(R u57 Z3123 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1229,Z2356,(R u64 Z3266 64)⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,Z1509,(R Z2615 u59 59),Z3534⟩,⟨⟨Z891,Z4157,Z891,Z891⟩,(R u37 (R u1 Z1678 1) 37),Z2760,Z3764⟩,⟨(R Z1075 u69 69),(R u101 Z1939 101),Z2904,Z3915⟩⟩,⟨⟨⟨Z181,Z4039,Z181,Z181⟩,(R Z1363 u59 59),Z2395,(R u64 Z3282 64)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4108,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1554,Z2657,Z3579⟩,⟨Z935,Z1765,Z2790,Z3820⟩,⟨Z1124,Z2048,(R u57 Z2928 57),Z3934⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4056 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u26 Z1405 26),Z2457,Z3335⟩,⟨⟨(R u71 Z751 71),Z4125,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1585,Z2679,Z3647⟩,⟨Z999,Z1844,Z2811,Z3860⟩,⟨(R u71 Z1163 71),(R (R (R Z2168 u74 74) u105 105) u122 122),(R u123 (R u121 Z3040 121) 123),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4072,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1469,Z2547,Z3455⟩,⟨⟨Z833,Z4141,Z833,Z833⟩,Z1634,Z2698,Z3706⟩,⟨Z1025,(R u101 Z1896 101),Z2858,Z3888⟩,⟨Z1200,Z2231,Z3183,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R u37 Z2285 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4077,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1495 u89 89) u125 125),Z2565,Z3508⟩,⟨⟨Z864,Z4146,Z864,Z864⟩,Z1644,(R u37 Z2714 37),Z3724⟩,⟨Z1051,Z1905,(R u64 Z2874 64),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),Z2369,(R u64 Z3271 64)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4097,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R u26 (R u14 Z1517 14) 26),(R Z2643 u113 113),Z3563⟩,⟨⟨Z906,Z4162,Z906,Z906⟩,(R (R Z1734 u2 2) u42 42),Z2770,Z3782⟩,⟨Z1098,(R u37 (R u7 Z1973 7) 37),(R Z2910 u128 128),(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z187,Z4044,Z187,Z187⟩,(R u123 Z1374 123),Z2411,Z3317⟩,⟨⟨(R u7 Z723 7),Z4113,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1566,Z2662,Z3596⟩,⟨Z964,Z1814,Z2795,Z3826⟩,⟨(R u7 Z1135 7),Z2056,(R u57 Z2951 57),(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4061,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1427,(R (R Z2482 u108 108) u128 128),Z3353⟩,⟨⟨(R u14 Z774 14),Z4130,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1594,Z2685,Z3656⟩,⟨Z1007,(R Z1868 u108 108),Z2830,Z3866⟩,⟨(R u71 Z1172 71),Z2179,(R u123 Z3087 123),(R Z3957 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1222,(R u101 Z2317 101),(R u64 Z3220 64)⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4083,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,(R u26 Z1501 26),Z2583,Z3515⟩,⟨⟨(R u26 Z869 26),Z4150,(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z1656 u128 128),(R u101 Z2736 101),Z3752⟩,⟨Z1058,(R u37 Z1913 37),Z2889,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 (R u10 Z1305 10) 26),Z2382,(R u64 Z3275 64)⟩,⟨⟨Z599,Z4101,Z599,Z599⟩,Z1528,Z2650,Z3569⟩,⟨⟨Z917,Z4166,Z917,Z917⟩,Z1752,Z2776,Z3787⟩,⟨Z1106,(R u101 (R u71 Z1999 71) 101),(R u57 Z2917 57),Z3926⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4048,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1394,Z2418,Z3322⟩,⟨⟨(R u71 Z739 71),Z4117,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1572,Z2666,Z3620⟩,⟨Z970,Z1822,Z2799,Z3833⟩,⟨(R u7 Z1143 7),Z2061,(R u123 (R u121 Z3027 121) 123),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4065,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1438,(R (R Z2487 u108 108) u128 128),Z3386⟩,⟨⟨Z801,(R Z4134 u42 42),Z801,Z801⟩,Z1600,Z2689,Z3665⟩,⟨Z1016,(R u37 Z1885 37),Z2837,Z3875⟩,⟨Z1182,(R Z2194 u59 59),(R u57 Z3111 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4003,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1226,(R u14 Z2344 14),Z3257⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u26 (R u14 Z1506 14) 26),(R (R Z2591 u113 113) u122 122),Z3530⟩,⟨⟨(R u26 Z879 26),Z4154,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u37 (R u1 Z1666 1) 37),Z2754,Z3758⟩,⟨(R Z1070 u69 69),(R u101 Z1934 101),Z2897,Z3910⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,Z1349,Z2388,(R u64 Z3279 64)⟩,⟨⟨Z644,(R Z4105 u42 42),Z644,Z644⟩,(R (R Z1547 u78 78) u90 90),Z2654,Z3575⟩,⟨Z924,Z1760,Z2784,Z3805⟩,⟨Z1120,Z2028,(R u57 Z2925 57),Z3931⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4053,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1399,Z2434,Z3328⟩,⟨⟨(R u71 Z746 71),Z4121,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,Z2676,Z3641⟩,⟨Z994,Z1839,Z2805,Z3854⟩,⟨(R u7 Z1149 7),(R (R (R Z2165 u74 74) u105 105) u108 108),(R u123 (R u121 Z3037 121) 123),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4069,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1444 u90 90),(R u57 Z2499 57),Z3424⟩,⟨⟨Z811,(R Z4138 u42 42),Z811,Z811⟩,Z1608,Z2693,Z3675⟩,⟨Z1021,(R u101 Z1891 101),Z2847,Z3881⟩,⟨Z1194,(R (R Z2218 u105 105) u108 108),Z3158,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1231,Z2358,(R u64 Z3267 64)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,(R u14 Z1510 14),(R Z2616 u59 59),Z3536⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,(R u101 (R u65 Z1692 65) 101),Z2762,Z3775⟩,⟨Z1076,(R u101 Z1941 101),(R Z2906 u128 128),Z3916⟩⟩,⟨⟨⟨Z182,Z4040,Z182,Z182⟩,(R Z1364 u59 59),Z2404,(R u64 Z3283 64)⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4109,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1558,Z2658,Z3589⟩,⟨Z945,Z1773,Z2791,Z3821⟩,⟨Z1125,Z2051,(R (R u57 Z2929 57) u59 59),Z3935⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4057,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u26 Z1407 26),Z2463,Z3339⟩,⟨⟨Z754,Z4126,Z754,Z754⟩,Z1586,Z2680,Z3651⟩,⟨Z1001,Z1845,Z2813,Z3861⟩,⟨(R u71 Z1165 71),(R (R (R Z2169 u74 74) u108 108) u122 122),(R u123 (R u121 Z3041 121) 123),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4073,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1470,Z2548,Z3463⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1635,Z2700,Z3716⟩,⟨Z1028,(R u101 Z1898 101),Z2859,Z3892⟩,⟨Z1206,Z2240,Z3204,(R Z3990 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1217,(R u37 Z2290 37),Z3211⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4078,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,(R (R Z1496 u89 89) u125 125),Z2566,Z3509⟩,⟨⟨Z865,Z4147,Z865,Z865⟩,Z1646,(R u37 Z2716 37),Z3725⟩,⟨Z1053,(R u37 Z1908 37),Z2882,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1250 57),Z2372,(R u64 Z3272 64)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4098,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R u26 Z1518 26),Z2647,Z3564⟩,⟨⟨Z909,Z4163,Z909,Z909⟩,(R (R Z1737 u2 2) u42 42),Z2771,Z3783⟩,⟨Z1101,(R u37 (R u7 Z1974 7) 37),(R Z2911 u128 128),Z3923⟩⟩,⟨⟨⟨Z188,Z4045,Z188,Z188⟩,Z1384,Z2412,Z3319⟩,⟨⟨Z728,(R Z4114 u42 42),Z728,Z728⟩,Z1568,Z2663,Z3610⟩,⟨Z966,Z1817,Z2796,Z3827⟩,⟨(R u7 Z1137 7),Z2057,(R u57 (R u26 Z2953 26) 57),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4062,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1428,(R (R Z2484 u108 108) u128 128),Z3382⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,Z1595,Z2686,Z3658⟩,⟨Z1008,(R Z1869 u108 108),Z2833,Z3868⟩,⟨(R u71 Z1174 71),Z2181,(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z3958 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1223,Z2329,Z3226⟩,⟨⟨Z520,(R Z4085 u42 42),Z520,Z520⟩,Z1502,Z2586,Z3521⟩,⟨⟨(R u26 Z873 26),Z4151,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1657 u128 128),(R u101 Z2742 101),Z3753⟩,⟨Z1062,Z1931,Z2891,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z1310 26),Z2383,(R u64 Z3276 64)⟩,⟨⟨(R u14 Z602 14),Z4102,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1530,Z2651,Z3570⟩,⟨⟨Z919,Z4167,Z919,Z919⟩,Z1753,Z2780,Z3789⟩,⟨Z1107,(R u101 (R u71 Z2000 71) 101),(R u57 Z2918 57),Z3927⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4049,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u26 Z1395 26),Z2420,Z3323⟩,⟨⟨(R u71 Z740 71),Z4118,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1577,Z2667,Z3632⟩,⟨Z973,Z1825,Z2801,Z3835⟩,⟨(R u7 Z1145 7),(R u57 Z2076 57),(R u123 (R u121 Z3028 121) 123),(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1439,(R u57 Z2490 57),Z3388⟩,⟨⟨Z802,(R Z4135 u42 42),Z802,Z802⟩,Z1604,Z2690,Z3668⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),Z2839,Z3876⟩,⟨Z1183,(R Z2195 u59 59),(R u57 Z3112 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1227,(R u14 Z2345 14),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R u26 Z1507 26),(R (R Z2592 u113 113) u122 122),Z3531⟩,⟨⟨(R u26 Z882 26),Z4155,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u37 (R u1 Z1672 1) 37),Z2757,Z3760⟩,⟨(R Z1072 u69 69),(R u101 Z1936 101),Z2898,Z3913⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4037,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1355,Z2389,(R u64 Z3280 64)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4106,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R (R Z1551 u78 78) u90 90),Z2655,Z3577⟩,⟨Z926,Z1761,Z2786,Z3809⟩,⟨Z1122,Z2029,(R u57 Z2926 57),Z3932⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4054,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1401,Z2435,Z3331⟩,⟨⟨(R u71 Z748 71),Z4123,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,Z2677,Z3644⟩,⟨Z995,Z1842,Z2806,Z3858⟩,⟨Z1151,(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),(R u123 (R u121 Z3038 121) 123),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4070 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1447,(R u57 Z2503 57),Z3427⟩,⟨⟨(R u1 Z814 1),(R Z4139 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1627,Z2696,Z3689⟩,⟨Z1022,(R u101 Z1892 101),Z2855,Z3883⟩,⟨Z1195,Z2228,(R u64 Z3160 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4008 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2361,(R u64 Z3268 64)⟩,⟨⟨Z589,Z4094,Z589,Z589⟩,(R u26 Z1511 26),(R Z2618 u59 59),Z3540⟩,⟨⟨Z897,Z4159,Z897,Z897⟩,(R u101 (R u65 Z1698 65) 101),Z2764,Z3776⟩,⟨Z1077,Z1957,(R Z2907 u128 128),Z3919⟩⟩,⟨⟨⟨Z184,(R Z4041 u42 42),Z184,Z184⟩,(R Z1365 u59 59),Z2406,(R u64 Z3284 64)⟩,⟨⟨(R u14 Z676 14),Z4110,(R u14 Z676 14),(R u14 Z676 14)⟩,Z1560,Z2659,Z3591⟩,⟨Z947,Z1787,Z2792,Z3823⟩,⟨Z1126,Z2053,(R u57 Z2947 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4058,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u26 Z1409 26),Z2465,Z3341⟩,⟨⟨Z758,Z4127,Z758,Z758⟩,Z1588,Z2681,Z3652⟩,⟨Z1002,Z1860,Z2817,Z3862⟩,⟨(R u71 Z1167 71),Z2170,Z3052,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4074,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1471,Z2562,Z3477⟩,⟨⟨(R u65 Z843 65),Z4143,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1637,(R u37 Z2703 37),Z3719⟩,⟨Z1032,(R u101 Z1899 101),Z2863,(R Z3895 u12 12)⟩,⟨Z1210,(R (R Z2245 u12 12) u42 42),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1219,(R u101 Z2304 101),(R u64 Z3215 64)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,(R (R Z1499 u89 89) u125 125),Z2567,Z3512⟩,⟨⟨(R u26 Z866 26),Z4148,(R u26 Z866 26),(R u26 Z866 26)⟩,(R Z1654 u128 128),Z2722,Z3726⟩,⟨Z1054,(R u37 Z1910 37),Z2886,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),(R Z2379 u78 78),(R u64 Z3273 64)⟩,⟨⟨(R Z597 u108 108),Z4099,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u26 (R u14 Z1519 14) 26),Z2648,Z3566⟩,⟨⟨(R Z911 u90 90),Z4164,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1749,Z2772,Z3784⟩,⟨Z1102,(R u101 (R u71 Z1988 71) 101),(R u57 Z2915 57),Z3924⟩⟩,⟨⟨⟨Z189,Z4046,Z189,Z189⟩,(R u123 Z1386 123),Z2414,Z3320⟩,⟨⟨(R u71 Z733 71),(R Z4115 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1569,Z2664,Z3613⟩,⟨Z967,Z1818,Z2797,Z3830⟩,⟨(R u7 Z1139 7),Z2059,(R u57 (R u26 Z2955 26) 57),(R Z3943 u12 12)⟩⟩,⟨⟨⟨Z334,Z4063,Z334,Z334⟩,Z1430,(R Z2485 u128 128),Z3384⟩,⟨⟨Z791,(R Z4132 u42 42),Z791,Z791⟩,Z1597,Z2687,Z3660⟩,⟨Z1009,(R Z1870 u108 108),Z2834,Z3873⟩,⟨(R u71 Z1175 71),Z2185,(R u57 Z3106 57),(R Z3959 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1224,(R u14 Z2333 14),(R Z3237 u59 59)⟩,⟨⟨Z522,(R Z4086 u42 42),Z522,Z522⟩,Z1504,(R (R Z2588 u113 113) u122 122),Z3524⟩,⟨⟨(R u26 Z875 26),Z4152,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z1658 u128 128),(R (R Z2748 u113 113) u125 125),Z3756⟩,⟨Z1064,(R u101 Z1932 101),Z2892,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1341,Z2385,(R u64 Z3277 64)⟩,⟨⟨(R u14 Z609 14),Z4103,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1535,Z2652,Z3572⟩,⟨Z921,Z1755,Z2781,Z3791⟩,⟨Z1111,Z2011,(R u57 Z2923 57),Z3928⟩⟩,⟨⟨⟨Z289,Z4050,Z289,Z289⟩,(R u26 Z1396 26),Z2430,Z3325⟩,⟨⟨(R u71 Z742 71),Z4119,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1580,Z2674,Z3633⟩,⟨Z991,Z1827,Z2803,Z3837⟩,⟨(R u7 Z1146 7),(R (R Z2086 u9 9) u42 42),(R u123 (R u121 Z3029 121) 123),(R Z3947 u12 12)⟩⟩,⟨⟨⟨Z360,Z4067,Z360,Z360⟩,Z1440,(R u57 Z2493 57),Z3390⟩,⟨⟨Z803,(R Z4136 u42 42),Z803,Z803⟩,Z1605,Z2691,Z3670⟩,⟨Z1018,(R u101 Z1889 101),Z2841,Z3877⟩,⟨Z1186,Z2214,(R u57 Z3118 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1228,(R u14 Z2349 14),(R u64 Z3265 64)⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,(R u14 Z1508 14),Z2594,Z3533⟩,⟨⟨(R Z887 u2 2),Z4156,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u37 (R u1 Z1677 1) 37),Z2758,Z3763⟩,⟨(R Z1073 u69 69),(R u101 Z1937 101),Z2901,Z3914⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4038,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1358,Z2392,(R u64 Z3281 64)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4107,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1553,Z2656,Z3578⟩,⟨Z932,Z1763,Z2788,Z3813⟩,⟨Z1123,Z2035,(R u57 Z2927 57),Z3933⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1403,(R u64 Z2438 64),Z3333⟩,⟨⟨(R u71 Z749 71),Z4124,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1584,Z2678,Z3645⟩,⟨Z996,Z1843,Z2807,Z3859⟩,⟨(R u71 Z1158 71),(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),(R u123 (R u121 Z3039 121) 123),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1468,Z2541,Z3430⟩,⟨⟨(R u1 Z823 1),Z4140,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1633,Z2697,Z3699⟩,⟨Z1023,(R u101 Z1895 101),Z2857,Z3884⟩,⟨Z1198,Z2229,(R u64 Z3173 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4009,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2366,(R u64 Z3269 64)⟩,⟨⟨(R Z593 u74 74),Z4095,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u26 (R u14 Z1512 14) 26),(R Z2619 u59 59),Z3545⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,Z1712,Z2766,Z3778⟩,⟨Z1083,(R u37 (R u7 Z1962 7) 37),Z2908,Z3920⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R Z1366 u59 59),Z2408,(R u64 Z3288 64)⟩,⟨⟨(R u7 Z716 7),Z4111,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1564,Z2660,Z3593⟩,⟨Z948,Z1788,Z2793,Z3824⟩,⟨Z1128,Z2054,(R u57 Z2948 57),Z3937⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1425,Z2470,Z3351⟩,⟨⟨(R u14 Z762 14),Z4128,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1589,Z2682,Z3653⟩,⟨Z1004,(R Z1865 u108 108),Z2824,Z3863⟩,⟨(R u71 Z1169 71),Z2174,(R u64 Z3064 64),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4075,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1472,Z2563,Z3486⟩,⟨⟨(R u65 Z849 65),Z4144,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1640,(R u37 Z2710 37),Z3721⟩,⟨(R Z1046 u5 5),(R u101 Z1901 101),(R u64 Z2867 64),(R Z3896 u12 12)⟩,⟨Z1212,(R (R Z2249 u12 12) u42 42),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
