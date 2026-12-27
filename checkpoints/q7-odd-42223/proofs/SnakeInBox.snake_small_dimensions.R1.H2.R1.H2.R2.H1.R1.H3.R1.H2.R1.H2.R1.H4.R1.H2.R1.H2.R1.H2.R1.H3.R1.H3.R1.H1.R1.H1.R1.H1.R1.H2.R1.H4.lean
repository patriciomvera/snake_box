import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 56630687899719) (lf 62129722662989)) (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 62127843418185) (lf 141303956185273)) (node (node (lf 119307280490633) (lf 136351656640566) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 1843421) (lf 3547567)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 131407143297191) (lf 3195197))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 128106595147973) (lf 15906676909)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 62125695672361) (lf 8855446076609906966672) (lf 140753327849660)) (node (node (lf 51129237069845) (lf 12885549120) (lf 51129237069845) (lf 51129237069845)) (lf 16711622809) (lf 69825364418591) (lf 3358995)) (node (lf 123708011454617) (lf 106115691372719) (lf 66527500754985) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318601250) (lf 1695949) (lf 140203907735787)) (node (node (lf 10268876933) (lf 11274993704) (lf 10268876933) (lf 10268876933)) (lf 132503030833321) (lf 1540279456911376406) (lf 140203706269886)) (node (node (lf 4228128799) (lf 16107044931) (lf 4228128799) (lf 4228128799)) (lf 104466155389082) (lf 141302345490649) (lf 3522847)) (node (lf 24741763391493) (lf 11806208975238779502624) (lf 136905372803303) (lf 3539287))) (node (node (node (lf 9887797112474236461060) (lf 15436144742) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307602444) (lf 15906480325) (lf 141303419363565)) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12617973908) (lf 15101272217) (lf 141303956250849)) (node (node (lf 14966841503) (lf 15301640271) (lf 14966841503) (lf 14966841503)) (lf 12953559213) (lf 129757943210180) (lf 3195179)) (node (lf 11611185285) (lf 565315) (lf 9150666052579048063144) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 113263121064070) (lf 132507057873125)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 53331750363153) (lf 140754200363192)) (node (node (lf 7969822190145161576596) (lf 109963645616186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622839) (lf 15101304989) (lf 3227913)) (node (node (lf 106113677910173) (lf 139653010145376) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148527) (lf 127558852591782) (lf 3408193))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 101716705222823) (lf 128107668906121) (lf 1957999)) (node (node (lf 14027202705) (lf 126454307012636) (lf 14027202705) (lf 14027202705)) (lf 35737416572945) (lf 1810629) (lf 69826438225983)) (node (node (lf 51131384569877) (lf 125357211287616) (lf 51131384569877) (lf 51131384569877)) (lf 136901614182553) (lf 139652943691934) (lf 3211543)) (node (lf 8265006124671624773776) (lf 140200686117023) (lf 62129454227497) (lf 3162443))) (node (node (node (lf 92919001325701) (lf 13422362631) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 10537312389) (lf 131952670539816) (lf 10537312389) (lf 10537312389)) (lf 132503030800529) (lf 53332287348809) (lf 17249067201)) (node (node (lf 6375596055) (lf 13893173320) (lf 6375596055) (lf 6375596055)) (lf 33539064438813) (lf 9445746397716005191888) (lf 3178789)) (node (lf 95119098552483) (lf 1441187619047604256) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 16644104312) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739076749) (lf 8707854109071898083468) (lf 132507057856721)) (node (node (lf 1253401) (lf 139649520484396) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 136904298930377) (lf 9482770504547611443392)) (node (node (lf 53328528793629) (lf 16107044943) (lf 53328528793629) (lf 53328528793629)) (lf 12953559213) (lf 129757741613220) (lf 3178801)) (node (lf 8412490009117514285188) (lf 55530236715013) (lf 9150666052578913616040) (lf 3506535)))) (node (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (lf 57727649128487) (lf 44535120453641) (lf 130307900350637)) (node (node (lf 3288604689) (lf 92369446043676) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 101553901283135817486237712) (lf 1153058409375531192)) (node (node (lf 32437673631771) (lf 123157785346106) (lf 32437673631771) (lf 32437673631771)) (lf 101717107875993) (lf 14832738461) (lf 3244301)) (node (node (lf 123708011454623) (lf 139653278580836) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 62129454243941) (lf 3522881))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 69826572574823)) (node (node (lf 1234000593027235859) (lf 94569274638376) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 91880723694654925561987088) (lf 14832836757) (lf 1720444884026638398)) (node (node (lf 121506572230805) (lf 139650862661696) (lf 121506572230805) (lf 121506572230805)) (lf 1414164371881812010) (lf 53332555735073) (lf 3473689)) (node (lf 2886000675) (lf 140200551866527) (lf 66528037642313) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 1105999) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 5436448781) (lf 1974385)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320592) (lf 48934106505241) (lf 141304358904033)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 9445746397715736690848) (lf 3309863)) (node (lf 125905692565667) (lf 141300197695665) (lf 132506789388457) (lf 3490145))) (node (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 8707709974640019669132) (lf 778319) (lf 8892402629997261095088)) (node (node (lf 10330573015638421454868) (lf 109963377180726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 170427993604118) (lf 1117015867454455960) (lf 3227907)) (node (node (lf 18143888220177) (lf 17046683727) (lf 18143888220177) (lf 18143888220177)) (lf 1548445) (lf 57731273252903) (lf 3424567)) (node (lf 30239724216359) (lf 125907840344261) (lf 1630363545496281130) (lf 3211631)))) (node (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 99135754527523827993837576) (lf 132507057823917)) (node (node (lf 9731940489) (lf 105563585773596) (lf 9731940489) (lf 9731940489)) (lf 62125695688745) (lf 132506252353737) (lf 15906611389)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 12953526425) (lf 69825498701911) (lf 3260687)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405495) (lf 66528037642343) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 11543830572) (lf 40133852209157) (lf 40133852209157)) (lf 32438747504683) (lf 745551) (lf 69826438291503)) (node (node (lf 1243008891726479364) (lf 11274838056) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751783081) (lf 52232775720983) (lf 140754603065534)) (node (node (lf 8117414155484147122316) (lf 704579) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 104466222637226) (lf 12986944728738332016672) (lf 3277083)) (node (lf 11476983971) (lf 9371810785588751483038) (lf 132506789404901) (lf 3408215))) (node (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (lf 33538393350181) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 47832447000599) (lf 11543371820) (lf 47832447000599) (lf 47832447000599)) (lf 12416491669) (lf 66526963769369) (lf 17249018049)) (node (node (lf 12819095707) (lf 704591) (lf 12819095707) (lf 12819095707)) (lf 1548475) (lf 13134568226422339960868) (lf 3457321)) (node (lf 125905692598437) (lf 9445602264933595545760) (lf 136905372803273) (lf 3391845))) (node (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 1827023) (lf 991333)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 1810525) (lf 3326211)) (node (node (lf 53328528777233) (lf 15435874390) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244527) (lf 1612345848116068390) (lf 3359035)) (node (lf 56628540203047) (lf 15369609413) (lf 130857723322538) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 62129722662957)) (node (node (lf 1695903) (lf 10201251864) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 62128917192781) (lf 141303956054201)) (node (node (lf 119309428072601) (lf 139650191573046) (lf 119309428072601) (lf 119309428072601)) (lf 12953526455) (lf 15101304989) (lf 3383707)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 130857454854342) (lf 3277119))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 119310502125705) (lf 130307497500845)) (node (node (lf 14026940553) (lf 10469687324) (lf 14026940553) (lf 14026940553)) (lf 35737416605713) (lf 1810649) (lf 15839494332)) (node (node (lf 33537319477269) (lf 13893107776) (lf 33537319477269) (lf 33537319477269)) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3391763)) (node (lf 123708011454609) (lf 106115691372703) (lf 57731273269289) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 12885426183) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 1925325) (lf 140203907735783)) (node (node (lf 10268876933) (lf 123156577386536) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 12617996333166656798742) (lf 17249067257)) (node (node (lf 6375612447) (lf 16643981379) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 123710025179297) (lf 3178785)) (node (lf 55528357437477) (lf 1441187619047702576) (lf 132506789404873) (lf 3391835))) (node (node (node (lf 95118293049477) (lf 16107044871) (lf 95118293049477) (lf 95118293049477)) (lf 130304007577771) (lf 13758931085) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 126455380754476) (lf 100615985504407) (lf 100615985504407)) (lf 12349374612) (lf 16711885001) (lf 141303956250817)) (node (node (lf 1318945) (lf 15302516836) (lf 1318945) (lf 1318945)) (lf 12953559197) (lf 129757943210148) (lf 3309867)) (node (lf 15369347237) (lf 581699) (lf 8855486620552901755048) (lf 3359079)))) (node (node (node (node (lf 10872733828) (lf 3408249) (lf 10872733828) (lf 10872733828)) (lf 8486285992611741450374) (lf 1035941177416278150) (lf 16175177963)) (node (node (lf 2214731785) (lf 131951596797976) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 62127843385361) (lf 140754200232120)) (node (node (lf 7969822186296669536392) (lf 12482895930) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 1810637) (lf 3326217)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 1071984270166769830) (lf 3440961))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 8560262142083443769540) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 1810581) (lf 210015244632158)) (node (node (lf 85837127663781805736280084) (lf 126456722931776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433495704) (lf 1843297) (lf 3326231)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 66527500738633) (lf 3195211))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 102816082649251) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 1286293) (lf 136350717116456) (lf 1286293) (lf 1286293)) (lf 132504104607889) (lf 66526963769431) (lf 141304358969585)) (node (node (lf 6375858207) (lf 13422477384) (lf 6375858207) (lf 6375858207)) (lf 35738221912093) (lf 8302034753247350751392) (lf 3195173)) (node (lf 11342749859) (lf 1441187618913386528) (lf 128108608430249) (lf 3375457))) (node (node (node (lf 918828891648401540) (lf 17046683655) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936768500368374268044) (lf 1695823) (lf 132507057856689)) (node (node (lf 13745439023113) (lf 102266795671606) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 123709622395033) (lf 3162371)) (node (node (lf 35736342749209) (lf 16107823216) (lf 35736342749209) (lf 35736342749209)) (lf 12953559197) (lf 1062977070777794724) (lf 3309873)) (node (lf 1368103) (lf 11953832472922519257092) (lf 1925227) (lf 3539303)))) (node (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 44535120437257) (lf 15906726061)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 123709085556937) (lf 17248919773)) (node (node (lf 32437539397651) (lf 125356808634426) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 1826911) (lf 3162383)) (node (node (lf 88521223381137) (lf 131956831289446) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672815) (lf 66527500755045) (lf 3547567))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 14564237461) (lf 1720444884026638398)) (node (node (lf 121506572230797) (lf 13422362691) (lf 121506572230797) (lf 121506572230797)) (lf 1414164371881811994) (lf 12986944728738600517712) (lf 3490073)) (node (lf 1306066984232058915) (lf 140200551833775) (lf 66528037642281) (lf 3244369))) (node (node (node (lf 6198790635083801870468) (lf 1695879) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 6241755205) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497287824) (lf 66526426882073) (lf 141304358772929)) (node (node (lf 12819112095) (lf 131954818023496) (lf 12819112095) (lf 12819112095)) (lf 12953559227) (lf 9445746396616225063072) (lf 3375401)) (node (lf 15369281699) (lf 141300197695649) (lf 136904835899593) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 909391) (lf 9445818464107209818288)) (node (node (lf 10330573011789929414664) (lf 12214460470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1396149973036613654) (lf 6376104027) (lf 3252619)) (node (node (lf 35736342732825) (lf 17047347326) (lf 35736342732825) (lf 35736342732825)) (lf 12684992669) (lf 61029808136231) (lf 3473719)) (node (lf 56628003282983) (lf 15369576645) (lf 16040960235) (lf 3285391)))) (node (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 89464347790445215167578120) (lf 99135754527527676485877768) (lf 16175177933)) (node (node (lf 10805715085) (lf 10469531676) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 123709085524113) (lf 17181802716)) (node (node (lf 10604478619) (lf 139650460008506) (lf 10604478619) (lf 10604478619)) (lf 16711688377) (lf 53332690001951) (lf 3293455)) (node (node (lf 123705863938193) (lf 139654083887216) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405487) (lf 62129454243913) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 12214255623) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 876623) (lf 110620845065368920025317422)) (node (node (lf 86321931657349) (lf 109962437656616) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849705) (lf 52232641372183) (lf 140754602934462)) (node (node (lf 8117414157133615890572) (lf 15033172035) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104466222637210) (lf 12986944727638820388896) (lf 3391773)) (node (lf 93469629776035) (lf 9371810785588483047582) (lf 136904835916005) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 15301640199) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307651620) (lf 14832771277) (lf 111225344864161882050265136)) (node (node (lf 47832446984211) (lf 13892943916) (lf 47832446984211) (lf 47832446984211)) (lf 12684927125) (lf 66526426767385) (lf 17248952545)) (node (node (lf 14966579355) (lf 1695830) (lf 14966579355) (lf 14966579355)) (lf 103916399599773) (lf 130307766132933) (lf 3506473)) (node (lf 11342749829) (lf 9445602264933595480224) (lf 136905372803241) (lf 3424613))) (node (node (node (lf 1695889) (lf 10201096216) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 1958095) (lf 2039929)) (node (node (lf 119307817394327) (lf 125356540198966) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 53332555816989) (lf 3350935)) (node (node (lf 53330676293661) (lf 16107044950) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 13208364209916567142438) (lf 3391803)) (node (lf 88859811084653856798556166) (lf 15369543813) (lf 1941613) (lf 3408241))))) (node (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 98531217785703672605851654) (lf 62129722466349)) (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 53331750395921) (lf 136904835801273)) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639145) (lf 15101305037) (lf 3178761)) (node (node (lf 87045020344130017658339344) (lf 131956428636256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956079) (lf 130857454854310) (lf 3350935))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 92919941079177) (lf 119310502109321) (lf 15906480301)) (node (node (lf 11879587985) (lf 123155772080156) (lf 11879587985) (lf 11879587985)) (lf 62126769446957) (lf 1777861) (lf 140753327849660)) (node (node (lf 33537319477261) (lf 12885606464) (lf 33537319477261) (lf 33537319477261)) (lf 136902151184553) (lf 140202833862815) (lf 3522835)) (node (lf 7084274890716363292816) (lf 140200686117047) (lf 66528037642341) (lf 3490121))) (node (node (node (lf 79791760533807327459983364) (lf 12886007872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 1925327) (lf 132507192058031)) (node (node (lf 1253525) (lf 125355600674856) (lf 1253525) (lf 1253525)) (lf 132503030833297) (lf 1540282755446259734) (lf 17249067249)) (node (node (lf 6375596059) (lf 17046683715) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 123710025113761) (lf 3277089)) (node (lf 55528088969221) (lf 1441187619047702560) (lf 132506789404841) (lf 3178845))) (node (node (node (lf 112710479093893) (lf 16107233392) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125925) (lf 15906611405) (lf 141303419363561)) (node (node (lf 86871620378758) (lf 131952938975276) (lf 86871620378758) (lf 86871620378758)) (lf 12617810068) (lf 14564270233) (lf 141303956119745)) (node (node (lf 18144022470681) (lf 15435874383) (lf 18144022470681) (lf 18144022470681)) (lf 1581245) (lf 1062977070777794724) (lf 3391789)) (node (lf 125905692565637) (lf 1613893) (lf 9150634525732254580904) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 126457663250566) (lf 132507057873069)) (node (node (lf 3288473609) (lf 136349643374616) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 62128917192721) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 13893058618) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 14832738461) (lf 3178765)) (node (node (lf 106113677910169) (lf 131956697071716) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705591) (lf 130857387475110) (lf 3473729))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 1613973) (lf 210015244632126)) (node (node (lf 85837127663781805736280076) (lf 131954281152576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1531963) (lf 53332690051153) (lf 3375385)) (node (lf 1335331) (lf 140200551866551) (lf 66527500738601) (lf 3244363))) (node (node (node (lf 110512261111941) (lf 647175) (lf 110512261111941) (lf 110512261111941)) (lf 129205167055019) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 1220741) (lf 139649252048936) (lf 1220741) (lf 1220741)) (lf 7084346957107568115856) (lf 53332287348761) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 123158724870216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1423172670715281436) (lf 9445746397716005191840) (lf 3227943)) (node (lf 125905424130211) (lf 141300197744825) (lf 136905372803301) (lf 3440993))) (node (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 663631) (lf 9445818464107210014928)) (node (node (lf 18143619768329) (lf 105565330604086) (lf 18143619768329) (lf 18143619768329)) (lf 170428463505446) (lf 136904298930329) (lf 3187075)) (node (node (lf 53328528793625) (lf 16643981391) (lf 53328528793625) (lf 53328528793625)) (lf 12684992669) (lf 1892455) (lf 3359031)) (node (lf 30239321546787) (lf 11953940561512599404548) (lf 7449976939) (lf 3391851)))) (node (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 48933703852041) (lf 16175177957)) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 132505178579145) (lf 17248919741)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 53332690034775) (lf 3211535)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 57731273498697) (lf 3178821))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 102265856147496) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783085) (lf 14832672917) (lf 140203773386943)) (node (node (lf 103914654638229) (lf 647235) (lf 103914654638229) (lf 103914654638229)) (lf 1414163272302936090) (lf 106389051217826615441096736) (lf 3522841)) (node (lf 11208532131) (lf 140200551833759) (lf 62129453998121) (lf 3342673))) (node (node (node (lf 7379382255801213173892) (lf 704519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 5167947789) (lf 62129856913489)) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (lf 12685090981) (lf 66526963769417) (lf 17249018097)) (node (node (lf 14966595743) (lf 136352864600136) (lf 14966595743) (lf 14966595743)) (lf 12685107373) (lf 1876069) (lf 3408169)) (node (lf 11611218085) (lf 7121298999747529801888) (lf 136904835899561) (lf 3539297))) (node (node (node (lf 1187975) (lf 100065759117336) (lf 1187975) (lf 1187975)) (lf 3154468903) (lf 1712335) (lf 9445818464106941382832)) (node (node (lf 10330573015638421454856) (lf 13893025846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015777091751) (lf 6376087579) (lf 3285391)) (node (node (lf 53328528777241) (lf 15033172054) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 1612349146718330950) (lf 3506487)) (node (lf 56628540153895) (lf 13490495621) (lf 15906726059) (lf 3309935)))) (node (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 99135754527527676485861384) (lf 16175177901)) (node (node (lf 14026940557) (lf 109961632350236) (lf 14026940557) (lf 14026940557)) (lf 35737416605737) (lf 8265082710607389065360) (lf 17181802684)) (node (node (lf 12483543195) (lf 12885450816) (lf 12483543195) (lf 12483543195)) (lf 12416524441) (lf 69825498701855) (lf 3326223)) (node (node (lf 106113677861009) (lf 139654620758136) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405471) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 12214919222) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 876635) (lf 110621361578709332567638062)) (node (node (lf 10537345173) (lf 11274936360) (lf 10537345173) (lf 10537345173)) (lf 132504104607919) (lf 1540282755513507910) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 15301640259) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 141302345490653) (lf 3440927)) (node (lf 1351717) (lf 9371806279240076607646) (lf 128108608659657) (lf 3473751))) (node (node (node (lf 24740957888517) (lf 15301927012) (lf 24740957888517) (lf 24740957888517)) (lf 90673421184014633310388236) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 47832447049751) (lf 11543429164) (lf 47832447049751) (lf 47832447049751)) (lf 103366442385556) (lf 15101272265) (lf 17248952513)) (node (node (lf 12819095703) (lf 15033172047) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 130307766132901) (lf 3522857)) (node (lf 15369314469) (lf 9445602264933327044768) (lf 132506789159081) (lf 3457381))) (node (node (node (lf 1302663) (lf 109961363914776) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 1712209) (lf 206716307046488)) (node (node (lf 88520954912905) (lf 126456051843126) (lf 88520954912905) (lf 88520954912905)) (lf 104465954168982) (lf 53332555702301) (lf 3449251)) (node (node (lf 35736342700049) (lf 16643981398) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956091) (lf 131407277777063) (lf 3440955)) (node (lf 88859811120685952352403462) (lf 1026932878649892996) (lf 62129722712165) (lf 3441009))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 59930162339885)) (node (node (lf 927837191354318982) (lf 125354526933016) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 62128917192777) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 12482797626) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639129) (lf 123709890863261) (lf 3211529)) (node (node (lf 87046200935750735069642768) (lf 136354475212896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956063) (lf 1071984270166769830) (lf 3375425))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 128106595131529) (lf 8855504637150434525356)) (node (node (lf 14027071633) (lf 125354795368476) (lf 14027071633) (lf 14027071633)) (lf 62125695672337) (lf 1777813) (lf 2089087)) (node (node (lf 51129237020685) (lf 123158187999296) (lf 51129237020685) (lf 51129237020685)) (lf 136902151184537) (lf 123160269275294) (lf 3195157)) (node (lf 8264866511433774596240) (lf 140200686117039) (lf 62129454227529) (lf 3539273))) (node (node (node (lf 79791760605864921497911300) (lf 1105987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 15705161932) (lf 140203773485287)) (node (node (lf 10537312389) (lf 126455112319016) (lf 10537312389) (lf 10537312389)) (lf 132504104607913) (lf 1777753) (lf 17249067233)) (node (node (lf 4228112407) (lf 13422420040) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 141302345441441) (lf 3359011)) (node (lf 10773348923200854310916) (lf 11806208975238779502624) (lf 136904835915977) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 15906480269) (lf 141303419347177)) (node (node (lf 100066162565254) (lf 136350985551916) (lf 100066162565254) (lf 100066162565254)) (lf 103366442385556) (lf 16711884953) (lf 141303419248833)) (node (node (lf 35736342749213) (lf 15436734566) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 127558718357668) (lf 3522861)) (node (lf 15369281669) (lf 55530505183301) (lf 9150666052579047833768) (lf 3457383)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1646665) (lf 15906726117)) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 101553310987325458780586000) (lf 1153058409375531192)) (node (node (lf 7969822190145161560200) (lf 12482953274) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 1810589) (lf 3195149)) (node (node (lf 123705863954585) (lf 136354743648356) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 1908841) (lf 3506497))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 62129856929839)) (node (node (lf 1812111379) (lf 139648446742556) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 14832836805) (lf 210015244501054)) (node (node (lf 88521223397525) (lf 136352327729216) (lf 88521223397525) (lf 88521223397525)) (lf 34638576050203) (lf 53332689952801) (lf 3424537)) (node (lf 2617548835) (lf 140200551866543) (lf 57731139051561) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 1695751) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022243) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 66526426882121) (lf 141304358969537)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (lf 12953559227) (lf 9445746397716005126304) (lf 3260711)) (node (lf 11611185315) (lf 141300197728441) (lf 132506789388489) (lf 3473761))) (node (node (node (lf 647199) (lf 85772107743256) (lf 647199) (lf 647199)) (lf 8707709976289488486540) (lf 647239) (lf 9445818464107210014896)) (node (node (lf 48930482233353) (lf 12214362166) (lf 48930482233353) (lf 48930482233353)) (lf 170428463505430) (lf 136903761928345) (lf 3195139)) (node (node (lf 53330676293663) (lf 16644694136) (lf 53330676293663) (lf 53330676293663)) (lf 1548461) (lf 61029942616103) (lf 3408183)) (node (lf 56627600613411) (lf 13758963909) (lf 7449960491) (lf 3441003)))) (node (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 99135754527527676485877828) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 102265050841116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 132506252353741) (lf 17248788669)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526441) (lf 69825498701915) (lf 3244303)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 96114251527134608856825886) (lf 57731273498665) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 11543085063) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 647245) (lf 69826438324327)) (node (node (lf 15944596496389) (lf 105564391079976) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 120960776175764) (lf 140754603065566)) (node (node (lf 8117414157133615939732) (lf 1695811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414164371814563866) (lf 12986944728738600517664) (lf 3195163)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 66527500509225) (lf 3359063))) (node (node (node (lf 7379454313395251101828) (lf 1106006) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (lf 12685090965) (lf 53332287234073) (lf 17249018081)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 12685107357) (lf 59930162274341) (lf 3424553)) (node (lf 95119098552453) (lf 9445602264933595545776) (lf 128108474212521) (lf 3375461))) (node (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 1695943) (lf 9445818463007429755056)) (node (node (lf 10330573015638421438472) (lf 12214517814) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015777091735) (lf 1558297154291458074) (lf 3293443)) (node (node (lf 35736342732817) (lf 15301640278) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 1612349146718330918) (lf 3522871)) (node (lf 56628540137507) (lf 125907571875973) (lf 16040943787) (lf 3342703)))) (node (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 114912455614661) (lf 15906676941)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 8855378520966094717072) (lf 17181671612)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 69825364451415) (lf 3490065)) (node (lf 123705863905425) (lf 140200686117051) (lf 66527500755017) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 12482723847) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 132507192090855)) (node (node (lf 10537345173) (lf 13892911144) (lf 10537345173) (lf 10537345173)) (lf 106114751766697) (lf 1540282755513507862) (lf 1153061708313116862)) (node (node (lf 2214846491) (lf 15435874371) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 123710025212065) (lf 3490079)) (node (lf 24741763391523) (lf 1581121) (lf 128108608659625) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 15435874311) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307651596) (lf 14832738501) (lf 13577312604388730732592)) (node (node (lf 84023517438318590189256710) (lf 123156845821996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12617973924) (lf 16711950553) (lf 17248821441)) (node (node (lf 14966579351) (lf 15034081376) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 130307497435301) (lf 3162411)) (node (lf 125905424130181) (lf 9445602263833815416992) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 1433735) (lf 10201194520) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 53331750395977) (lf 141303956185305)) (node (node (lf 101715631349909) (lf 131953610063926) (lf 101715631349909) (lf 101715631349909)) (lf 101167352037526) (lf 1567303803656044572) (lf 3482023)) (node (node (lf 53328528744465) (lf 17046683734) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 128108608413863) (lf 3522875)) (node (lf 100616656707747) (lf 1630279) (lf 62129722712109) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xddc4cfc2a50785 0x239c4cc89a1868a 0x164c4c949a39232 0x16644c649a58b4a) (w 0x23e24d2c9a51316 0x220a4d3c8f70996 0x25324d4c4cb09b2 0x252a4d5c975099e)) (q (w 0x26ac4d6c4cb09aa 0x13ec28a85369357 0x120c27e853a935f 0x37428d84be9363) (w 0x7e431985769367 0x36426684c0936b 0x26e60ed800a936f 0x2a4ddc1f50aed))) (q (q (w 0xc7c34649bd836e 0x26e60e589b8937f 0x62e0cd818b010d 0x66e38988170ed1) (w 0x1be23b4c76d05dd 0x1a7237cc0030df6 0x140434d49c186ca 0x1bc440387ac9387)) (q (w 0xb924e2c003087e 0x1e41db49c78166 0x142c22349c980ee 0x273638087909397) (w 0x1f724e7c61b088d 0x1bcc37847dd9002 0x206438a46f18006 0x1bce00180730dde)))) (q (q (q (w 0x20344e8c80f0f15 0x27562ed868893a7 0x1e1c4ebc81f0ed9 0xf044edc2ed13b3) (w 0x1f8a4eec29d03ea 0xc7c34449df903e 0x278e184868893c3 0x27960f081cf0015)) (q (w 0xc544f3c4e70d15 0x27ae40d878893d3 0x9cc13781b704a9 0x27b62ed89e084df) (w 0x279a4f7c1810789 0x3644a549f18642 0x27ce381876d05de 0x186630c81e30ac5))) (q (q (w 0x1dcc37f87e70aed 0x6440d1808693eb 0x8360dc820c93ef 0x1bee03986fb0e39) (w 0xd5c172471d8f3a 0x27ee06582e493f3 0x11c38988170e09 0xddc177404780e6)) (q (w 0x27fe0cf808693fb 0x774500c0c505c5 0x28160e6800a9407 0x2a503c4d31295) (w 0x212c504c1d303ce 0x283640f87869417 0x111a507c1810791 0x202433e4a118c3e))))) (q (q (q (q (w 0x28564a48a109427 0x208c50bc80f0f75 0x162250dc4bf1433 0x203c3b84a1d8406) (w 0xbbc50fc8230ee3 0x28861c180d90d5e 0x102428c8a1d11e2 0x1a34273887d1296)) (q (w 0x164445d8951063e 0x255c4a6891f0b52 0x1b0c36b86d912a6 0x163c42589490daa) (w 0x158c34a82de943b 0x289628786a29447 0x27cc3c34a278c42 0x18a42c2895093e7))) (q (q (w 0xbb435681eb03ea 0x20a2514c76d103a 0x183c5084a2b8e02 0x28563078a149423) (w 0x28b635182d50ac5 0x285451684a90ac1 0x28be0b983ca945b 0xdc446b889d053a)) (q (w 0x12a4351834306de 0x1bf43c58a090ad2 0x252c269867d101a 0xc1c43e8a151096) (w 0xc1445d8303123e 0x28b42c7830912aa 0x28c628c8536945b 0x12fa519c6310cb1)))) (q (q (q (w 0x146451ac7030f6e 0x19f44ab894d1012 0xcac2d986c90dbe 0x134c47880d91176) (w 0x28a251bc87d12aa 0x60415583c9141a 0x247c43e88bb0706 0xc7c4a98957129a)) (q (w 0x1b5c36c86810642 0x28b447886d50d86 0x28e62df85849453 0x7ac314863112a2) (w 0x1db440e82ed0d5a 0x5cc1e087870e06 0xdc446b889d054a 0x1404351834306de))) (q (q (w 0x247c19586e90706 0x28a450a8a2d11e2 0x28ee4ab865110fa 0x28b418b8a371295) (w 0x12a42b44a379452 0x28fe2c78562947b 0x1e2c37e880d0cfa 0x242415283770782)) (q (w 0xd0c1b7835911ae 0x13640c08a3d0d46 0x28ec0ee86c7129a 0x23c451b891f0656) (w 0x28a44aa8a15145a 0x7742b14a3790fa 0x254c36e832b0ba2 0x28a450a8a2d146e)))))) (q (q (q (q (q (w 0x6ec1fd800a9453 0xcc40f582370ad2 0x1c0c3b6877905da 0xa741bb83c30f0e) (w 0xd6416a88d71212 0x28de425834306de 0x28dc3518a091479 0xc6418e891f1176)) (q (w 0x28b4478884b1452 0x203c4064a15942a 0x6044f983c89453 0x22ec47882ab0706) (w 0x255c4a6891f10fa 0xc8418f830912a6 0x1b5436186d70db2 0x28544a7867912aa))) (q (q (w 0x285600f800a93e7 0x28b63f2880f1045 0x254431885770d5a 0xf2251bc1eb0406) (w 0xbfc51b88bb0556 0x1e1c3dd84bf019e 0x207441187030dfa 0x28de51088f10d5e)) (q (w 0x3941ac81570675 0xdd41be82fd1212 0x133451088f1146e 0x146442580e90302) (w 0x207c40e4a219296 0x156435787d7146f 0x24241f2860306fa 0xd640de84b711ae)))) (q (q (q (w 0xb84171869706de 0x288443e84e7018a 0x247c50e894b0a32 0x1b644a98957129a) (w 0x255436a86c30dae 0x28764f9894f0cf2 0xb8a510ca0905bd 0x212c0628a3b9412)) (q (w 0x15a2520ca1d13e6 0x5ec29b4a4387f6 0x1dde3808776948b 0x314523c36505c1) (w 0x282e5058a1c9493 0x1aba3f2c80f0fc9 0x1e4628c87911456 0xf24506ca0d1039))) (q (q (w 0x22ec31882ab0d5a 0x28ae2dd85d512a2 0xdf448483591441 0x28343564a4b9096) (w 0x27cc5118a1c949b 0x2874527c84b1412 0x25340c08a2a94a3 0x1b5436b8a5112a6)) (q (w 0x28745258a4110fa 0x281c33e4a2b93e6 0xf243c586fd101a 0x287452588bb0556) (w 0x163c520887d13e6 0xb7a528ca2b12aa 0x1c0c3c383c50686 0x254431886ad103a))))) (q (q (q (q (w 0x292c52881dd0b7e 0xb9a40ec9f3143a 0x22741b880cb1416 0x290443e881d02e6) (w 0x78c16f42e793e6 0xa741a188d7103b 0x1bf43c583c9078a 0x60426c867d101a)) (q (w 0x1b6c2e8894d1176 0x292c2c782e712a6 0x28ac4aa89f3143a 0x28745278a4110fa) (w 0xf2c15288d685cf 0x1e2c16f834306de 0x163c33e880d0dfa 0x254c50e89f31446))) (q (q (w 0x253426c81810d8a 0x2554520887d0d8e 0x282417389570d86 0x2882173ca1d1096) (w 0x2874173891f06ca 0x1fe2173c84b13e6 0x196435589f3946e 0x18c450ec5191417)) (q (w 0x288e25685689443 0x1a32515c5f30b05 0x292e1908a4189ce 0x1e3c3e8c7d30fa1) (w 0x1a22528c537149f 0x143c34f4a538b76 0x295e2e6868694ab 0x29661e289d905dd)))) (q (q (q (w 0x39252dc4a50acd 0x297617d82ff02ba 0x10fc38a88190f55 0x18cc3158a5f80e6) (w 0x1db440f872c94c3 0x298e253868a8edb 0x1fe2532c38d0d5d 0xa7446b4a67903e)) (q (w 0x29ae258869e94d3 0x1d4a536c15b0235 0x28241724a6f93ae 0x29ce51b87ca94e3) (w 0xf1a53ac37713b9 0x16ec3434a77941a 0x29ee184868a94f3 0x1d3a526ca4d0785))) (q (q (w 0x15bc356474f8fe6 0xc8418e88ca94fb 0xc6418e88b694ff 0x314272810a9503) (w 0x8d616382349507 0x1a7a542c0c5096d 0x175c2b04a8786ca 0x249a545c3f31513)) (q (w 0x21040054a8d8d8e 0x1f6e40787da951f 0x1582548c8450015 0xc8c4974a9387e6) (w 0x1b643484a958652 0x2a6636b8690952f 0x1a4254dc1dd129d 0x138c2ef86918daa))))))) (q (q (q (q (q (q (w 0x7544704a9d863e 0x2a861b082de953f 0x175c551c3f30acd 0x1d8640c8760954b) (w 0x1a72553c8390015 0x27ac3ec4aa98c42 0x2aae434800a93d7 0x1e243b2c81b0ec9)) (q (w 0x1cde40c8736955b 0x1a72557c5f3088d 0x274c1e44ab186d2 0x2ad630e869c9567) (w 0x14ec37ec6fd0f99 0x2ae61f98568956f 0x2aee27785df0d19 0xb7a55ec39f0675))) (q (q (w 0x206c3ec4abf8396 0x2b062778a968fb3 0x2b0e23a84770865 0x21a562c1ff05fd) (w 0xe9435c4ac782a6 0x432565c6c91593 0x1a2a566c1a109da 0x2b462738acf8db2)) (q (w 0x10cc21883ef0941 0x2b56271868c95a7 0xbf256bc6df07bd 0x16043604ad9874a) (w 0x2b6e4e983ca8b03 0x31456ec9b905c5 0x1bfc4084adf863a 0x2b8632186b88dff)))) (q (q (q (w 0xb7a571c3291481 0x117c34d4ae586de 0x5540d2445f88c2 0x1a6a573c5490aa6) (w 0x158a574c5fb09f2 0x18743524aeb8c2a 0x18542b546a586de 0x1cea576c1dd07e6)) (q (w 0x73c572473b9036 0x2bc6310856295df 0x73c1724af383c6 0x111a57bc36f15eb) (w 0x18745584af98c16 0xdd419d4ab18dba 0x2bf605f810a95f7 0x2bf257fc6c30d0d))) (q (q (w 0xe6417e4afd89ce 0x177c1928ad49603 0x1f8e53387e29607 0x2be2533c5df15a9) (w 0xdac34f4af98c36 0x124c2a94b058a1e 0x2c261ba83c6960f 0x6ea585c0cb15b9)) (q (w 0xbb419881eb046e 0x2c3e1b8869e961b 0x1a7a588c3f3096d 0x2fc0834b138a12) (w 0x1a7a58bc4e5162b 0x2c6e2878b1986be 0x111a58ec5190d5d 0x1af44b94b1f8bea))))) (q (q (q (q (w 0x2c861c1891a8d7b 0x24b2591c38d1261 0x21a592c9290c2a 0xb8a1d7c3af0762) (w 0x1b0c34f4b2783ba 0x184c31284469653 0x2cb61aa833a9657 0x221a597c1dd05c9)) (q (w 0x1eac21f4b318cf2 0x2cd61ba82fc9667 0x2bc259bc6c90d39 0x17ec35141d983b2) (w 0x2ce6318865695e3 0x2b5a59dc4cb1181 0xe341774ad78342 0x11d423d8670967b))) (q (q (w 0x18c42ce89ba967f 0xa3c14483389683 0x197a5a1c5f30c9a 0x1ac25a2c2af091a) (w 0x10fa5a3c6310a32 0x21a376c6ed0f52 0x21a3d4c0a50506 0x228a15ec2cb057a)) (q (w 0x18242b042cb899e 0x29f653e82ec9693 0x10aa15dc2bb010d 0x18fc2c24b4b87e6) (w 0x2d3e1c183c2969b 0x160a5a8c0e3010d 0x182c3364b538c7e 0x185434d4b558c82)))) (q (q (q (w 0x77c1fd856696af 0x2d6e2de8aa296b3 0x229c45184cf113a 0x16c44554b5d8cf2) (w 0x158c1f98615113a 0x19e4453858f0ace 0x2284508856896bf 0x2d8e1b28b3696c3)) (q (w 0x28245af8b5d0cf9 0x2d7633c88a71062 0x19e445388a11421 0x2d7e33c88a70ad2) (w 0x22742cf82cb0cf9 0x229c5ae88a907e6 0x229c5048b5f0cf2 0x21a165c8310cf2))) (q (q (w 0x1e0a5aec155014a 0xb7a3c1c7190fe6 0x119458f4b5f869e 0x2d961cc833a963f) (w 0x12da3dbc81f0f6d 0x8625b3c50109be 0xbc25b4c59703ea 0x25fa5b5c0270052)) (q (w 0x7d41764b6d81b2 0x2dc626d867c96df 0x2dce2da84870835 0x27fa5bac4d50cf9) (w 0xffc2c6418f831e 0x27fe32e84170c52 0xf045bbc9d10e5d 0xbec067837501e2)))))) (q (q (q (q (q (w 0x1f4c3994b7985fe 0x3c45bdc8130e67 0x2dec0794b7d8cfa 0x2dee02184db16e2) (w 0x2dfe0f8838905d9 0x1bd621f86f50f5d 0x8823d7c3450785 0x7fc17d4b818382)) (q (w 0x2e16233813a9707 0x158a5c3c0670275 0x13b43454b898b7e 0x2e3602180f69717) (w 0x2e325c7c5d30d0d 0xaac1e54b9182ea 0x16a401a82209727 0x1d644008730972b))) (q (q (w 0x8845ccc0f7172f 0x6045cdc2ab0086 0x2e7e11b8330973b 0x10fa5d0c1730789) (w 0xd1c5d047ad8f5a 0x2e8e243853a9743 0xf244e8c9d10ead 0x1b5c4c44ba58442)) (q (w 0x2ea636a89ec974f 0x7d45b78a6f043d 0x16e42b14bab86ee 0x2ebe0f182e4975b) (w 0x2ec60ee831705bd 0x8823abc80f0ead 0xc6c3444bb393a2 0x2ede36c8688976b)))) (q (q (q (w 0x5ec56dcadb0cf9 0x2eee10182fa9773 0x1cc3d888170e25 0x1bfe37f8758977b) (w 0x2dba3acc5c70d0d 0x1da25dfc78b0ee2 0xb82381c70301b2 0x3141704bc18196)) (q (w 0x2f1619489e69787 0x15d25e3c32713cd 0xa945dc4bc98802 0x1c540394bcb89b2) (w 0x2f3616b868a8e2b 0x1cd25e7c2a515b5 0x203c39747018e02 0x1cd626b8b908e5f))) (q (q (w 0x66e158819b00e5 0xac616182b5010d 0xbba15ac4010af1 0x7fc52e42c381b2) (w 0x2f4637189d49723 0x1bca5e9c173115d 0x1a3a5eac0d501a2 0xb0a5ebc5d909d2)) (q (w 0xddc1e08bd993b2 0x2f7633c899c97b7 0x2adc4064bdf9322 0x246a55bc4870cfa) (w 0x2b6a5f0c3c506ee 0xa2c5634be3853a 0x106a563c2ff05fa 0x137425b4be58912))))) (q (q (q (q (w 0x173c2b24be78a06 0xb0c4bf456587e6 0x18545494be986ee 0x2fb6265897e97d7) (w 0x134c4bf4bef9312 0x2fce1bb82c297e3 0x2a5a5fac325152d 0x9441a04a978636)) (q (w 0x3d45bb83ca8683 0x2fe618482fc97ef 0xb925fdc4e90d0d 0xc5c16e4bfd86aa) (w 0x300627884b697ff 0x3d2348c5db0d21 0xafc1eb476d8eda 0x301618f82dc9807))) (q (q (w 0x27c00a80fd00a5 0x1a7c58f869c81fb 0x1bf637e87ba963f 0x1c223ddc6430b05) (w 0x33c2604709900e 0x203440787fc980f 0x302606c80f2901b 0xa3cbc8070f2d)) (q (w 0x12f2375c8170dd6 0x9140dd45158a2a 0x30362fb82509817 0x1582607c841010d) (w 0x121c32f4c118b9e 0x11ec23a86749827 0x305e3db8808982b 0xed40434c198982)))) (q (q (q (w 0x16dc4254c1b8766 0x16844a84c1d906a 0x167c4634c1f9176 0x21a60fcc1f0b6e) (w 0x12fa1d0c3a30742 0x18a43564c21819e 0x16c44a84c2386ea 0x11945574c258b32)) (q (w 0x162a557c6750cee 0xf6a613c47b08ee 0x243a1a8c351073e 0x30a6488891b0a32) (w 0x1c62615c45b0941 0x1e0c03947198fe6 0x20643a54397872e 0x11e423a85508e97))) (q (q (w 0x1e0e314865c8aa3 0x1da61ba881f0ed1 0x1d0a3f9c6470d71 0x6143a1c713102e) (w 0x18a42c64c2d80e6 0x1d0e3a18072985f 0x30c6290851f14bd 0x1ae2619c11b0675)) (q (w 0x92419c4c358be6 0x303e4868c0e986f 0x30e6017803105f1 0x1fc261dca371011) (w 0x10fc31d87ab1032 0x1eae12381ba887f 0x21a61ec2450671 0xc0215bc2c5056e)))))))) (q (q (q (q (q (q (q (w 0x207c3bc42c58b02 0x1de63c9877e8b03 0x297a3bfc5130d81 0x195c32f862d055a) (w 0x16b42d9898c987f 0x310e2f084349883 0xbc2377c6ef0005 0x1c640394c4581b2)) (q (w 0x311e06c84be8e33 0x21a624c6310aed 0x1b4c1a8449b8936 0x4c6098811a86a3) (w 0x303207ec02d01f9 0x11ec32746d38512 0x149e23c85268c9f 0x1932294c4790a51))) (q (q (w 0x11ec324464d88f6 0x82601882088c93 0x82a325c47b0c95 0xa14106420b8062) (w 0x39e01780e6841b 0x1282072c02f01c9 0x11d424e44a188ea 0x127e23a849e893b)) (q (w 0x14a02ac02d00a9 0xb402b4053805a 0x2d7623c8b5c80af 0x2f5a3d4c47b0f51) (w 0xeb43604bd78dc2 0x30ae23a8c2a981b 0x38206fc02701bd 0x11b424740e1804e)))) (q (q (q (w 0x100e0158402891f 0x101a202c02b0809 0x9402244078056 0xfae1f083ea808b) (w 0x148a1f6c3e107d9 0x11cc31d452388e2 0x124623684908c77 0x7ea31ec4730c79)) (q (w 0xa40fe41fb8052 0x2b361938acc83fb 0x2b025aac6c516a9 0x940234ac1864e) (w 0x29d61a28a74808f 0x2f2a5a1c47b1685 0x16c455b4bcb8696 0x10fe239843e956f))) (q (q (w 0x2f525cdc5b51735 0x16d45ce4bd5804e 0x2abe60a8aae973b 0x1ca001c6f70005) (w 0x1c4c03946f78e2e 0x1ce38d80728e27 0x2c204bc71f012d 0x1c8405847178e46)) (q (w 0x2c639280b08e37 0x53238fc73f0299 0x1d040a647218e7a 0x6ce3a381b2829b) (w 0x17c227bc7c309ed 0x1fbc2f847238fda 0x1c6e40f871a8be3 0x1e8a0d9c81f0365))))) (q (q (q (q (w 0x20043f347259002 0x1cfe40087fe8e7b 0x1efa3a0c7d30f49 0x1f4c04b47478fa6) (w 0x1c7e3e9871e812f 0x1c5a3bdc81b0ef5 0x206c27b47179036 0x1c8e40d872289ef)) (q (w 0x1d9a3d0c80f0f41 0x1e4c3ae47678f26 0x2c63c980b08ebb 0x1d7a0a6c7930299) (w 0x205c389475f902e 0x1c3e40c870e8e27 0x1e02393c8190e4d 0x206437747819032))) (q (q (w 0x1e4e40c8b328ddf 0x1d323cdc8070f35 0x1f24001474d900e 0x1ce3e480728007) (w 0x1caa385c7850e15 0xf8c201472b8f0a 0x10161f184048807 0x100a203c3e3080d)) (q (w 0x11bc202440388de 0x101e2378406880b 0x102a3c2c8530015 0x11dc204440b88ee) (w 0x103623b840c8813 0x2a106c0310419 0xcc00547a3908e 0x1efe011800a8f4b)))) (q (q (q (w 0x111a3e1c8510015 0x212c00547c990a6 0x1f9e41a800a8fa7 0x2a3f6c86d0015) (w 0x20c400547ef90ba 0x2006430800a8fff 0x2a403c8570015 0x20b4005480f907a)) (q (w 0x206642c800a902f 0x2dea40dc8650015 0x135455b481f8b6e 0x2ade26b8b9c9063) (w 0x90c1228785010d 0x2dee1d683389667 0x2e7626c84d510f9 0x2e7444284db1299))) (q (q (w 0x133c26d8882973b 0x312c503887c9897 0x23c426d8874940f 0x3136265895a9897) (w 0x26a44ba84d31109 0x206426c8816989f 0x205c269880698a3 0x3156626895e98a7)) (q (w 0x315e15f832307a9 0x1e8e3d187c30de5 0x39a62cc6470bf1 0x22e43794c5b82ae) (w 0x16b44614c5d917a 0x191c2c14c5f9302 0xd9418d82e098c3 0x31960f882ec98c7)))))) (q (q (q (q (q (w 0xb3a633c1c30441 0x17043434c6980ee 0xbb2636c6d518d7 0x31be6328bd503da) (w 0x31c61a3834b11a1 0x31c44498345112d 0x31d6152865e98e7 0x31de0f681bf0439)) (q (w 0x197c63cc7570ff9 0x31f6150865e98f7 0x31fe3ba87470981 0x2f52640c6d9150d) (w 0x3644924c8383da 0x321e11c86f2990b 0x32261ba85130d75 0x320a291c7c70a45))) (q (q (w 0x135c5b947c783e2 0x31bc59e4b738086 0xa743d74c6f871a 0x320e4eb8b6e8f5f) (w 0x243a645c5fb0cbd 0x17043444c8d8586 0x297a648c6d5191f 0x1c943984c938906)) (q (w 0x325e0e782de992b 0x3266110875d0f4d 0x326e36c86c31261 0x327646d89cf11c9) (w 0x327e14f805b04c1 0x1c6a0d9c23b0365 0xcbc11d86f117aa 0x1bdc130825b00ba)))) (q (q (q (w 0x2f52197c38b0712 0x1c6e07b80f1007a 0x328602185b50441 0x328e28b851d14bd) (w 0x1ce411f8117066d 0xcde03987190ec6 0x8723b1c5c70b09 0x1e843fe4ca583d6)) (q (w 0x1bdc3cd8404994f 0x32ae31886ac9953 0x32aa656c62d0f25 0xdf41e18caf941a) (w 0x286650c84bc9963 0xa343264cb38d56 0x23da65ac5830b12 0xc2416f4cb7963a))) (q (q (w 0x32ee184868c9973 0x237265ec5bb0ac5 0x200a65fc9770386 0x6d41054cc18fa2) (w 0x331617f828b1987 0x14da663c7b70e59 0x23d42234cc98fa2 0x6040b988a49997)) (q (w 0x333e0ae80e4999b 0x7ac668c2fb05fe 0x33562f9864a99a7 0xbfc05980cf01e5) (w 0x87c0de81eb05c6 0xdf458e4cd78442 0x1d743808cd699b3 0xe141c386f699b7))))) (q (q (q (q (w 0x1e1c51b86b099bb 0x3386314858299bf 0x1a22671c923088d 0x1e5c3884ce5861e) (w 0xf641d182b08e23 0x2e821d1c30f07be 0x183c3514ce786fa 0x33ae4f9865899d3)) (q (w 0x282a676c01b03d1 0x3042505c59d0c62 0xe443574cef87e2 0x18b42fe865899e3) (w 0x197429786b099e7 0x33d631886aa8a5f 0x2fe267bc74d03f9 0x1ab267cc0cf06ea))) (q (q (w 0x330432e4cfb86ea 0x33f61be8caa9983 0x45c0fd874f0e71 0x35413c81b109ea) (w 0x33f435786ad01a2 0x2cf417683310666 0x1e1c4eb8581146e 0xb7239cc377078a)) (q (w 0x7ac617474f83c2 0x340631086a299ff 0x111a681c6290b09 0x18d43564d05917e) (w 0x120c6564d07871e 0x33c2656c65f0cb2 0x123404b4cf18a3a 0x1aaa684c03d055a)))) (q (q (q (w 0x3422685c47308e2 0x1b744cd4d0982fe 0x1b144964d0d8d92 0xf0a686cd0d1262) (w 0x25a2687c29706f2 0xf124aec95d0db6 0x2612688c16b06f6 0x2482689c6df0dba)) (q (w 0x14e268ac9710d92 0x19f268bc46d08e2 0x2ace2d982ab1566 0x224a68cc6211319) (w 0x197268dc36f06e2 0x261268ec46d08e6 0x262268fc6c70d8a 0x347e68f899b0db6))) (q (q (w 0x2622546ca8d1261 0xb82690c6c90dbe 0xdc444c4d238606 0x9407a4d2586ca) (w 0xdf43d74d27804e 0x237c0f189809a53 0x1c5431787ac9a57 0x205a317c6ef0de2)) (q (w 0x4410f4d2d818e 0x5ec1e240118432 0x123438a4d2f868e 0x862656c65f195a) (w 0x5e429d4d31837a 0xf40be80f69a67 0x34de18182de9a6b 0x34e61ca83930e29))))))) (q (q (q (q (q (q (w 0x34ee15082ab11a5 0x229a69ec3750d71 0x238269fc8ab0c2a 0x34626a0c8e50c2a) (w 0x258c4e74d198c3a 0x25ac22349cf931a 0x351630a861f1a87 0x351e30e86251a85)) (q (w 0x352601e817101ed 0x352e671861b1259 0x273a14fc29f0441 0x2ef424749cf9a8a) (w 0xc0c1d282fa977b 0x353e1c582ee9a9b 0x96c12f81c100c1 0x354e0fe821e9aa3))) (q (q (w 0x6be11081af043d 0x71601b81c50441 0x1bda6aac345179d 0x1d240e34d5782fa) (w 0xbb43e382ee8e93 0x6fc0f682189ab3 0x2e0601b8b809ab7 0x13026aecd5b0de2)) (q (w 0xe344594d5f8f6e 0x358e0b98bce9ac3 0x22c26b2c61b1a09 0x274c1e14d67854a) (w 0x24f442d8a5e9ad3 0x11cc32b4d6b92c2 0x2dac41d4d6d88da 0x35be0e98aa696d7)))) (q (q (q (w 0x35ce0f38d7183c6 0xf2a6bac5f70d81 0x297a6bbc2a902fa 0x1ab26bcc8631282) (w 0x78c5504d7b871a 0x35f610285849543 0xbac10f4d7f8b86 0x20bc44d8a5e9b03)) (q (w 0x361632086b69b07 0x353a3a4c6eb0e91 0x4fc1994d4f81aa 0x1d843f8863a827f) (w 0xdec09f83c48fe3 0x361e31486aa827f 0xe261c583890ded 0x36265b78a1f1955))) (q (q (w 0x287c1614d8b871a 0x363e1c68d8d963a 0x1964246848314c1 0x5940954a618cbe) (w 0xaac517412b8222 0x3474653841a945f 0xb8a653c46d08de 0x31c4074d918612)) (q (w 0x31c4004d93912a 0x79c6b74d959152 0x31fe63f82f09adf 0x1b8424c84e90aa5) (w 0x366614682089b2f 0x85a6cdc36305c1 0xbfc6c881eb037a 0x3dc06780b31b3b))))) (q (q (q (q (w 0x1aaa6cfc30901ea 0x171c48a4da18a32 0x1cbc3e64da39212 0x18a469e82ec9b4b) (w 0x195a69ec1f50aee 0x225a6d3c6ab13e6 0x3145fe4da986c6 0x1fa43a384bc9b57)) (q (w 0x168c0fa85791b5b 0x36c63a384be9b5f 0x320c3a94db38eea 0x1bca6dac1c316d2) (w 0xbfa6dbc0d701a6 0x81c5a84db9860e 0xc341d082fb05fa 0xdc05b80f6861b))) (q (q (w 0x154c292849a96a3 0x1cf43b9449b8a9a 0x36ee0fa8b6f0af6 0x100a662ccc517f1) (w 0xc6c345471d8e3a 0x15d40f9871c9b7b 0x1cf43c641f38aee 0x7d41c183c90aee)) (q (w 0x7541aa82de8e3b 0x370601c86f29b7f 0x1fa26e1c30f0d15 0x14642ba85390fa2) (w 0x17642054dc58802 0x102e37086870b82 0x94215dc2c90575 0x11a2164c2850372)))) (q (q (q (w 0xa3435c4469892a 0xc7c6df4dc78516 0x372e39f878c9b93 0x373e1e38dcd8cbe) (w 0xf124dfc5df137d 0x132c5dc4dd182de 0x37562e88aea9ba7 0x311e4878c29188d)) (q (w 0x136433e88090f6e 0x2cda6ebc5b31222 0x1a7a6ecc90d1422 0x377636f8ddb8a02) (w 0x1a726efc1dd17fd 0x245c36e8de18c2a 0xb8418c88771bae 0x37646ee8ddf116a))) (q (q (w 0x244c1b28d2311d6 0x16dc5dc4dd78cf2 0x139427089091222 0x74c5474dd9898e) (w 0x37961728de383ce 0x2d3a6f3c4d51771 0x246c4758815139a 0xb8c36383070cfa)) (q (w 0x133c30781d30d36 0x210448784470016 0x14041fc83fb121a 0x24242db8de71222) (w 0x136c56d4de987e6 0x37b643b81731bd7 0x242414e85b71bd2 0x5cc56d4de987e6)))))) (q (q (q (q (q (w 0x37c618e82e29bdf 0x16c46f9cdd5122d 0x37c46f64df59212 0xa946f94ded83ba) (w 0x7746fa81dd1bda 0xfcc4848de9116a 0x37b634c85689bd3 0x159c48b858f179d)) (q (w 0x37b425b84c71baa 0xb8c18e887702e6 0xdbc468834303ba 0x21dc2c78dee9be3) (w 0x12dc2638dd90ace 0x378c14e83431bda 0x23446f48df1116a 0x24146f2834306de))) (q (q (w 0x19e448988971bae 0x375c1b88de49baf 0xf2a6ebc6791226 0x162448a4bb39766) (w 0x275c17881eb03ea 0x22d402180f50e5a 0xb8c263831f0d0a 0x210420489090302)) (q (w 0x21dc48780d909c6 0x378c6c888eb09ce 0xb8a6eccdd71232 0x24646ec89050636) (w 0x12da6eccde31bae 0x378c6ec82e51bda 0x144c6ba81ba9bb3 0x311c25f837503d6)))) (q (q (q (w 0x275c3db82c305e2 0x111c06c80f50e5a 0x3644475890d121e 0xfe418d89050302) (w 0xfcc484804309ae 0x21dc18f88b51bb2 0x378c48882e30642 0xfec5478dd71232)) (q (w 0x31fa6bac9111bb2 0x37660fa8c7f8802 0x24542dd8a2b1979 0x111c06c84d11bb2) (w 0xfe4484890f0812 0x3644475890d07e6 0xc8443b831f116a 0x24644208de305c6))) (q (q (w 0x24646ba8b671bae 0x24345084a2b9bae 0x378e18f86909aeb 0x32826f2cdcb0795) (w 0x1c943e74de98556 0x323465d88ea8f9f 0x1b0c3454c8d8b8e 0x23ac48d83091bdb)) (q (w 0x323448a8b6f1956 0xf243c389d7146e 0x1a5c3454c8d8556 0x37c618482e11bdf) (w 0xd0c1b789dd11a1 0x31b430589150d3a 0x323448b4df38daa 0x72c5474df39be6))))) (q (q (q (q (w 0x128c6f74df783b6 0x178c204858c9bdf 0x1a2430585f309c6 0x28726fcc69b0d16) (w 0x17e42d486030c52 0x1a5448d8911122e 0x37e436186d70daa 0x243c42081b7036a)) (q (w 0x22d4489836f11a2 0xdd45fc88ea943b 0x3d41e080cf01b2 0x1d6c3ab87330f16) (w 0x24242d780430442 0x139c271817b10ee 0x2d9c25b8911098e 0x1d043fe89fe9bf3))) (q (q (w 0x1f7c3ed84c9090e 0xfbc2ac89090bc6 0x244448b84470c06 0x1b542c781b5143a) (w 0x1a2c3468a8f0dae 0x37e41f284a50042 0x37dc45a829d1bde 0xdbc1b888d1112e)) (q (w 0xb8c17081bd0686 0x318c482890f121a 0x28ac4898dd71232 0x8845cb80f48fbf) (w 0x1ae42f9869a943b 0xdd41c1891b0d86 0x24341f784471be6 0x16bc0218a1c972f)))) (q (q (q (w 0x13345cb89091bf7 0x234414e81c301b2 0xdc444b817306de 0x2da46508da2972f) (w 0x182c3f089170eba 0x17ec2c784470ab2 0x1b5c34d868708be 0xf942528b971222)) (q (w 0x23ac487890d1bf2 0xd0c19088770612 0xa740e18371112e 0x318c482836f11a2) (w 0x24643ef831f116a 0x2e5e51589131bae 0x24545b489d10795 0x287402189090b8e))) (q (q (w 0x244434384cd0b1e 0x2e5c28084a30d2e 0x225c0e1829d02e6 0xd0c1b7837111a2) (w 0xc7c45a8c63120a 0x243c18488eb01b2 0x244c3ef832110ee 0x27466eb89191456)) (q (w 0x1b0c35c85f30d39 0x37cc1ba83831236 0xfbc25b4b978302 0x138c5cb84470a16) (w 0x23ac6318905121a 0x21dc18f88b50612 0x375c48c87df0642 0x1eec6234b9793a2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb448b87b70b82 0x287448a80f50556 0x10242d78dd90086 0x6042668b971212) (w 0x318c48288410a56 0x23ac06c831f116a 0xc8443b890f0612 0x6f46eb89190fbe)) (q (w 0x28ac48989d105ca 0x140436b869e8fbf 0x27443ef89111457 0xf023efcdd71232) (w 0xc845c549d18f16 0x2e5e36186b89717 0x1c726d1c7470fd1 0x1c762ce82ab0c62))) (q (q (w 0x375e5b789d90791 0x2c726d7c4011b5d 0x5d40784dd9946e 0x272e48689ca9be7) (w 0x1f7a6fcccc70981 0xc7c3468dfd894e 0x121c6e2890e9bff 0x246c488863109ae)) (q (w 0x371634586c30dae 0x24442438de50cbd 0x5cc1528dc509be 0xd0c1b28603120a) (w 0x2a3c57782df11a2 0x33444b88771bee 0x242418f80cb018a 0x177c48a8913122e)))) (q (q (q (w 0x163c2e485d50bb6 0x2e426e2c7df1bfe 0x18c41cb4df7860a 0x26d40b9817102ca) (w 0x1cf407882c30aea 0x1f043de87010eee 0x37dc47580d90982 0x20fc485890f0802)) (q (w 0x32c44b80b31082 0x3345478dd5122e 0x16fc48a858f03ba 0x244c2eb890909b6) (w 0x1f7c06288770cf2 0x2ec21cbcdc51232 0x37d46f54dff86ca 0x31cc1f982a51212))) (q (q (w 0xe5c579856711a2 0x245c6ff890502e6 0x31444b88771baa 0x19e448981dd0196) (w 0xe5e3ef8dc51232 0x32326e2c4d1121d 0xe5c45a86c31642 0x2a5c48281730d0e)) (q (w 0x2a8a54bccbb11d6 0x32364898b2183a6 0x1f7c0658a97112d 0x2a5e6e28909098e) (w 0x1a1a646c6791919 0x323448c8deb8daa 0x323448c8a97122e 0x2a5e2638dc51212))))) (q (q (q (q (w 0xbc26e2cdfd1bd5 0x16740fa863113ea 0x1b5c5fd890893eb 0x1d1c0798c470086) (w 0x22d43ef80b30e66 0x2fee48780d9072e 0x1024623c4e30d0d 0x7ac48285890db2)) (q (w 0x1dd417782f10706 0x246c4fa891517f6 0x2a5c1cb88b51082 0x243c06c8dc5122e) (w 0x1624271840897f7 0xbc40f581f5122a 0x3641cb88b51082 0x2422420c687121e))) (q (q (w 0x1ccc079804309c6 0x1b0c34388410eea 0x1f7c05980d917f6 0x243c54b8397116a) (w 0x1b0c25386869083 0x331c0784bfb8fbe 0x35f448a4cc7897e 0x36da6f5c6290c62)) (q (w 0x3dc69a8385006e 0x20a44e687010792 0xaac6638deb0d56 0x244461489050302) (w 0x246c4f186d70db2 0x242c42088eb17f6 0x1f7c059883f120e 0x2a5c0d68397116a)))) (q (q (q (w 0x20fe4878dc5122e 0x19741e486a90a71 0x1cbc39f878b0f9a 0x121c2da80f70e62) (w 0x1aa60c082ab0086 0x1cd2420cc731ac5 0x19f448888150e02 0x21044828a870dbe)) (q (w 0x225c25a8615122e 0x16dc2b3856311a2 0x24240e98af30196 0x246433c8c8d1226) (w 0x1f7c0598a97107e 0x1f7a41fc397116a 0x20fe41f8877018a 0x241e4868af90d39))) (q (q (w 0x243c11084d11731 0x24140e18173053a 0x241c1b7836511a2 0x31444b88770086) (w 0x176448989090196 0x22d43ef80b30b9a 0x241e41f858f072e 0x298e3ef82d714c5)) (q (w 0x131c2718b9b1211 0xe5c45a87df0166 0x2adc6ed8910952f 0xe5c45a87df0166) (w 0x275c4ef8d3c956f 0xe0c3a9891b1733 0x171c48a89dd16d2 0xc244758ab71212)))))) (q (q (q (q (q (w 0x5cc6388a970d16 0x21dc06588970b1e 0x70c15087df018a 0x27761cb88b511a2) (w 0x241418d8a6b0d15 0x272a4eec7df13ba 0x272e34e869f0c26 0x272c4ee8d751225)) (q (w 0x245c41f8a630d3a 0x135c3544907920e 0x2cc06288770d53 0x245c1cb88b50fbe) (w 0x241436b89110daa 0x241c361891b0db2 0x28bc6e5865893bb 0x31cc43b88d10c06))) (q (q (w 0x32c0628aef112e 0x171c48989150c62 0xaac4ee89090ba6 0x1b0c48b89051236) (w 0x241c34086d50db2 0x163c1cb88b50fbe 0x137c3454397907e 0x12b46ba8568907f)) (q (w 0x19e448981d30fbe 0x2a3a1cbc3971232 0xe5c3ef8907819a 0xe0c5df8b4e872f) (w 0x13a434547df8556 0x298e0aa852893bb 0x36426884011abd 0x2ade36b883e952f)))) (q (q (q (w 0x1a1a5fdc29d1b69 0x1b645da4c2989be 0x272e4e588d098e3 0x1ada646cdad0ae9) (w 0x1f8c2ba4d3d8c52 0x371627187589ac7 0x149a6f5c1bd05c5 0x180c32c415582aa)) (q (w 0x121c2da865c9beb 0x38062ef8c469bfb 0xf22701c5130d6d 0xdd429c8e05949e) (w 0x381e35b86b90a26 0x1a226b1cd630cb9 0x5842934e098b92 0x1a3a705c6b70d72))) (q (q (w 0x1edc25e4e0d89c6 0x38465068a0e9c1f 0x13344f78a350f0d 0x19b4141864e9c27) (w 0x12942b042838cee 0x38562ec8c468c9f 0x385e06c84cd097d 0x2862649c48d1925)) (q (w 0xa441164e198802 0x2f41704e1b806a 0x387e0c183c89c3b 0x60c1578cc10a71) (w 0xe0c1764cc1891a 0x388e1b882e09c43 0x1c36389870d00c1 0x14e2712c1d515c9))))) (q (q (q (q (w 0x27cc6fe4e27949e 0x121c29c4e298d62 0xac615883d69c57 0x1a8a6d1cda30985) (w 0xc02716c69f0cce 0xd8469b4e2f840a 0x38ce3678bc69c63 0x3d271ac5cd0acd)) (q (w 0x18c45e44df99bf2 0x3140f182e29793 0x31262c88c489c6f 0x38e62c886310ae9) (w 0x38ee2cd84010835 0x26fa71ec1bd1bd1 0x17242c54e3f89c6 0x9ac2fa82548b17))) (q (q (w 0x75e0eb806304e6 0x9ae243859b1671 0x2ce61e28b7701e9 0x390631a862d14bd) (w 0x1a22721c5c715a9 0x391e1898e458baa 0x6640c483a10561 0x6660a882fc8313)) (q (w 0x2752158c0e50601 0x100426043a18626 0x3926367868a93ab 0x1a32725c5bb0d19) (w 0x1b345c54e4d8baa 0x394636589ec9c9f 0x3852729ca371955 0x18c46754e558d96)))) (q (q (q (w 0xdb44fd4e579956 0x1d746c080f49cb3 0x33ac3564d818e02 0x1abc539853699d7) (w 0x397614582089cb7 0x3d472fc7011051 0x365a730c181163a 0x14c04f80a1155e)) (q (w 0x126421584330032 0x1eea00cc4e90dc2 0x1ddc1784aaf8b82 0x134463f4d978f82) (w 0xc6c7244c7f81b2 0x7c40f686f29cc7 0x197c39f87308de7 0x39960bf82ad01ea))) (q (q (w 0x399e19286e50d1d 0xf2a734ca0d13dd 0x100425e4e6b8302 0x23c04585389cdb) (w 0x39be2dc87ba8117 0xf641eb81990f51 0x182c34e4199874a 0x39ce0ee8dd49ce3)) (q (w 0x1a8a112c225085d 0x186273ac5110c36 0x16e42b046198b72 0x2b863628ae09cef) (w 0x1a6a73cc74d0ded 0x5440854e7b8d8a 0x190c2c24e7d821e 0x1bac3ca83ea9cff))))))) (q (q (q (q (q (q (w 0x13ec28b85328dd7 0x48c094853a9d03 0xda415f8ad69d07 0x121c29942bf8646) (w 0x3a1610182fe95af 0x3a1e27d85170a6d 0x31fa744c4090f75 0x3a3646e8e8b83ea)) (q (w 0xb7a747c3490665 0x2141de4e9183a6 0xa2c0dd4e938106 0x135c07b4e95850e) (w 0x25bc57c4e978086 0x28464b78a1095f3 0x100426485191919 0x3a6615583c2991b))) (q (q (w 0x2a74dc5c90d19 0x22842234e9d8042 0x3a862e485889d3f 0x1e942c44ea38406) (w 0x2972752c1df039a 0x1624019840909de 0x29762e4868d0406 0x28611780a10465)) (q (w 0x1632753c20505fd 0x139425b4ea98c7e 0x55c0724eab817e 0x3a5e0c08e9682af) (w 0xd9448c837d125d 0x16442bb491986b2 0x3ab46d887e89d5b 0x1ada6d8c5190c62)))) (q (q (q (w 0xb72757c47b08f2 0x287c58e4eb186da 0x249c37189849d67 0x1b3c371899a9d6b) (w 0x1c5428e86ae9d6f 0x1b0c3444eb99a72 0x3af62fa82509d77 0x3afe54886e31035)) (q (w 0x24b2760c38d1955 0x24b2761c6e10dca 0x3ade75b89310d96 0x3b1636c86d51259) (w 0x3b1e49582a511c5 0x23a2764c3631a45 0xa9464d4ecb8d86 0x1b0c4cd4ecd9d96))) (q (q (w 0x3b4636a89849d9f 0x3b4e0e581db1035 0x364a575c1dd15d5 0x364e16f82e10396) (w 0x364a76ac1db1809 0xcea6c9c89506e2 0xdf453b4ed786b2 0xd0c1ac839719b2)) (q (w 0x3b6e1ab82e09db3 0x3b52733c4e91ccd 0x177c7334ed5818e 0x72c0ed87ec9ccf) (w 0x3b7e0ee8aa29dbb 0x2a62770c17b10dd 0x76c40b4a9989d2 0x128622e84a09dc7))))) (q (q (q (q (w 0x3b961c286390d59 0x10ba510c5911441 0x1962026c04d07ee 0x55c17e43f78fc6) (w 0x3b9e25985668fc7 0x3340054ee985c6 0xbc01882fe9dd7 0x3bbe29386b69ddb)) (q (w 0x15d2778c0cd102d 0x3bce20080d91b46 0x130c701c6291c05 0x121c6e74ef58aea) (w 0x3bde3018dcf8302 0x1a7277cc7cd0a69 0x8f42f84efb86de 0x57417d45f18c56))) (q (q (w 0x146425e4efd85fe 0xf9c1f489c49dff 0x3c0658e888287cf 0x14e215ac5950569) (w 0x60c29d4f038912 0x76c16f4f058912 0x166c3188c8c9e0f 0x300e1b48c029e13)) (q (w 0x1f8e1a987e316c9 0x1a8a5b2c5191c55 0xe6417d4f0b86be 0x28402a82329e1b) (w 0x8ce01984088143 0x32aa204c3990fc5 0x1a2a3f1c7e51046 0x183c34e4f0f8946)))) (q (q (q (w 0x3c4e78488c09e23 0x12fa78ac5bf0b11 0x3c244be4f178a32 0x3c6e1018f149e33) (w 0x942619c3531865 0xe6c19f8f1d836e 0x3c863c583c89e3f 0x3c8e4a78f0912ed)) (q (w 0x1a3a792c973088d 0x3c2793c5db0dc2 0x29d448d4b7796ee 0x3ca61b7835911d2) (w 0x37ce06c84cd1be5 0x1a7a795c6130d39 0x92419f4f2d9936 0x3cc673e80e69e5f))) (q (q (w 0x106c64acc9501e9 0xb8a244c48902fe 0x2ad2799c0c103b6 0xaac10c4f358daa) (w 0xd946f04f378b3a 0x3cee0dc820a9e73 0x111a206c0330819 0x24342234f3d92de)) (q (w 0x3d0646d84469e7f 0x2a3268ccd191a81 0x183c6a24a8d9a42 0x35163098d469a83) (w 0x39da696c0bd1a59 0x3b0c75a4d478c2a 0x32766a28c9c9cef 0x2972677c61719dd)))))) (q (q (q (q (q (w 0x175c0264a5d8626 0x3ad61898e9a809b 0x102a761c36f1a01 0x176400c440b8066) (w 0x2f262c88bc88033 0x2e4276fc5d71dbd 0x16fc7524b918012 0x2b1e7768ac69d4b)) (q (w 0x360a62ec83318b9 0x25a46bc489f913e 0x75e00381d69af3 0x2b4a375c3e10dd5) (w 0x11c46514ad39586 0x1e8e3df87a29947 0x30c224dc5510935 0x9c6db47bf88e2))) (q (q (w 0x1bce01486f29863 0x3902649c46d1925 0xd9c0c44d8388e6 0x36de2688ef28313) (w 0x12221f3c3e107cd 0x47c420448989ae 0x384e28c8e129083 0x2982317c4730c5d)) (q (w 0x12347324a619a3a 0x30fe6b68c3e9c83 0x161a197c349065d 0x39126b6c0310066) (w 0x246fb4e65863e 0x122601f84889bef 0x3902420c2571081 0x18fc2fc4e41807a)))) (q (q (q (w 0x340a306c2490c1a 0x16bc6334d0383d6 0x302e0e48c0a98cf 0x2742779c3750d75) (w 0x1d0c0c349d18eae 0x1b9426f8dc2830f 0x3d0e2ec8ad48e87 0x3d276dc0bd1db5)) (q (w 0xe0c47d4f458086 0x182c6654f479322 0xce27a4c69d1cea 0x6dc4074f4b8bea) (w 0x3d3e30485629e9b 0x3bba7a8c24d0671 0xc9c00c4eef8c82 0x79c1724f5397ae))) (q (q (w 0xe6e1cd8f509eab 0x24023fac0730fe9 0x74c1724f518636 0x3d6606581369eaf) (w 0x3d6e0e581db101d 0xce27aecc3b1639 0x1bfc6504f5f873e 0x328a37fc5b316e2)) (q (w 0x18d429d853302fe 0x142c6654f618ca6 0x3d961c682ec9ec7 0x3d9e4648f091199) (w 0x26744c386d11331 0x24c436689268da3 0x1a74232869e9ed3 0x38227b6c6c31ed7))))) (q (q (q (q (w 0x13bc1194f6f863e 0x3dce1c18a4c9ee3 0x3dd64c685af12a5 0x3dd42d485b5129d) (w 0x23242c888c69eeb 0x16a44c94591918a 0x16744c64f778b2e 0x16462c88f771316)) (q (w 0x231a65bccb711f1 0x230c45d88c11ece 0x188e31184469ecf 0x24aa7bbc1cf1cb1) (w 0x24b448f89311e12 0x3647a24f79924e 0x188e30886229e8b 0x19447ba85a71189))) (q (q (w 0x32842438c7a9ef7 0x230c15589849efb 0x3e0633c898a9eff 0x3372605c2011815) (w 0x14bc1e44cf799ee 0x1632297c78b0ffa 0xc3c7864f838842 0x3e1674589529e1b)) (q (w 0x3e1e4648c411331 0x8ca7c4c31f157d 0x1b0c35b4f8b95aa 0x3e3623d847912e6) (w 0x3c8e4c58f231301 0x2afa589c6d71625 0x1b247574f8f862e 0xd7c7c789229f23)))) (q (q (q (w 0x3e5636486be9f27 0x11ec2c64f97873e 0x3644ad4f9988ee 0x3e7675789729f37) (w 0x3e7e09d80c70f09 0x160a7d0c4d312b5 0xbc27d1c47b08ee 0xc6c16f4fa581a2)) (q (w 0x3ea6200895a9f4f 0x3eae17280cd0f09 0x3eb623c847b0d81 0x25bc7d7c3591f11) (w 0x19e44b74fb18cf2 0xa741c18db49f67 0x3e9c4918cb91ec6 0x25bc7c683590d3e))) (q (q (w 0x199c7cc89670cf2 0xb327ccc8bf088a 0x1b5416f8c150636 0x21403d867912de) (w 0x6dc7d88f9906b2 0x273c12982510592 0x2142228d45193a 0x4c41704c1592d6)) (q (w 0x3ec60b98bda9f33 0x2afc16f801f0f09 0x3aba7dac30505c2 0x2ea47d94fb78d8a) (w 0x3ece4b58445139e 0x2c727dcc3750d81 0x19e44e74fbb86ea 0x258a7dec96f088a)))))))) (q (q (q (q (q (q (q (w 0x1445614fbf8cf2 0x3ece7d988be9587 0x256a7e0c355067d 0xe9435f4fc3899e) (w 0x214c4f28cb89f8b 0x3f1e3718ce493cb 0x11ec33a8bb50599 0x83c042807b08ea)) (q (w 0xdd46da4bb58daa 0x236c18d836507ae 0x1af27e4c8f50daa 0x248c6da83750706) (w 0x236c23c847b1f92 0x318a7e4c8f50daa 0xd94716833f0262 0x21404183bb1d26))) (q (q (w 0xc6c1eb4e939f6e 0x3f2414e892306ca 0x259c74986d511b6 0x3e6419f4e938b82) (w 0x392716c3591c5a 0x7a40da82ff01f2 0x20c65c82e1003e 0xc243458555041e)) (q (w 0x6d425382e29f33 0xd941dc82fb0416 0xc243458e2d1f32 0x19ac2e08fb71d26) (w 0x20c6a286d5176a 0x83c60a896b010a 0x19ae22289cf1f66 0x39625dac1a10aa1)))) (q (q (q (w 0x14042a44c15837a 0x3a4e2708bb49c5b 0x3e6623c847b1f89 0x58c4ad8f451101) (w 0x15242a784e1098e 0x16322a7c47508f2 0x14042a74f4583d6 0x73c0f087848a9f)) (q (w 0x19ae3358fbc9f67 0x25ac7dbc6dd1381 0x32c7644fbd8cd6 0x3f261a9869c9f8b) (w 0x259a7e5c1f505e5 0x3d165b782ed1e8a 0x3ee24fcc0cb13f1 0x39aa7dcc47908f6))) (q (q (w 0x78c5fe4fcd853a 0x3f461ac82e09f9f 0xc1c1dd8f1d0671 0x111405e8edb05ca) (w 0xb9278ec0850106 0xcec1288131036e 0x21404184450672 0x3f561838bc29fa7)) (q (w 0x256a7ebc3771a5d 0x3c7474f4fd98586 0x111422088db0696 0xc1c1704f1d9246) (w 0x3f7618382e29fb7 0x3a447efc1e70f09 0xb9425a856a9fc3 0x15a27f1c5d103ba))))) (q (q (q (q (w 0x25227f2c2e5096a 0x163c7f3c5cf1bce 0xb3414e834b167e 0x22fc7f281e311b6) (w 0x143c4af8e9f1fc6 0x110434e86a30db6 0x25ac042807b088a 0x25bc33c89630cd6)) (q (w 0x3f7a7f1cfbd1246 0x25bc33c896303a6 0x16847f38b3e9fbf 0x1ec45f82cd053a) (w 0xd0c7de8923010a 0x110422283711d3e 0x2eb44b3836f11b6 0x258c4b58fe31fbe))) (q (q (w 0x2cfe335896f0cf2 0x31544a4859f0cf9 0x2cfc2e8856b07e6 0xdf4697878b1452) (w 0x1b1436d897312be 0xd644868fbd1246 0x110422283711d3e 0x3f8c7ef8bad12ce)) (q (w 0x25bc33c896312d6 0x17441664b3f8cd6 0xdbc59f866d0ce6 0x1ec23a847b1fc6) (w 0x258c335896b010a 0x2cfe7de896f0cf2 0x1b543398efb0599 0x21403d847508f6)))) (q (q (q (w 0xefc59f866b12d6 0x176c36a866c859b 0x25ac23a847b059a 0x2702166cb3f0cd6) (w 0x19ac16689230dc6 0x2ed2166c96b167e 0x1e44507466b89da 0x2cfe2dd8fa292d7)) (q (w 0x15425dacdcb0cb9 0x6e4104455189be 0xbc4537821c9f7b 0x10c271894894df) (w 0x3f8e5e388809fbf 0x3872718cfb31c61 0x6d46684e1d86e2 0x32e406387851fcb))) (q (q (w 0x3b2618d83631d92 0x38ac1508cdb0fa9 0x256c718851911b6 0x163c18d89490086) (w 0xb343a1895f098e 0x278c6e18f9912e6 0x3b2474f84e302ea 0x1104074874312be)) (q (w 0x1d0e7f18dc3088a 0x3ecc0d382cf07bd 0xe5c1a78b5f1782 0x257c7ce895b1b1e) (w 0x1944042808300f6 0x23d418d820f059a 0x20fc5e388810e86 0x2cc5cd41a78636)))))) (q (q (q (q (q (w 0x1d0e16f82e1037a 0xd0c09a8deb1765 0x16d40b182ab0e86 0x4d616684d10086) (w 0x220409a89dd1291 0x248c4ad8551032e 0x140c2a44135834e 0x259a281c47508f2)) (q (w 0x1a144a48fa31d16 0xc2447a850309d2 0x256c09a83211102 0x36440de8bb2826b) (w 0x10c3a180cb0686 0x131c16682ab1292 0x6044f1858f0612 0x257c0d389231102))) (q (q (w 0x140e4f484e3026a 0x1e1c4eec7b71c2d 0x139c4408e31941e 0x23d47ce85190706) (w 0x69c49182ab0a06 0x4d44af895b059a 0x3b26190868a8a07 0x14641c18e311102)) (q (w 0x248c15588f51f3a 0x257c4ad82cd034e 0x140c53d8503026a 0x140e2e38cc2826b) (w 0x1d0c072894905fe 0x83c04280831972 0xc2434584c713c6 0xb344f4888102e6)))) (q (q (q (w 0x110422281351d3e 0x335a3a1c1a71246 0x1e2c39787571fbe 0x163c3a183430796) (w 0xc2434584c713c6 0xaac4f4888102e6 0x111409a8e9f059a 0x1d0e0d389230882)) (q (w 0x1542661c83f12bd 0x20c03d8b8b034a 0x220209ac1a7026a 0x256c28c8e3113e2) (w 0xb34155813512be 0x1d0c47a8f9d0706 0x1b6409ac1a71246 0x154606082dc834f))) (q (q (w 0x1a0457782090b19 0x11dc042847b1f46 0x3f3a3a1c135041e 0x14ba7cccec30262) (w 0x258c75687e51046 0x18c41cb8b2d1f32 0x259c2ce81f51b16 0x23d41dd83830e86)) (q (w 0x248c15580850106 0x1b5c4af82cd034e 0x279409a86c312e6 0xcfc09886a28a5f) (w 0x6dc0da82fb0772 0x32e4170801f03d2 0x189c04280830612 0x111422082cd0ca2))))) (q (q (q (q (w 0xe5c78e88808e87 0x256c66c8a0f169e 0x1fe44028a37139a 0x171c4a484870cbe) (w 0xe0c6da89671f46 0x16a4301874311ea 0x248c155820f12c6 0x14bc46d82cd034e)) (q (w 0x1b0c4b986d712be 0x60438e4743826a 0x1f7c1cb8f1d1102 0x69c49188f51b16) (w 0x25cc36b895f0a5e 0x2cfc4b381350d86 0x32e2297c2cd0e86 0x1d0c29783091fc2))) (q (q (w 0x5ec76c895a8a5f 0x1b0c74f895f12e6 0x111422083710dae 0x69c49182ab026a) (w 0x28ea09ac52f059a 0x32aa0d3c0c50642 0x3ea44a4452f94ee 0x11dc23d8f448e3b)) (q (w 0x1b1c71647439f72 0x202433e84c718aa 0x11d423c874313ae 0x4d44b782cd0b66) (w 0x1abc25c895a8e87 0x1e1c4eb8a3705de 0x14042a581630792 0x11d423c867d098e)))) (q (q (q (w 0x25bc16682ab0b66 0x17a23efc383026a 0x7ac61386a30aba 0x83c32881bd0432) (w 0x25bc16682ab0b66 0x137419582df026a 0x58c280854b09c2 0x2d3c1e489670686)) (q (w 0x277c4e6875d1682 0x11e43ef8809102a 0xaac1df820f08ea 0xe0c1748135059a) (w 0x27961b88a548fbf 0x3a7c0bd8c551565 0xb34222844113ca 0xe0c4af813512de))) (q (q (w 0x1d0c4b987df0dd2 0x4d416683bf0ca2 0x4c41328bfc8e87 0x20c34f869d1fa6) (w 0x3cfc3efc33b0672 0x11044b986e906fa 0xdd41df8651088a 0x19f440a89cd141e)) (q (w 0x22040c08adb0686 0xaac62a85b312be 0x1b0409a896f059a 0x11ec4408a0f06ea) (w 0x27344af82ab08f2 0x16cc62a867d102a 0x28ee09a896f059a 0xd0c1af8bb91d3d))))))) (q (q (q (q (q (q (w 0xaac2d984450882 0x1f7c09a896f059a 0x25cc374837d1e7e 0x111422083751f5a) (w 0x257c1df82cd0ca2 0x2cb609a896f18aa 0x3a7c59fc0bd1fb5 0xf241e1817b0686)) (q (w 0x20544e68a3b165a 0x11044af8c550cfa 0xb3415585b3088a 0x37a251dc13512de) (w 0x252459f8881182a 0x3a7c284854b09ba 0xf0c3d7834711b6 0x20540b189cd0eba))) (q (q (w 0x11e4220867d1566 0xaac2d9844508ea 0x28ec09a896f059a 0x2cb6486874311ea) (w 0xfcc4b385bd0855 0x25cc4b183471962 0x65c36386791d3e 0x2524280854b0a92)) (q (w 0x3e84440895b099e 0x11044868b2d098e 0x11dc222847508f2 0x4d44b782cd0556) (w 0x2cb63a188f51476 0xfcc25b80fd0859 0x14042a5867912c6 0x131c4ad84cf1292)))) (q (q (q (w 0x83c23b847508f2 0x3f651d813512de 0x11d423c85010a95 0x3f455984e102c6) (w 0x4d44b78a3b059a 0x18d473c81fc982b 0x196410f81af0c62 0x1a8c4a485fb0086)) (q (w 0x1d74427846b09ba 0x19f4408873f102a 0x25bc16685b31f42 0x3a7c284854b026a) (w 0x58c0b5817d02e6 0x30544408fa11566 0x11ec5968c0d12e6 0x111423a84790882))) (q (q (w 0x4d44b782cd0556 0x7f63a188f51476 0x1e2c51480fd0cf9 0x16cc0fe83430786) (w 0x4d44b782cd0556 0x3cfa07ec74311ea 0x1114220837d06b2 0x2cb608f811a83fb)) (q (w 0x7f4606cfd51101 0x30561ba8fad12e6 0x11dc23d81b90b19 0x9441328faa9cf3) (w 0x196431889671c5e 0x140435181570bf6 0x25cc1668085088a 0x1cfc19c833b1f5a))))) (q (q (q (q (w 0x3a47d0867d1022 0xdf479f81fd182a 0x11142208fad12e6 0x16cc1558a3b06ea) (w 0x3f4166813512de 0x94207ec74311ea 0x348c0db801f1666 0x20c03d84451a6e)) (q (w 0xd4c19c8853010a 0x7f607e89230732 0x1d0e07e8fc51245 0x33c6c18cfb05f9) (w 0x5d474380f11362 0xb3449b884f19e2 0x214c6ee895e90a7 0x2cc3a18e9f1a92))) (q (q (w 0x1c043e883031a46 0x202440a8813146e 0x11142208fa10cfa 0xb340fe890d0b66) (w 0x3f44918f9112e6 0x3a4a0fec13512de 0x7f460647438dbe 0x7f607e892306ca)) (q (w 0x248a429cf9112e5 0x14da51dc0fd06ca 0x2f0a091c1290246 0x1b7c71641298632) (w 0x11e42638c4d12be 0x1c042a74b3388ea 0x137433e8949102a 0x11d423c85010a92)))) (q (q (q (w 0x7f447a82cd0b66 0x1b7c09a896f1666 0x25ca2a7c0fd1246 0x11ec1ba838d1f2a) (w 0x2c744294c0d88f2 0x202451b8c0d12b6 0x16cc2a7895f0cfa 0x2ccc0fe88f5059a)) (q (w 0x4d44b780fd1246 0xbac78b895a982b 0x257c33e88090f6e 0x2ccc16685b30a9e) (w 0x3e5c4b9813512de 0x3f4491847b08f2 0x110460a8f3f11ea 0xbc2175c1fd088a))) (q (q (w 0x275c175854f9f36 0xb342d9867d1012 0x4d44b78b3311ea 0xbae0fe80fd1246) (w 0x220418c8edb0235 0x20c1ba833b05d6 0x3cfc51d80fd1246 0xbae2228441182a)) (q (w 0x3ecc626cf1f0675 0xc6476d8b5f0236 0x2202678c083088a 0xbac6788cfb9fb2) (w 0x20244eb8c151e7e 0x23d451d8b330cfa 0x110407e892303fa 0x4d44b785b3088a)))))) (q (q (q (q (q (w 0x11ec7cb40fd859a 0x11142208f3f08f2 0x7f62df8c26826b 0x22fc10185c9184d) (w 0x16fc2c142eb81fa 0x3f445f847708f6 0x22fe07e88be9477 0x2cce4b385c90b05)) (q (w 0x2b0e27385df1585 0x11d41f9822516b5 0x22fc2df8c2708ee 0xb8c0e5800a844b) (w 0x11d42eb8b4a982b 0x22fa5a5c8bf08ee 0xc2c17d4cf19776 0x1343c24ddd917e))) (q (q (w 0x11d44ad84011292 0x15ec4b188bf08ee 0x277c6ee81eb1d5a 0x18c42cc8b831012) (w 0x22fc1858cf112ce 0x1361668fad12e6 0x2202185cc0d05d9 0x153e0f588f50a9e)) (q (w 0x1234649819b19e5 0x228428c8e870a72 0x6544af8c550b4a 0x315c15f896302c6) (w 0x8341648a3b04ae 0x24dc427846b088a 0x204c3e888bf01fa 0xd4c1df88110e7e)))) (q (q (q (w 0x23d41c98395059a 0x11ec23c8f9712e6 0xd4c19c40fd92b6 0x7ac07e82ec832b) (w 0x1342a7819511ea 0x154207ec80913ae 0xd947c7878503b6 0x3f4185890c832b)) (q (w 0x23d440489d703d6 0xc8c0ca40fd809a 0x275c6068cfb117e 0x65602688f51012) (w 0x23d20cdc6f90f39 0x1f7a106c8811f36 0x65448683530dbe 0xc2c78b895e8617))) (q (q (w 0x22043db895b09a6 0x65409a8973041a 0x257a026c809009a 0x28dc45f82bf1b42) (w 0x83616686311012 0x8341288f930235 0x214041844512ce 0x257a106c3bf117e)) (q (w 0x315c15f816316ca 0x39e44a48251099e 0x256c1068c270b96 0x1f4445f8085088a) (w 0xce416683531026 0x25cc026833b06a6 0x654486813506a6 0x2c744af404d81fa))))) (q (q (q (q (w 0x1341ba8809146e 0x1d0c161888081fb 0x3f41ba880913ae 0xd947da404d809a) (w 0x13645f804d11ea 0x54214810100a9 0x22fc03d822d045e 0x136026895a802b)) (q (w 0x214a02ac48d1a65 0x3eb44b9404d809a 0x197207ec37506fa 0x5ec418408f811e) (w 0x13745a58fbe8203 0x6560c08bce826b 0x16944b3822512c5 0x3f02106c2cd0b32))) (q (q (w 0x2ff47d58131048a 0x89645f808303aa 0xa94117c34b1611 0x89611288db1fa6) (w 0x14044af817b059a 0x1a6428788a11246 0x3f607e83c6857f 0x11ec1ba837d0d79)) (q (w 0xafc4868d2f08f2 0x248c280895f0d26 0x95215fc50f1142 0x9bc1368069000e) (w 0xa9446d836f03aa 0x24341a380fd0522 0x21403d84450882 0x1a645088bf059a)))) (q (q (q (w 0xafc03483590449 0x1404450895f02f6 0x1a616689230a1e 0x259a03dc3770785) (w 0x1a9c67e83b919e2 0x248c16680850106 0x27340344225921a 0x2cfa034c04d102a)) (q (w 0x2284440825586e2 0x1b1c4af817b0302 0x89407e89731d5e 0x202451b832d068a) (w 0x236c1528815139a 0x248c45f83051c4a 0x77431340fd859a 0xd64351822585be))) (q (q (w 0xc1471280fd121a 0x194445f84450882 0x36fc11240fd859a 0x194445f84450882) (w 0x22fa112c359059a 0x166451941fd83fa 0xce416481fd12ce 0x20c22286a70776)) (q (w 0x248c46d82a5010a 0x3e6c07841fd859a 0x1b1c62a895f0302 0x2cc0fe897304df) (w 0x111431381dd05ca 0x1cfc40a87010ca2 0x248c47a82cd1022 0x22042fd83590882)))))))))) (q (q (q (w 0x7f645f8225063a 0x248c40a870104dd 0x4bc7cf426f9102 0xcec61e82670236) (w 0x2cc13783bb0672 0xc740fe81d517fa 0xd64351869f044a 0x23d445f80850106)) (q (w 0x4747ac412f81fa 0xf241a381631142 0xdbc1bb808300f6 0x4bc48689a111b6) (w 0x248c03480fd11ea 0xb3440a89cd009a 0x75c7bb878483fb 0x75e45f836f010a))) (q (q (w 0xc742a5801505b9 0xf14440895f02c6 0x22841a38ba11a5e 0x7540fe829103ae) (w 0x7ac4d088db06de 0x4bc486837705da 0x248c03480fd11ea 0xb3423a8479009a)) (w 0x273440489d7117e 0x15902a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(8,10920940892388331929605),(10,25301737593),(12,75264524615074624495222936),(34,9740205143287027277828),(35,193140408490553001469529890820),(41,756688309946753156),(42,106389641527147773028442129),(43,900812294115631236),(57,14942214005766452543494),(61,11806208974139200823344),(69,12986944728738331500553),(71,111225344864159679268397065),(75,129660245848911147956273160),(80,574464631308560197744541761668),(88,1950072933779144723),(111,10256777031044749778962),(112,10256777044239291965458),(114,10604445847),(115,12215107735),(128,36574175444402937182822429),(145,106389051217824414605484053),(148,12953551001),(149,703177749821822150881258446868),(152,121506639339669),(154,123708951306361),(159,11807330373195262287903),(166,130869688240410236721250326),(170,15034212513),(171,10403119255),(195,1947304454500553425822304321011718),(196,5192806948168473227682587933384838),(197,8301962670360853979270),(199,8301962670360853946502),(202,2454451367926380991922908166463513),(204,633902377953528098685929840774),(205,12064467880474358890500),(211,136904566841478),(215,10920940892388331905032),(217,15237276342003666550819),(226,89464348029139843910148101),(236,127558718169257),(249,487302628425351562695454515688255405555718),(253,10847144907794660253730),(260,819750800968704162),(261,1035923583082487970),(262,113812943347817),(279,96721112518166858103521309),(281,1638599),(282,72846340790327503503016072),(298,12282208409),(309,111225861386506744732852297),(321,633902075796053851399440351440),(335,89464347776934416151093256),(344,855784545655701656),(346,13208332683068834390054),(347,8892258482369632387206),(349,8892258482369363951750),(350,8892258491165993844870),(353,1396163717401862169),(354,77077544396103195135762582),(356,128654404575399),(357,206718655995932),(358,1695856),(371,17248616520),(373,136904701501623),(390,69823067010598546839830662),(407,20741383209188952404685426699574670144533995710796372646166534),(411,234972378682401629920674220171352545369729375154601990),(416,70729171052472615723876506),(424,77077322904563323418026144),(452,119686534117683002794442758),(459,1523770),(461,1058452027922145455),(464,1153058409979240617),(465,5192913414941192748050597348114566),(471,9408767324131020636294),(499,2150185509078721673959301611405318),(501,1459208065542299652),(502,1459221259950268420),(507,13245271212161739063344),(513,179226167279687),(514,179227241021511),(515,179227241136199),(516,869297544769233048),(517,1121528813467664583),(518,1884359),(543,277332120402588647808542720046),(559,17181548741),(564,72846488485888830138253452),(580,31435650307131915578294289),(583,12396644407632368042000),(584,12396716465226405969936),(589,5192928275965058066074050271379590),(590,1008921229187940496),(591,1080978823225868432),(592,1080994217730908304),(635,1878052727834763290),(641,75264229359068208665256101),(650,12618009845614873600070),(657,14757827656764711682078),(659,15034212510),(660,17047478430),(663,314470925933212750347397103648),(690,1085497267937943716),(704,3383611),(709,9187550532425552830630),(712,1080990369708310633),(760,126941380510144312243609645),(774,1085496718316232877),(780,132506655170733),(785,130307497509037),(791,153826074712310752356334116195437035700228),(797,13503521126143666995246),(798,13503584177088541573166),(804,1144046262788374758),(805,1080995317913796782),(806,1144046262788374702),(807,129757943210201),(821,9445854485755456921753),(840,1121528812863422633),(850,140753663393965),(852,314470925711887851907893633044),(872,9482743415871583944800),(873,131403183644834),(885,22972247214591635689095172),(886,14352044320389790793794),(887,14499438098204019703812),(888,14647012050793696116740),(889,1582191373794258791636246970105860),(890,14794766178158820032578),(891,14610172612439680614406),(893,15089787958356128956422),(894,2892119),(895,36574175336292354722398233),(896,3547417),(897,1860034479021023257),(900,3252489),(901,3350793),(902,1582216129874555527191914881269764),(903,3219725),(904,2662669),(905,14351918195407746891782),(906,14462598659850004201478),(907,1878015339741216787),(908,14794640053176776130566),(909,3122224120148755144278218918196238449356472324),(910,113812876091463),(911,129660762420795607546544150),(912,126940679326662691903455254),(913,1878061525001658410),(914,3481929),(915,3219733),(917,3350807),(919,3449113),(921,3514649),(922,84628386370159656615223316),(923,3219739),(924,21103786506321093292463018965465268249),(925,3416349),(926,3481959),(927,3481969),(928,3514697),(931,3514711),(932,247607956756579826726766428164),(933,3219749),(934,3252519),(935,846777896626454661),(939,3449129),(940,1153058409308422345),(942,3547433),(943,3186987),(944,3219755),(945,1121527164602753190),(946,3416365),(947,3547437),(948,227061969379350),(950,11474271148208413655048),(952,3449143),(955,3547447),(956,3547451),(957,3416379),(959,140203706007647),(960,3219773),(961,13577880060690558484528),(968,1445725305884565566),(969,14499618272979467206722),(971,3252549),(973,3252551),(976,3449161),(977,401132468977764085492573405188),(978,13355991172),(980,1076457628526428294),(981,1058441031329284259),(982,14610298737421724516418),(983,11806208975238712369193),(987,3383639),(989,1148550411701772486),(991,2576128491667288936085706539925510),(993,10872717391),(995,1582191373794258791633498526580740),(996,15705145479),(999,2892105),(1000,3514721),(1001,109962035494984),(1004,3416421),(1005,3449189),(1006,3481957),(1009,1616862092798517310),(1010,3449191),(1011,92369849450536),(1014,139648849444990),(1015,125355198283876),(1016,11031657420266587078702),(1017,1153061708111863998),(1018,13540261456164526620678),(1023,89070911914012),(1024,126454709911654),(1027,10872717398),(1030,3088753),(1031,100066430844982),(1035,89070643478552),(1036,123156175028320),(1037,131952268050544),(1038,125906699354285),(1039,4464440851152175808532),(1048,4464621025928092917792),(1055,140754200305848),(1056,3772827801924709484113824456089625),(1103,386269332112014665571836854288),(1119,1695912),(1155,102265454239802),(1164,1116996619960516671),(1198,141294761148495),(1205,38386973832963681820213273),(1231,11806425149670295044141),(1232,11806425149670093676589),(1233,792356587398734402421600559159),(1234,1080990369707925609),(1235,1008906380210020406),(1236,83571004678233),(1237,123158725075033),(1238,109959283744857),(1239,106389051204313617468227613),(1240,106389641527145573267013661),(1241,12618009843965538787359),(1242,13208377720715449131055),(1243,12618009843414642122777),(1244,11342749830),(1245,13208364209916567019561),(1246,94019318235268),(1247,136903694819497),(1248,17181802689),(1249,17181802721),(1250,2150158270771006118228631549427716),(1251,12617809941),(1252,864796144299327633),(1253,1153024871182581804),(1254,3547457),(1255,130307832283236),(1256,10957658747848140128288),(1257,3088705),(1258,12618036865563303157782),(1259,3383607),(1260,2629943),(1261,176475777458214),(1262,15237447505730830000153),(1263,3383655),(1264,140754200363177),(1265,140754200363191),(1266,2097309),(1267,140754199969945),(1268,140754199961753),(1269,2924865),(1270,140754200436905),(1271,11806353092076257116185),(1272,17181909145),(1273,3137905),(1274,4685981958108659130390),(1275,8301962680807086891142),(1276,12550701213),(1277,12617810077),(1278,1396151622572630038),(1279,500950147141096248461446815653474203107376),(1280,12349374617),(1281,125906430795929),(1282,1031417234474451076),(1283,109961364316249),(1284,15369281670),(1285,38387564223370525569056809),(1286,3137857),(1287,11806353092076257017881),(1288,136355348521080),(1289,226507516346456),(1290,90720582148230),(1291,3449175),(1292,1724930340235698246),(1293,1724930340235698198),(1294,2109588490735310581555671108599816),(1295,3137847),(1296,314470926117851349313292787760),(1297,129757741351061),(1298,15839232157),(1299,125906699264157),(1300,3449209),(1301,16711950524),(1302,3137895),(1303,96718234826097956214775833),(1304,106390158035981836896362528),(1306,1860038329056813078),(1307,3383679),(1308,1071983720276500646),(1310,129757741818020),(1311,129757741351017),(1312,136904768422041),(1313,129757741351045),(1314,106389051217826615440973853),(1315,12953518228),(1316,12953518233),(1317,16712007833),(1318,4685968426419526008880),(1319,2892097),(1320,11843246596168608317472),(1321,1153058409308528824),(1322,17181409437),(1323,1153058409979617496),(1324,2398355985748178763798),(1325,127558718529700),(1326,136904701305001),(1327,2150158270771006118235229424582662),(1328,500914421643819640010762882085025894088710),(1329,17047478433),(1330,1720444882952609847),(1331,136902688047273),(1332,7379472288206509449257),(1333,140752052519061),(1334,14966554779),(1335,31434100636496944452255752),(1336,125906699059334),(1337,3137889),(1338,31132238197548901095252000),(1339,14130498728526183006240),(1340,1153058409308528856),(1341,140754200232119),(1342,115463853326537670055673911),(1343,101715094208552),(1344,101715093749800),(1345,905324690440110216),(1346,120960776175769),(1347,17181671617),(1348,1062975419631304873),(1349,129757741654185),(1350,141295700672576),(1351,102265454100538),(1352,105563988983872),(1353,129757943210185),(1354,833258850064728128),(1355,15237474523479364001817),(1356,1121523865665216696),(1357,900812845280428104),(1358,136905372541097),(1359,1026913634846801964),(1360,125907034898605),(1361,127558718398628),(1362,125907571646628),(1363,94568872706092),(1364,140752857825453),(1365,136350314561656),(1366,2629933),(1367,1148554810352263366),(1368,16174817453),(1369,36574175403855696391118880),(1370,140753663131821),(1371,16711950520),(1372,129757741654180),(1373,1121506820483260569),(1374,1148524020469555354),(1375,103366442426531),(1376,1121523864054538393),(1377,1121510120158994585),(1378,828762948092846230),(1379,7600887321315891134608),(1380,1153061708312879287),(1381,140203706032311),(1382,9187491964736656031880),(1383,136903694753976),(1384,136902151176345),(1385,594281344819634413499311063176),(1386,136904768561336),(1387,106389641527148872808988745),(1388,1148524020201087126),(1389,36573843362462369485029408),(1390,101166412365958),(1391,11342651526),(1392,140203907670206),(1393,136904768299161),(1394,12349448356),(1395,5192853998051396058752934149816464),(1396,17180762205),(1397,132506722279593),(1398,1085495068914688169),(1399,12349448355),(1400,14765490285),(1401,15571132589),(1402,103365704179860),(1403,11611168916),(1404,136355617022072),(1405,103366643630143),(1406,9187307297360724541576),(1407,140204444549336),(1408,869297544769233046),(1409,136902688121001),(1410,17181450397),(1411,77379554481080115515695264),(1412,11806776430441095626784),(1413,101166412439686),(1414,777520042473505123402571538487),(1415,17181671581),(1416,1031445275444060308),(1417,136904298692765),(1418,7969714102104837243016),(1419,7416311779893550694536),(1420,140752253837469),(1421,17181401245),(1422,1720444883154165822),(1423,140751314321579),(1424,127558718398627),(1425,9371810715761507786807),(1426,1067458672320086080),(1427,125906430795924),(1428,140204444451004),(1429,15906488493),(1430,10604470301),(1431,125906699231380),(1432,125354527105048),(1433,9187550519231413297254),(1434,101167351906367),(1435,140203571814588),(1436,217897094246462164817825415176),(1437,756671264362012712),(1438,1396185707433091094),(1440,13208440776058034642985),(1441,9372026984762567000251),(1442,111225344855152483302383633),(1443,115457101755155197662519358),(1444,1085496718383685828),(1445,125908578590921),(1446,1085496718383702182),(1447,11806488200064943972400),(1448,84628054184646193965113349),(1449,1085496718383702214),(1450,1148550411903107280),(1451,140753663467740),(1452,127558718136453),(1453,127008962584740),(1454,1004400035360940166),(1455,106115422945444),(1456,1031432077814497308),(1457,17114693825),(1459,136904298758292),(1460,89464311135655545251635236),(1461,20805238791),(1462,1143983578275848215),(1463,1396172513494884393),(1464,1693419987324706841),(1465,99136086609449551411879961),(1466,1693419987324903497),(1467,11843206029682604687380),(1468,30575955995033225141599889792096739348),(1469,1148521271623344298),(1470,36573843362444225194147860),(1471,1396148323769245737),(1472,89464347790447414392070149),(1474,71636972302900499246719124),(1475,66498484090646673965162644),(1476,1062976521021759652),(1477,140754200305817),(1478,84628054328766330044620820),(1479,1153058409174204617),(1480,828762948092846232),(1481,11806425149670160670752),(1482,89465565568321041797029924),(1483,140204444598462),(1484,124831036756651288075624489),(1485,2292130184724847454198364400459796),(1486,1008916277895307353),(1487,1414224295399751739),(1488,11806208975238712238105),(1489,106389641527147773028802592),(1490,257511175503540295367609548808),(1491,1157564758922084448),(1492,16712081577),(1493,257522660409556646080314417160),(1494,1085497268072390820),(1495,125906699264148),(1496,125907034931369),(1497,257511175429753319072771342344),(1498,11843318662559544508464),(1499,136904768495800),(1500,299612925157436709689146867741),(1501,1040435979876753577),(1502,1947311891813782304172406491709446),(1503,1445712109395959849),(1504,12617973917),(1505,12617973913),(1506,140754199847065),(1507,140754200043673),(1508,108203546837467422882717769),(1509,299615645498825792032363225113),(1510,1153058408301568149),(1511,299615645498785259636723654688),(1512,1121528811319918761),(1513,9371648620259916914713),(1514,1582191373794443236556237485244420),(1515,1121528813467541688),(1516,1445703313302937625),(1517,215421214094099937019488895001),(1518,139654620758117),(1519,139654621593726),(1520,792358398794945189599190114336),(1521,299612924825291730821159657504),(1522,812120101421584147896101642248),(1523,1013420430231576724),(1524,93701122533612496628408345),(1525,132506722279625),(1526,1143983582705623129),(1527,1144037459111125081),(1528,1143983582705557529),(1529,11437373174605591011353),(1530,1121523865061171369),(1531,217897094172621145327458762760),(1532,136901949841558),(1533,31133566390147654909009961),(1534,102815948374164),(1535,869298093518258324),(1536,74961665948353913049776276),(1537,9445602264933327020201),(1538,1121499672651006100),(1539,1540314091594899526),(1540,84628054391824420939399176),(1541,1040434329870999715),(1543,837765198806908986),(1544,1085497267937943748),(1545,111225344855152483302449200),(1546,828755250101928068),(1547,3088727),(1548,1697905443869343766),(1549,9408767324130752200838),(1550,900812293511520361),(1551,1035937876733272169),(1552,1540314091997560919),(1553,210022761488511),(1554,1035937873579090025),(1556,140754200363233),(1557,1080987070704001168),(1558,1582186419313723367543556622385158),(1559,127006881923183),(1560,1764762774112797123438590556241924),(1561,869299194237796508),(1562,1153061708246114494),(1563,1058450378654703789),(1564,104465954168967),(1565,3137913),(1566,855787295844180131),(1567,33615953909756450349054972688480033772165342150662),(1568,1080989263015518249),(1569,41210936217158603273843025604647387272),(1570,1396163716931960857),(1571,140754200363209),(1572,13208440776058035019814),(1573,7379517368187006689334),(1574,70729281737447804434161818),(1575,123155503849561),(1576,8264871011733256216665),(1577,729666711377092697),(1580,1148547663124029610),(1581,12215083159),(1582,415961757322706005379592093700),(1583,8412724196295184293984),(1584,1148547113166889158),(1585,16711688340),(1586,1396149973036687401),(1587,89464237222574612355031048),(1588,8855234388183685071007),(1589,1153058409979633880),(1590,136905372786904),(1591,51510160895823749418672850371321397252),(1592,16712007873),(1593,837764099160416317),(1594,111225344855152482161532973),(1595,89464347821972611783745544),(1596,3023145),(1597,10957874945921974403120),(1598,111225344855152482161369129),(1599,3800421132487614578713),(1600,16711909569),(1601,1860043275114045481),(1602,864726316518416407),(1603,106179065807071620372715647736749119029252),(1604,140754601893951),(1605,13577871053491303743536),(1606,38387453524891685003911241),(1607,1153058409979633848),(1608,136905372786872),(1609,2292174757820739162940200003551238),(1610,12138353934861957513224),(1611,103366442459299),(1612,12138426001253162319880),(1613,141303955308608),(1614,130307832283180),(1615,742796666782169733297973993489),(1616,89464679944432381115793433),(1617,2576128492272046993798200480104454),(1618,10921224649951181832200),(1619,34155991723240808589426696),(1620,252563344724350988826827685894),(1621,1720444884228038718),(1622,33615953909756450349072306871418365109981552033798),(1623,1445725306958438462),(1624,38387564200831634429665328),(1625,4685968442364189663302),(1626,9372026982013452738758),(1627,14094321378694709887030),(1628,136901815623844),(1629,136904768684215),(1630,1121526065091354788),(1631,1026915278812160037),(1632,279807698175895012607900786705),(1633,1153058407697547360),(1634,75264118602047520544956566),(1635,28413003779731519931858964),(1636,15827743316089871466528),(1637,128656552149046),(1638,1008892082800304153),(1639,12819038359),(1640,101167352037528),(1641,101167351922727),(1642,1080995318115123374),(1643,49187115374348156415745987398179430408),(1644,14093884482798926438459),(1645,8782738975627823879990097253441544),(1646,119688341966159519812812806),(1647,1445725306757038142),(1648,127558852591727),(1649,128656552230976),(1650,1153058409375342775),(1651,11806488200064876650521),(1652,129207985995964),(1653,38387564232380474274070576),(1654,8412490009117514285197),(1655,132506520756425),(1657,111225861386506195044180016),(1658,1720444884228038750),(1659,172880391634971897449285331096375063085062),(1660,136901479096343),(1662,14093884491596093202491),(1663,127006881472551),(1664,125908846870701),(1665,127558851878951),(1666,128656552034344),(1667,1720444884227678255),(1668,129661463554701342867070988),(1669,25636626511),(1670,141295700803648),(1671,11806208974139200757801),(1672,11806208974139200626713),(1673,141300197097568),(1674,141295700533312),(1675,1585320401054588960),(1676,130299644903468),(1677,12683935772),(1678,1657386792259280944),(1679,141295700803680),(1680,141300197212256),(1681,106115490046100),(1682,12684099612),(1683,1261056276323049479),(1684,11806488200064876781609),(1685,1008897032951955500),(1686,89070979162136),(1687,11806353092076257107997),(1688,10921215642752396894246),(1690,84628054292737532555853841),(1691,106115490046116),(1692,118479416146543790589607942),(1693,864785694038827049),(1694,140754602934383),(1695,1067438881110786076),(1696,15906676848),(1697,131957100478576),(1698,15906218096),(1699,132506655170756),(1700,84628054184644544429195281),(1701,1067481767433076800),(1702,140200686051494),(1703,1396148323769114649),(1704,408383371633673373053801974378318516158480),(1705,49187399129987718660769329979488223240),(1706,299615645498785259636656545824),(1707,980472087565787576298069237766),(1708,6287740115727710018373574700695556),(1709,89464347821974261319671843),(1710,540417582215828345356596821566431277760518),(1711,1860035030454681622),(1712,6715371517390891737128),(1713,34156213156240481751449648),(1714,1085497818029031464),(1715,6346436628220253446184),(1716,1697892797807820848),(1717,564532698138107373520033136656),(1718,130857454854279),(1719,125905625456684),(1720,125905155424300),(1721,15369281580),(1722,130307497345082),(1723,11806208974137992618001),(1724,594245072691046850945888796688),(1725,1720444884026351671),(1726,1071984270166646947),(1727,8892402627246401446051),(1728,71946574860353840919886549875855400968),(1729,2576145827663652890332513010057222),(1730,1153061708514549982),(1731,210022760964190),(1732,4685981958109129007145),(1733,4685981958108927680553),(1734,4685909891718998056985),(1735,4685909891718796730393),(1736,136901479923860),(1737,828762398336139292),(1738,1035916984737120284),(1739,188569935462422),(1740,1076460377775333538),(1741,106115221397652),(1742,6004209792437798451090517064491016),(1743,49187115535280360932369464942370430984),(1744,1720444884026662999),(1745,13245185631672781553686),(1746,2892057),(1747,38387564232380474274332752),(1748,869298644414054428),(1749,102815948374169),(1750,1616843949178806342),(1751,31133308239327159508197417),(1752,2576145825246207174060566898851862),(1753,1400671167065022486),(1754,31133566376633007266439209),(1755,272378244514546306219145355289),(1756,100616455266454),(1757,33249297426078882578489385),(1758,140754200232129),(1760,106180229023547272559514011692603965251590),(1761,1153058408301600951),(1762,140754200355017),(1763,140754602549415),(1764,136901748433065),(1765,3023169),(1766,11843318661460032880688),(1767,18777536198219978401174215792364224537),(1768,11806353092076257116191),(1769,299612925157432206089519497245),(1770,132506520461476),(1771,31132238211059700178690080),(1772,1860056471602651198),(1773,17181712572),(1775,1031430430157774996),(1776,140753663467708),(1777,136905372663977),(1778,1661864000654540832),(1779,299612925157369155694736310301),(1780,89464679944441726964629529),(1781,12349243429),(1782,140204444418232),(1783,136904030265528),(1784,1121517817747136660),(1785,84628386433217747979804692),(1786,111225344864159682825420845),(1787,100616656674968),(1788,26599578080260235085398024),(1789,2048741269480400219812491260272662),(1790,111225344864155832655675433),(1791,15369511081),(1792,140754200109225),(1793,140754602025055),(1794,1589806406750830624),(1795,5192928279889528504252182466789408),(1796,1153058409308160169),(1797,140754603065568),(1798,1153058409375408312),(1799,1860038329056813126),(1800,14130642845363660521497),(1801,314466089639638481471992438806),(1802,140754200436937),(1803,12618009847264073670681),(1804,14130669882906088497225),(1805,6789163018732611969033),(1806,12349317273),(1807,11806353092076257017873),(1808,1396185707835744294),(1809,12349317268),(1810,12349448361),(1811,11843246596168339816480),(1812,2576145827361679770914531381215273),(1813,106389641527148872540430368),(1814,1153045214564909264),(1815,1040435979809480854),(1816,240188780588150954005828599833),(1817,140204444229785),(1818,1121528813735936164),(1819,125906430828697),(1820,13208440776058035019846),(1821,812122821726039217393512292360),(1822,89466598585973777509982233),(1823,16711753897),(1824,2292179711696774774715384676401169),(1825,136904701452472),(1826,1153058409173942441),(1827,1153058409173934249),(1828,1148554808674230456),(1829,1121523316177961144),(1830,1121522215793655977),(1831,140204444491929),(1832,140204444623017),(1833,1860056472676524094),(1834,140204444623049),(1835,38387564223371075928965168),(1836,11611177117),(1837,38386973864503724363726880),(1838,860287595661549730),(1839,3137817),(1840,2576106206630961565373360966385672),(1841,140204444418241),(1842,140754200338601),(1843,1121520015763841193),(1844,14130642845363660619801),(1845,11806353092076122800153),(1846,12618036868861905264713),(1847,1148550411634647238),(1848,140753663516860),(1849,16175112361),(1850,132504910004381),(1851,1157562000948854848),(1853,140203907711196),(1854,7969822189595405746312),(1855,1148550411701772454),(1856,106390158035981287140491293),(1857,106389051190798418794749973),(1858,1040432681274646678),(1859,106390158035981287140098077),(1860,9408924972660920221830),(1861,3800421132487614603289),(1862,51987610601501251000934425),(1863,11584834533905108541466),(1864,125906699354275),(1866,105015105847459),(1867,84628386370172851560062996),(1868,11806425149670295044137),(1869,1121523315305283753),(1870,108312969625734),(1871,128656551936028),(1872,1121523314097201318),(1873,1121523314097316009),(1874,1040457419346722981),(1875,1040432681274597526),(1876,1085496718316322982),(1877,990902432094724249),(1880,828757450199113876),(1881,1400689309610860606),(1882,1121523315305275561),(1883,1157562001888510016),(1884,7951650389208442629143131976761350),(1885,140204444549304),(1886,1067448780742549666),(1887,9482747939263225921600),(1888,14093884491596093153335),(1889,15369732269),(1890,141303955193920),(1891,8486367059600433004593),(1892,140754200232089),(1893,1157562004975632428),(1894,9482747944760381415473),(1895,1157562009539035248),(1896,1157562008465178720),(1897,131952738082928),(1898,1121499672650948741),(1899,12752216218),(1900,57126430886682947704193056),(1902,139649319477374),(1903,15369576617),(1904,5756068751471416713240),(1905,761199057607786520),(1906,1720444883556638767),(1907,1044961022195302549),(1908,1044961022195466404),(1909,10872856710),(1910,12349530247),(1911,9445881516151193469086),(1912,89070643617816),(1913,140754602934335),(1914,59489890029361807156232175743280922646),(1915,153824911860972941793527712595675833540633),(1916,126940790151275311411101728),(1917,17181802669),(1918,101167352037535),(1919,12618144956902229598278),(1920,14093997089282956181528),(1921,106389051217824415410814993),(1922,106389051208817216156344337),(1923,103366442426501),(1924,4685981958111478079561),(1925,129757137559709),(1926,1121502422638190758),(1927,140754200273080),(1928,140753260814524),(1929,50779570405772536815624232),(1930,1040457421292904614),(1932,74958086829595815662329929),(1933,1040457421293019305),(1936,1891547581784653856),(1937,69521647352055065318662244),(1938,139653681873022),(1939,9187564039927108141225),(1940,628930666350993383951505367072),(1941,140753260478637),(1942,1121517266111807552),(1943,1058449279075852442),(1944,65288783480748355504734344),(1945,101166412406917),(1946,136905372434605),(1947,89464680079549715785760804),(1948,140753663467713),(1949,1035923583283822759),(1950,136355146989688),(1952,128656552067116),(1953,136905372541112),(1955,9371972910221762240575),(1956,9445818436615794827318),(1957,1067482317055295675),(1958,819749151499649078),(1959,1085496718383685796),(1960,869296445122871350),(1961,75264524615074624495427752),(1962,125906699059333),(1963,125906699182228),(1965,100066900877366),(1966,1697926885017313342),(1967,1148524020469555370),(1968,32154452272426045992801374437256702236908895543302),(1969,128657692999734),(1970,1396185707433091110),(1971,76775645018635406199291944),(1972,9482747955755497553984),(1973,17181548732),(1974,140204444328124),(1975,140754200354985),(1976,136903761911961),(1977,4685968426419391750192),(1978,1080989268317118505),(1979,11611168925),(1980,628946083992661247586210603072),(1981,8412616109903590531145),(1982,2292179711696774707165239630397465),(1983,8855446054062535483441),(1984,126459139006566),(1985,8781699644806007398566),(1986,594271669280497854515320791065),(1987,9150666049826107293801),(1988,136901815509155),(1989,136904768544952),(1990,16711803006),(1991,106115489931427),(2002,1396146123604959251),(2003,136902151209124),(2007,136901748400291),(2008,215421214094099937019488870425),(2011,16175169729),(2013,1720480069539602519),(2014,819750801170038951),(2017,113807574376521),(2018,12953510045),(2019,1121528813937238199),(2020,140753327628475),(2021,11437445230550092947478),(2022,96717644530287597777657881),(2023,125906632155284),(2024,12550865044),(2026,12617965721),(2027,11806353092076055748637),(2028,1396229688099528729),(2029,103366375186580),(2030,100616321048724),(2034,828762947824410776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471845,get4 s2471845 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471845 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc23d8cfd1665 0x202451b88bf059a 0x13600a896f1f1a 0x35ea034c0d91abd) (w 0x259c3188809146e 0x1b6445f83251c12 0x25bc7c6804d1246 0x38e207ec2cd002a)) (q (w 0x4be4b185df0e3a 0x3f447a8e4719ca 0x1b641928e0912ce 0x22fc166804d1246) (w 0x25bc7c6880913be 0x8ac1eb404d802a 0xd4c7868399176e 0x1a2207ec8bf0db2))) (q (q (w 0x277c45f8e47025e 0x25bc1668f8d1012 0x1804651412f802a 0x195c157829b0bfa) (w 0x135c2438e2b0cba 0x17542ef89631292 0x22fc49b884f0b1e 0x75e0c08f8d059a)) (q (w 0x236c0fec35d0d45 0x14ec15285fb09f2 0x166c243865d0cae 0x299c4a44225859a) (w 0x75c34684c7044a 0x4bc36b895f0302 0x204c3e888bf1102 0x248c31888110e7e)))) (q (q (q (w 0xb34026890d01fa 0x13600a896f1f1a 0x257c7848abb1291 0x3f67c682cd117e) (w 0x13b4097c6d70d15 0x1344ad80fd03af 0x1ab2026c01512de 0x202451b89230706)) (q (w 0x23d41668f8d0c62 0x3f600a896f009a 0x19ac4a48a971101 0x1b5c4ad80fd1cce) (w 0x544b78809117e 0x3682026c04d11ea 0x257c3188809146e 0x25bc7c682cd009a))) (q (q (w 0x1b647e4404d802a 0x136026895a81fb 0x220449183831fb1 0xc4c194832511ea) (w 0x20244eb88bf009a 0x13600a896f1f1a 0x23d47c68e211245 0x8941928bb6844b)) (q (w 0xbac2c585c903d6 0x544b7804d12ce 0x11dc23d880913ae 0xc947874015917e) (w 0x1b641a9869f117e 0x256c7848cc2809b 0xef467285df1292 0x1a9c16680850106))))) (q (q (q (q (w 0xc9470489671f1a 0x13602686d9117e 0x1346018e450c4d 0xb3432884450882) (w 0x13636c88bf064a 0x134041c6d91381 0x2165da83c8809b 0x1a32112cac3117d)) (q (w 0x397c5a3422b8626 0x23d406c838301ea 0x138c219822b006a 0x8944408181099a) (w 0x11d478489490bbe 0x3e3445f82cd08ee 0x1364ad804d1246 0x2cca112c5191b65))) (q (q (w 0x22fc23b847b009a 0x1b5c26f8e2c809b 0x11d423c804d12be 0x13c4106867c809b) (w 0x131c026896f002a 0x16c433e420d81d2 0x1394137c94904cf 0x54263820d1102)) (q (w 0x836026896f059a 0x19e44b18b4b04dd 0xb344af80150996 0x256c106804d12de) (w 0x25bc00a867c841b 0xb342d88fc3009a 0x252200ac04d12de 0x25bc1068015026a)))) (q (q (q (w 0x176c4c94015809a 0x2954456404d932a 0x266430e86a2826b 0x142c74f420d91ce) (w 0x113429c426f8a1e 0x143c456429b8a6e 0xafe2878894855f 0x1622166cd0111cd)) (q (w 0xc4c53342eb8062 0xc8e5ac80a08617 0x111a220c50b1e79 0x540c54445802a) (w 0x21e00a80868317 0x63a223c01513ed 0x5415e418f802a 0x113600a8b1e857b))) (q (q (w 0xada235c015158d 0x541d742b7802a 0x11d600a8c1a875f 0xc3215dc0150575) (w 0x541d1430d802a 0x62600a81888747 0x2caa23bc0150c45 0xfe42224015802a)) (q (w 0x12dc2ad869a88f3 0x13c62898e2a88f7 0x11122a7c37314a9 0x12bc2b045518a16) (w 0x60471383c48bfb 0x16bc2cb89508c03 0x22ec2ca88c68c47 0x13444bc46238c46)))))) (q (q (q (q (q (w 0x5d477c466b92a2 0x121c26b8b730f42 0x1be62858ce28d7b 0x39aa38ec61f19c5) (w 0x6d41044743854a 0x1e163618ba68413 0x1f7e37286cf1311 0x3da20a3c14701e9)) (q (w 0x184c68247df8fbe 0x214e271868a909f 0x6665648eed0331 0x22064ab85df1199) (w 0x82a0c4c1890745 0x184c79e43a39b8e 0x22fe47388a18c4a 0x2d5a46dc5b315b5))) (q (q (w 0x16cc4a948f58d8a 0x182c6a5490d8b6e 0xfd425b4923925a 0x236e15588da926f) (w 0x252632185c30cd9 0x3cf24adc20519a1 0xfd4005495f9ed6 0x259e3648b0492c7)) (q (w 0x25be285861f0d35 0x25ce2db85ad129d 0x270c4fbc60f0889 0x142c7924a3392de) (w 0x2a5e0ab83009477 0x39fa55dc8a10d45 0x187c2224ac38b8a 0x2a4c564c60f158f)))) (q (q (q (w 0x2cae3098444963f 0x253a599c0150d45 0xc0259fc5b10b4a 0x16ac4a94b4b875a) (w 0x1a7a5b2cb3f131a 0x183c2b44b838d8a 0x2ed63128250974f 0xfaa601c6470b19)) (q (w 0x144435147118e22 0x34a44734c0d8c4a 0x306e1af8373072e 0x37f2613c37d072d) (w 0x13c0434c558556 0x330e52783ca98af 0x1622678c0790351 0x3ddc5554cfb840a))) (q (q (w 0x352e31085689a67 0x351c119841f1291 0x19ba4a4ce6f0c2a 0x36ce3368d5f8152) (w 0x162205dc0bb1555 0x2cac46f4dbf8b76 0x38861ae869c9bbb 0x3cf2054c0a90939)) (q (w 0x21a713c6170c12 0x15a20cec19d031a 0xbea0f2c3fb03ca 0x2aaa716caab040a) (w 0x16dc5ba4e39803e 0x1846308856896eb 0x2522723c5110889 0x1b1c51949498d8a))))) (q (q (q (q (w 0x170436a89e29467 0xb8471c82de9cbf 0x76c5554e39957e 0x7843f64e798396) (w 0x64c2354e93839e 0x2be435141938206 0x3362756c6e908d7 0x3b6e6978eaf941a)) (q (w 0x1b543444ef986fa 0x80c7b88ea09e1b 0x20641028db89d43 0x3f6a787c0c101f2) (w 0x79c5554f178686 0x3045554f1d83a6 0x41400b80569e3f 0x336279fc07702a6))) (q (q (w 0x239c1cb829d14ee 0xd0c48c836f06b2 0x314170897d14ef 0x5ec4ce88cb060e) (w 0x261c4978255115a 0x39e41714f4589ce 0x3a846dc80f91eb3 0x3a861838f450406)) (q (w 0x4ea7a2c16f0a6d 0x194464e406580ca 0x18743744f698c16 0x182c6b24f718d46) (w 0x3e3635186e91acb 0x3e4645a8cd91181 0x3e4e46e8cd911a1 0x1a7a7cac9d30cf9)))) (q (q (q (w 0xa5c1e44f719ee2 0x3dc266ec6f719ba 0xa746f34f978946 0x228c66c88969f33) (w 0x19f44e98d2e9f37 0x3bfc49c49d386fa 0x3e7e3db8f9d87c6 0x3742654c46f1951)) (q (w 0x19444914dd1870e 0x143c52a86e90d46 0x3ee07d81929f43 0x24420bcc1791e05) (w 0x336448941939a52 0x3040054f0392ee 0xc1c77683591fb6 0x1ffc6978a8e9f47))) (q (q (w 0x3cfc1714fa98182 0x3e8c1dc8fa91f57 0x3eb618382fd06ea 0x3ea67d48f170789) (w 0xdd47d18f9b02f6 0x28dc18382fd1d4e 0x3ece40a89cd1012 0x3e447dac29d0795)) (q (w 0xd647c98f9b02f6 0x3e47ed834306de 0x27344048a371f66 0x252a7c8c255102a) (w 0x1e1c51b8b1d09ca 0x19f40bd85b71f52 0x3eb27d9c4c70596 0x336441489cd09ca))))))) (q (q (q (q (q (q (w 0x3e8c7d988c1116a 0xbf4753820706ea 0x3bfa7d6c3071b72 0x33ec3db897707fe) (w 0x34bc7d9878703a6 0x163c2d6839706fa 0x3bfe26382cb0cfa 0x22d428c8a1b19b1)) (q (w 0xb8c1ac8eff1182 0x3eb406780f91fb6 0x9547c88307098e 0x3e8c7d44a1b9d42) (w 0xc1c17e8ea706ea 0xdbc7da88e89dff 0x3bfc07c8fdb0686 0x20544e688af02f6))) (q (q (w 0x16dc27289569dff 0x286c4668eff0cfa 0x286e12a8ea1098e 0xdbc1ac819311bd) (w 0x78440c41939fb6 0x20544e681929dff 0x3c3e4c48f0f1f23 0x19f42db84e51299)) (q (w 0x131c50d88c31e1e 0x3045484a1b9d42 0x183c32685829e1f 0x10940f485611a8e) (w 0xdbc21184290096 0x3f6c1718fab020a 0x54c6dc82071d4e 0xee4787830705fa)))) (q (q (q (w 0xbf475382071f46 0x2a42025c3071b72 0xb8c082c1d303ce 0x24a4183804b01f2) (w 0x12e7508a1b0cf2 0x80c6dc80f91fb9 0xc1c776804b1372 0xce4142820a8097)) (q (w 0xa741e144238602 0xc040dc8338884b 0x10a630a85648373 0x11122b2c02d18ad) (w 0xdcc7b84a1b8c16 0x9c01584c298af 0xd2c14e8bb8804f 0x108e0dc84229d43))) (q (q (w 0x1a8c34f86150dd1 0xbec1428f3a9f53 0x3eb6273897c9e77 0x32c27d9c4e71159) (w 0x24ba7dcc9851efe 0x6d47d14fbf89ce 0xb8416f80f91b72 0x274a7d1c30706b2)) (q (w 0x25e4451890f0b42 0x25f412a84c71f46 0x3e8e1a18bc293a7 0x3e6e1658c3b1f35) (w 0x3147e0c3591fb5 0x3f4e12a8f9b1f87 0x202414e8a371f25 0x139460f867d1772))))) (q (q (q (q (w 0x3147ed836f06b2 0xc1c7d184c71fa6 0x5ec53b8fda9fb3 0x274c7ec8fb3018a) (w 0x274e273804b04aa 0x33647ecc3591169 0x3f6c28c84011432 0x139406288c11176)) (q (w 0x12c4e988c7098e 0xbe40da82de93a7 0xf0c488837506b2 0x237c1a5829d1a52) (w 0x30407c881915de 0xc1c12a8193114a 0x168433e8815139a 0x12c4c184c7130e))) (q (q (w 0x206207cc9d31186 0x274e0f3819383a6 0x24a207cc4e701f1 0xb8c7efc679020a) (w 0x3f8e18380c51fc3 0x3e607c8fbf01f2 0xdbc4578f9911d1 0xb844ab834304aa)) (q (w 0x26742d084e5018a 0x23344988989060e 0x139c02580f9132e 0x3e6630d8a1a81f3) (w 0xd6470c8cd9072d 0x131c33c8a9b12ee 0x31417181dd05c2 0x201a54dc0f90622)))) (q (q (q (w 0x7747c08a9b0a32 0x31417181cb03b6 0x139407c83110096 0xc440628f588097) (w 0x204a025c0f90096 0x76c4034a9b8fa2 0x280c4944f598396 0x76c5484a038cf2)) (q (w 0x280c4974fbf8396 0x12e07c83110096 0xf0c0488293030d 0x76c40c4a03878a) (w 0x3141718fe78396 0x12e02580f90622 0x33c60a98cf10771 0x2642025c4e70095))) (q (q (w 0xb8c0ee8fe98cf2 0x3e4188899d018a 0x176c786404b8096 0x12e273804a81f3) (w 0x3ea27f5c47d0a75 0x25429c4fed89f2 0x3fbe1a58fb4812b 0x30ec33e4ff182f6)) (q (w 0x2a4a61dc4cb19b2 0xd6416f4ff38b9e 0xfcc30a8c109feb 0x25ec33c89771823) (w 0xa746f38cb11296 0x3fde2d0890f11ba 0x30ec56d829d11a1 0x3e6c0bd8ff70996)))))) (q (q (q (q (q (w 0x19e44624ff78b42 0x3fee25b83f31ff3 0x396c70c84f91176 0x336428c84cb02f6) (w 0x22d4460889106fa 0xb847d1836f1fee 0x3f0c183804b04aa 0x3ff669488dc9fef)) (q (w 0x22b27fbc0c51fed 0xb8412a8a7702f6 0x25f2800c97d1fff 0x400405f88ad1db6) (w 0x3fdc465839706fa 0x297a7e1c3071f86 0x3fca7fbc29b135e 0x40064968929164a))) (q (q (w 0x3f82801c6791251 0x3147e1892f060e 0x26ac60889809f87 0x3ee47c8867d0cf2) (w 0x16847e089111e2e 0x249c4c380c51186 0x3ed47c94f179f86 0x3e6c1a1836f02f6)) (q (w 0x2734183825505c2 0x3f044048815146e 0x2c7e2de8b1e9f23 0x3e4e4bc894b12ee) (w 0x34bc3c38a3719b2 0x3f4c33c839706fa 0x3c5c7e08f9116ea 0x12fc0678ea69f23)))) (q (q (q (w 0x13e425b80210016 0x5ec4138e5b0e8e 0xb8c448837d19b2 0x3bb47e88255116a) (w 0x132c18388c10a32 0x12c7c888c71182 0x18a43584f179e2e 0x3ee61ba858d1f23)) (q (w 0x3c5a7e0c51912f1 0x3147ff4f17818a 0x3c5c465830712fa 0x3c5c7f1892e9e2f) (w 0x19e44e989809e2f 0x261c18380c505c6 0x3c2447249d39e2e 0x32c278bc8dd11ae))) (q (q (w 0x3c2444e4fc38556 0x368a7e9c8a91156 0x368e15a84c90802 0x1e4087842700ad) (w 0x3bf417d83b919e2 0x12dc010800b036a 0x3146f88fd105c6 0x95418a8eed1976)) (q (w 0x274c678c04b00af 0x100426484bc93a7 0x33c0f58da29fc3 0x238a6d1cbf905f6) (w 0x183c23c4f179e2e 0x3ffe016810a9fc7 0x1441f985d70861 0x28d651a87caa00b))))) (q (q (q (q (w 0x15da803c1a90219 0xbc4dc500993be 0x402e062810b05c6 0x3052392c7251021) (w 0x402c024802d018a 0x274c60ac3110093 0xdbc47449d38096 0x402e1a18bb9053a)) (q (w 0x2a4c67786091e49 0x16dc2d689571322 0x236c4cd900b0b1e 0x2fbc12a88af02f6) (w 0x31417083431312 0x15c4ce4bef860e 0x24c402588cd17de 0x12e0258c1513a6))) (q (q (w 0x1e2c3ab8d3105c9 0x20225f7c1f50792 0x4141724d319906 0xe0c1be88ea820b) (w 0x40361b78baea017 0x403e0f381d30fcd 0x161a698c3831a61 0x404e314901183d6)) (q (w 0x4ec351846700d5 0x2560488094a02b 0x1a7280bc60b1a09 0x6d46cc455d8aba) (w 0x25526ccc5890b06 0x406660f89950b46 0xff20cdc19b0809 0x286c374401d803a)))) (q (q (q (w 0x1a8c09d8a5508ce 0x2fc273810306e2 0xdc45e040bf8a1e 0x201a05fc0bf2037) (w 0x784699501d83c2 0xd0c2128d1a9a67 0x407e1908fd0884b 0x408614e834b0785)) (q (w 0xf22811c5bd15e5 0x3782812c2a902ee 0x3d92813c9851da2 0x244446f87af13b2) (w 0x40a61c1835906de 0xe0c815cf5d16e9 0x3ecc44888a3113a 0x19e447d502d912a))) (q (q (w 0x13e41ac8fa9205f 0x204c47587d10a6e 0x14642db8b751876 0x5ec48088f711e2) (w 0x23741a18f969877 0x20544e69021078a 0xe0c0bd897d16ea 0xaac7028e2a9f2f)) (q (w 0x4084251820c9c0b 0x14647028a770f22 0x40ac263817b0706 0xf127cbc3831f2e) (w 0x13e44e68fa90686 0x396c4a7902b9052 0x252c28c8679163a 0xe0c0bd8f9712aa)))))))) (q (q (q (q (q (q (q (w 0x139405f902d1876 0x30ee02584c709ce 0x2c7472d902b1189 0x23041c185190cf2) (w 0x5ec61d88b31196 0x2fc263804b205a 0x3ea261dc4e709ca 0x7d415a4f978946)) (q (w 0x17ac31d8da0a057 0x13e42858ad719c6 0x248437d87f70a32 0xb242c3502d9086) (w 0x1ba4333860b0cc2 0x40b434f86a31ee2 0x3e5c494902b1256 0x249447683590672))) (q (q (w 0x1f444048a3713be 0x131c2db867d1026 0xe541c98905125e 0x5e46ec8375071a) (w 0x19f440488130fa2 0x249448f85b70a32 0x23b445b8899125e 0x2fc263804b1876)) (q (w 0x199e272823309ce 0x24442fc8347173d 0x1a74374860d0c7e 0x2e7e49383830c26) (w 0xdbc5cf85511ee1 0x237c4c188090b02 0x20544e683832042 0x249c4c384c70cfa)))) (q (q (q (w 0x16dc33e88091906 0x22944c3894d0706 0x199c47c88c3124e 0x131c05f84e709ca) (w 0x33fc17640bf8096 0x74c0f388008ccf 0x30ee0f082e4973f 0x11267fc1e11001)) (q (w 0x7845554f978022 0x1dc035502b95ee 0x40c657c86e8a05b 0x3782819c1f51ec9) (w 0x1b547a44de18daa 0x2f41908e229e93 0x3d9450f86aea06b 0x40de36a8a56943f))) (q (q (w 0xf223a7c0c10e9d 0x337e155863119be 0x2b920acc1590235 0x1ab267fcaef19fe) (w 0x89417750399b06 0x248e491869ca077 0x32f281ec6312011 0x366465eccb50c1e)) (q (w 0xd641cb503f8b76 0x2fbe14e8a7517de 0x36aa1ddc0790775 0x33726d5c0c52056) (w 0xac201851d0f36 0x15e48128d0b0d5e 0x5ec39e87871046 0xb2c3b989d70ee2))))) (q (q (q (q (w 0x16846988b6f16ea 0x19ba66ec38303ea 0x3fc415f40a98152 0xd647e78fa9119e) (w 0x34a468c8a929a63 0x23ac478858f0b66 0x28a46988b750cfa 0x24044148823139a)) (q (w 0x291268cc8fb018a 0x1e3c27c82bf0fa2 0x23ac1ac8d311f52 0x19e447d8d1919b2) (w 0x23dc4d38519018a 0xafe02589011166 0x29161b8850f1f51 0x34661658f5d1145))) (q (q (w 0xe0c5b78eb319b9 0x252c2db8de699bb 0x237458f829d0696 0x132c72d4d3192f2) (w 0x3ea427c8d310a32 0x34640bd83591f9e 0x2c7c4a54d31948a 0x28a458e8b7512f2)) (q (w 0x34bc3c3878b146e 0x346466e8d31072e 0x33761c180c5148a 0x7c465482111c3d) (w 0x26cc25e8b750cfa 0x1d1c51482ed16de 0x209c41189cd0eee 0x14642658b1d1052)))) (q (q (q (w 0x19e466e897710b6 0x2c3a66ec2bf0706 0x34661b8850f1d5a 0x22b48108dab11cd) (w 0x1fdc24286fa9a63 0x1216649863b087e 0x34641c187911a61 0x34644568edb072e)) (q (w 0xafc1c18cdd12fa 0x143c7c68b0e8c77 0x3fb446247f786e2 0x22d41ac86791cb6) (w 0x1fdc448817b1db6 0x232c46085190996 0xafe15f83830c76 0x23fa31dcd331cb1))) (q (q (w 0x56419f47f79e6a 0x31480f41598672 0xc8470e8894916b 0x3ff266ec8f71db6) (w 0x287c4eb85190f0e 0x304a50fc1f516de 0x25dc4a5873f0c06 0x163c2e3878d12f6)) (q (w 0xa748108c6d1c96 0x228c4bc83211496 0x27346944d1991ba 0x336476d88291126) (w 0xb7250fca1f1a32 0xc841b78af7203a 0x7843ff4d19818a 0xc841b78af705ba)))))) (q (q (q (q (q (w 0x287c68c8edb018a 0xe5c8058cdd206a 0xafc05f804b116a 0x33761b78f34943f) (w 0xe5c76d90351121 0xe0c15f88c1116a 0xafe0258a1f1166 0xafc08f8d251f41)) (q (w 0x24ac1ff8666943f 0x28dc64184bd0d62 0x247a333c9d70f6e 0x16dc2d98d19a002) (w 0x199a698c67d0cf2 0x41a333c4cb0a32 0x2c08d8017029e 0xb9419c8c5b036e))) (q (q (w 0xe3448283591dae 0x34c4404866706ea 0x2fc49284cb018a 0x22dc497884511da) (w 0x199e50f804b057e 0x287e4968ec514ad 0x1a4e5498693096d 0x1a4a38ec60f0e39)) (q (w 0x1a4e5c783f30ba6 0x1a4c119903f1ef1 0x1a4e4928a1f0ca2 0x287e28c84c915ad) (w 0x180c1f287d90ab1 0x2c7446984b71042 0xdbc6f781bd071a 0x2414762858f1252)))) (q (q (q (w 0x292c34982e105c6 0x31419088b51d92 0x199c02588ed017e 0xb9215fc2bf124a) (w 0x3bfc16e46679dfe 0x40a46c490268d27 0xe0c725898303ea 0x2b5e1c18d889043)) (q (w 0x20247f989ab0cf9 0x2dbc4c089d70c2a 0x168456b8679130a 0x230c02588f90706) (w 0x2e3e15f8927130e 0x16cc33e84b912e9 0x16e42c24d319186 0x1abc0f58d31130a))) (q (q (w 0x28a431482ed05de 0x1e2c52689d7146e 0x2294810834b0f0e 0xa7433c8981148a) (w 0x230c02588f90706 0x2e3c4c18927130e 0x19e44c04a45857e 0x1a7437486191a63)) (q (w 0xdbc7b885510c26 0x2e3c4c18a4511be 0x1a4a522c2bf130e 0x2612349c36f15ee) (w 0x33c636810b172a 0x1d5c5b78b3d1306 0x70c3c3878b13ae 0xe0c41089811a52))))) (q (q (q (q (w 0x1a4c46f829d0642 0x291419088b51222 0x230c02588f9017e 0x2fe15f80c5124e) (w 0xafe0bd834b0789 0xd6455f8f33101d 0x11c43584693863a 0xc7470e482188e6)) (q (w 0x2f47ac82dc948b 0xb825c7c31d06e2 0x34ce55f8b959e3e 0x158a6c4c51d1e89) (w 0x121c63a4dab8c1e 0x395a63ac5a70c06 0x13e450f4e1d8c06 0x39667a58cca9c3f))) (q (q (w 0x3ab61578f7111cd 0x23fc47b8f0911e1 0x17145754eb391fa 0x38ac47f902f1dff) (w 0x209c70c87d111fa 0x364c475817b19b2 0x23c418e86930a32 0x25ea475c90111ee)) (q (w 0x16ac2d8897715d6 0x1e2c514867d0b1e 0x228c0bd8fa3078a 0x3eb44a5831d171e) (w 0xc747d14aeb898e 0xe0c3c883c4971f 0x3cce52280be8f23 0x31418e8fd11f35)))) (q (q (q (w 0x3cce05f8f331f66 0x1e427a2cb8f017d 0x3d143c84f5d82f6 0xe0c5758f3302f6) (w 0x12c26384e511d6 0x1d1c6104791817e 0x23ac41380511506 0x23dc4d38cb70a32)) (q (w 0xc7448086932016 0x23ae18e80488d27 0x25e24d3cf9b1159 0x167c31481eb0b0e) (w 0x163c4a586ad05da 0x8cc4d5867d1eba 0x28a43c38a3713ae 0xe0c0bd83c50f16))) (q (q (w 0x25f476d839695d7 0xe0c52289a715d6 0x3f440258b8f0d26 0x269e06280bf063a) (w 0x43c067816314b1 0xe0c4d380511506 0x1e440258b8f0d26 0x1a4e06280bf063a)) (q (w 0x25ea3c8cfd31145 0x3b6c3c389791ca6 0xca402449a79a5e 0x12605f869309ce) (w 0x2b7a349c5bf0acd 0x12605f8049108a 0x2b7a522c56d0819 0x12605f804910b2))))))) (q (q (q (q (q (q (w 0x186c56fc60b1e49 0x295435186e915d7 0x10602086f2971f 0x1fb2610c1f51e6d) (w 0x143c5c74e538182 0x29c47f44b8f86e2 0x2d6a76dc0c510da 0x255c7f48f339412)) (q (w 0x3fbc3c58a2916ea 0x3ca41b7899711d2 0x2e3c457817b1db6 0x12c481886d119a) (w 0x1244988989133a 0x3b6e18e8b26971f 0x26745c78fe9018a 0x79c16e4b8f8092))) (q (q (w 0x3d1674887ed0182 0x1f647aec1bd0ab1 0xf1c1f2878905c6 0x23a476684b70c06) (w 0x5ec5e1836f0d2e 0xddc1a3899b1322 0x246c36a81a7115e 0x22d44f390350b1e)) (q (w 0xc842738a4b018a 0x24c44c4886d171e 0x12602580491206 0x12e74980bd1d61) (w 0x114e22984570ab1 0xf2245ac5170d5d 0x1a8a5c7c0f71c36 0x360c3914e1b8c4a)))) (q (q (q (w 0x286c34e472394be 0x3ac636a8e751d27 0x3b36309824904d9 0x1cc27bcc0d92075) (w 0x22c07a4f8d8e7a 0x36ae2ea8daa8117 0x1a8a7cdc70b0f69 0x18b43d64fa18c3e)) (q (w 0x3eb618482e09f47 0x34b27e7c31f05c1 0xdc47e783711f12 0x3fb614e88729fa7) (w 0x3fc61a1836f0786 0x3b8a7fec6150d45 0xdc47584ee38396 0xdc455f8d2c9d63))) (q (q (w 0x407614e8c66a003 0x38e280fc3051c49 0xc141705025860a 0x1fde3fb88cea04f) (w 0x3c82814c0c71035 0x7c4de4f218e5e 0x40ae1848cb91dda 0x3d2647f8f491129)) (q (w 0x3eb281ac8211ab1 0x2ddc1e4502ba056 0x14462888fa096ef 0x3b567c48ed51031) (w 0xe5c1ac902b0671 0xe0c1be88f91f43 0x3fac339502b86ea 0x10c2db82209fd7))))) (q (q (q (q (w 0x20761aa881ca077 0x158a539ca731c55 0x340c356504183a6 0x340e4eb8a371eca) (w 0x3fd2821c17d0e29 0x76c5535045837a 0x403a823c1d50396 0x76c3ff500f83ba)) (q (w 0x39e446550499122 0x3fd450a8fd0a097 0x413e1018cd0a09b 0x206a828c3e30ae9) (w 0x2e52829c1d303ce 0xf1a5cac36f15de 0x5de1a581770546 0x159282ad00f1fe9))) (q (q (w 0x63c084810f01c6 0x73c555456589d6 0xa946fa505783c2 0x122c2408d82a0b3) (w 0x1abc32f8115028a 0x160451b873f1d1e 0x51667587870f1a 0x43a82dcaf90d39)) (q (w 0x8140c781e9002e 0x141434d418f840e 0xdf41a3852e840f 0x141e283813a8a5f) (w 0x5f60be803f17ed 0x27ce68589f31a39 0x2ef601e80431779 0x205a685c043043d)))) (q (q (q (w 0x36446e505d83c2 0x1cbc3ab8cd6a0bf 0x354e0d78d5299af 0x61a6abc16b1aad) (w 0x335c3c541438286 0x41860f08bfc830f 0x66274840b0031 0x2222205c5091631)) (q (w 0x2c66445887515ae 0x286a831c6131d3d 0x419e34e90659ed6 0x1a747b585f51995) (w 0x41a61ba900b0672 0x1a8628286250d41 0x31cc35090630d39 0x187c7a046a18686))) (q (q (w 0x189c2fa8158a0c7 0x1147cd848ea0d7 0x88432f805d08a2 0x1d5c39f8c9f04c2) (w 0x1e243c5878d0eca 0xdf42d486030f5e 0x4ba228c1c3053a 0x95c835506d8612)) (q (w 0x32ac5168bc8a0df 0x40a68148fce945b 0x2a620b5c16b2085 0xdc45894a998bbe) (w 0x410e27487589627 0xc8a710c61d1c41 0xc8e2ea831f03ba 0x23da838c6d71cc9)))))) (q (q (q (q (q (w 0x2aaa839c8c115ae 0x141a83ac13b00c6 0x2aac0c58f3d00c6 0x21a419c82430492) (w 0x19479e418b9eee 0x92c12680bb1556 0x3fd406089bc80cb 0xc1c7ed83391872)) (q (w 0x113c247424b86b2 0x87a126c6590cba 0xc1c5ca45078b66 0x16cc43849bd91ce) (w 0xa147de5077911a 0x76231801c850b 0x3e3a231c40f1ef5 0x83c80c4f7b86ca))) (q (q (w 0x399e7338f529f1f 0x32a27a9c3631781 0xd747664ca98056 0xdce1b98c0c9d9b) (w 0x26ea606c3471f61 0xc746994fb18b2e 0x3ef636d905a9a67 0x409279fc15d1e7d)) (q (w 0xdf44d3501986b2 0x40ae8158988934f 0x3eaa5dec0251779 0x11cc2424fab82ba) (w 0x62e1ad818a890b 0x3d821adc4cd1cc1 0x345c7fb4e618c5a 0x7460e88d4a9a2f)))) (q (q (q (w 0x17c26a5c6dd1e71 0x133c70c45f18bfe 0x3d861ac81589c33 0x50a5dec46d1779) (w 0x2461e283c30122 0x22b20a1c5bf03b1 0x34cc44641d984aa 0x275c6324d339196)) (q (w 0x4641dd901498cb 0xb9409b801b04d2 0xd7c05e86a30276 0x1940db8ebc8777) (w 0xce435182e50316 0x14240cb80bd0776 0x2ec83a406586be 0x268c60d80bd15ee))) (q (q (w 0x7c7a640bb8ca2 0xd647fa8fd10672 0x2f61ba83832016 0x62e1ba837d1f41) (w 0xeee1be9019072d 0x285260dc1d517f9 0xb7c1708abf1872 0x3a1250ac359060a)) (q (w 0xc145dd4c39860a 0xd0c4cf8d1a9d0b 0x28bc6b383ca933f 0xd761a1835d02e6) (w 0x15e25dfcbbf1a51 0x253a014c02b0052 0xb8a75ec59f0b26 0x20fa7a6c0c103ce))))) (q (q (q (q (w 0x3c741714fa18dc2 0x405626f906c9fef 0x138c4418f0910f9 0x1cf46698c48a033) (w 0x62c4418b47104a 0x221c2e9887c99a7 0x32ec4418cd31e12 0x334e80a88852032)) (q (w 0xb841b78fed1db1 0x21bc441817b094e 0x222c36a8eb10d16 0x334e80a888519a6) (w 0xb841b88ee11db1 0x2214441895b1de2 0x324444582ab202a 0x334e4468cd31112))) (q (q (w 0x1a9c1df81d719e1 0x1a6a678ccd3041e 0x266436d8ed995f2 0x263c2cb8e1d1dc3) (w 0xefc02485011e3a 0x2fa7f6c29d0d4e 0x8ca80cc6a709c2 0xa3c2c685850842)) (q (w 0x63c7168efd0772 0x140425b8f1d0042 0x3fb44ca90190092 0xb841718fd11232) (w 0x21a40628b95137a 0xefc1078cd319e2 0x3c24441418f8d4e 0x222c52e88851112)))) (q (q (q (w 0x299c43e8ba9202a 0x63c4468871137b 0x305480a805699a7 0x334c35383bf09ce) (w 0x305427089d280af 0x63c66980571196 0x36ba02bc6a7077e 0x138c441887d0a32)) (q (w 0x1a2c26f8885098e 0x21d42b68b190daa 0x5ec80d886e831f 0x220c43e85191c0a) (w 0x131c26f84e3110a 0x324444588750706 0x220a4e9c18f1112 0xf24669c7871bb2))) (q (q (w 0x221480d886f02f6 0x222c15589d3025e 0xe0c0c788891922 0x3b8c7fa412f90ea) (w 0x63c77c8876831f 0x22144418fd310de 0x274e097887109be 0x221c43e8a2d1105)) (q (w 0x221254cd0711532 0x21bc43b8a99134e 0x1a447e9818f1116 0x21c44e98e9b1112) (w 0x223443a8383025e 0x104c32f412f80ae 0x1d5c39f85590442 0x1e243c5878d0fb2))))))))) (q (q (q (q (q (q (q (q (w 0x1220c7c6030386 0x1a9c1df81d783ae 0x63c2284413825e 0xa741a385a9169e) (w 0x239c4c78ee108a3 0xb8c5ca88cb1e3a 0x3f44456839715ba 0x124295901b0a02)) (q (w 0x104c4348901018a 0x1a9c1df8057025e 0x4be3708a5680af 0x114444485c11115) (w 0x221a209c38317f6 0x21bc343841308f6 0xd641b8887310ee 0x140434f82d706de))) (q (q (w 0x21d429584df0dae 0xc8418f88710612 0x18a40f587628827 0x63c82c821910fa) (w 0x1d5c2d482ab0386 0x11463c6873f0f16 0x114443984ab1665 0x19441558b190792)) (q (w 0x11ee0bd88750706 0x419a348c50b1d25 0x11ec44589d38daa 0xc2406582d710de) (w 0x104c442831f10e2 0x3384714447b8642 0x220c43e82330a32 0x21d41c1868509c6)))) (q (q (q (w 0x21c43288b190556 0x2a661908309063e 0xdbc57b905d05c9 0x5ec1e4845110e6) (w 0x2c6415588750706 0xc2418f88710ca2 0xc8423d8413110a 0x17cc0da876288a3)) (q (w 0x111440b83fd172b 0x1a8c4fd84610042 0x21bc2878371096e 0x194458c8a9908a2) (w 0x221418f88710612 0xc84443847b0826 0xafc79a887288a3 0x334c758886f1fe2))) (q (q (w 0x21c4228847b9116 0xc2443a8383063e 0x11461908413110a 0x40fc0198f330465) (w 0xc2435386511632 0x1144190831f10e2 0xe0c209888508f6 0xc7c184887510e2)) (q (w 0x27ac2ac44138642 0x16a40e186032042 0xdbc82b82e488a3 0x1944e680ba88f7) (w 0x156445687e1032e 0x239c0e1860308a2 0x140425b83e508f6 0x1241c180c50b52))))) (q (q (q (q (w 0x19635383bf1202 0x194c0f584b913fd 0xbb417786ad0d5e 0x28dc3d0873f028a) (w 0x1e1c3c5878d13ae 0x2d3c4738397115a 0xd0c1b7835906e2 0x12dc4be86a307ca)) (q (w 0x25542da85011422 0x2654032898f1e66 0x219c4a182ab15ae 0x1241c180c510d2) (w 0x19635383bf1202 0x1b6c05dcaf91385 0x12403281459332 0xc1c18e8a7f2032))) (q (q (w 0xefc02b8413111a 0x54407240578d4e 0x104e4b184b680cb 0x258e67485110889) (w 0x31aa4f5c6d70d0d 0x30c40d49ff8dc2 0x2c666b289c29533 0x30ba01dc03b0081)) (q (w 0x270c2fd86590466 0xe1467b404183d6 0x158467d8e9c985f 0x12da669c5b9175a) (w 0x2d5a670c3fb0186 0x30c49b4cf18db6 0x33de41186aa8187 0x33c267dccf11331)))) (q (q (q (w 0x3641ad4d658a02 0x13444ba435b8706 0x137c4ff4daf89ae 0x23bc1ad893a93ff) (w 0x33440d493b9272 0x38b606688009c53 0x384a749c3571781 0x1ffa709c38301b2)) (q (w 0x1f3c20d4ee1819a 0x10c1ad47cf8a72 0x225444e88a506b7 0x3f4e3db8e6c9dfb) (w 0x35627f6c29d1765 0x1e2c4eb8757038a 0x16bc1e1817d0f0e 0x3c8679080f482fb))) (q (q (w 0x106a7f8c01d096d 0x4ea80cc02b004a 0x137c097505d8192 0x3640b98b76825f) (w 0x166c2ce88baa0cf 0x23e47458982a0e3 0x252a83ac94d12ea 0x36bc4a68daf099a)) (q (w 0x41e606688189b5f 0x364230bc6170ac1 0x175411581dd1dce 0x3b9e1c18d8c8457) (w 0x22b27bcc3831ef1 0x18ee47381730c76 0x25f27f6c1c31fd9 0x30f4555507b8586)))))) (q (q (q (q (q (w 0x40447c7507d819a 0x6fc0d782170b1e 0x85e0668aaa835f 0xaac7358a4f1c55) (w 0x40ac47f81810a32 0x41a426886d70daa 0xd6445988f111ee 0x293e1c186a70316)) (q (w 0xa1481585891d65 0xce436b86d50d02 0x1a9c0c59069017a 0xd0c119838306ea) (w 0x230c58c88c8a023 0x293e8088a4e9633 0x2f618f818b0179 0x293a78bcf1711bd))) (q (q (w 0x128c5ab40bd817a 0xe5a527c6d5206e 0x2f602b837d017a 0x3bb466881b51dd5) (w 0x40461848cb91f5a 0x3d243fb834b1fd9 0x10c0c085191c0a 0x23c447b88f90b5e)) (q (w 0x3d266d788fb1166 0x2b5c0c08fc11c09 0x36bc3538f6720ea 0x6f45fe8cbe9f83) (w 0x1aa45d285190166 0x60402182ab1c0a 0x385c37e8e2a997f 0x118c65f88c10a32)))) (q (q (q (w 0xd6c4bd46fd8302 0x3fc21adc6fd1192 0x32c5e0813b0d06 0x3c840b18ccd0a1e) (w 0x3dfc4ba804301b2 0x3d246d7835b1186 0xd6451580e92022 0x41ac309855086b7)) (q (w 0x2c6c7b5869d0d3e 0x38c21adc35906b6 0x253415586fd8a32 0xd6c45d894b12a6) (w 0x28ac07490111e92 0xd6e1ac89d306b2 0x1d5c39f8041043d 0xaac1e1878b0f1a))) (q (q (w 0x274463340418086 0x29c24f49d1853a 0x15342a48b6708b2 0x1abc07b85130166) (w 0x1e1c3c58a370e5e 0x140426f86d70792 0x225406c817c88b3 0x228c453889b0d42)) (q (w 0xaac653845902e6 0x5f67ba80430dae 0x3640b983471671 0x5f44bd88ff1156) (w 0x104335417d8086 0x228c4bd8ad7068e 0x1b5c0be84d111ee 0x2cf2020cf75202a))))) (q (q (q (q (w 0x3643c3817d93ae 0x230444888b319ce 0x125c50d89c293a7 0x28dc35785130a92) (w 0x140426f86d70f0e 0xf145d086a096cf 0x22a2350c6d716ce 0x2d9e45188951d16)) (q (w 0x27fc5b381730d41 0x40541ad89d30082 0x1db459e40419626 0x10c26880d902e6) (w 0x23244bd88ff1156 0x25dc4e888dc8d43 0x61e0c383c88edb 0x3dfc4bd8ef91155))) (q (q (w 0x49c29d4cbf8556 0x122c04b89751146 0x1a8465b87c701b2 0x367c10f80131276) (w 0x1d5c3e8882101ee 0x1e2c3c78a370e5e 0x2e941e48f210f0e 0x4e0218ccd197e)) (q (w 0x25e065837105c9 0x3dfc3fb8d8f12f5 0x23e2093c29d0556 0x6043a989750e06) (w 0x6f40938ba50442 0xdc40658fad012e 0x36bc0218f750026 0x60453941278082)))) (q (q (q (w 0x2324461851919b2 0x1046d781271182 0x1a942588fac824f 0x1b54184868b06de) (w 0x224c77c88dc8fef 0x61c14e87f711be 0x1b5418489e30b1e 0x33743b64187999a)) (q (w 0x23e23b6c8a3068e 0xd1c77c8b3901b2 0x33340c3876d1dfa 0x61e75880431b5e) (w 0x1a9445883450789 0x396c41484f9139a 0x230c0c0851919b2 0x49c36a81871182))) (q (q (w 0x2272020c0411b5e 0x405458988f1181a 0x25347088cd8824f 0x29a20c3c2ab024e) (w 0x1b5428081270d4a 0x1db6184901a824f 0x363c77c88f1113a 0x61c4a98127129a)) (q (w 0x10602088bb1296 0xe5a093ce6919b1 0x2f402b835b0082 0x25ec74589928083) (w 0x40fc83a8eb31f82 0x8cc07486a72022 0x23c21adcde11456 0x146480882ab1c62))))))) (q (q (q (q (q (q (w 0xd6c4a58953129a 0x3a41ac8de11456 0x1fde75988f886b7 0x3e42410cce90889) (w 0x32bc1ae493b946e 0x29e45ab88c71192 0x28ac26f85011122 0x1f2a1aec6d70816)) (q (w 0x38ac2dd85831276 0x8cc35388c91ece 0x230446185191176 0x230c0c08a4f0817) (w 0x22ec46084d106ba 0x19ac22c435b86b6 0x2d9c15581730a5e 0x254a1aec0430d42))) (q (q (w 0xd74478895115ae 0x1a9c80a8b13207e 0x1fda1aec12f0466 0x32c7d6903f1f82) (w 0x1a9c2da801306e2 0x4e1ae8daf0466 0x363c455876d11fd 0x11664bd89851df2)) (q (w 0x116400981871295 0x48429d401386ba 0xccc4ba88a308fa 0x3dc31480d90cda) (w 0x1cbc3e886ad196e 0x1e2c3c78581146e 0x33341e28b390f0e 0x23e414e8c0c830f)))) (q (q (q (w 0x19ae4ba88a511be 0x3e7c4a38c6f11e1 0x10c01e803713ae 0x19ac4f781870f0e) (w 0x278c1a1836f06e2 0x173436a86151bc2 0x4e1ae8daf0026 0x61e80a8b1313a5)) (q (w 0x134446181810815 0x4c0c388c11176 0x396c27c8b56830f 0x4bc46181810a32) (w 0x230426881870daa 0xd6c1cb80131176 0x4e05e80570082 0xcfa020c34513a1))) (q (q (w 0x18b41f3412f8bea 0x1ab420b80d10362 0x145c7b28b3d0662 0x275c2c08a370f42) (w 0xd1c3c3878b0c02 0x169c24384d71742 0xcfe18f8ab6830f 0x1464243834b0c01)) (q (w 0x3d648248aa70fa6 0x2f047fa81db1fce 0x83c1ac8dc91f5e 0xd6e19f8daf063e) (w 0xa9470e8dcf1305 0x3c5c2d383450c06 0x407c751835d9e46 0x28b440043e78466))))) (q (q (q (q (w 0x2bbc16e80cd100e 0x3c8c1ae836f03aa 0x22944cf8ed486bb 0x23e438187871742) (w 0x1e6c7d1440b92ea 0x1f4420386ad1362 0x1e3c0c38517146e 0x215447b86010f0e)) (q (w 0xd1c5d089591272 0x61e24381811df2 0xd0c45180cb1f9d 0x83c6c987391b1e) (w 0x25da203c181063e 0x102c2038ef9030e 0xc7c1f3835d0ada 0x23c20c3c33f1b5e))) (q (q (w 0xa941e3435d9b1e 0xd7480f88d7068a 0x33640c08829139a 0xe5c0c3894b129a) (w 0xcfc05e805706b6 0x38a47e841878026 0xe5a1adc31f1f5e 0xcfc0c3835b08b2)) (q (w 0x3f420c3c0570026 0x61a1adc35914d6 0x22920c3c0131752 0x275c3c38ba10f22) (w 0x8ac65a87f71eca 0x36ac7fa8097072e 0xc8c0ee86d503d6 0x8cc0c385d51cca)))) (q (q (q (w 0x2f402b80e90d4e 0x4e009833f063e 0x33f205ec5c90d0d 0x25d44bc89ef141a) (w 0x8ae2438600830f 0xc8e5e4863107ed 0xaac19185831329 0x2d0c4cc85e90bf6)) (q (w 0x25f41ac8fbd0d46 0x255446585af0466 0x1a9c0098501131e 0x1ab4809821e8647) (w 0x1e1c3c58a370eae 0x1ebc31d83c886bb 0xaac516899506ba 0x8cc4be89990bd2))) (q (q (w 0x232c2d780570086 0xdf4009898f12aa 0x27421aec323072e 0xdc447388ad02e6) (w 0x3ef41a180430d4a 0xe5c1be835d0db6 0x232c4c785010646 0xc8e009895500ae)) (q (w 0x2464172875d1c79 0x38ac70280b30faa 0x4c46589550d52 0x108a1aec0570302) (w 0x232c02b818114ee 0x13e466443e78026 0x2be410e86a30eb6 0x3bac0f582e5037a)))))) (q (q (q (q (q (w 0x55c1f38e2f0602 0xdd41c18ed71202 0x2664021886901d2 0x2554268851906ba) (w 0x15c0c0897d14ee 0x2e921f3c0131196 0xada1fbc29d0386 0x11f43388c370756)) (q (w 0x323448087cf0c52 0x26542f28e8b0802 0x16bc02184d110d2 0x14644c789551196) (w 0x83430e84410c1a 0x10c1f383f711ce 0xd744cc898f0b5e 0x29dc4aa84d10a32))) (q (q (w 0x261c02b818112fa 0x83600988cb0646 0xdf477c80411d59 0xefc53b820d072e) (w 0x232c021898f12fa 0x261c0c086a712aa 0x83602b80130646 0xe0c15bcbd90791)) (q (w 0x25f402b83051202 0x39e44fc43238026 0xc8c0b988ad06bb 0x1a8c45088e7054a) (w 0x3ef44cc85011c72 0x834009805706b2 0x2404182904e8647 0x239c45682a5181a)))) (q (q (q (w 0x15c074836f06e2 0x25f45168995041a 0x4c1be8955131e 0x22b40ea89fa8757) (w 0x275c3c38ba11346 0xeac81289010586 0x4c4be80571332 0xc8c1cb837d041a)) (q (w 0x3346fb8aaa8757 0xf9e434830515ba 0x8ec08880af1b81 0xcc419980f501e2) (w 0x1dc43ba877d0e66 0x2f6c16182930546 0x5cc1f3890101b2 0xd0c1b888e7115a))) (q (q (w 0xeac36d8fbd0d4a 0xc8c1cb837d0a02 0x25b4433894301d2 0x255402b897d09a2) (w 0x2402057c20d0026 0xc8e02b90251ef2 0xdc41cb8ef91159 0x2bc4c3832306b2)) (q (w 0x255402b897d09a2 0x1a8a057c20d0026 0x2bc1ac85011422 0x32ac4ca420d8026) (w 0xeae48089991e36 0xf2c14e83231195 0xdd461b88e70696 0x146429b87d5139a))))) (q (q (q (q (w 0x3b32191c0570302 0xafc14888e703c6 0x1f544e683230792 0x13e422082af0a6e) (w 0x60428c83591f52 0x1a9c1df820d130e 0x255402b897d09a2 0x354a106c0af0026)) (q (w 0x33ec6558d070b6a 0x34c28080030ea2 0x2d440d78b3917b6 0x219c4a18043053a) (w 0x25544be84d10466 0x1e2c3ab872f015e 0x1e1c51b86ad0c52 0x4c02b8173078a))) (q (q (w 0xe106839706fa 0x232c3818e730755 0xf143c38a370006 0xdf4057823312fa) (w 0x239c1a1820d072e 0xdc4456817306de 0x24020d7c0570026 0x30344658323a04a)) (q (w 0xd144be80570006 0x2664152820d072e 0xe00981af1f7a 0xeae4658e3d05c9) (w 0x32c1d587030645 0x1e2c3ab8003115a 0xd1415283c30f0e 0xdf44be895500ae)))) (q (q (q (w 0x3ef44cc820d072e 0x14041668013035e 0xe0578013035e 0x22b415783711f51) (w 0xefc00189871df2 0x2bc353801312fa 0x49a001c20d072e 0x10c020401386fa)) (q (w 0x2be0888e8e8083 0x49e5eb831f0031 0x1e920d7c5d31545 0x359c658420d839a) (w 0x30344bc42cd9f86 0x23f476383239152 0x29d21d5c3bf059a 0x22ac472840782e6))) (q (q (w 0xeac4c988c911fe 0xd641b78127072e 0x3a419f906d1626 0x3714274834300ae) (w 0x311a093c0030dae 0x384c4bd43ab8ba6 0xa94464440b91fe 0x61c00989828bcb)) (q (w 0x17642e38459059a 0xdbc65d818b072e 0x49c1a1805706b2 0x230a0c3c00309c6) (w 0x171c681418b8cd6 0x23dc3c38bbf12f2 0x4c4f789d311ba 0xdc41cb900b0316)))))))) (q (q (q (q (q (q (w 0xd0c02b835906de 0x61e0c38003024e 0x11620c5c0030616 0x138c5ed8de3054a) (w 0xd0c4ba88f911be 0xdbc0c58003030e 0xdc46668359072e 0x269a093c057024e)) (q (w 0x228c2718de31d36 0xc7c1cb81270026 0x61c1a1835906e2 0x3852093c00300ae) (w 0x18c482c41878daa 0xa2c0728bf88317 0xb361848cd10102 0x3cca185cbd912ed))) (q (q (w 0x5c55144598066 0x10c421580a300a6 0x73c472405387e6 0x49c51540a39036) (w 0x334416685028857 0x140e1848cb91976 0x3b444c18ad711f1 0x18ee5a390728c03)) (q (w 0x18ec4bc8e1311f9 0x2f6447c440b8816 0x1e1c51b840b12ea 0x33cc68b440b878a) (w 0x1e343c7873f0fa2 0xaac3188a2f1982 0x23f444a84cd0a32 0x23dc41d88ef11fe)))) (q (q (q (w 0xe1c1c28f472056 0x1a9c2c8840b0706 0x61c001463b999a 0x138c2e980528cd7) (w 0xe0c72c900a8ce3 0x60420586a186ea 0xfbc52a86a30c02 0x18ec28780cb096e)) (q (w 0x138c281842b0cd6 0xc2068671024e 0x23e2205c05701d2 0x25d48158f7f056e) (w 0x3d8c49b42b78d4e 0x30f41248eeb0016 0x225419c834b119e 0xdd41c1900b107a))) (q (q (w 0x18ee00184e3024e 0x23fc47e851919bd 0x2f644bc466b91ee 0x1a961558ad7141e) (w 0x133406c82251f95 0x19ac352897b1326 0x10ac66682b70c76 0xc09384e30a06)) (q (w 0x896205805701d2 0x1a944c98bef0145 0x18040c086a10cd6 0xfbc1fa8a550d46) (w 0x143c0658097096e 0x140c2158591044a 0x1034338812709c6 0x61c02b80e90006))))) (q (q (q (q (w 0x3b9c45942258006 0x96a15bc8c31182 0x1d8a205ce6b155a 0x138c63686a31686) (w 0x3d8c2fb87628c03 0x402c19c82850c02 0xc35383750706 0x2e542224601824e)) (q (w 0x6c1f786a31032 0x32c04b813b096e 0xf240b18ccd0a1e 0x25d47bf88f917b2) (w 0xadc112860118da 0x49c27185030856 0x18ee02b80e90006 0x23dc47f82ab12d5))) (q (q (w 0x9f4169466b80ae 0x23740de827104e6 0xfdc5d280590bf6 0x22401e8d09168a) (w 0xefc2d481c5206a 0x25dc49c82ab0302 0x1e1c51b89d70f1e 0x1e3439f878b0eae)) (q (w 0xaac37e82ab141e 0x19ac6c6897b163e 0x89463686010c76 0x15c0748503056e) (w 0xc271842b024e 0x89658e8976824f 0xc27189bf024d 0x9c61b98b2a824f)))) (q (q (q (w 0x2ff2139c5510d3d 0x30f44348eeb20ae 0xdd41be839706aa 0x75419542b7824e) (w 0xdce6c6897c85a7 0x96a1fbc3711f79 0xce43c482370eca 0xa9430181c3145e)) (q (w 0xe5c47388cb0696 0xdf415b89190776 0xade093805706ea 0x11445d9844b1779) (w 0x172c32f88cb0386 0xf143c6873f0b1e 0x1a8a1ddc60302e6 0x3bac209442b86b2))) (q (q (w 0x25f429083bb1afa 0x1ab435789950c52 0x14ac4348d0719fa 0xc09384dd0a02) (w 0xadc1e48787146e 0xeee1a5805702e6 0x70c12d823702b1 0x47c1ac90251196)) (q (w 0x104e4c786030696 0x1d9420983bb072d 0x263c15b83c90f12 0xade02b8173024e) (w 0xadc473836f1575 0x239a15bc1270a02 0xaac15288cb203e 0x51409382b70777)))))) (q (q (q (q (q (w 0x3abc1cb4145824e 0x49c48c8359078e 0xeec02b817312fa 0xade09389871332) (w 0x17c6518c2f0d5d 0x19640c582770362 0x102c130821919e6 0x1d943ab873f193e)) (q (w 0x1e340e185a9146e 0x232c3c387890f16 0x180c15b90250e86 0x219c4a180570696) (w 0x26641dd82e912da 0x110202fc127130e 0xade1b7869f1e56 0xefc374805f11ce))) (q (q (w 0x25f202fc1270d4e 0xd641cb80138026 0xeee093898700ae 0x25f4209c4cd1461) (w 0x1e3c3e8846b09f2 0x4094465829d0796 0x15c0b9834b0776 0x17e02f8127130e)) (q (w 0xeee473824902b1 0xeec1cb83470025 0x239c1b78f710882 0x47c35383bf00be) (w 0x17e093898700ae 0x17a1ddc29b0921 0x17e093898f028a 0x62c4ca8f831af9)))) (q (q (q (w 0x6d43ed85f30ffa 0x16a42ac862711ce 0xfbc1fa847b1556 0x232c0de85fb07ca) (w 0x27ec351899917ce 0xdc41fb80cb204a 0x17c15788ad131e 0x10aa0a2c003024e)) (q (w 0x4a0c5cb1b2062 0xefc0c58397068a 0x261c15780570d4e 0x49c02f88ad028a) (w 0x4c62b88e68027 0x17c45682af028a 0x4e09386a7077e 0xfcc5088f1d0ad1))) (q (q (w 0x4e00181270026 0x17e3c389d720f5 0x22b41c1805719ce 0x24041ac839706e2) (w 0x2d3a0a2c1270026 0xe0c02b82a500be 0x3ef44cc80131202 0x1a8c45f8145024e)) (q (w 0xcaa02fc145024e 0x62e80d89fb1cf2 0x62c456834b117d 0x15c07483bf00be) (w 0x51409386a30026 0x5161b9898680bf 0x24041c1805700be 0x51202fc1270026))))) (q (q (q (q (w 0x24041c1805f0a02 0x17e09380570026 0x24041c18d8d00ad 0x205a009c1270026) (w 0x182c74f4057800a 0x62e33c805e828b 0x297a1b9c23b0661 0x30ea1fbc93910aa)) (q (w 0x39444594451818e 0x25641fb446b91fe 0x11ee0ad852687ef 0x6ce0df81ef0365) (w 0x7be2d481c30431 0x192a281c36f1551 0x1112144c5f70512 0x14867b5869d0be6))) (q (q (w 0xb4c17045cb8d72 0x408c45842d385ca 0x169446388bb118a 0x18062cc85b30b62) (w 0x1dfa31dc6c30b95 0x19ae32e85390c52 0x1a86488837711f1 0x1a9622f861f0ac1)) (q (w 0x1aa628286250d35 0x236046829d008d 0xb7a37ec3710d45 0x9d417947399dba) (w 0x3bb4182883485e7 0x16cc7ca83c28ea3 0x325420c47638556 0xb36166820a8833)))) (q (q (q (w 0x2632115c5130455 0x1db66a089cf0c16 0x1df6222860b1309 0x26ea3bfc6291c0d) (w 0x186c10347db93be 0xb142be842e8fef 0x413241dc3010d82 0xf1242ac31f1f5e)) (q (w 0x18a47d848a194a2 0x24663628ab4917f 0x351464e860b11c9 0x4e404d81369277) (w 0x267e149808c92d7 0x13024d1c5db1851 0x18a46db49a781b2 0x3bcc35c89cf8a26))) (q (q (w 0x1b3441f49d186ea 0x27563a389d493a7 0x2962506c31f13a5 0x1b1c5874a2da0be) (w 0x25f2518c11f055e 0xa941ae839717b6 0x240458786c51332 0x261c0c0811f055e)) (w 0xa319462 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,109959686586433),(8,10920940892388331929605),(9,572023129883992129),(10,1941677),(12,9187564039926101377176),(14,125357748953229),(19,1540282755513507847),(20,196819561537543),(29,1582208708279871308746537518120969),(32,2048704128861886609078791503609881),(34,9740205143287027277828),(35,193140408490553001469529890820),(36,139653010686105),(37,9371774746894181539966),(38,8597218659179732795494),(41,70126147119322284827148440),(42,106389641527147773028442129),(43,89070643503128),(47,8523808833),(50,10805772439),(52,15237406969484752117785),(57,14942214005766452543494),(61,11806208974139200823344),(65,16712040641),(66,279807698175818435469571915808),(67,95668115996806),(69,7140101456227307312058351917121553),(70,1582206232097339944674742583238660),(71,111225344864159679268397065),(72,435577382321772702863963788039392172638214),(74,12986944728738331762705),(75,1343645),(80,574464631308560197744541761668),(81,1080954629137498156),(84,5192893617573557357054497390166216),(87,11584834533905108557853),(88,1950072933779144723),(93,1153057860223770744),(94,1153058409308422313),(95,9371954901325375021183),(97,990910678767444101),(111,10256777031044749778962),(112,10256777044239291965458),(114,10604445847),(115,12215107735),(124,136905372401833),(125,977381735259152537),(126,136905036931259),(128,36574175444402937182822429),(130,1031429880401788992),(145,106389051217824414605484053),(147,136897721466945),(148,12953551001),(149,703177749821822150881258446868),(151,1067482316921069722),(152,121506639339669),(154,1153057856666140700),(159,11807330373195262287903),(161,127008962355369),(162,1085497816015667228),(163,84628054283725385901481992),(166,130869688240410236721250326),(170,15034212513),(171,10403119255),(172,103366643761308),(181,118477608307068424572575750),(187,11806208975237772714001),(188,106389051217824415410790417),(190,1860056469052252182),(195,16712081609),(196,5192913411011999348847916925296774),(197,8523653185),(199,794791661212995920788770365481),(201,1031447471044198496),(202,2454451367926380991922908166463513),(204,9445881489759759958199),(205,252561531298705554139634515972),(206,869290396399902854),(211,136904566841478),(215,136904567234724),(217,15237474508084322050083),(220,7010609527556194721942),(226,89464348029139843910148101),(232,125907236135075),(235,1144051207436173465),(236,1116993323170463772),(242,129757741424773),(247,89464680070533170950643750),(249,487302628425351562695454515688255405555718),(253,10847144907794660253730),(254,129757137559725),(259,140753327890637),(260,819750800968704165),(261,1035923583082487970),(262,1031433727417557124),(267,136350314700920),(274,14094339362854837952574),(277,4523257145382899081892605693755417),(279,96721112518166858103521309),(281,1638599),(282,72846340790327503503016072),(293,104466155495577),(294,7464758664006427647793953608433680),(298,12282208409),(307,1693419987928809545),(309,111225861386506744732852297),(311,15705284636),(312,15906218141),(313,17181786300),(321,633902075796053851399440351440),(322,100067035119783),(324,131957436235947),(333,12986944728738331992096),(335,89464347776934416151093256),(343,136354273886236),(344,855784545655701656),(346,13208332683068834390054),(347,140754132770936),(349,1085464828318040198),(350,1085473624947933318),(351,11806353092076256993309),(353,1396163717401862169),(354,77077544396103195135762582),(356,128654404575399),(357,206718655995932),(358,75264118597535674513244312),(361,74960485212608110414463124),(371,17248616520),(373,127558852591751),(377,11437260579116543205398),(389,11843836571016315199513),(390,8523265057397478129798),(401,569499569941668454443222695961),(407,20741383209188952404685426699574670144533995710796372646166534),(411,234972378682401629920674220171352545369729375154601990),(415,16711950505),(416,70729171052472615723876506),(424,77077322904563323418026144),(429,140752052510904),(430,1116995523267764344),(441,11584834534455804010531),(452,119686534117683002794442758),(459,1523770),(461,1058452027922145455),(464,1153058409979240617),(465,9445881510099382755490),(469,140754200338633),(471,1148522920890466438),(477,58492846981491014088465040423315046416),(499,1116993324244467832),(501,1459208065542299652),(502,1459221259950268420),(507,32039855021072293331976208),(513,179226167279687),(514,179227241021511),(515,255035295314320597772304359449),(516,869297544769233048),(517,2190740417209260163783726748434457),(518,1884359),(521,106390158035981836828803097),(524,2109588498292167009418566680363016),(529,69520245237368733740368022),(530,11806767423241975046172),(532,132506520723620),(533,15839494331),(543,277332120402588647808542720046),(544,136355147128952),(546,1917132),(547,1013416030708703366),(550,17181409451),(552,103365704130693),(553,13134550210374026240036),(556,127008962584775),(559,17181548741),(561,1026913081601368137),(564,72846488485888830138253452),(565,9408960973962161340456),(570,1148522920622030982),(571,15906676909),(572,15705350341),(573,15034212507),(578,18445188629502782599727253331441336326),(580,31435650307131915578294289),(583,12396644407632368042000),(584,12396716465226405969936),(589,5192928275965058066074050271379590),(590,1008921229187940496),(591,1080978823225868432),(592,1080994217730908304),(632,106393699882904331947155488),(635,1878052727834763290),(641,17181745325),(643,89464975272481545563455496),(648,125907840237725),(650,12618009845614873600070),(656,17181827260),(657,14757827656764711682078),(659,15034212510),(660,17047478430),(663,314470925933212748697324224541),(679,17181286557),(680,1917149),(686,1153049613080952997),(690,557133772990082832345339166854),(704,3383611),(709,9187550532425552830630),(712,1080990369708310633),(741,140754602672316),(754,8855193795855399624744),(760,15495773987504701005869),(766,1062977070777999577),(768,756671265435885612),(774,1085496718316232877),(776,1058471819668201636),(779,1085495068914720964),(780,132506655170733),(785,1035937876733141093),(791,153826074712310752356334116195437035700228),(797,140204444205244),(798,13503584177088541573166),(804,1144046262788374758),(805,1080995317913796782),(806,1144046262788374702),(807,129757943210201),(819,8264988116870453428320),(821,500954135311920854818591356039379395412000),(824,9187509983536232071320),(840,140753663402172),(841,1040457421158686884),(848,8264979114614571147327),(850,140753059487949),(852,140752589529261),(862,2292152473993411412333976445231129),(872,9482743415871583944800),(873,131403183644834),(885,22972247214591635689095172),(886,14352044320389790793794),(887,14499438098204019703812),(888,14647012050793696116740),(889,1582191373794258791636246970105860),(890,14794766178158820032578),(891,14610172612439680614406),(892,128657693081664),(893,15089787958356128956422),(894,15839494301),(895,36574175336292354722398233),(896,3547417),(897,1860034479021023257),(900,3252489),(901,3350793),(902,1582216129874555527191914881269764),(903,3219725),(904,1211510086036922372),(905,14351918195407746891782),(906,14462598659850004201478),(907,1878015339741216787),(908,14794640053176776130566),(909,3122224120148755144278218918196238449356472324),(910,130307497394240),(911,129660762420795607546544150),(912,126940679326662691903455254),(913,38091802674082340252070311267312570887706863861766),(914,3088713),(915,3219733),(917,3350807),(919,3449113),(921,3514649),(922,84628386370159656615223316),(923,3219739),(924,1144017671794532478),(925,3416349),(926,3481959),(927,3481969),(928,3514697),(929,96718234970215894344900633),(931,3514711),(932,247607956756579826726766428164),(933,3219749),(934,3252519),(935,846777896626495621),(936,12282028072),(939,3449129),(940,1153058409308422345),(942,3547433),(943,3186987),(944,3219755),(945,36574175403855696391274537),(946,3416365),(947,3547437),(948,227061969379350),(950,15905718372),(952,3449143),(955,3547447),(956,3547451),(957,3416379),(958,1067476270680244320),(959,5192928241506133731487706169868320),(960,3219773),(961,13577880060690558484528),(962,141303955308640),(968,72544035579957352780800028),(969,14499618272979467206722),(971,3252549),(973,3252551),(976,3449161),(977,401132468977764085492573405188),(978,13355991172),(980,1076457628526428294),(981,1058441031329284259),(982,14610298737421724516418),(983,11806208975238712369193),(987,3383639),(989,1148550411701772486),(991,2576128491667288936085706539925510),(993,10872717391),(995,1582191373794258791633498526580740),(996,15705145479),(999,2109610787560398836092710112460808),(1000,3514721),(1001,109962035494984),(1004,3416421),(1005,15237506058024617697321),(1006,3481957),(1007,1157562001888378944),(1009,1616862092798517310),(1010,3449191),(1011,92369849450536),(1014,139648849444990),(1015,125355198283876),(1016,11031657420266587078702),(1017,1153061708111863998),(1018,13540261456164526620678),(1019,140753663434957),(1023,89070911914012),(1024,126454709911654),(1027,10872717398),(1030,3088753),(1031,100066430844982),(1035,89070643478552),(1036,123156175028320),(1037,131952268050544),(1038,125906632245421),(1039,4464440851152175808532),(1040,125908847001788),(1048,4464621025928092917792),(1053,42373828151970885986479512257870086280),(1055,140754200305848),(1056,3772827801924709484113824456089625),(1063,1067465273484050472),(1065,140754200109240),(1066,136901748400262),(1088,9372067513853228417064),(1103,386269332112014665571836854288),(1104,240188780772721979184090939424),(1114,1720444883154198590),(1119,13208945173718607781929),(1133,36574175403855696256901152),(1141,14496899225),(1146,140203907653852),(1155,102265454239802),(1158,1080973869852729385),(1164,140203907317933),(1169,1153027070340497472),(1179,990910678767403141),(1181,15905718316),(1188,140203907670245),(1197,1040432681274597528),(1198,141294761148495),(1199,1153057859753705592),(1201,125908846870685),(1203,17114341533),(1205,8117414155484147122321),(1207,17181745357),(1209,1026930674324283433),(1231,193140409191569816914415919108),(1232,11806425149670093676589),(1233,1153058409979584681),(1234,1080990369707925609),(1235,12617969311017995788313),(1236,83571004678233),(1237,123158725075033),(1238,109959283744857),(1239,106389051204313617468227613),(1240,106389641527145573267013661),(1241,12618009843965538787359),(1242,13208377720715449131055),(1243,12618009843414642122777),(1244,11342749830),(1245,13208364209916567019561),(1246,75262421497081441983389720),(1247,136903694819497),(1248,17181802689),(1249,17181802721),(1250,2150158270771006118228631549427716),(1251,12617809941),(1252,864796144299327633),(1253,1153024871182581804),(1254,3547457),(1255,591802740230241972905132351513),(1256,5192928239390734903583541576523801),(1257,140204444491960),(1258,15827770334388765138966),(1259,3383607),(1260,2629943),(1261,176475777458214),(1262,15237447505730830000153),(1263,3383655),(1264,140754200363177),(1265,140754200363191),(1266,2097309),(1267,140754199969945),(1268,140754199961753),(1269,136904768757976),(1270,140754200436905),(1271,11806353092076257116185),(1272,17181909145),(1273,572019282062991408),(1274,4685981958108659130390),(1275,15906676940),(1276,12550701213),(1277,12617810077),(1278,1396151622572630038),(1279,136905372786913),(1280,12349374617),(1281,435577381976939552254095751695084300730374),(1282,1031417234474451076),(1283,109961364316249),(1284,15369281670),(1285,38387564223370525569056809),(1286,140204444491945),(1287,11806353092076257017881),(1288,136355348521080),(1289,226507516346456),(1290,104466155495593),(1291,3449175),(1292,1724930340235698246),(1293,16175177932),(1294,2109588490735310581555671108599816),(1295,106390158108042179981795401),(1296,314470926117851349313292787760),(1297,129757741351061),(1298,15839232157),(1299,125906699264157),(1300,3449209),(1301,16711950524),(1302,425871020846406063646537154585),(1303,96718234826097956214775833),(1304,42374172853887156271649233948905938969),(1305,17114636513),(1306,1589822351414583318),(1307,3383679),(1308,1071983720276500646),(1309,139653682012286),(1310,129757741818020),(1311,129757741351017),(1312,136904768422041),(1313,129757741351045),(1314,1630311),(1315,12953518228),(1316,12953518233),(1317,16712007833),(1318,4685968426419526008880),(1321,1153058409308528824),(1322,17181409437),(1323,1153058409979617496),(1324,2398355985748178763798),(1325,127558718529700),(1326,136904701305001),(1327,2150158270771006118235229424582662),(1328,500914421643819640010762882085025894088710),(1329,17047478433),(1330,1720444882952609847),(1331,136902688047273),(1333,140752052519061),(1334,14966554779),(1335,31434100636496944452255752),(1336,125906699059334),(1338,31132238197548901095252000),(1340,1153058409308528856),(1341,140754200232119),(1342,115463853326537670055673911),(1343,101715094208552),(1344,101715093749800),(1345,905324690440110216),(1346,120960776175769),(1347,17181671617),(1348,1062975419631304873),(1349,129757741654185),(1350,141295700672576),(1351,102265454100538),(1352,105563988983872),(1353,129757943210185),(1354,833258850064728128),(1355,855784545655677080),(1356,1080952981279645808),(1357,3088737),(1358,136905372541097),(1359,1026913634846801964),(1360,125907034898605),(1361,127558718398628),(1362,125907571646628),(1363,94568872706092),(1365,136350314561656),(1367,1148554810352263366),(1368,16174817453),(1369,36574175403855696391118880),(1372,129757741654180),(1374,1148524020469555354),(1375,103366442426531),(1376,1121523864054538393),(1377,1148550411634155686),(1378,828762948092846230),(1379,15906717925),(1380,1941733),(1381,140203706032311),(1382,9187491964736656031880),(1383,136903694753976),(1384,136902151176345),(1385,594281344819634413499311063176),(1386,136904768561336),(1387,4685981958109330333737),(1388,1148524020201087126),(1389,36573843362462369485029408),(1390,101166412365958),(1391,1144046812409725054),(1392,140203907670206),(1393,136904768299161),(1394,12349448356),(1395,5192853998051396058752934149816464),(1396,17180762205),(1397,139654151905406),(1398,1085495068914688169),(1399,12349448355),(1400,14765490285),(1401,15571132589),(1402,103365704179860),(1403,11611168916),(1404,136355617022072),(1405,103366643630143),(1406,9187307297360724541576),(1407,140204444549336),(1408,869297544769233046),(1409,136902688121001),(1410,17181450397),(1411,77379554481080115515695264),(1412,11806776430441095626784),(1413,101166412439686),(1414,777520042473505123402571538487),(1415,17181671581),(1416,1031445275444060308),(1417,16711950493),(1418,7969714102104837243016),(1419,7416311779893550694536),(1420,1153013871100559400),(1421,17181401245),(1422,1720444883154165822),(1423,15504023753),(1424,127558718398627),(1425,9371810715761507786807),(1426,1067458672320086080),(1427,125906430795924),(1428,140204444451004),(1429,15906472109),(1430,10604470301),(1431,125906699231380),(1432,125354527105048),(1433,14765490349),(1434,101167351906367),(1435,140203571814588),(1437,756671264362012712),(1438,1396185707433091094),(1439,1026930674324349033),(1440,13208440776058034642985),(1441,9372026984762567000251),(1444,1085496718383685828),(1445,1148520721598955670),(1446,1085496718383702182),(1447,11806488200064943972400),(1448,84628054184646193965113349),(1449,1085496718383702214),(1450,1148550411903107280),(1451,140753663467740),(1452,127558718136453),(1453,127008962584740),(1454,1004400035360940166),(1455,106115422945444),(1456,1031432077814497308),(1457,17114693825),(1458,1080989268317249641),(1459,69519949945285684618297369),(1460,89464311135655545251635236),(1461,20805238791),(1462,1143983578275848215),(1463,1396172513494884393),(1464,1693419987324706841),(1465,99136086609449551411879961),(1466,1693419986854944809),(1467,217897094246408121622296969236),(1468,30575955995033225141599889792096739348),(1469,1148521271623344298),(1470,36573843362444225194147860),(1471,1396148323769245737),(1472,89464347790447414392070149),(1473,140203907580092),(1474,71636972302900499246719124),(1475,66498484090646673965162644),(1476,1062976521021759652),(1477,140754200305817),(1478,84628054328766330044620820),(1479,3568500378591523195046538360543446991609470996),(1480,828762948092846232),(1481,11806425149670160670752),(1483,140204444598462),(1484,124831036756651288075624489),(1485,2292130184724847454198364400459796),(1486,1008916277895307353),(1487,126459206475878),(1488,11806208975238712238105),(1489,106389641527147773028802592),(1491,129207985799332),(1492,16712081577),(1493,257522660409556646080314417160),(1494,1085497268072390820),(1495,125906699264148),(1496,125907034931369),(1497,257511175429753319072771342344),(1498,8744810645962752352418),(1499,136904768495800),(1500,299612925157436709689146867741),(1501,1040435979876753577),(1504,12617973917),(1505,12617973913),(1506,140754199847065),(1507,140754200043673),(1508,108203546837467422882717769),(1509,299615645498825792032363225113),(1510,1153058408301568149),(1511,299615645498785259636723654688),(1512,1121528811319918761),(1513,9371648620259916914713),(1514,1582191373794443236556237485244420),(1517,215421214094099937019488895001),(1518,139654620758117),(1519,139654621593726),(1520,792358398794945189599190114336),(1521,299612924825291730821159657504),(1522,812120101421584147896101642248),(1523,1013420430231576724),(1524,93701122533612496628408345),(1525,132506722279625),(1526,1143983582705623129),(1528,1143983582705557529),(1529,11437373174605591011353),(1530,1121523865061171369),(1531,217897094172621145327458762760),(1532,136901949841558),(1533,31133566390147654909009961),(1534,102815948374164),(1535,869298093518258324),(1536,74961665948353913049776276),(1537,1148547113099509926),(1538,1121499672651006100),(1539,1540314091594899526),(1540,84628054391824420939399176),(1541,1040434329870999715),(1542,26296534919090384597655577),(1543,837765198806908986),(1544,16175112393),(1545,111225344855152483302449200),(1546,118759538106521),(1547,3088727),(1548,1697905443869343766),(1549,102815948415124),(1550,900812293511520361),(1551,1035937876733272169),(1552,89464680079549716725309476),(1553,210022761488511),(1554,1035937873579090025),(1555,102263104741439),(1557,1080987070704001168),(1558,1582186419313723367543556622385158),(1560,1764762774112797123438590556241924),(1561,869299194237796508),(1562,1153061708246114494),(1563,1058450378654703789),(1564,127005875314838),(1566,855787295844180131),(1567,33615953909756450349054972688480033772165342150662),(1568,1080989263015518249),(1569,41210936217158603273843025604647387272),(1570,1396163716931960857),(1572,13208440776058035019814),(1573,7379517368187006689334),(1574,70729281737447804434161818),(1575,123155503849561),(1576,8264871011733256216665),(1577,729666711377092697),(1578,111225344864155832655814697),(1580,1148547663124029610),(1581,12215083159),(1582,415961757322706005379592093700),(1583,8412724196295184293984),(1584,1148547113166889158),(1585,16711688340),(1586,1860020734655848489),(1587,89464237222574612355031048),(1588,8855234388183685071007),(1589,1153058409979633880),(1591,51510160895823749418672850371321397252),(1592,16712007873),(1593,837764099160416317),(1594,111225344823623436009480237),(1595,89464347821972611783745544),(1596,3023145),(1597,10957874945921974403120),(1598,111225344855152482161369129),(1599,3800421132487614578713),(1600,16711909569),(1601,1860043275114045481),(1602,864726316518416407),(1603,106179065807071620372715647736749119029252),(1604,140754601893951),(1605,13577871053491303743536),(1607,1153058409979633848),(1608,136905372786872),(1609,2292174757820739162940200003551238),(1611,103366442459299),(1612,12138426001253162319880),(1613,141303955308608),(1615,742796666782169733297973993489),(1616,89464679944432381115793433),(1617,2576128492272046993798200480104454),(1618,10921224649951181832200),(1619,34155991723240808589426696),(1620,3763460089245669244944),(1621,1720444884228038718),(1622,33615953909756450349072306871418365109981552033798),(1625,4685968442364189663302),(1626,9372026982013452738758),(1628,136901815623844),(1630,628948804444726307817977856164),(1633,1589806406616612896),(1634,75264118602047520544956566),(1635,28413003779731519931858964),(1637,128656552149046),(1638,1008892082800304153),(1639,12819038359),(1640,101167352037528),(1641,72846488535441619977429126),(1642,1080995318115123374),(1643,8539350060384003834902730238009352),(1644,14093884482798926438459),(1645,8782738975627823879990097253441544),(1646,16712081581),(1648,1031445275443667077),(1649,128656552230976),(1650,1153058409375342775),(1651,11806488200064876650521),(1652,129207985995964),(1653,38387564232380474274070576),(1654,8412490009117514285197),(1655,132506520756425),(1656,132506520920284),(1658,1720444884228038750),(1659,230905965559902),(1660,136901479096343),(1662,14093884491596093202491),(1663,126456186642534),(1664,125908846870701),(1665,124830151204862000592543799),(1666,128656552034344),(1668,129661463554701342867070988),(1669,89464347903039054343880729),(1670,141295700803648),(1671,11806208974139200757801),(1672,11806208974139200626713),(1673,141300197097568),(1674,141295700533312),(1676,864752707817766976),(1677,12683935772),(1678,1657386792259280944),(1679,141295700803680),(1680,141300197212256),(1681,106115490046100),(1682,12684099612),(1683,1261056276323049479),(1684,11806488200064876781609),(1685,1008897032951955500),(1686,89070979162136),(1687,11806353092076257107997),(1688,125359358943328),(1689,1116996069734285336),(1690,84628054292737532555853841),(1691,106115490046116),(1692,118479416146543790589607942),(1693,864785694038827049),(1694,140754602934383),(1695,1067438881110786076),(1696,15906676848),(1697,131957100478576),(1699,132506655170756),(1700,84628054184644544429195281),(1701,16175112385),(1702,140200686051494),(1703,1396148323769114649),(1704,408383371633673373053801974378318516158480),(1705,6004321182859828938082193601011720),(1706,299615645498785259636656545824),(1707,119686534126683053747281926),(1708,6287740115727710018373574700695556),(1709,89464347821974261319671843),(1710,540417582215828345356596821566431277760518),(1711,77380144857966264442298513),(1712,6715371517390891737128),(1713,34156213156240481751449648),(1714,16175112417),(1716,1697892797807820848),(1717,564532698138107373520033136656),(1718,130857454854279),(1719,125905625456684),(1720,125905155424300),(1721,15369281580),(1722,130307497345082),(1723,11806208974137992618001),(1724,594245072691046850945888796688),(1725,1720444884026351671),(1726,1071984270166646947),(1727,8892402627246401446051),(1728,71946574860353840919886549875855400968),(1729,2576145827663652890332513010057222),(1730,1153061708514549982),(1731,210022760964190),(1732,106390158035981836896182303),(1733,4685981958108927680553),(1734,4685909891718998056985),(1735,4685909891718796730393),(1736,136901479923860),(1738,1035916984737120284),(1739,188569935462422),(1740,8560329690579020873893),(1741,106115221397652),(1742,6004209792437798451090517064491016),(1744,1720444884026662999),(1745,41376075482247446975263051255745536073),(1746,2892057),(1747,38387564232380474274332752),(1748,869298644414054428),(1749,1121525515200831652),(1750,1616843949178806342),(1752,2576145825246207174060566898851862),(1753,9445818464107210014865),(1754,31133566376633007266439209),(1755,272378244514546306219145355289),(1756,100616455266454),(1757,33249297426078882578489385),(1758,140754200232129),(1759,1121523316177813670),(1761,1153058408301600951),(1762,140754200355017),(1763,140754602549415),(1764,136901748433065),(1765,3023169),(1766,11843318661460032880688),(1767,18777536198219978401174215792364224537),(1768,11806488217657465602079),(1769,299612925157432206089519497245),(1770,132506520461476),(1771,31132238211059700178690080),(1772,1860056471602651198),(1773,17181712572),(1774,1067476270680113196),(1775,1031430430157774996),(1778,1661864000654540832),(1779,299612925157369155694736310301),(1780,89464679944441726964629529),(1781,12349243429),(1782,140204444418232),(1783,136904030265528),(1784,1121517817747136660),(1785,84628386433217747979804692),(1786,111225344864159682825420845),(1787,100616656674968),(1788,26599578080260235085398024),(1789,2048741269480400219812491260272662),(1790,111225344864155832655675433),(1791,15369511081),(1792,140754200109225),(1793,140754602025055),(1795,5192928279889528504252182466789408),(1796,1153058409308160169),(1797,140754603065568),(1798,1153058409375408312),(1799,1860038329056813126),(1802,140754200436937),(1804,14130750952647586144329),(1805,120960037912749),(1807,106393626158987228589252681),(1808,140753663123629),(1809,12349317268),(1810,12349448361),(1811,1117025214645706872),(1812,131952268189808),(1813,106389641527148872540430368),(1814,126454710050918),(1815,1040435979809480854),(1817,140204444229785),(1818,1121528813735936164),(1819,125906430828697),(1821,812122821726039217393512292360),(1823,16711753897),(1824,2292179711696774774715384676401169),(1825,136904701452472),(1826,1153058409173942441),(1827,15705284765),(1828,1148554808674230456),(1829,1121523316177961144),(1830,1121522215793655977),(1831,140204444491929),(1832,140204444623017),(1833,1144003376062832766),(1834,140204444623049),(1835,38387564223371075928965168),(1837,38386973864503724363726880),(1838,860287595661549730),(1839,136905372786871),(1840,3925104037161382567477916260405842635789639686),(1841,140204444418241),(1842,140754200338601),(1843,9187564039926101622977),(1845,11806353092076122800153),(1846,12618036868861905264713),(1847,1148550411634647238),(1848,140753663516860),(1849,16175112361),(1850,132504910004381),(1851,1157562000948854848),(1852,136350784594040),(1853,140203907711196),(1854,7969822189595405746312),(1855,1148550411701772454),(1856,106390158035981287140491293),(1857,106389051190798418794749973),(1858,127006345191593),(1859,106390158035981287140098077),(1860,9408924972660920221830),(1861,3800421132487614603289),(1862,51987610601501251000934425),(1864,125906699354275),(1865,12550865053),(1866,105015105847459),(1867,84628386370172851560062996),(1868,11806425149670295044137),(1869,1121523315305283753),(1870,108312969625734),(1871,128656551936028),(1872,299612925157436709688140177437),(1874,1040457419346722981),(1875,1040432681274597526),(1876,1085496718316322982),(1877,990902432094724249),(1882,1121523315305275561),(1883,1157562001888510016),(1884,7951650389208442629143131976761350),(1885,140204444549304),(1886,1026930674324283495),(1887,9482747939263225921600),(1888,14093884491596093153335),(1889,15369732269),(1890,141303955193920),(1891,8486367059600433004593),(1892,140754200232089),(1893,1157562004975632428),(1895,1157562009539035248),(1897,131952738082928),(1899,12752216218),(1900,1153057860223729784),(1901,125905424031892),(1902,139649319477374),(1903,15369576617),(1904,89070912053276),(1905,92919806754840),(1906,1720444883556638767),(1908,1044961022195466404),(1909,10872856710),(1910,12349530247),(1911,9445881516151193469086),(1912,89070643617816),(1913,140754602934335),(1914,59489890029361807156232175743280922646),(1915,153824911860972941793527712595675833540633),(1916,4685909891719199416349),(1917,17181802669),(1919,132506655170729),(1920,14093997089282956181528),(1921,115460828326234054130933825),(1922,106389051208817216156344337),(1923,103366442426501),(1924,4685981958111478079561),(1925,129757137559709),(1926,136905372795064),(1927,864780199165861952),(1928,140753260814524),(1929,50779570405772536815624232),(1930,1040457421292904614),(1932,74958086829595815662329929),(1933,1040457421293019305),(1934,136354811125880),(1935,1116981778298609784),(1936,217897094246408121622296969224),(1938,139653681873022),(1939,9187564039927108141225),(1940,628930666350993383951505367072),(1941,140753260478637),(1942,1121517266111807552),(1943,1058449279075852442),(1944,65288783480748355504734344),(1945,127008962584710),(1946,136905372434605),(1947,89464680079549715785760804),(1948,140753663467713),(1949,8486358059002946216104),(1950,136355146989688),(1951,495233748711197223085636001940),(1952,128656552067116),(1953,136905372541112),(1954,9371977417125562359934),(1955,9371972910221762240575),(1957,1067482317055295675),(1958,125906430664837),(1959,1085496718383685796),(1960,869296445122871350),(1961,12953518237),(1962,125906699059333),(1963,125906699182228),(1965,100066900877366),(1966,13134824933800324931652),(1967,1148524020469555370),(1968,12550750364),(1969,128657692999734),(1970,1396185707433091110),(1972,16175177772),(1973,17181548732),(1974,140204444328124),(1975,140754200354985),(1977,4685968426419391750192),(1978,1080989268317118505),(1979,11611168925),(1981,12953395363),(1982,2292179711696774707165239630397465),(1983,8855446054062535483441),(1984,126459139006566),(1986,594271669280497854515320791065),(1987,9150666049826107293801),(1988,136901815509155),(1989,136904768544952),(1990,2941209),(1991,1117019164847710249),(1993,56081804607560),(1995,49186790657690541945617043362045624329),(1996,1974509),(1997,2760969),(1998,1540300898059354179),(2000,136905372737720),(2002,1396146123604959251),(2003,136902151209124),(2004,76775940162036987267121340),(2005,60453338465722316868493460),(2006,136901815623828),(2008,13208364209366676987945),(2009,977366891315003420),(2010,11806208974138261184544),(2011,16175169729),(2012,115460939060776880718209118),(2013,1720480069539602519),(2015,105564459016256),(2017,38387564200831634429665321),(2018,12953510045),(2019,1121528813937238199),(2020,140753327628475),(2022,96717644530287597777657881),(2024,12550865044),(2025,15237474527328661594185),(2026,12617965721),(2027,11806353092076055748637),(2028,103915123589160),(2029,103366375186580),(2030,100616321048724),(2031,105564190220352),(2032,12618036870511575359561),(2033,15906676933),(2034,828762947824410776),(2035,123156645060704),(2036,139653278580857),(2037,58491224708153871964872293743751528480),(2038,257522055946651336867326459912),(2039,11806208965891655467037),(2041,132506990715081),(2042,12550865060),(2043,1117018614018506872),(2044,125355600846888),(2045,66498889977560341146443816),(2046,132506520879292),(2047,7969822186296669536391),(2048,828755250706030616),(2049,125357211459648),(2050,8449581673792694198425),(2051,37222765357876624705280241754222755976),(2052,1860047126223708198),(2053,837769594772398143),(2054,15369347220),(2055,15369281576),(2058,16711950519),(2059,1085497816015765544),(2060,12101532535098593320967),(2061,1507485),(2062,89464237222583958203867144),(2063,12282339497),(2064,11806208975237772812317),(2067,103366375317652),(2068,75264487554935696261357680),(2070,918828892655034500),(2071,125356540370998),(2073,11437553339481406758953),(2074,63476924660163584491142427643201323012),(2075,136905372770520),(2076,63473212944551049206940270579064897542),(2077,89464975092337560468619289),(2078,15237582624166152822822),(2079,628948804444721803116758352040),(2080,129757943210147),(2081,1153058409308496073),(2082,12550864933),(2083,11342749740),(2084,743183009427292188),(2085,136350515789864),(2086,102816686555270),(2088,1612349146718330947),(2089,131956764614768),(2090,125906632245288),(2093,1153057860223467640),(2094,8117414157133615825029),(2096,102815948243077),(2097,1067481769916596268),(2098,140753663533244),(2099,1785067466335514866202424364965908),(2101,594282856124428834032363864220),(2103,594282856124428834032363733037),(2104,900812292034994279),(2106,69521499670006186899742745),(2107,9150341748867803717656),(2108,123156175167584),(2110,74960411425634564355301496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471845 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c41a2835d072d 0x27921aec8cb11ce 0xd761ae8a318d86 0x232c43483051615) (w 0x372c63a435d86ba 0x8aa528c743149f 0x8ae5cb86b706ea 0x1aea1aeca3106b9)) (q (w 0x2292518c6b9139e 0x2ec4c34a0d941a 0x110205dc9990d8a 0x1bdc34d813d1dde) (w 0x2dc05a86f115f2 0x219c034872d1be6 0x14ac362894312da 0x31fc0fb81f909ae))) (q (q (w 0x25f406c84010912 0x17142ee899512aa 0x177645689010b1e 0x2be45aa86410151) (w 0x1b1476c850b0882 0x146c088871e8153 0x3d405b808d14d3 0xbbc3ba87331be6)) (q (w 0x5cc60683770526 0x2a420784cd01b2 0x17741ac839712fa 0x2ec295890112da) (w 0x2664362905b115a 0x2a6606897c811b 0x177648080bb872e 0x1b1c280869f06b2)))) (q (q (q (w 0xdd41794a73854a 0x8dc02d8339008e 0x180c63a840b04c2 0xb940de81dd131e) (w 0x2cc05b839706b2 0x37cc5ed89b317ee 0x25b44be80d9099a 0x275c15281731202)) (q (w 0x1e243b287870f6e 0x1e3439f878b0e5e 0xd2c53989870e86 0xd7447388ad011a) (w 0x18542fe88f4808f 0x1cf43a38ef4811b 0x100416187730eea 0x254c4bd89d101b2))) (q (q (w 0x1342c785df098e 0x39447b789e11bda 0x11c361846b063e 0xe5c6398bda809b) (w 0xc7c1ad8dec85e7 0x228c179840b8d86 0x225450682a50302 0x134023835d1126)) (q (w 0x25d477b897688d7 0x31cc15282f31296 0xddc516839706ee 0x358a2fecc73072e) (w 0xa9420084870efe 0x23c447b88fd11f2 0x163c26385fd119e 0x102c6f68e4514ce))))) (q (q (q (q (w 0xc7c7b789e1067e 0x13423581730d86 0x381a023c35d008e 0x13624384d70f06) (w 0x146c2938d3d1b6d 0x7e40fb8c5d027a 0x163c58c8c7f0a56 0x22ec46086c315fe)) (q (w 0x1dd209ec8c9030e 0x353c088851b0e3e 0x7dc1cb8c5d13a2 0x1a1463f835b03f2) (w 0xfc05a80b70b1e 0x1a439680f101ea 0x134406c86c30802 0x230c0b981871176))) (q (q (w 0x14d2205c8cb09be 0x19d40a6847d0242 0x36dc26186290f82 0xf0462e82910a36) (w 0x31fc4e881f903ee 0x102c04688c50c46 0xfc09e84df1186 0x3c407a80b7016a)) (q (w 0x1a439687870f96 0x134455788c70802 0x23240c388bb0466 0x36446586c302e6) (w 0x1ada090c8b31182 0x18ec1d885270a42 0x4f636183591456 0x230409082a505e6)))) (q (q (q (w 0x224445881730696 0xd7402388cb1166 0x48623c8616808f 0xf9a0a6ceeb15b9) (w 0xbce465804701d2 0x5321f3c4411db1 0xc4c5c883130ea2 0x536179804701d2)) (q (w 0xe8e18483a319a1 0x33440da84a71b21 0x15f4115440b8612 0xe8c72f88c919a2) (w 0x131c27188bb0816 0x40544f18a7b1186 0x22c41a580e90612 0x11c1ae814d1122))) (q (q (w 0x11e17986c305e6 0x5361f480390831 0xe5c1aa907d17f9 0x11a115c37506ee) (w 0x13344c342b7856e 0xd7651e869a85e7 0xfa607887030e59 0x6044be80d9099a)) (q (w 0x8ac15b86c7130e 0x232c80f890103aa 0x2cc169422b808e 0x3a480f836f0456) (w 0x8ae4658047077e 0xade06c837714b1 0x3012169c4771445 0x7541b78ded14d6)))))) (q (q (q (q (q (w 0x11c20cc6c3063e 0x213c34e446b8456 0x11ac1b786c31eda 0x3062023c0470456) (w 0x1fd431e422b8802 0x122c81c446b88e6 0x5040a344778902 0x120618182fa828f)) (q (w 0x122e200859f0af1 0x129e0cf819d0091 0x2b722fec1b505f5 0x32c10783050ea2) (w 0x239c46d88d28c2f 0xbcc446462391ca 0x4e2179cc4f12fa 0x26c2878371023a))) (q (q (w 0x32c0a983ad08ea 0x554162409b8066 0x32c5f3840d0136 0x20ea04dc0fb00ca) (w 0x1aea0aac0a7013e 0x5542f086c10cca 0x29c21785270c2e 0x2f9c7e281ab013e)) (q (w 0x3ec03284e30196 0x9a4676409b8136 0x27ec3518139036a 0x53c180850f06e2) (w 0x4e630b80cb02a2 0x26c0a7c50f096d 0x53a04dc0cb0272 0xdc44b541398196)))) (q (q (q (w 0x3ec0d584a3023a 0xed41d68fc50272 0x222207dc0cb17ce 0x1684807414f89b2) (w 0x2c1848eec82ab 0xa742f241ab9556 0xb161b8896284d3 0x4ec04dc0fb0135)) (q (w 0x32c23084671802 0xdc435183070612 0x143c1628b0f0d8e 0x47400d902c81f7) (w 0x30022f2c1370276 0x2c3c36383090136 0x17d45bd85e5058a 0x1a8c18384450c26))) (q (q (w 0x143c1b889fb01f6 0x4744b5409b8196 0x6d418083b508ea 0x26c01081e90012) (w 0x17d45bd85e500ca 0xb1407d84450c26 0x32c1b889fb0d46 0x19618383050a1e)) (q (w 0xbd40dd85f504a5 0x194711409b8766 0xddc5b740fb8196 0x234c0e188b6823b) (w 0xbc7ff45e59252 0x18ee798810a8c2f 0x17c47386d911a5 0x8147dc8e2e8c7b))))) (q (q (q (q (w 0x2a4406780d911da 0x1f0425b80c9097e 0x20a435740c99052 0x1a146c385828ccb) (w 0x23b4332837505fa 0x1f0425f80cf01b2 0x24ac28c84cd1052 0xf9406446659e12)) (q (w 0x3ad445b85b5083a 0x36407688ed0cca 0x24ac0ba8899097e 0x121c7848e2b09f2) (w 0x1e9c48f8233143e 0x133428c87d50f82 0x19964ef8b408193 0x32a20f7c2a103dd))) (q (q (w 0x37625f84bd01ba 0x3b1438fc679125d 0x1dfe49484ab0d3e 0xb640da80c519a1) (w 0x35623c1c01f1522 0x327c130832f00ba 0x1d4c3aa89d70eca 0x390c495432f8692)) (q (w 0xcbc6508b69123e 0x19e4497878311da 0x21e44218921123a 0x22dc69d89290c06) (w 0x73c16d88d30efe 0x226400f8a9103a6 0x3147df82d90196 0x2412197c1bd0166)))) (q (q (q (w 0x6dc065832f02b2 0xcbe00f8a9105b6 0x1a7a3bfc71f1251 0x3c2449247838956) (w 0x20ee3078ce28feb 0x33bc549860919c5 0xcc413b86ac909f 0x139c6f64963871e)) (q (w 0x213e427891e92d7 0x3f7c49782d51bdd 0x33424d9c69d0d36 0x1a6a166c309059a) (w 0xfbc22249d18e3a 0x28b61828b26941b 0x2e9c222861f0ad1 0xf2a52cc1e707f6))) (q (q (w 0x29de0bd8a738696 0x3c2a554c3ad1429 0x1ddc5864aad8a1e 0x32c09d4ab58ef2) (w 0x3a447784ab786c6 0x2c2e4e68d2e9577 0x2812586c5190985 0x314a502cb5b16b2)) (q (w 0x2c6626384b707ea 0x19e44438f33140d 0x13259cc05f105a 0x1e5c3d9404d8302) (w 0xc844b581d69683 0x300c72e87f283af 0x247c745892a8fe7 0x21e4370801918d6))))))) (q (q (q (q (q (q (w 0x28d42094019916e 0x38d251ac17501b2 0xd5c44c44b38966 0x24944d18018968b) (w 0x24b426f8ec511da 0x75c4968fa10612 0x160c28c8d868033 0x24ac2e087bb1262)) (q (w 0x64493892d1d16 0x268e0eb887911da 0x28dc4d189ed116d 0x32c44c8df30e5a) (w 0x75c43c89250466 0x2cc762892d11da 0x268e00c8927081e 0x7ac39a8f8d0569))) (q (q (w 0x170466888991256 0x2cc18489e30196 0x27a443c8019124e 0x3b1449683a1116e) (w 0x24b200cc9251346 0x1a1c19789290966 0x24b400c89290b9a 0x2abc49540199d8a)) (q (w 0xe86271891e856b 0x24b400c8e15123d 0x3b1470a40199d8a 0x3b1434344b3925a) (w 0x5f60be89049347 0x21e44928e8b0741 0x278c47689a303ae 0x168c68543a19d8a)))) (q (q (q (w 0xa0e24a82829347 0x1a6a5a3c4a514f1 0x23452b44a98952 0x3a2c15a4a578b9a) (w 0x23b445b89250466 0x323c49642b5923e 0x24b42ec8e0c96ab 0x24ac1d088b6972b)) (q (w 0x285c39043a196aa 0x1c8628d81110986 0x24c25d2c1d7199d 0x144c28c828d0d7e) (w 0x17f46d182fb0416 0x17344948927174a 0x646c88cc5125a 0x21e44928e8b11da))) (q (q (w 0xe8445b892b03ae 0x1a2c26f8b55123e 0x6649689ed172a 0x277439643a1863e) (w 0x1344021817501ea 0x27e24eec51901b2 0x24144ee88991b32 0x23b4745892b1b1e)) (q (w 0x17044ff8927116e 0xad474589311256 0x12cc48f89250466 0x75c184887911da) (w 0x24b400c83a1116e 0xad663c89a28033 0x24aa00ccec50031 0x24c448f80190fea))))) (q (q (q (q (w 0x1d7465243a1924e 0x249411980c90b12 0x642da89310742 0x12443c8043124e) (w 0x88c6d540c9923e 0x19441198f15196a 0x21145028e4b0032 0x1be425b422395fe)) (q (w 0x2a4c551860f065e 0x27ac1d044b387e6 0x88e2598aff0446 0x32411981bd1979) (w 0x88c45b89eb0742 0x643288aff0966 0x16ec2e983a08193 0x26cc1ae40c98192))) (q (q (w 0x324361896f1076 0x140436b89d08193 0xab410f40c98192 0xd7660382fe8447) (w 0x25fa1d0c6d91609 0x11542ac44b3808e 0x286a22ac60704c2 0x181e36d89c30fee)) (q (w 0x1fde76f833f17bd 0x20ee4988a8d150d 0x26ce2d984d317c5 0x267451586d71799) (w 0x23344bf834b1366 0x5cc303899b0fee 0x14ac26e85011076 0x31444780cb115e)))) (q (q (q (w 0x23a41b78b328fef 0x233a3fbc5010fee 0x16945be80d91722 0x188c4588edf11c2) (w 0x2374473817309a6 0x346c49d8aa710e6 0x37b41b7834311a6 0x124c573462389ba)) (q (w 0x17d4129844500f2 0x1032129c50109ba 0x27c21a842d0afe 0x117c583849315ce) (w 0x256c04f8c42881b 0xedc2a281a503fe 0x1ae435b849b02c2 0x37b428086c71b8e))) (q (q (w 0x263204fc00909ba 0x16445e781a58cf2 0x126e33c8976886b 0x21d221ac4d30869) (w 0x21c443b888914ea 0x10d621a849a8a8b 0x10d42bfc5dd1159 0x223221ac2690a8a)) (q (w 0x19e445345458afe 0x27a2eec1730aff 0x111430785f3095a 0x1b1c4e181bb081a) (w 0x2a04fc4dd0a02 0x5cc40788db0ea2 0x2aac1528c0d09a6 0x3bc43ff8a91100e)))))) (q (q (q (q (q (w 0x94c04f881b120e 0xb5c16d8ded0c46 0x2a1c1a1836f06b2 0x1fdc36389c30d3e) (w 0x137406280cb019a 0x27e05986070a02 0xa9433e880d0cbd 0x1b1c3548b2a84a7)) (q (w 0x14ac1df883a881b 0x2f7436b90428c47 0x22bc0b98f288d53 0x2c4c48188cd111e) (w 0x28ac36b833f1d92 0x265c33c899d202a 0x188c49889910d52 0x27c28084b707e6))) (q (q (w 0x16947c3433f89ba 0x16143d28201118a 0x163c62089a518c2 0x3f9400546238cf6) (w 0xfd41718eed0aca 0x205a2b2c4dd096e 0x2a9c54887ff1082 0x26c1838b191036)) (q (w 0xfd41d9856505aa 0x10d2354c4dd096e 0x238221ac67b0bba 0x37341e145dd8cf2) (w 0x222a3d2c5dd04d2 0x1dfc3d280a3086a 0x2b9c23e841f1806 0x28e33d85fb0d8e)))) (q (q (q (w 0x1e2c3ab82211ff1 0x9a42ee441f8782 0x58c01a9003083e 0xb5405181090c76) (w 0x2c0dd81cb037a 0x27241db807f0516 0xd641b886a901ce 0xfd41f98623150e)) (q (w 0x1a7c1a185f5081a 0x1ae41ba86b70a4a 0xfbc22289c30be6 0x140426e86c7096e) (w 0x18ec21385848147 0x9a46da8545132a 0x239c4c789012096 0x72c16a8ded125e))) (q (q (w 0x1fc145800b0376 0x12dc1fa83f3076e 0xd641ba84dd0a02 0xb5404d441f86e2) (w 0x107c1d981ab0aca 0x1a7c1fa8a8706b2 0x149435c85f5081a 0x11144e185f30d6e)) (q (w 0x140426e84b707de 0x27c19f80a30d8e 0x2d64106409b8c0e 0x27e55285d7200a) (w 0x2b72051c0d912ed 0x2ce4444420d8956 0x10361b48f34867f 0x321a20fc32715a1))))) (q (q (q (q (w 0xccc19881110226 0x151650c86b2886b 0x6fe0df81c11389 0x169c2b2c019125d) (w 0xfbc75546078b56 0x34c0cd46238a1a 0x25e20cdc4bf097a 0x11c44446a989a6)) (q (w 0x132c4bc46b38cf6 0x260c024814e8eff 0x1e9636786ba829f 0x8fa031c06320b9) (w 0x73c400423f8fe2 0xdb417287f183c2 0x102c10783a28fef 0x1b0c4b58ded0d66))) (q (q (w 0xd94495805f132e 0x2ba41dc3090cf6 0x3f9440040af8722 0xb841c8c01f018a) (w 0x20ee184883b05be 0x22240ff84d916f1 0x218405980c51dd6 0x241e182883b132a)) (q (w 0x264c1a58ec715ba 0x218480f86c511c6 0x24ac07d88a902f6 0x1b144c949b3860a) (w 0x31444484d911b6 0x5ec16f82e30686 0x20ec4ca80fb1152 0x3bac1228b7a9387)))) (q (q (q (w 0xd1c17288e3122a 0x264c46d83430696 0xc1c44484d90d8a 0x22a40bd88611386) (w 0x270e41d899501f6 0x270c4e8cb9f1f01 0x20ec4ca89b3118e 0x2e7c50049b39256)) (q (w 0xc1c41d89951f02 0x2acc30589929387 0x3dac2e58375088a 0x2fac4c545cb8d3a) (w 0x2ee42c78c1f0b5a 0x236c4718993053a 0x231c2e5834306de 0x60441d899509b2))) (q (q (w 0x1a6a2e5c0fb1152 0xc147cc8861041a 0x8364cb88890b96 0x2f2c4838a2d1349) (w 0x31cc1068993054a 0x172c80f8aa911c6 0x22240c080fb1152 0x8364cb883b132a)) (q (w 0x8322e5c9d105c5 0x24ac4cb89b31386 0x26545168f80841b 0x3be44bc49079076) (w 0x20040e58ff5122a 0x406c4548907019a 0x241e495820d060a 0x2ee44c98429183d)))))))) (q (q (q (q (q (q (q (w 0x270e14e88db1367 0xb7c45488e30686 0x20ec4ca901b19fe 0x270a4f5cb9f118e) (w 0x1a8a4e1c8c70696 0x238c31081d1096a 0x32c40088a91386 0x7465cf82d7019a)) (q (w 0x236c454829d1365 0x40341a1837111c6 0x2e7c4f581d105ca 0x3e04463883b132a) (w 0x241c02488890302 0x24ac29586a7029e 0x53e41d8995041a 0x1fc44638fef11c5))) (q (q (w 0x24541ac82e5204e 0x307a0e8c17319ce 0x28b45cf820d9546 0x19f433c858f1316) (w 0x15623f8c83b132a 0x10ac5f385fb07ca 0x40ec48a85ad12a2 0x231c14e8d291316)) (q (w 0x409c47181bd173e 0x22a41b887f705ca 0x27343ae87d903a2 0x134c3f888151016) (w 0x53c4c1850112f2 0x20ec4ca892b132e 0x222418385ca83a3 0x74641d899503a2)))) (q (q (q (w 0x9140dd82f50671 0x24544718355103a 0xbd60b98ce71fde 0x19f2106c58f0419) (w 0x1e2c514820d0d52 0x231c4e88f8105ea 0x22a40668801132e 0x74406288890196)) (q (w 0xbd6495883b132a 0x27343808375171d 0x2dc4067881505f2 0x28426d858f16fa) (w 0x3e02050c88912a2 0x72c0ff80a11dbe 0x22240b982f5060a 0x32c06288011152))) (q (q (w 0x24ac0e880b3019a 0x1a6a050c83b132a 0x28cc4c141d193ee 0x26547c080a1029e) (w 0x140454340a19076 0xe44691414f8dbe 0x284181836505be 0xce450a8f3a8143)) (q (w 0x1b6433c899483ff 0x262c5cf82de85eb 0x172e06682dc8723 0x1fc655f8f071001) (w 0x2222088c1110665 0x4bc62647f79786 0x3f447fa839d0262 0x214c2f18688825f))))) (q (q (q (q (w 0x26543f886510aaa 0x2cda098c2f50cf2 0x22a21cecf6d1436 0xe744cb89dd160a) (w 0x28447e895112f2 0x1a245e885d9118e 0xbd433c89950fee 0x260a098c1311326)) (q (w 0x265417a8131107e 0x4c61b283910cf2 0x3c217ac4e31cc5 0xbc20b2c0d502ca) (w 0x207c2608ca903e2 0xe4606c8d4902ca 0x1a747b589f71f01 0x4c418d899506ca))) (q (q (w 0x13061618978873b 0x200404380170155 0x365408c813305ca 0x14cc0ba847d1152) (w 0x93c35184f90a6e 0x3b5c19c8f4b0736 0x23f44308a65122a 0xf441e683cf0142)) (q (w 0x1f444048a3707a6 0x264c2d9867d1026 0x136418b88c70dba 0xc64444814f1306) (w 0xe74098831b132a 0x2ae1c98c64802f 0x32b432e86051cc1 0x1a8c47184f90542)))) (q (q (q (w 0x259419c8f4b0492 0x204c3e883cd079e 0x2ac64988110e7e 0x13642d9867d1012) (w 0xc6c4ca83191112 0x23f40988317118e 0x264c28b885f0142 0x17ac49f839d0dba)) (q (w 0x53c4c180170a3a 0x9261508b808267 0x5d40bf8c6f066e 0x7b459e80d1071a) (w 0x70c229439b9eca 0x184c4c58c3f11c6 0x13e43518ce90bf6 0x4cc48a839b0a76))) (q (q (w 0x145c28e80ab1926 0x1f643e8873f002e 0x20444eb85810eba 0x202440a880b1026) (w 0x1b744c985b30cfa 0x231c4b2893f10be 0x136405088fd062e 0xc6c4ca814f1306)) (q (w 0xe741e783191112 0x265a00bc5eb0262 0x5e1ce80170d92 0x904743834d1aa1) (w 0x1c3c3b087810f26 0x14c43168c6f1d72 0x197c32c848d0906 0x4ce1508d5b1702)))))) (q (q (q (q (q (w 0xf3c61e84511001 0xf46098839d079a 0x1643168d09066d 0x1ab406881ed0a2e) (w 0x2cf47b28a65156e 0xf4448a8d4f071a 0xf4c4b2885f1152 0x28dc2c089d71026)) (q (w 0x202436489970156 0x260c26c85b30cfa 0xe7418c8889029e 0xc5c463831b132a) (w 0x238c05088fd0262 0x29942968c3e866f 0x38b417244519a9e 0xce461e842b04ca))) (q (q (w 0x26c427d8451122a 0x4cc471833702ea 0xefc4b2893f10be 0x28dc4eb83cd079e) (w 0x1f4440a875d0ece 0x2ac408873f1026 0x19f440486c9132e 0x53c4c184d90b66)) (q (w 0x26541ce83191112 0x4c418b88c70636 0x4ce27c80a111fa 0x1e0411b834d04bd) (w 0x34e419c81750e1a 0x40d448a8537072a 0x120c3168c6f1946 0x2e0432f8659091a)))) (q (q (q (w 0x259449f885f0542 0x275c1e683cf077e 0x20543ae8767146e 0x204439f88130fa2) (w 0x202436489970156 0x260c26c85b30cfa 0xe7418c8889029e 0xc5c463831b132a)) (q (w 0x4cc05088fd0262 0x123428e872284bf 0x26c4743853b0a6e 0xf4411b88a902ea) (w 0x259449f885f0672 0x1f4440583cd079e 0x1b244cb80ab1026 0x13642d9867d1012))) (q (q (w 0xc64444814f1306 0x231c18d8995073a 0x28447e8131062e 0x97e12f88e30266) (w 0x18b41cd84850a75 0xe3453286ad0a2e 0x4cc12f89151a9e 0x275c4b2893f10be)) (q (w 0x20543ae8a370b02 0x265c05588130fa2 0x16cc33e88090d92 0x22240a7898309b2) (w 0xc6c4ca839d0632 0x23f40988317118e 0x1f1427f41338142 0x115c4e286ed16a2))))) (q (q (q (q (w 0x17b4329839b0a76 0x1ab406881ed0a2e 0xe3459e8f6514ca 0x24fc42f89151a9e) (w 0x28dc2c089d712ca 0x1f4440a875d0e02 0x1b244cb80ab1026 0x13642d9867d1012)) (q (w 0x154421540ab9112 0x231c09985fb0156 0x260c05088fd062e 0xc6418d8995029e) (w 0x5e00b8131073a 0xe7400b86dd1325 0x22246c78978802f 0x23f429586a70092))) (q (q (w 0x3552055c0170142 0x7540ee88e3134a 0xddc0c08ab3118e 0x5c49580a111fa) (w 0x9c445441319326 0x231c18e87f08267 0x4cc47183450ec6 0x2e0c4c981311112)) (q (w 0x143c05589970dfa 0x22a404b837106ee 0x5c49580a111fa 0x6ec4004097922a) (w 0x2ae5cf82e5019a 0x2e9c098c4490889 0x200400683fb138a 0xdbc471823d0376)))) (q (q (q (w 0x44c08a80ab173e 0xccc4c582370362 0xbb40f586790662 0x34bc3c389d70b02) (w 0x24fc42f8097068e 0x23f448a837712ca 0x1dfc00b892b0142 0x23f41bb84c0801b)) (q (w 0x275c00b892b0142 0x183c82040979012 0x33c423c88eb0bce 0x338425b880107e6) (w 0x2ae28084e1018a 0x16cc6128edf118d 0x19f42808cf11326 0x2ac44486a9012e))) (q (q (w 0x260c33d86791316 0x2caa006c915001a 0x1b0c1b7869d1eda 0x3402f8997132a) (w 0x25e204bc0171256 0x28447e818117b6 0xa744448915068a 0x265436189f10d66)) (q (w 0x24ac006805f132e 0x2ae04b88e3002e 0x2ac4c18b130645 0x27c444486b3053a) (w 0x23f4361809711c6 0x265c4ca89150142 0x5c495800d00be 0x17c4cb813d001b))))))) (q (q (q (q (q (q (w 0x5e00b892b0cf6 0x26542228ce91f01 0x3e0204bc359002e 0x26541ac886114e2) (w 0x2002050c00d002e 0x2840668159049e 0xd64285850f088a 0x3404b80a1801a)) (q (w 0x25c30f8f80812f 0x2842158017132a 0x17347e3400d801a 0x25e1cc8338802f) (w 0x2861a986d90d3d 0x39aa055cce9158d 0x1b0c02441338556 0xc3c0c440498db2))) (q (q (w 0x5a46c186aa829f 0x146427e853902f2 0x5e62438e81143e 0x382a0c4ccc31745) (w 0xda479541d58d86 0x97e536833a83db 0x23244bd8f8511fd 0x2ed43e442719116)) (q (w 0xd7c51283391e96 0x2282191c07f0012 0x218219bc8390696 0xc46dc433b8b1a) (w 0xb1442e439b805e 0x21b402f850f0cf2 0xc041cc8a911696 0x24002802f0062)))) (q (q (q (w 0x185433c885c873b 0x3cbc19b43cf8856 0x142c40c84450a32 0xf3c27c85010236) (w 0x1d441ac8ab310ca 0x314c1ce87ff02e6 0x1f442b839b00ae 0xe64548805f06ea)) (q (w 0x21b400480050602 0x303c01780311696 0x20f403f807d00ea 0xe661dc8300866f) (w 0xc441e802f1b71 0x20f41818eec8737 0xee630787c8873b 0x16d40268dcb1cd5))) (q (q (w 0xf3e28587c8809b 0x2400281ab1079 0x20541ba8b0a8357 0x19433e83010ffe) (w 0x20f4018802f18a2 0x143f68a91066e 0xf4629581ab0012 0xc401785ad1b72)) (q (w 0x2192224c1ab107a 0x16cc60e8053011a 0x21741cd83d10b1e 0x1fb4019820f0892) (w 0x1d440d58009000a 0x1d4441e408d907a 0x1ffc1ba8ba08737 0xbc02b80650602))))) (q (q (q (q (w 0x273419b883d0062 0xe6c2db867d102a 0x26c42584cf1522 0x1fb4046885910ae) (w 0x36e40d58009000a 0xbfc41e8031005e 0x19641e8031005e 0xbc03286a70731)) (q (w 0x20f403f807d0062 0x1961ce8337065a 0x20d48078dd510c9 0x21745b78cab011b) (w 0x28dc03289d70cf2 0x18a401980310676 0x28dc03283830d5a 0xec23b841a8357))) (q (q (w 0x36c25c84bb10ca 0x16e441a884b0a3e 0x16fc2de88570b1e 0x211c42880231ada) (w 0x1d044048a3700ca 0x2022011c1491026 0xc8c619403b8356 0x2dbc1ba838d181e)) (q (w 0x21740328dff106a 0x1d403f807d0cf2 0xc8c08d40db93ae 0xdd41c68c0f1dae) (w 0x19403f807d00ea 0xbb431480228293 0x52435686af05de 0xec42280db10c2)))) (q (q (q (w 0x275c33c885d00ca 0xee2011c809146e 0xd943648b371ed6 0xee00480050fda) (w 0x15a441a81bd1841 0x20c442583f31512 0x3434e86c510ca 0x1f240bd8c030c1e)) (q (w 0x142c28087ff1032 0x2400284f90a1e 0x217403280330062 0x187c3e440db8cf2) (w 0x1d7406d8ce90d46 0xec54887ed102a 0x1433c885d0046 0x39cc41a40db8012))) (q (q (w 0x26843d7808c8293 0xdbc547883906ee 0xec54880db06b2 0x1440a89cd0046) (w 0x19e442e80650012 0x19e46b2885c8047 0x21841f98d468077 0x1945ba8a751096)) (q (w 0xec40c817b0292 0x20e4011867910ba 0x2a3c1b887ff06de 0x141b28a9106b2) (w 0x314433e403b8012 0x8b4118831d0b1e 0xb4004800503ba 0x8c33c885d0062)))))) (q (q (q (q (q (w 0x31440628106811b 0x23441a8ab3098e 0xbc40c81a902f6 0xdc43ff807d005a) (w 0x2a441ac8a8f06ee 0x21940328009000a 0x1fc1b7803b05a2 0x212a046c36500ea)) (q (w 0x3145888857099e 0x36e263867910ba 0xddc1a1876318a6 0x2a44032803b10ca) (w 0x141ac8a8f06ca 0x23604685010012 0x163c2eb8a070cf9 0x403c1168231063a))) (q (q (w 0xec168808d106a 0xc4016836506de 0x1d403f867910ba 0x14629403b8046) (w 0x3bfc430408d8012 0x30742d8859f10ca 0x52633c885d1096 0x351c2b581550019)) (q (w 0x1a8a0aac58f0c2a 0x13740aa8c2b0942 0x5241f9842f0862 0x2174019802d0b1e) (w 0x6a20a4c0750cf2 0x41c28785010632 0x23406280db0c2e 0xec0a4867d098e)))) (q (q (q (w 0x1d4016802f0046 0x1b24543402380fa 0x22e0bf808a8077 0x1f22046c1e30c21) (w 0x182433640db8a1a 0x8c26f88688293 0x20d41928f2682ab 0x399c02b884b1d16)) (q (w 0xb4004802f159a 0x8c43480650066 0x21a4365883e8357 0x2e2c41641e38046) (w 0x8c43480651d16 0xb42ec8432845b 0x8c601188690066 0x78c02383291059))) (q (q (w 0x20d400480051522 0x125c118884b045a 0xcc557800d0356 0x21a4365885702aa) (w 0xc9411a41558046 0x21a42ed8031005a 0x394443441ab8046 0x3a2c42b41e38046)) (q (w 0x24168c057046b 0x34f46dd42ff80ca 0x215c29384011de6 0x554365806500fa) (w 0x78c557800d106a 0x556019802310d2 0x1b2c0aa8e151095 0xa0a0aac02310d2))))) (q (q (q (q (w 0x1622141c4430bb2 0xcc01883238b82 0x3219bc02310d2 0x21140d5883505fe) (w 0x2f1c011886d00be 0x21a400480051d7e 0x21b402f88450ca2 0xcdc141884b0046)) (q (w 0x554436805f1d7e 0x8c4348009000a 0x162443041558ca2 0x163c01980310b46) (w 0x2a4402f886c8507 0x2400281ab03c6 0x138c11841ab8046 0x20d4141884b092a))) (q (q (w 0x8c43481550356 0x78e1f8856082ab 0x1d47b280fd181d 0x8c434807f00fa) (w 0x7d462487eb0eee 0x78c42e80fd80ca 0x161c006886d10ca 0x110c32680330062)) (q (w 0x215a0f1c07f02aa 0xbc56688191e12 0x21a40168009000a 0xb44118c86d0046) (w 0x161c00681e31096 0x19401980310012 0x219403f84430c9a 0x8d442541e382aa)))) (q (q (q (w 0x19407e885d0ba6 0x3f6436802310d2 0x215c3f2851919ed 0x212c2e9885d1892) (w 0x20b456682311032 0xbc31881f501fa 0x21a40168009000a 0xcec032886d0046)) (q (w 0xcc018864d03c6 0x554432844300fe 0x8c731886881fb 0x1582118c0fd03c7) (w 0x3a2c43085bb07f2 0x8c434806510ae 0x218401982ea846b 0xf72168c0651d16))) (q (q (w 0x8840b187530ed2 0xb3c0e182a11bf6 0x83c03f80751072 0x36402188650b6a) (w 0xd9c5c342cf80ca 0x5d405987ff01b6 0x1407a80f302c6 0x1e9206dc4430012)) (q (w 0x1cb44eb82ef06ea 0x21a436782cf01b6 0x19406c80430046 0x206429382d10d0a) (w 0x1f4004800509be 0x3f40aa802310d2 0x8d442e8231098e 0xbd407e40db90ae))))))))) (q (q (q (q (q (q (q (q (w 0x36c425802310d2 0x8c719886881b7 0x3f406d882d0463 0x8c273886881b7) (w 0x185c69681a881fb 0x3f47278321021a 0x1d4016802f105a 0x17c3f6886900fa)) (q (w 0x1401180db1522 0x1f3433540fd8012 0x1cc439783750e7e 0x121c0c080f51e42) (w 0x17c00480050fda 0x134403280d90046 0x21643668206846b 0x1fb41558857046a))) (q (q (w 0x55443285b500be 0x2a4407e884b0086 0x21a4004800501b6 0xdd45bb40fd8046) (w 0x133405981810d82 0x2064293864b01b2 0x124c2e38857096e 0x138c216843108b6)) (q (w 0x1f4019802d07de 0x1fb4221806500fe 0x21a402f8009000a 0x1a0435b42078046) (w 0xbc31181a9021a 0x1fb403e8075005a 0x240028a9100be 0x149c011886909de)))) (q (q (q (w 0x2b4c2e3864b00fa 0x1fc03a8033005a 0x81c41684ef0886 0x1454888650556) (w 0x393c01188690012 0x1fb407e8207105a 0x36c548805f0556 0x8c4348009000a)) (q (w 0x1a2a06dc15510ca 0x21a426f83250dca 0x11c02b40fd8046 0x17c3f686cd178a) (w 0x1407e810d9522 0x20d401188690012 0x3824434420781b6 0x162c43042d18046))) (q (q (w 0xc4436864d1e12 0x8c434807f0066 0x192c35b42eb90ca 0xbac36782d1066f) (w 0x20640aa844300fe 0x21a41928009000a 0x215c06d88350046 0xb46103807d0a4e)) (q (w 0x8c43486cf13c1 0x177c2718ad28677 0xcc01682d11096 0x554011886900ea) (w 0x55610380db106a 0x8c02f80470fd9 0x21a2168c009000a 0x401a1ccc02315c6))))) (q (q (q (q (w 0xb401784e715fa 0x8c434807d00ea 0xb4441683290737 0x20d410381551522) (w 0x21a4004800501b6 0x139c54240db8046 0x1184232802310d2 0x21820aac82d01b6)) (q (w 0x6ac41a82ff0646 0x55407480330062 0x36fa103c02310d2 0x8c43480330062) (w 0x1fb42ea833a85ff 0x347458f09106a 0x194004800505fe 0x8d217fc02310d2))) (q (q (w 0xb4415580430506 0x8d600480051522 0x8c434831b059d 0x8d417f885d09ae) (w 0xcdc17542cf90ca 0xb3c41a83251c12 0x219411a86250db2 0x1f442b8527040e)) (q (w 0x110c011886900fe 0x24002881901b6 0x138c216407f82aa 0xcc016807f1096) (w 0x1174230802310d2 0x13a4216407f81b6 0x8c4348033005a 0x1fc06d845d08c2)))) (q (q (q (w 0x15240f1852882ab 0x119401188690dca 0x1f403f80db08ba 0x17c4e987ec83c7) (w 0x2400281e31522 0x81e03f802310d2 0x15c06c84d1198d 0x2425b80b301fe)) (q (w 0x212c06d846108ca 0x81c032816302aa 0x154c2a488570a26 0x2a4402f87ed0d9a) (w 0x21a4004800503c6 0x36c22e84650046 0x8c43484df00fe 0x294c006405780fe))) (q (q (w 0x36e2b685e680ff 0x3207fc5c10019 0x15b42f041558b72 0x81e321800c83c7) (w 0x32167c56d0c91 0x162400642eb8b06 0xc8e2c2800c85ff 0x3219bc5870019)) (q (w 0x15b4105439d8b1a 0xee62e1800c8417 0x321e8c5bd0019 0x172400643dd8b8e) (w 0x10b62df800c87e3 0x32217c5c50019 0x15b42f144318b76 0x80e101800c8887)))))) (q (q (q (q (q (w 0x32224c63f0019 0x15f400644518c8e 0x115e322800c88a7 0x32102c2050019) (w 0x29e400642018402 0x11de5ad800c88b7 0x307a241c7bb0019 0x318400644858ada)) (q (w 0x125e62c800c892b 0x32250cd7d0019 0xc3400644c19afe 0x13be737800c861b) (w 0x3227fcaaf0019 0x3824006450d9c96 0x14b66a3800c8a3f 0x32298cae10019))) (q (q (w 0x2eb4006457d9b8a 0x16165a6800c8b07 0x322c3ce2f0019 0x18640064589996a) (w 0x163652e800c8b17 0x322dcce890019 0x3aa400645bb9d4a 0x16fe7b7800c8b7b)) (q (w 0x322e0cc0b0019 0x15b42c845c38c1a 0x171658f800c8b23 0x322e3c9490019) (w 0x300c00645c99cbe 0x17865dd800c8bb7 0x322f1ca390019 0x3a9c00645e792b6)))) (q (q (q (w 0x1836648800c8c13 0x108a308cd990019 0x15b47c744238ada 0x186677f800c8c2f) (w 0x32311c56d0f21 0x1a4c006463fa07e 0x50e0a1800c8c87 0x32322cf1b0019)) (q (w 0x3a1400646479d36 0x192e61c800c8c93 0x32326c7590019 0x2d4c006465399a6) (w 0x1a16681800c8cd7 0x2d9a05ec0bd0019 0x15b483a46938ada 0xe8e2b683a28d53))) (q (q (w 0x32359c56d19a9 0x2b0c00646ed9cfe 0x116622c800c8dfb 0x32166c56d0599) (w 0x2e24006470d968e 0x1c8e3f9800c8e1f 0xa22006cc8f0019 0x15b410642898ada)) (q (w 0x7fe2b681fe841b 0x21a20d5c1ab10c9 0x176c3e4456d8046 0xcc018822d0e63) (w 0x1fb4403856d0d9a 0x2a4402b802300be 0x1f4a116c009000a 0x17c3f3822d0136))))) (q (q (q (q (w 0x1400480231522 0x26c3728dbc8137 0x43407e809b8ada 0x24002809b041e) (w 0x15b426f856d0046 0x205c2738b148137 0x58c0bd81810ffe 0x20642b6802d005e)) (q (w 0x3f600480050136 0x26c40c84c9100d 0xe72086c009000a 0x17c3f6422d8c52) (w 0x1440d8ebf0d96 0x1d462b680230012 0x1b640248235102d 0x26c40c856d0ea2))) (q (q (w 0x1260048005100e 0x200c77987d109e1 0x381c3148c55010a 0x17c15580fd0fda) (w 0x4343f382830046 0x26c40c84870092 0x1cc2042c009000a 0x1fb471988171d16)) (q (w 0x15c03280330062 0x2a4440387e70ada 0x3f60048005010a 0xf3c08d85f50679) (w 0x3f241a980a11636 0x36346c78375072e 0x2a4407e8bc7102e 0x26c40c807d010a)))) (q (q (q (w 0x2400288070ada 0x205a042c04900ca 0x1fb427f8e8b13e2 0x1f9c032856d0066) (w 0x21440d8049100e 0x42a024c009000a 0xbc2738327018a 0x17c548856d005a)) (q (w 0x3f600480050046 0x205c74585bd0f91 0xcc018804901fa 0x201c3f3805700ca) (w 0x2400280851036 0x38cc190839a8093 0x242b6809b0fda 0x1b0c3f64057800a))) (q (q (w 0x21600280090ada 0x283a07ec3771bad 0x7d402b881713b6 0x1f9c15580650afa) (w 0x385440d809b1032 0x1243e9856d010a 0x3bca02bc009000a 0x26c03e80570a4e)) (q (w 0x2400287ed010a 0x15c17a8a9080af 0x1402487d30fda 0x206a02bc56d0012) (w 0x36426687ef1b62 0x1a3c40b86710bb2 0xb4017831b1506 0x201c04d88190066))))))) (q (q (q (q (q (q (w 0x15b402487d309c6 0x8c02b805f1522 0x243f3806503ea 0x1cf4624402f800a) (w 0x1aac2e988250fde 0x1d44371863115a6 0xcc01681f5005e 0x138c03287e700ea)) (q (w 0x14642b680490fa6 0x2a4404d8819100e 0x14011805700be 0x1b8c569402f8012) (w 0x2a4401783dd0afa 0x1f4c271805700be 0xb400480050092 0x15b401180750066))) (q (q (w 0xb4440b40238136 0xbfa016ca910732 0x15b4019803107e2 0x14016402f8046) (w 0xb6011820f0012 0xc6011856d1606 0x1f4c019cf09100d 0x1fb401780310093)) (q (w 0x26c40c81ab0676 0x24002802d0046 0x26c0198818805b 0x177c3e9802f0356) (w 0x14011856d005a 0x8c41cd40318012 0x1404d80310fda 0x8c2b683290012)))) (q (q (q (w 0x1c8405a87a280af 0x1ffc01c81751be6 0x1e7c4b383971c76 0x1a41ba839f0e5a) (w 0x28c424481f903ee 0x201c06c8c7f0802 0xbc2c780650fda 0x1f4c26b81ab090e)) (q (w 0x2a4404d88190bbe 0x83c02b881705a2 0x19fc00480050046 0xbc019802d0ada) (w 0x6ac01685df0fa6 0x24002809b1032 0x1fb2016c0230ada 0xc9401680311c92))) (q (q (w 0x15c40b82d11522 0x242b68023041e 0x260058005800a 0x1a7a005c2a10cb1) (w 0x19fc2c4402386b2 0x100c2bc402d8dc6 0xc62188566805f 0xd42019c3490869)) (q (w 0x245a02bc005088e 0x15a032c92d069e 0x2af202bc2630486 0x97a03ac92d08f6) (w 0x9f412881b713f6 0x1d402b854307b6 0x15e496839f186a 0x15c25b80cb14d9))))) (q (q (q (q (w 0x30d46a1846508c2 0x1aec496839f157a 0x24b47af892d073e 0x1d6002808680af) (w 0xaf203ec00516b9 0x143d44085800a 0x26e00283ae810f 0xaea085c00508e9)) (q (w 0x14186410d800a 0x6ae00285b88237 0x69a118c0051371 0x1477541a7800a) (w 0x676002819c846b 0x29c2121c00515b9 0x14826425f800a 0x9f6002865284c7))) (q (q (w 0x3a72141c00510a9 0x1450442bb800a 0xb4600284a6857b 0x15a002c005029d) (w 0x24b448b80650d92 0x1962858d4280af 0x1db405086791331 0x107c445406580ca)) (q (w 0x3644bd40a19332 0x26146898dda829f 0x23fc6c6897a861b 0x292204bc30d012e) (w 0x19e4050430d8632 0x3d2c1ba876d012e 0x24b4032899b0bea 0x56202bc057122e)))) (q (q (q (w 0x12da032c2451eee 0x96410f409788c2 0x29403a4259843a 0x2961ec827f02a2) (w 0x37e20a8c51912f5 0x2d7a19dcbf9019e 0x3b14345433d9da6 0x33921a8c325077e)) (q (w 0x36447f83bf1d8a 0xfc5f2439992f6 0x13ec27e8d788737 0x45427b87b8875f) (w 0x14d423f8d790a2a 0x18e42a243af875e 0x2cd42a2438f871e 0x1f2c1cd83af0c6e))) (q (q (w 0x10041c781750f3e 0x2c0448b81511fa6 0x266c1d28bf882a3 0xfc47e288ab02a2) (w 0x3641cc88ff0b1e 0x222c4a9898501ae 0x139c27184df12f6 0xc940678351098e)) (q (w 0x17c023899a82a3 0xc94194892d1116 0xbea1a8c20f0cf6 0xe3e10284a11846) (w 0x39121ccc7db0ea5 0x15f44a6439b864a 0xf3e192851e875f 0xeda1edc0d91679)))))) (q (q (q (q (q (w 0x58404d82810216 0x1ae435b866f1b66 0x26a085c58f0137 0xbfa04dc207085e) (w 0x5c45ea44358466 0x27a0b8c0f701e6 0xdcc019409f89ca 0x7360e68ba68067)) (q (w 0x17e21b9c76d1f91 0x3d2c2a844478892 0x317c1f9852c88cb 0x2a4a23ac8c30b42) (w 0x3f9c2e543d187a2 0xd9418b8f7b1032 0x1a747b5877c88f7 0x39cc4c044a19a3e))) (q (q (w 0x158a253c9850cf2 0x2292278c5671fc6 0xdbc1b888df1082 0x2b1c27bc6a30856) (w 0x23e227fc58f0aa2 0x13dc25a8a2d134e 0x1edc27f8ba70c1e 0x19f44a688090802)) (q (w 0x13c42c7842d0bae 0x221433d897505e6 0x77423d8927094e 0x129e1a58bce88f7) (w 0x34c2278c8a5199a 0x313c278447b88f6 0x11ec18e8a0089ef 0xcac5e0447b9fce)))) (q (q (q (w 0x33347f744ff877e 0xc1c7a64515914a 0x150e30a85828a6b 0x1d8a2a2c0c11ea9) (w 0x11dc18389ab0d42 0x11ec46182bd05c6 0x15b62e38985018a 0x2614214848b1299)) (q (w 0x275c39e87871342 0x1a840fa8b6f0ee6 0x74c171830711f2 0x230c2b689751032) (w 0x2964488834508f6 0x122e33c8981018a 0x3bc2b6c9d71425 0x168453a8bab16de))) (q (q (w 0x313c3b140ef853a 0x1a8407785c7130a 0x260423d88c311f2 0x221448883450cf2) (w 0x16cc27840ef8916 0x19ec2e3898505e6 0x19e44c0847b1186 0x3bc07d848b110a)) (q (w 0x23d415e8a3c8b07 0x168427b89850c2a 0x221407780fb0b06 0x260423d88c30916) (w 0x3ec27f40ef8cf2 0x19ec0748c4f09e2 0x3bc1ac84a10b66 0x122e23d88c30d4e))))) (q (q (q (q (w 0x3142a2819305c9 0x3bc1ac848b110a 0x2dc2077c6791302 0x3fcc4a681938b6e) (w 0x1e2c34e8a290dd2 0x143c2a885150c1e 0x230c33d83591f52 0x2fc44286791302)) (q (w 0x3bc4c4847b077e 0x1d8c23a89848917 0x64c4a682f30cfa 0xdf4694878b1452) (w 0x22142458911068a 0x19ec0778989017e 0x2fe23d88c3077e 0x260469586211571))) (q (q (w 0x3be05f88df0cf2 0x34c2179cc4f0cf9 0xdbc062847584be 0x199a245c0bf11be) (w 0x2fc46f836f15ea 0x13c66ee869c817f 0x3dc39988130325 0x2fc05980cb199a)) (q (w 0x122c4428b9d0086 0x11ec46180ef129a 0x3be0f68272817f 0x25d2245c56d0585) (w 0x1edc4eb86650722 0xc0c7488d308723 0x2fc493907906ca 0x1c04627839089ef)))) (q (q (q (w 0x22940598809102a 0x2a3406288850196 0x230c05f89271a26 0xbcc27b88f908f6) (w 0x2fc4938d130b66 0x1e0c23d88c3018a 0x11d405f892706ca 0x2fe05f892706ca)) (q (w 0x7c18d8fe503d1 0xbce1b28fa718c6 0xe4605f8c81130d 0x2fc4c384b118c5) (w 0x5841ec43918722 0x1b641c8868a88eb 0xe4605f89870636 0x95c1b78f6d09e1))) (q (q (w 0x249c02f87851312 0x11ee05f89870722 0x752278c20f008d 0x2ca434e85510be6) (w 0x249c02f87851312 0x75605f89870722 0x1a8453a8041075d 0x262427888c311f2)) (q (w 0x27c444289e5199a 0xe44493805f0f0a 0xebe05f8987072e 0x25340208cf91bf5) (w 0xebc53d84c709c6 0x33340ea8359072e 0x13c446181c313ca 0x237c15289f1110a)))))))) (q (q (q (q (q (q (w 0x1e144c4898508f6 0x261c1c8892700be 0xe8a0eac981017e 0xebc53d85c90816) (w 0x262407484a106b2 0x237c5d486511302 0x17c3c281d519ba 0x2fc4c38391124e)) (q (w 0xe8e190896a83ab 0x17c4c481d5110a 0x2fc4c38391124e 0x17c1d1898883ab) (w 0x2fc4c38391124e 0xcec3c58b08875f 0xc2403f8cd70802 0x4f41cb8bdb11f2))) (q (q (w 0x3dfc66684c712ea 0xeac4a685b50086 0xd2c4c284f11186 0x75452b847b11be) (w 0x22144f288a51312 0x17c4c38785075e 0x4f61c88927017e 0x4f453d86a908b5)) (q (w 0x221427888c30756 0x26243c281d5075e 0x261c1c8892700be 0x116411940bf817e) (w 0x75615e8a5a827b 0xc7c32343918862 0x116e39680f4875f 0x2f0a23dc75d1841)))) (q (q (q (w 0x55437644a18642 0x13fe1ee868c89ef 0xc6428ac0c50485 0x9fe13f82088a8b) (w 0x90a2b6ccef0889 0x8140dd4583863a 0x16f61b189fa8b73 0x112c1f58b41091d)) (q (w 0x172618b8f528897 0xb8a100c2010df9 0xf437b45f58606 0xb8a31bcd5d043e) (w 0xc643a74639860a 0xc9e1938a408c8f 0x4182329c4d11c75 0x1c340184665819a))) (q (q (w 0x199e1c68ab48063 0x1ab435583930f7d 0x19fe1c686848cdf 0x142c2578b491e49) (w 0x12be81b8b570b9a 0xbac2c485f30ac1 0x1a162be82328b13 0x1a8623784730ae9)) (q (w 0x239c4728e5511ad 0x1bf66d686a08d53 0x13160fa8d970989 0x130a386c0d90985) (w 0x11c423780d91b2e 0xaac6f28d1c8e63 0x13a627480be8e9f 0x3472386c4cd0e19))))) (q (q (q (q (w 0x8cc27747518556 0x137626e80be8eb3 0x2fa36fc6df017d 0x1b5c05f46cd8d9a) (w 0x137e26f80be8daf 0x2fa372c6e5017d 0x1b6c05f46c78d8e 0x13b627680be8db7)) (q (w 0x2fa280c501017d 0x1b8405f44e189c2 0x1b9e37380be8dc3 0x2fa2a0c541017d) (w 0x65c05f45098a12 0x124e24980be832f 0x2fa282c505017d 0x149405f453d8a7a))) (q (q (w 0x14fe29f80be8a4b 0x2fa24cc499017d 0x151c05f44eb89d6 0x6860d080be8a8f) (w 0x2fa0c8c191017d 0x67c05f41a38346 0x154e2a980be833f 0x2fa2a4c549017d)) (q (w 0x152c05f454d8a9a 0x149e2958526817f 0x1ba224ec52b0939 0x14ac0d4454b8a56) (w 0x30e27280c28353 0x295a168c07905a1 0xb12257c4af0daa 0x169c0c742c58a1e)))) (q (q (q (w 0x102e273840a831f 0x1c82016c6cf0059 0xd24019416982d2 0x21422b86748067) (w 0x132c659408580ea 0x11c4239846f12b2 0x115e36f83bf1a2a 0xd94295c5010d3d)) (q (w 0x1ba633c89608ceb 0x115c34e87218c1e 0x115c7b5844506ca 0xf74638445786ca) (w 0x115e22b896d0ed3 0xf744b884e315fd 0x115c490896d00be 0x115c2e286e888af))) (q (q (w 0xb8c11888bc88af 0x55433584788efb 0x50c46c477f8a5a 0x1e0e15582a5117a) (w 0x1dfc4b485b113e6 0xe22b89470006 0x23645b88e3710fd 0x27cc41182a11452)) (q (w 0x23cc31f8a6512da 0x1a9c22b894708e2 0x1f0a3bfc8bd12d2 0x1dfc6918d37003e) (w 0xd947488dff1a96 0x1dfc131890a8eff 0x106a3bfc3651d22 0x10c26d8b710e4a)))))) (q (q (q (w 0xc6c18c896d10fe 0x22f4237846d0efe 0x16d422b89471bfe 0x352c4b48dff117a) (w 0x115c4a380031242 0x1dfe36c807e8007 0x1bc6b582330005 0x1b403884370872)) (q (w 0xe33c84570876 0x1f3c148816307bd 0x279c43f8043194e 0x131c2c7896909be) (w 0x1a2c5db800d117a 0xd9436c831b0b7e 0xc4b6805f1242 0x251c238846f08da))) (q (w 0x182c4b4400388ae 0x1ff4514867c8f23 0x135468a87831a3a 0x1b144b485b10d8e) (w 0x115c4a3800312e2 0x7838dd2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8523661391),(2,77380439803183068995756189),(4,1327236),(5,111225344864161882049978409),(6,1153058409979248742),(8,10920940892388331929605),(9,572023129883992129),(10,1941677),(11,1121528813735911607),(12,136902083477568),(14,125357748953229),(17,17181671611),(19,1540282755513507847),(20,196819561537543),(22,77682671442750254937022566),(23,108210888601076361631170598),(24,1153058409173778534),(25,52173781025933858554560196665447333892),(29,17114562753),(32,2048704128861886609078791503609881),(34,9740205143287027277828),(35,1148483880039546905),(36,60452268320356318015447137),(37,9371774746894181539966),(38,42540468159370007132018931088681672729),(41,70126147119322284827148440),(42,106389641527147773028442129),(43,8855504611853881311290),(47,8523808833),(49,8117414164280642871429),(50,103366643785891),(52,15237406969484752117785),(57,14942214005766452543494),(58,11678236816),(61,11806208974139200823344),(62,122607426191521),(63,1153058409173942374),(65,16712040641),(66,633898146454972587193329123430),(67,131403519107230),(69,871594416043372474616028250129),(70,129207985799341),(71,111225344864159679268397065),(72,435577382321772702863963788039392172638214),(74,12986944728738331762705),(75,1067474072463057044),(77,77380661380311124507172966),(79,125907571646617),(80,1080970021494980632),(81,1026875694313054231),(82,633883637795520632512555835543),(84,614054529658479527425254596633),(85,130307497623740),(87,11585127267880887640093),(88,1950072933779144723),(93,614074478963672038512452149273),(94,1153058408301404262),(95,8191345279406278180960),(97,120959769190533),(100,1121522215793721408),(109,9150666052577034305639),(110,6936836652629889282319551539036176),(111,10256777031044749778962),(112,10256777044239291965458),(114,10604445847),(115,12215107735),(119,140750441906349),(124,136905372401833),(125,17114259613),(126,31132238197548901296578592),(127,136905372803174),(128,36574175444402937182822429),(130,1031429880401788992),(133,77380661380312226971779177),(134,132503030800542),(136,11584834534455803895837),(141,869295343665283174),(142,11437445232199628939305),(144,1085496168627871949),(145,106389051217824414605484053),(147,136897721466945),(148,12953551001),(149,703177749821822150881258446868),(151,586850378894107461911445962924),(152,1917005),(153,96718234970215894344867865),(154,1153057856666140700),(156,14497120413),(158,15369560166),(159,11807330373195262287903),(161,125905692598374),(162,1085497816015667228),(163,10330573032681254363144),(164,77380144857965714686648528),(166,2109620689266770942332214974791685),(167,1080925486911266839),(168,9187559518732140019735),(170,132506789388390),(171,10403119255),(172,103366643761308),(178,84628054247696038992486420),(180,1967611635297845658095384078295062),(181,118477608307068424572575750),(184,3122224120148755144278218659919299570659557380),(187,11806208975237772714001),(188,520009945263154331902782951914856830443526),(190,124828675262674120730927126),(195,16712081609),(196,2292152473388800928571324677619744),(197,8523653185),(199,97020466443138347389263913),(200,106113677910112),(201,1693419985244069913),(202,2454451367926380991922908166463513),(203,88521223381088),(204,9445881489759759958199),(205,465523227511554482182240438307168861601796),(206,106114550341785),(207,88520954880096),(208,106113677860960),(209,106113677795424),(210,131956697145456),(211,16711983257),(212,7084274890716363227233),(213,1148550411701518438),(215,136904567234724),(217,15237474508084322050083),(220,7010609527556194721942),(223,17614096554156082120578501895277133830),(226,89464348029139843910148101),(230,1058471819668168867),(232,140752858087628),(234,15571132633),(235,16711680153),(236,1116993323170463772),(241,9150666052578913353831),(242,129757741424773),(246,140753260519597),(247,10920981453922304860198),(249,487302628425351562695454515688255405555718),(253,10847144907794660253730),(254,129757137559725),(255,7010609527556261994599),(256,1148550407473356902),(257,100616656707686),(258,100616522457190),(259,140203907735654),(260,819750800968704165),(261,783718705347706983),(262,8449365480664447393895),(267,136350314700920),(273,89464680084040121072099336),(274,14094339362854837952574),(277,13909308950722971770902),(278,108862792130662),(279,96721112518166858103521309),(280,1384613),(281,1638599),(282,1327253),(287,277332120402588623617139236898),(289,12349415572),(292,89464680084042320296747013),(293,104466155495577),(294,7464758664006427647793953608433680),(297,299615645646431282466164056109),(298,12282208409),(300,89464347848994209547993096),(303,15369470100),(305,12550865058),(307,1693419987928809545),(308,1080956273908129837),(309,111225861386506744732852297),(311,15705284636),(312,72542928694254735662645351),(313,17181786300),(318,8892393618947433750630),(319,819752450236145829),(321,16711639209),(322,100067035119783),(324,131957435752551),(333,12986944728738331992096),(335,89464347776934416151093256),(343,136354273886236),(344,855784545655701656),(346,111527207217517889363165209),(347,26296534923596183718068249),(349,13221798050),(350,1876133),(351,11806353092076256993309),(353,1396163717401862169),(354,1876125),(356,128654404575399),(357,206718655995932),(358,9187302799809015119975),(359,1144046262788374631),(360,139648782508177),(361,125905692557461),(371,17248616520),(373,130857454583910),(377,75264044855603622621544600),(378,140204444295361),(383,127556637737062),(389,11843836571016315199513),(390,1581209),(401,130857454321766),(403,136904768495769),(407,105564190449728),(411,1071984267951915110),(413,5050790463835797646245237497208840),(414,8855306452925353894000),(415,5608382211641445982232),(416,70729171052472615723876506),(424,1121528261027111024),(429,140752052510904),(430,103369946803119916732571718),(441,1153027620029202532),(452,119686534117683002794442758),(455,115460975891210235106287718),(456,136904567365734),(459,1523770),(460,10957861432924001722409),(461,1153058409174016169),(462,130855172620390),(464,16711688349),(465,17114800281),(469,140754200338633),(471,136903694557286),(476,132506789159014),(477,58492846981491014088465040423315046416),(487,1153058406757900390),(488,129757741654118),(493,11437553330685313736729),(494,136904835670118),(499,1153057860223844472),(500,217903743338447527280149446676),(501,1459208065542299652),(502,1459221259950268420),(504,136904835407974),(507,32039855021072293331976208),(513,179226167279687),(514,179227241021511),(515,255035295314320597772304359449),(516,869297544769233048),(517,136903761780899),(518,136905372475565),(521,106390158035981836828803097),(524,140204444065961),(527,16711688345),(529,57430913249740347497693287),(530,11806767423241975046172),(532,132506520723620),(533,15839494331),(534,128108473950310),(535,132506788896870),(536,136904835899494),(538,127556771954790),(543,277332120402588647808542720046),(544,136355147128952),(545,8855486619451510816871),(546,1917132),(547,1085497268340342886),(548,132507192090726),(549,3542139693309100163076),(550,17181409451),(552,140203773485158),(553,131407277252710),(554,7221280614359363798183568682098724),(555,13489717327),(556,125907571892326),(557,15200513451097743081480),(559,17181548741),(561,1026913081601368137),(562,1067474620473901243),(564,72846488485888830138253452),(565,311994743918519630106273644550),(570,77379480572491236166074527),(571,125907571605606),(572,15705350341),(573,130870389401350765958996004),(576,106115624263846),(577,1148550411701502054),(578,900812292571865191),(580,31435650307131915578294289),(581,36573843362474464247210009),(583,12396644407632368042000),(584,12396716465226405969936),(585,114912724066400),(586,1148547113166618726),(587,1148547663123529830),(588,132505178546272),(589,15301812310),(590,941364485729419361),(591,1080978823225868432),(592,16711647385),(595,299615645498785259635716915229),(596,17181802693),(599,1153058409979617406),(601,4649119985813453864985),(608,8892402610752518905958),(610,31133308234814212823916566),(622,14564270176),(623,16711884896),(624,14563876960),(628,136903761928288),(629,119310501748832),(630,136903761535072),(631,1148550411500175462),(632,1148510821765619737),(635,1148550411499913318),(639,1121515067961442406),(640,1810528),(641,17181745325),(642,14832738400),(643,89464975272481545563455496),(644,14832345184),(646,1121522215793655910),(648,125907840237725),(650,12349415577),(655,1153058406153920614),(656,17181827260),(657,14757827656764711682078),(658,140202699120736),(659,14966571105),(660,17047478430),(661,17181409376),(662,132506520682598),(663,314470925933212748697324224541),(664,140203907334246),(666,125906363555973),(670,141302211256416),(671,122610378874976),(672,141302211223648),(673,132506520420454),(674,12953395353),(675,141301808111712),(676,9445732885817342951520),(677,9482770504547611181153),(678,9445732885817342558304),(679,17181286557),(680,1917149),(681,9445723876418527690848),(686,1153049613080952997),(690,105561170247744),(694,132506856497353),(702,140754200109158),(703,125354795540508),(704,3383611),(705,11342651540),(706,1085496718383169638),(707,855784545454309478),(708,76775645027645354099114086),(709,132506520494182),(710,136901479964774),(712,1080989266169634919),(732,824252201304350822),(733,1031417234541813862),(734,12953354397),(735,140754199847014),(736,842268249416818790),(737,1085496715363328102),(738,15369576550),(739,140203907653734),(740,12953395357),(741,103366442385541),(749,1148547110884655206),(750,125355869282348),(752,855785096552456294),(753,1071982616738316390),(754,8412580083309285474341),(755,828762947690102886),(760,15495773987504701005869),(762,106115154346132),(766,855785096552423587),(768,756671265435885612),(771,864748859594186816),(772,828762947690086502),(774,136905372401766),(776,8560181062994285076582),(779,1117002665797935145),(780,132506520461414),(785,72542928577138602074185756),(791,153826074712310752356334116195437035700228),(795,221502996771234556355550738579835572488011938655256582),(796,100616656683156),(797,7969822202239789465736),(798,1157519670758015020),(799,628948804444712778873999523942),(801,1031432078150107238),(802,1031433178601300070),(803,869298093786603653),(804,104465886945382),(805,100616656568422),(806,1153058408301666406),(807,129757943210201),(809,812122821726034709945124069384),(818,12550774917),(819,130872271239496347171643447),(821,1085496718383431782),(823,63473212937128245080379855264953794566),(824,9187509983536232071320),(826,17181450336),(831,15238055509823473541175),(834,140754200092774),(840,140753663402172),(841,55011880640527521374502937),(848,196819561537615),(850,140753059487949),(852,9408614162705993498668),(857,1080995318114664551),(862,2292152473993411412333976445231129),(867,17249067104),(870,141304358969440),(872,9482743415871583944800),(873,131403183644834),(875,17249017952),(877,17248952416),(879,17248559200),(880,141303956250720),(882,141303955857504),(883,141303418986592),(884,15301812303),(885,22972247214591635689095172),(886,1148550411701239910),(887,14499438098204019703812),(888,14647012050793696116740),(889,1582191373794258791636246970105860),(890,14794766178158820032578),(891,14610172612439680614406),(892,128657693081664),(893,15089787958356128956422),(894,31435871762646292033560646),(895,36574175336292354722398233),(896,3547417),(897,1860034479021023257),(900,3252489),(901,3350793),(902,103366736668787292517097497),(903,1062975417483559014),(904,1211510086036922372),(905,14351918195407746891782),(906,14462598659850004201478),(907,1878015339741216787),(908,14794640053176776130566),(909,3122224120148755144278218918196238449356472324),(910,130307497394240),(911,136352327573568),(912,130307899465807),(913,633902377805976660794781483110),(914,3088713),(915,3219733),(917,3350807),(919,3449113),(920,3247018813574862913561),(921,3514649),(922,84628386370159656615223316),(923,3219739),(924,1144017671794532478),(925,3416349),(926,3481959),(927,3481969),(928,3514697),(929,96718234970215894344900633),(931,3514711),(932,247607956756579826726766428164),(933,3219749),(934,3252519),(935,34155991682700714489225248),(936,13577312602188029632553),(939,3449129),(940,1148550411500191846),(942,3547433),(943,3186987),(944,3219755),(945,36574175403855696391274537),(946,3416365),(947,3547437),(948,136902688120934),(950,15905718372),(952,3449143),(955,3547447),(956,3547451),(957,3416379),(958,101165002514472),(959,1121522214250152038),(960,3219773),(961,141295365177423),(962,141303955308640),(968,130307899392079),(969,14499618272979467206722),(971,3252549),(973,3252551),(976,3449161),(978,1148554809076883646),(981,1058441031329284259),(982,14610298737421724516418),(983,11806208975238712369193),(987,3383639),(995,1582191373794258791633498526580740),(1000,3514721),(1001,109962035494984),(1004,3416421),(1006,3481957),(1007,1157562001888378944),(1009,1616862092798517310),(1010,3449191),(1011,92369849450536),(1014,139648849444990),(1015,125355198283876),(1018,58033125323460311863861312),(1023,89070911914012),(1030,3088753),(1031,100066430844982),(1035,89070643478552),(1037,131952268050544),(1040,125908847001788),(1048,4464621025928092917792),(1056,3772827801924709484113824456089625),(1063,8892375604548520706112),(1088,9372067513853228417064),(1103,386269332112014665571836854288),(1104,240188780772721979184090939424),(1114,1720444883154198590),(1119,13208945173718607781929),(1133,36574175403855696256901152),(1141,14496899225),(1146,140203907653852),(1158,1080973869852729385),(1164,140203907317933),(1169,1153027070340497472),(1179,990910678767403141),(1181,15905718316),(1198,141294761148495),(1199,1153057859753705592),(1201,14094726672420107149359),(1203,17114341533),(1205,140204444156057),(1207,17181745357),(1209,1026930674324283433),(1231,193140409191569816914415919108),(1232,11806425149670093676589),(1233,89464311009550906924777497),(1236,83571004678233),(1238,109959283744857),(1239,106389051204313617468227613),(1240,106389641527145573267013661),(1242,13208377720715449131055),(1243,12618009843414642122777),(1245,13208364209916567019561),(1246,75262421497081441983389720),(1247,136903694819497),(1248,17181802689),(1250,2150158270771006118228631549427716),(1251,12617809941),(1252,864796144299327633),(1253,1153024871182581804),(1254,3547457),(1255,591802740230241972905132351513),(1258,15827770334388765138966),(1259,3383607),(1260,2629943),(1263,3383655),(1264,140754200363177),(1265,140754200363191),(1266,2097309),(1268,140754199961753),(1270,140754200436905),(1271,11806353092076257116185),(1272,17181909145),(1274,4685981958108659130390),(1276,12550701213),(1277,12617810077),(1278,1396151622572630038),(1280,12349374617),(1281,435577381976939552254095751695084300730374),(1283,109961364316249),(1285,38387564223370525569056809),(1286,15705120965),(1287,11806353092076257017881),(1288,136355348521080),(1289,226507516346456),(1291,3449175),(1293,16175177932),(1294,2109588490735310581555671108599816),(1296,314470926117851349313292787760),(1297,129757741351061),(1298,15839232157),(1299,125906699264157),(1300,3449209),(1302,125906363687060),(1303,96718234826097956214775833),(1306,2576106208444534865832579162152985),(1307,3383679),(1309,139653682012286),(1310,129757741818020),(1311,129757741351017),(1313,129757741351045),(1314,1630311),(1315,12953518228),(1317,16712007833),(1318,4685968426419526008880),(1319,97020466443151543206682669),(1320,279804977834438360324469268505),(1322,17181409437),(1325,127558718529700),(1327,2150158270771006118235229424582662),(1328,500914421643819640010762882085025894088710),(1329,17047478433),(1330,1720444882952609847),(1331,136902688047273),(1332,8701393906630612214259998047576086),(1333,140752052519061),(1335,31434100636496944452255752),(1337,11806208967541191344157),(1338,31132238197548901095252000),(1339,11806353092075317469213),(1341,140754200232119),(1342,115463853326537670055673911),(1343,101715094208552),(1344,101715093749800),(1346,120960776175769),(1347,17181671617),(1349,129757741654185),(1350,141295700672576),(1353,129757943210185),(1354,833258850064728128),(1355,855784545655677080),(1356,1080952981279645808),(1357,3088737),(1358,136905372541097),(1359,1026913634846801964),(1360,125907034898605),(1362,125907571646628),(1366,15839223965),(1368,16174817453),(1369,36574175403855696391118880),(1370,130872271239460613043740727),(1371,990898031632294028),(1373,8449455563654191816728),(1375,103366442426531),(1376,1121523864054538393),(1378,828762948092846230),(1379,15906717925),(1380,1941733),(1381,140203706032311),(1383,136903694753976),(1386,136904768561336),(1387,4685981958109330333737),(1388,1148524020201087126),(1389,36573843362462369485029408),(1391,1144046812409725054),(1394,12349448356),(1396,17180762205),(1397,139654151905406),(1398,1085495068914688169),(1399,12349448355),(1400,14765490285),(1401,15571132589),(1402,103365704179860),(1403,11611168916),(1404,136355617022072),(1405,103366643630143),(1409,136902688121001),(1414,103367843486943064869093398),(1415,17181671581),(1416,1031445275444060308),(1419,7416311779893550694536),(1421,17181401245),(1422,1720444883154165822),(1424,127558718398627),(1425,9371810715761507786807),(1426,1067458672320086080),(1427,125906430795924),(1428,140204444451004),(1429,15906472109),(1430,10604470301),(1431,125906699231380),(1432,125354527105048),(1433,14765490349),(1437,756671264362012712),(1438,1396185707433091094),(1439,1026930674324349033),(1441,9372026984762567000251),(1442,864795044853841948),(1444,1085496718383685828),(1447,11806488200064943972400),(1448,84628054184646193965113349),(1451,140753663467740),(1452,127558718136453),(1456,1031432077814497308),(1457,17114693825),(1458,1080989268317249641),(1460,89464311135655545251635236),(1461,20805238791),(1462,1143983578275848215),(1463,1396172513494884393),(1464,1693419987324706841),(1465,99136086609449551411879961),(1466,1693419986854944809),(1469,1148521271623344298),(1470,36573843362444225194147860),(1471,1396148323769245737),(1472,89464347790447414392070149),(1473,140203907580092),(1474,71636972302900499246719124),(1478,84628054328766330044620820),(1480,828762948092846232),(1481,11806425149670160670752),(1483,140204444598462),(1484,124831036756651288075624489),(1485,2292130184724847454198364400459796),(1488,11806208975238712238105),(1491,129207985799332),(1495,125906699264148),(1496,125907034931369),(1497,257511175429753319072771342344),(1499,136904768495800),(1500,299612925157436709689146867741),(1504,12617973917),(1505,12617973913),(1506,140754199847065),(1508,108203546837467422882717769),(1509,299615645498825792032363225113),(1511,299615645498785259636723654688),(1513,9371648620259916914713),(1514,1582191373794443236556237485244420),(1517,215421214094099937019488895001),(1518,139654620758117),(1519,139654621593726),(1520,792358398794945189599190114336),(1521,299612924825291730821159657504),(1524,93701122533612496628408345),(1525,132506722279625),(1526,1143983582705623129),(1528,1143983582705557529),(1529,11437373174605591011353),(1530,1121523865061171369),(1531,217897094172621145327458762760),(1532,136901949841558),(1533,31133566390147654909009961),(1535,869298093518258324),(1540,84628054391824420939399176),(1542,26296534919090384597655577),(1544,16175112393),(1545,111225344855152483302449200),(1546,118759538106521),(1547,3088727),(1549,102815948415124),(1555,102263104741439),(1558,1582186419313723367543556622385158),(1560,1764762774112797123438590556241924),(1563,1058450378654703789),(1566,855787295844180131),(1568,1080989263015518249),(1570,1396163716931960857),(1572,13208440776058035019814),(1573,7379517368187006689334),(1578,111225344864155832655814697),(1581,12215083159),(1585,16711688340),(1587,89464237222574612355031048),(1588,8855234388183685071007),(1593,837764099160416317),(1594,111225344823623436009480237),(1595,89464347821972611783745544),(1596,3023145),(1597,10957874945921974403120),(1598,111225344855152482161369129),(1599,3800421132487614578713),(1601,1860043275114045481),(1602,864726316518416407),(1604,140754601893951),(1605,13577871053491303743536),(1611,103366442459299),(1612,12138426001253162319880),(1613,141303955308608),(1615,742796666782169733297973993489),(1616,89464679944432381115793433),(1617,2576128492272046993798200480104454),(1619,34155991723240808589426696),(1620,3763460089245669244944),(1621,1720444884228038718),(1628,136901815623844),(1637,128656552149046),(1640,101167352037528),(1644,14093884482798926438459),(1645,8782738975627823879990097253441544),(1648,1031445275443667077),(1649,128656552230976),(1650,1153058409375342775),(1651,11806488200064876650521),(1652,129207985995964),(1653,38387564232380474274070576),(1658,1720444884228038750),(1660,136901479096343),(1662,14093884491596093202491),(1664,125908846870701),(1666,128656552034344),(1668,129661463554701342867070988),(1670,141295700803648),(1671,11806208974139200757801),(1672,11806208974139200626713),(1676,864752707817766976),(1677,12683935772),(1678,1657386792259280944),(1679,141295700803680),(1680,141300197212256),(1681,106115490046100),(1682,12684099612),(1683,1261056276323049479),(1684,11806488200064876781609),(1687,11806353092076257107997),(1689,1116996069734285336),(1690,84628054292737532555853841),(1691,106115490046116),(1692,118479416146543790589607942),(1693,864785694038827049),(1695,1067438881110786076),(1696,15906676848),(1700,84628054184644544429195281),(1701,16175112385),(1702,140200686051494),(1703,1396148323769114649),(1705,6004321182859828938082193601011720),(1707,119686534126683053747281926),(1709,89464347821974261319671843),(1710,540417582215828345356596821566431277760518),(1711,77380144857966264442298513),(1712,6715371517390891737128),(1713,34156213156240481751449648),(1716,1697892797807820848),(1717,564532698138107373520033136656),(1719,125905625456684),(1720,125905155424300),(1721,15369281580),(1722,130307497345082),(1723,11806208974137992618001),(1725,1720444884026351671),(1728,71946574860353840919886549875855400968),(1730,1153061708514549982),(1732,106390158035981836896182303),(1733,4685981958108927680553),(1734,4685909891718998056985),(1735,4685909891718796730393),(1736,136901479923860),(1741,106115221397652),(1742,6004209792437798451090517064491016),(1744,1720444884026662999),(1746,2892057),(1747,38387564232380474274332752),(1748,869298644414054428),(1752,2576145825246207174060566898851862),(1754,31133566376633007266439209),(1755,272378244514546306219145355289),(1758,140754200232129),(1761,1153058408301600951),(1764,136901748433065),(1767,18777536198219978401174215792364224537),(1768,11806488217657465602079),(1769,299612925157432206089519497245),(1772,1860056471602651198),(1775,1031430430157774996),(1778,1661864000654540832),(1779,299612925157369155694736310301),(1780,89464679944441726964629529),(1781,12349243429),(1782,140204444418232),(1784,1121517817747136660),(1785,84628386433217747979804692),(1786,111225344864159682825420845),(1787,100616656674968),(1789,2048741269480400219812491260272662),(1790,111225344864155832655675433),(1791,15369511081),(1792,140754200109225),(1793,140754602025055),(1799,1860038329056813126),(1802,140754200436937),(1804,14130750952647586144329),(1805,120960037912749),(1807,106393626158987228589252681),(1808,140753663123629),(1810,12349448361),(1811,1117025214645706872),(1812,131952268189808),(1813,106389641527148872540430368),(1823,16711753897),(1824,2292179711696774774715384676401169),(1826,1153058409173942441),(1827,15705284765),(1830,1121522215793655977),(1833,1144003376062832766),(1835,38387564223371075928965168),(1837,38386973864503724363726880),(1841,140204444418241),(1842,140754200338601),(1846,12618036868861905264713),(1848,140753663516860),(1849,16175112361),(1850,132504910004381),(1851,1157562000948854848),(1852,136350784594040),(1853,140203907711196),(1854,7969822189595405746312),(1856,106390158035981287140491293),(1857,106389051190798418794749973),(1859,106390158035981287140098077),(1861,3800421132487614603289),(1862,51987610601501251000934425),(1864,125906699354275),(1865,12550865053),(1866,105015105847459),(1867,84628386370172851560062996),(1868,11806425149670295044137),(1871,128656551936028),(1872,299612925157436709688140177437),(1883,1157562001888510016),(1885,140204444549304),(1886,1026930674324283495),(1888,14093884491596093153335),(1889,15369732269),(1890,141303955193920),(1892,140754200232089),(1893,1157562004975632428),(1895,1157562009539035248),(1897,131952738082928),(1899,12752216218),(1901,125905424031892),(1902,139649319477374),(1903,15369576617),(1904,89070912053276),(1905,92919806754840),(1906,1720444883556638767),(1908,1044961022195466404),(1912,89070643617816),(1916,4685909891719199416349),(1917,17181802669),(1920,14093997089282956181528),(1921,115460828326234054130933825),(1922,106389051208817216156344337),(1924,4685981958111478079561),(1926,136905372795064),(1927,864780199165861952),(1928,140753260814524),(1929,50779570405772536815624232),(1932,74958086829595815662329929),(1934,136354811125880),(1935,1116981778298609784),(1938,139653681873022),(1942,1121517266111807552),(1947,89464680079549715785760804),(1948,140753663467713),(1950,136355146989688),(1951,495233748711197223085636001940),(1952,128656552067116),(1953,136905372541112),(1954,9371977417125562359934),(1955,9371972910221762240575),(1957,1067482317055295675),(1959,1085496718383685796),(1960,869296445122871350),(1961,12953518237),(1963,125906699182228),(1965,100066900877366),(1966,13134824933800324931652),(1968,12550750364),(1969,128657692999734),(1970,1396185707433091110),(1972,16175177772),(1973,17181548732),(1974,140204444328124),(1977,4685968426419391750192),(1978,1080989268317118505),(1979,11611168925),(1981,12953395363),(1982,2292179711696774707165239630397465),(1987,9150666049826107293801),(1988,136901815509155),(1989,136904768544952),(1993,56081804607560),(1995,49186790657690541945617043362045624329),(1996,1974509),(1997,2760969),(1998,1540300898059354179),(2002,1396146123604959251),(2005,60453338465722316868493460),(2006,136901815623828),(2008,13208364209366676987945),(2009,977366891315003420),(2010,11806208974138261184544),(2011,16175169729),(2013,1720480069539602519),(2015,105564459016256),(2017,38387564200831634429665321),(2018,12953510045),(2020,140753327628475),(2022,96717644530287597777657881),(2024,12550865044),(2026,12617965721),(2027,11806353092076055748637),(2028,103915123589160),(2029,103366375186580),(2030,100616321048724),(2032,12618036870511575359561),(2034,828762947824410776),(2036,139653278580857),(2037,58491224708153871964872293743751528480),(2038,257522055946651336867326459912),(2039,11806208965891655467037),(2041,132506990715081),(2042,12550865060),(2043,1117018614018506872),(2044,125355600846888),(2045,66498889977560341146443816),(2046,132506520879292),(2048,828755250706030616),(2049,125357211459648),(2052,1860047126223708198),(2053,837769594772398143),(2055,15369281576),(2059,1085497816015765544),(2060,12101532535098593320967),(2061,1507485),(2062,89464237222583958203867144),(2063,12282339497),(2064,11806208975237772812317),(2067,103366375317652),(2068,75264487554935696261357680),(2071,125356540370998),(2073,11437553339481406758953),(2077,89464975092337560468619289),(2078,15237582624166152822822),(2082,12550864933),(2083,11342749740),(2084,743183009427292188),(2085,136350515789864),(2088,1612349146718330947),(2089,131956764614768),(2090,125906632245288),(2093,1153057860223467640),(2097,1067481769916596268),(2098,140753663533244),(2099,1785067466335514866202424364965908),(2101,594282856124428834032363864220),(2103,594282856124428834032363733037),(2104,900812292034994279),(2107,9150341748867803717656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471845 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dac34e87210889 0x1af43c847218f06 0x143c43f8445113e 0x11c423784a10a02) (w 0x10dc038806f00da 0x1af627c843b0872 0x22f20d5c0ff0355 0x1b0c2df869d0d7a)) (q (w 0x115c4a38f6d1652 0x25b235ec00312e2 0x106a35ec6bd0e42 0x16dc021829d1932) (w 0x106e26d846f08da 0x24841b788d90efa 0xb6c16a81bd06ca 0xb6e35e8457128e))) (q (q (w 0x131c2c78043194d 0x3aec4b488bd04d2 0x25b40d584f11bda 0xc4b882d505b6) (w 0xd94490836f11b2 0xb6e22b89470d7a 0x25a445e85b50e9d 0x25c44b681ab09e2)) (q (w 0x227c0b983430006 0x1bc21b843906e2 0x248421d806d00e2 0x115c4a386bd06ca) (w 0x70c2a18d6a8e43 0xd0c46d841b12d2 0x24840b9836f11b2 0x1af41b8889f06ca)))) (q (q (q (w 0x1c403784370872 0x136c16d843b00da 0xb6e22b89470e42 0x25c43628f990135) (w 0x22f435e83650006 0x16c45e7409b85b6 0x1c8426d809b12d2 0xdbc46c834302e6)) (q (w 0xdc444f83651242 0x10e422b89470d7a 0x1b4038806f086e 0x133c1fb409b8876) (w 0x34743fe8a290cfa 0x1c4037806d0b62 0xa9421d8439086e 0xb6c1d1896c85b7))) (q (q (w 0xdbc46c800312e2 0x251c35e83651242 0x26e04d887f08ae 0x6ac4b685c70dd1) (w 0xc4b8809b12d2 0x11c4736400388ae 0x26e0018959099e 0xd945b1860f04e5)) (q (w 0x1cf435042db9242 0xc2cf809b0f7a 0x43424c86768137 0x164c45e89690eda) (w 0xc2c785a10b32 0x25a41348d62821b 0x283446c860b11d6 0x1a6c25b836f1242))))) (q (q (q (q (w 0x140429580c50076 0x11b426384d310fe 0x1b1c001847308de 0x11c42378e0e8747) (w 0x4341d186fc87ef 0x11c4237809b128e 0x1494363800312b2 0x36426280468137)) (q (w 0x23cc490810d90fe 0x137c53d8e631d92 0x11bc363809b12da 0x26e001895908e2) (w 0x1a7c29f84750a51 0x24841b2831b0747 0x25c44b6805f0dae 0x7d4398441b8136))) (q (q (w 0x22f447984d308af 0xc6418b830310fe 0xc4ac83650746 0x1ba21d1c41b0136) (w 0x339c43f44759622 0x251c26e8475018a 0x1ac44148e19139a 0x227c485850106fa)) (q (w 0x11c4239837106b2 0x10dc038806f00da 0x1316001843b0872 0x25641d189210a56) (w 0x26e20d809b12e2 0x11d21d1c3f71425 0x134c4a3887f018a 0x166423ac3a3099e)))) (q (q (q (w 0x26c29e895d0a82 0x26e4ac80030836 0x166423a84c70745 0x106e280800312ba) (w 0x13744a3859f0745 0x1ada23ac003098e 0x14f628085490cc6 0x16641528de50cad)) (q (w 0x1a6c2fd853d12d2 0xdbc26288d912e2 0x15340b1852b0686 0x11b4280841b08ea) (w 0x23ca20dc00308e6 0x137c53d8ec9021a 0x25b402f86d712e2 0xc238846f0836))) (q (q (w 0x106e276868a821b 0x248423ac6df0ce9 0x26e4ac809b021a 0x26c4ac84cb0745) (w 0x25a45768d6a821b 0x16642c988bd128e 0x4342c785a10b3e 0x10dc038806f00da)) (q (w 0x1be001843b0872 0x12bc6a580131241 0x25b436a809b12b2 0x2a7445e407180de) (w 0x25842ca8597128e 0x1bc4b6800300e2 0x251c71f88bc80e3 0x1c44b4859b0b3a)))))) (q (q (q (q (q (w 0x1c6037896d0006 0x1d1c238846f0979 0xc03886a10fd2 0xc8443f410d92b2) (w 0x43426384cd0d1e 0x25b436a809b12b2 0x132408643a380de 0x25641d185d9128e)) (q (w 0x436037896d0136 0x3c244908ac1128d 0xc8475d89710026 0x25b404d89590006) (w 0xe8e086896900de 0x14cc36c84f9150d 0x3aec4b880131242 0x1bc4b6847108da))) (q (q (w 0x21fc26683f70f96 0x4e4ac809b0746 0xc7c47984571179 0x21fc26680130612) (w 0x26c00189590746 0xb6a009c06f12da 0xfdc36187f918aa 0x251c78484c912e2)) (q (w 0x11cc2ea85d3117a 0x25b404d89590006 0x4c086896900de 0x25c433788f285b7) (w 0x11cc36c82f51b86 0x10ec21b806d109a 0x138c3f28823126a 0x1c4350806f12da)))) (q (q (q (w 0x2482036c9590006 0x22f4221806d0ea2 0x1fe4009810d12d2 0x1c416d86a113be) (w 0xd940cc406d8006 0x31d46db892111e6 0x10644b588d910fe 0x251c78489710d86)) (q (w 0x11c423985df063e 0x4344b4806f12da 0x1a844ef87f90026 0x26c03882db12c2) (w 0xe03689590006 0x4e2a680a70a91 0x19c2036c0c50b05 0x774387406f948a))) (q (q (w 0x1f435986be80e3 0xf5c1ec82c70572 0xc5c1b286c916c6 0x18cc14a865c80fb) (w 0x29e0ee8a9e8137 0x31a2086c8130cf9 0xd9469b41998102 0xae636c839a852b)) (q (w 0x22ea163c2a10dfd 0x80c2f142db8b62 0xe8e0da820a85eb 0x1c6a1fbc00317a9) (w 0xc37b44198006 0x10e600187ac886f 0x1c4a21dc0030f8d 0xc03944578006))))) (q (q (q (q (w 0x11b6001871480e7 0x1bea237c0030e31 0xc3c944718006 0x131600186f488e7) (w 0x34e2264c00314bd 0xc1c444ed8006 0x7ce00181f28713 0x1bca29ec0031861)) (q (w 0xc616453f8006 0x15360018a028a83 0x355a048c0030121 0xc0b545958006) (w 0x166e00189c482d7 0x6fa2e3c003133d 0xc0b841bf8006 0xce001803282e3))) (q (q (w 0xbaa001c0030c6d 0x1bc421b45d98c52 0x25bc28081d08bc7 0x18de2828cca8c67) (w 0x91e123861304d9 0x10e2331c0c515e9 0x19be1f584398f2e 0x2f2a33bc36517fd)) (q (w 0x19ec09346a18b32 0x522093c32b116e 0x3d7417141498892 0x139c34b84b707ca) (w 0x1fec3ec84a1018a 0x169c301878518ea 0x1b544c889571336 0x1af626f8dbc8d63)))) (q (q (q (w 0x2892374c4e31b79 0x1bce1b88e7515be 0x1bd62808aeb0d35 0x1bde14e834b15b5) (w 0x24c44cd8d0d1e71 0x68c0c880848df7 0xc6408440858dce 0x6dc15d4191818a)) (q (w 0x161b380048347 0x2c6a1b3c6c70a55 0x8cc17546fd8d8a 0x6561a281948dff) (w 0x1c4e08981150b35 0x38aa0adc15b0a4d 0x1c560bd83c71912 0x1a3a38cc3771b69))) (q (q (w 0x1a6a347c5df09d2 0xd6434e471b8a0a 0x4744ec87ae8e43 0x112c32f473186ee) (w 0x112e39f87dd0ab2 0x1a6a3a7c5010d35 0x1df628087519f32 0x19da3c1c8810d11)) (q (w 0x1a2c54384b11dba 0x27f448d4791863e 0x200c63a88e91b92 0x1e4449889d50eea) (w 0x137c4c8899b01b2 0x39944f6897f098e 0xc7c2df868b0f06 0x240c036888f041e))))))) (q (q (q (q (q (q (w 0x1e1c4eb8be88f07 0x1e4e76e8ff48f23 0x73651d81cd1fd1 0x223cbc24f02b1) (w 0x267406684b5039a 0x266c2d284a6839b 0x604307860b1322 0x140434e88af09b2)) (q (w 0x23a458d83591476 0x2674036888f1836 0x183c51f45a58f06 0x28a44c8867d03ba) (w 0x1364697878b0cf2 0x279451d8501115e 0x246c1bb806d111e 0x1e0c4ce81cd0b4a))) (q (q (w 0x2e822d2c9311206 0x1e0e45783770f22 0x27e23c8c88f13ca 0x8c48d47a39dba) (w 0x1b449885a50f22 0x7747a745a59206 0xc5c1b287388f23 0x246a2d2c5a50f53)) (q (w 0x1ce43c983710f06 0x223c3d489311206 0xd645f0473980da 0x275c5f947838686) (w 0xd643c1891b0f0e 0x2cc59789908f07 0x1e2c39780f10cf2 0x25fc3c180d909a6)))) (q (q (q (w 0x24c439c831f133a 0x1b444789030f52 0x3ff40e682e48f27 0x3fa439c831f03ba) (w 0x26744bf87830a96 0x240c2d28739063e 0x24c4036888f0302 0x289c4c841cd8f52)) (q (w 0x2e8447488af0cf2 0x2f723d6c3771342 0x29ca3dcc739063e 0x27e447488af054a) (w 0x1ee44c881dd1a02 0x240c3c987ad1236 0x1b444787a91262 0x140439c831f133a))) (q (q (w 0x1e4e2d281cd1a3e 0x246c5f989d90f59 0x1e4c0b988af0f46 0x223c3d489311206) (w 0x1ce418f899d00da 0x16940e68d1f12fe 0xdc45e98782839b 0x1ea4498897f039a)) (q (w 0x736481806d111e 0x169607880b30485 0x18e40668b910fd9 0x3b740e6830500da) (w 0x3346fb8008839b 0x1e0e26f8a7a8e73 0x3c922ddc5bb08ed 0x1e4e1af851119d2))))) (q (q (q (q (w 0x3672111c03d0445 0x3643d1c9030612 0x1d5c74b80b312fe 0x2fdc3c580cf0e5e) (w 0xa74021834b14ee 0x60426b81cd119a 0x3643ab87a28f53 0xf2c5fb878b019e)) (q (w 0x26423d1c1cd119a 0x1e4c06c81bd1bf6 0x3eb448d890313f2 0x25fc3d18343068a) (w 0x6043d488af0196 0x233414e804309ae 0x12d45d74793839a 0xdbc3518a3b011a))) (q (q (w 0x18c3f6408d8c42 0x12a031c36d1eee 0x5ec44788af0642 0x784171404b8302) (w 0xdb672987ed0642 0xc841b681cf1401 0x22bc284806286db 0x12c1b6888f02e6)) (q (w 0x674087404b82c6 0x1ca439380b880c7 0xba056c0ad01c2 0x36406a84370f36) (w 0x36371800c805f 0x14042a98a630a91 0x14a400940b989be 0x1a6c22e849f00ee)))) (q (q (q (w 0x1e1426f85010172 0xc843584013881e 0x1a5c4748793111e 0x326c207855506de) (w 0x1d746f4888e80ef 0x31d40e188050942 0x3a0c25d80ac81ab 0x2dcc29c81471b02)) (q (w 0xf2c74b80f5038a 0x1d743d087d1141e 0x1ff440189cd0e02 0xaac24385a7100a) (w 0x240a056c4d70086 0x360405981bd1b22 0x1d745078e971bd2 0x10c15589cd0e02))) (q (q (w 0x12ec4bf40e189ae 0x107429c85571bf6 0x3843d387d516e6 0x10c26b80ad0cbe) (w 0x121c2d384a1111e 0x354474804b0556 0x1b544cd8c9b00ee 0x1de0e688cc8097)) (q (w 0x1da056cda51c55 0x19a434d404b8096 0x1b5c05c80130d0e 0x1e12009c4df0a02) (w 0x3d4c44a404b8096 0x1ffc0f085ca80ef 0x35626285228173 0xaca05ccc970171)))))) (q (q (q (q (q (w 0x14ca070c21f04b2 0x76c00440938126 0x15c42c782fe828f 0x209c3a384bd07fe) (w 0xbb40f5867d0a32 0x132c58e88290eee 0x241212ccdd91012 0x8d21b6c35906ca)) (q (w 0x21e222ecfd1157e 0xdb422e83171502 0x231418c905488bb 0xe5c22e8871116e) (w 0x8c4172445d8cf2 0x1b748328fc8893f 0x405a25dc3531116 0xe0c22e44c59ed6))) (q (q (w 0x12ea22ec259071a 0x19e41cb8d19061a 0x20243db903d1fc2 0x11740fa85a10cfa) (w 0xe341c185190996 0x15bc6d0445d84b2 0x202441182f10cfa 0x1f043db8a170eee)) (q (w 0x36428c84cb097e 0x31dc377445d88ba 0x70610a82b30382 0x28dc0bc85411c55) (w 0x9c7ce88130fa2 0x37428c88090f6e 0x37628c88090f6e 0x1a8a049c0930a6d)))) (q (q (q (w 0xc5c43841798eda 0x22aa10aca8110f2 0x2ab444584f9146a 0x1b7402b830d0d46) (w 0xace28c835306e6 0x112419b86190509 0xdb411986f90672 0x2c940aa8ff30856)) (q (w 0xba4159892d1252 0x1a747a586f88567 0xcde2a5836d0d3e 0xdce1a98f4b158d) (w 0x14e42e48175114d 0x36842d98655118a 0x1f2c40488230cfa 0x36425f87b7142e))) (q (q (w 0x14641868373110e 0x19e41598651066e 0xdd41c184cb08ba 0xe341cb867b0d4e) (w 0x305c33e437384b2 0x14dc0ba82ca8977 0x12fc3db87cb1012 0x24a291c4cb01b2)) (q (w 0x19f406e88130fa2 0xc341c9839520ee 0x2ab421584f90a46 0x1a9c328833706e6) (w 0xe0c22e82b30cf6 0xe5c265867906ea 0x24e28c8259071a 0x3bc40498ddf110d))))) (q (q (q (q (w 0x13e42918551049e 0xc341b98aad0856 0xcdc1a985190672 0x117433c82b30ca2) (w 0x1a9c1ba83830996 0x9641c683970cf6 0x3766d489048127 0x37606e834f1689)) (q (w 0x3a7a127c3ff0979 0x1b7c34f42598c3e 0x2e444942b38a02 0x412406086768173) (w 0xcde4488f7b0ffe 0x57479f84eb0211 0x3147e882dd077a 0xf7c1408337041e))) (q (q (w 0xc640d086df07b2 0x24c35382e906ca 0xe0c21282e482bb 0x2bd40f08008866f) (w 0x138428084b686e7 0x6dc0ac445d8042 0x225c22e800902b3 0xcdc1b988931a52)) (q (w 0xe0c04980c5084a 0x22641658815139a 0x4fc2a6433782ba 0x3fd41a18d1b112e) (w 0xe0c41781cb157e 0xb741a18090827f 0x29946bd80c104f2 0x3fd444b80091eca)))) (q (q (q (w 0x41241c180e9105e 0xcdc448831d027e 0x275c2c08a37139a 0x22641658809102a) (w 0x24604980e902ba 0xb2c40483830e05 0x226209fc09110de 0x24c1ac813f0566)) (q (w 0x20244eb8b3d112e 0x24443780d90596 0x4fe00d85bc8123 0x57626e84990aa5) (w 0xcde280893b0d35 0x1d21b9c3f50011 0x77c521419f833e 0x109670d8b2a83bf))) (q (q (w 0xb8a22ec5010d45 0x22ba188c0c50622 0x412c18844eb8c46 0x684270810e8623) (w 0x2fe29480be8a47 0x43a294c4e51829 0x4220cfce7d033e 0xbf40a98fab09ca)) (q (w 0x38e18380e3018a 0x23a40f081cf0011 0x9540d441098d62 0x27a41df82d10f0a) (w 0x109c6f884b682a7 0x36440848153021e 0x292c06289e909ce 0x42607181a7060e)))))))) (q (q (q (q (q (q (q (w 0x31417181d31fd1 0x17144ab4153860e 0x16b42db85a11322 0x140415d84b68353) (w 0xa746e982d189c2 0x9541b788af11d2 0xd0c4bf81530352 0x26740628bc305c6)) (q (w 0x42618388cd0212 0x163c2d086ed1881 0x956119839c82a7 0x109e33c836f11c1) (w 0x139e21385351ae1 0x273403d8bb9112d 0x1a7a29ac67d102a 0xc4446545418d8e))) (q (q (w 0x15361018cd08623 0x37da2a9c2170c71 0x232c2a988cb0622 0x57c56c4311a096) (w 0x412c10b8bfe8aa7 0x155e4658317157e 0x23a2274c4e90c99 0x3b2a2b7c05f09e2)) (q (w 0x239a2b8c8e70c7a 0x16f6439857113e2 0x149a2e4c3a50f49 0x34ec606461982c2) (w 0x234446788dd1276 0x1d3c1ac83091a36 0x1a2c2b788b10a56 0x16f447486cd09be)))) (q (q (q (w 0x188e47388d300be 0x188a31cce8d119d 0x418a31ec8e70636 0x18f434546558c1e) (w 0x137c31188e70dca 0x157414a462391ce 0x12c4170463d86ca 0xc6c2b88dbd0d3e)) (q (w 0x233a334c36511ce 0x275c3268a7b023a 0x373c3c384c711ae 0x144c1ba81331142) (w 0x1adc5cb88d118e6 0x17cc69d85a920d6 0x3d0449d88e10c16 0x1a7427c85fb0caa))) (q (q (w 0x188c0c08b291eda 0x15bc45888e711d2 0x234c02f85bd13ca 0x233a326c5710cd2) (w 0x1aa453d8d3b01fa 0x239c20784e30afa 0x23a431181810ae2 0x234c2b788b100be)) (q (w 0xd6446885bd0cd2 0x18e446b40fd8c9a 0x234c2b788b101fa 0x334231cc5bd0cd2) (w 0xcec17183b30746 0x23742058401046a 0x60431c830914f6 0x17c07488e711d2))))) (q (q (q (q (w 0x15bc45880430ae2 0x235c26b866911a6 0xe8e2de862301fa 0x6ac4728d3b0099) (w 0xd0c07e88d70746 0x239c47486230c9a 0x15bc458857100be 0x13633488d30b7a)) (q (w 0x3f607f86850905 0x13fa0d5c1f51b61 0xb5456a43a389c6 0x6be2e981af04be) (w 0x68e25b81a30671 0x120e47086790099 0x15be06584ff84be 0x2f0a2b8cd6f0905))) (q (q (w 0x31418382e309ce 0x134c46e44e7809a 0xc1439c82428b7b 0x18e66b785dc8c47) (w 0x109a326c5bd0099 0xd0c46d88e50852 0xb7c326804d02e6 0x21cc80d88930ae2)) (q (w 0x271a214c6231162 0x15c66bb8d350686 0x137436d84990a91 0x19a628985190a02) (w 0x27ea354c17316a1 0x2df2358c8931a36 0x234429e8359138e 0x15c47728ce70d52)))) (q (q (q (w 0x205451b89cd0e02 0x5cc46a867d1012 0x1342d0887311a6 0xeb421145719162) (w 0x108c6398ada8847 0x3524067853d052e 0x47c17280b301e2 0x178a211c5a102e6)) (q (w 0x27345be8d11016a 0xa5c15488150a7a 0x1b1419b8bb90cfa 0xd6446d88d111ca) (w 0x13446a88370686 0x1ccc086429782e6 0x235414b8423021b 0x22c402685a110e6))) (q (q (w 0x188c358857111d2 0x1aa214bc8d309ce 0x21cc2d08297021a 0x139c31188b1009a) (w 0x177214bc6b111a6 0x13446e829708ee 0x21cc02685bd035a 0x15a4213429789ce)) (q (w 0xfd417284b70d32 0xcde0268009046a 0x108e1ac823505c9 0x2394251893b1cf5) (w 0x31cc77c88db11d2 0x137446e842311a2 0x5cc14b864d066e 0x13443986b1023e)))))) (q (q (q (q (q (w 0x234c27386231162 0x13741b984b6852f 0xb6427f43378a02 0x139c214829705aa) (w 0x15c4474429791a6 0x139c06d81ad0d8a 0xfec34d8a2d0012 0x15a42b18a3d095a)) (q (w 0xb1415e86551126 0x235c46e84cf0cf6 0x8d21b9c04d052e 0x8c417180c51722) (w 0xdcc2414427860a 0x1a8c1a188da86e7 0x150c51e817311ca 0xb1415e86551126))) (q (q (w 0x21cc1b985dd009a 0x133c21388b109ce 0x235c469804d11ba 0x2041a04297852e) (w 0x31521a0c0e502ae 0x195435143738ae6 0xa5c31c82948853 0x2941eb4297809a)) (q (w 0x139e1b28d22814b 0x26ea053c0a70e1d 0x133c46e44ff8b42 0x144c7364571809a) (w 0x16f630c86b88ae7 0x176432b45e38d6e 0x125a2adc5fb0ab6 0x12542ad842d050a)))) (q (q (q (w 0xf9420b84010bb6 0x125604988dc882f 0x235a24bc6c712dd 0x17dc1ce455b8ae2) (w 0x150628485408bb3 0x188e1a1856f18e5 0xa5c467832d00f6 0x21cc27088ea8c73)) (q (w 0x233c1bb8d1b1742 0x18e415588b1052e 0x19e432a88e08c73 0x13431c86a30c9b) (w 0x1b6c5ab84828c73 0x18e6280863911ca 0x235a2b7c3710add 0x15bc44946579dbe))) (q (q (w 0xa5c46786391fae 0x238473988e48adf 0x19f42b886568c73 0x19e447086390b32) (w 0x2dbc458878b1452 0x1342b7878713ae 0x15c614b88cf06ee 0x13de02684f70bb9)) (q (w 0xcc42f781b1047d 0x23a211fcd7b12c6 0x1604472823f09ee 0x275c17681eb146e) (w 0x233c2b783770f0e 0x156a11fc571052e 0x22c46b7876308ee 0x23842b88377014e))))) (q (q (q (q (w 0x233c026823f0cf2 0x19e44708655052e 0x29e1968623009a 0x1c8411fc64d0099) (w 0xb9227bc0a711a2 0x23441ac80c51ade 0x35bc5d3455b814e 0x3d0441888d707e6)) (q (w 0x13e4280850b0302 0x10a42ad8873009a 0x29c468848306b2 0x10a624a88e8814f) (w 0x29c47286db0d8a 0xa5c467804d09ee 0x120e7cb8506814f 0x1afa24ac9df1369))) (q (q (w 0xe9e04083a70a4e 0xc64062804f00c5 0x29c23a88d2809f 0x13de5a8841880c7) (w 0x18c11f8b630851 0x234c14b88cf009a 0x8c416f404d814e 0x29e29f82f080c7)) (q (w 0x1adc35c83a90a4d 0x12dc2a3813a847f 0x32c671846108ce 0xa5e52a8a250a1e) (w 0x400a214c23113f5 0x1b5c497829719d2 0xa5e28782b314aa 0x2894230855f07f9)))) (q (q (q (w 0x8620789fb0042 0x295449486830e3d 0x8425b8bc1058a 0x338a010c50f0196) (w 0x141e287851119d2 0x208229fc3111201 0x6944cc455b8a1e 0x143c36e869e8abf)) (q (w 0xa84460456f8abe 0x204439f84870cbe 0x23140de82c68ae3 0x24c2b8860305ca) (w 0x2cc4231867d205e 0x180c63d8ca08ae3 0x263c15081c30bbb 0x32c2b88557111a))) (q (q (w 0x2f7c23184871f8a 0x118e4b3856f0852 0x15be26b84d51119 0x118c288c5110ab5) (w 0x8414b804d0ade 0xdc401083a1061a 0x138c1d0891e8043 0x2adc1e98b0e852f)) (q (w 0xe5a09fc50f027e 0xf344118a650672 0xdac25f8b0f142e 0x4fc4fd81e9036e) (w 0xc6444684cd01b2 0x24044be85191782 0x144421482b3133a 0x24bc1b589671f8a))))))) (q (q (q (q (q (q (w 0x13340d5413f8a1e 0x1b5c34081b50646 0x24c406c80090be6 0x27ec5068b0f144a) (w 0x21e4476892507ea 0xc2425b8b29116e 0x32c1b8831f0642 0x247c00c80c91252)) (q (w 0x4fc14b901b0742 0x23ea010c50f0042 0x264409fc9770126 0xa5e6ec89768357) (w 0xdae28890030041 0x220a1d0cfc5205d 0xfd644783cd8126 0xe847f480930935))) (q (q (w 0x84288836b12ce 0x400c159850686d7 0xdc4010836b0566 0x23b404989248043) (w 0x814260825486d7 0x20a455a800884ab 0x8aa1d0c38d1956 0x249410a867d01b2)) (q (w 0x13542cc88b70486 0x1c3c48f83a1151a 0x7740ef88ed154a 0x105a0efc8b7145a) (w 0x199c4988a8d090e 0x204c40887410e7e 0x8cc267867d102a 0xfcc1fd8009123e)))) (q (q (q (w 0xaf42b4892508f2 0x8560ef85b305d2 0x36c10285d90375 0xfcc1fd80090466) (w 0xaf42b1856908f2 0x83c10a88ed0377 0x77e33d865103be 0x132c10684bb1cd9)) (q (w 0x8cc13e891f0a32 0x28b415e8ff3124a 0x24b468686db06d6 0xcbc51141df83be) (w 0x1a541a1836d03be 0x12720efc6791252 0xaf42b4420d9abe 0x1c7434b82158952))) (q (q (w 0x8ac0ef869a8457 0x16f46c2422b8e3a 0x1b144f2427d8c82 0x5bc0c1846c86d7) (w 0x60e279853882df 0x14ea1d0c5170d55 0xd640ff41838306 0xfee1ac852a83ff)) (q (w 0xfb61f0843907d9 0x1ffa20bc0911145 0x3dec18b90490b96 0x10e61df8d25041e) (w 0x132231c4df0d15 0x180c34e84a986d2 0x1b9423144bb8bf6 0x68436f83d88983))))) (q (q (q (q (w 0x1d4a283c3650632 0x149a28bc1ef1732 0x3644ea455b82be 0x17242a985268adf) (w 0x380c62a4553861e 0x121c3e587f90a66 0x14cc5748c128a67 0x1401045338ff2)) (q (w 0x15c61a982b2800b 0x14e22dec38d0661 0x6222ecc51b0282 0x75c43c46238556) (w 0x11e02388708c73 0x188e26b81810c45 0x1772326c731072d 0x70c2d782a1090e))) (q (q (w 0xbc45cb8b6c8bbb 0x275c1508db506ea 0x3ec431481f51892 0xd94535465593be) (w 0x1b6418d8c630d16 0xc8c2288a0c8caf 0x3f47ba4667896e 0x263c36186838afa)) (q (w 0x3b3c341469583ea 0x1a542d486ed0d4e 0x1a0e0f581f50b1e 0x13340c0806908b5) (w 0x1bb44cc406981b2 0x7ac34a85a90d06 0xb7222dc1f50b1e 0xd947488f1f1e3a)))) (q (q (q (w 0x1a1417f46838632 0x4f609e82fe8d2b 0x1aa60fa858f03d6 0x13345fb445b88b6) (w 0x2552358c18101b2 0x11e2372c5b50b8a 0x266471385610b0a 0x163c0fa81eb0dca)) (q (w 0x1be650883d08dcb 0x24bc36e836520b5 0x16a44cc805f0e3b 0x116c4ce86e5131e) (w 0x1b9437186948dcb 0x1a560f581f50b1e 0x17c447858f1495 0x116c32886950032))) (q (q (w 0x116433846958dca 0x16d4443887d0e4f 0x83c193888b0b52 0x1b9434a81f50b1e) (w 0x264402f8928864f 0x266c02f80188e53 0x1e4e02f86388e73 0x1ca43c981a7111d)) (q (w 0x1a5419387390b52 0x255a0d3c6e508b6 0x116448f432788b2 0x1ca431f832700be) (w 0x83c32885a90b6a 0x7d4372845b05d2 0x4f609e8728864f 0x17c1ff806912fd)))))) (q (q (q (q (q (w 0x255c70a86e105fe 0x1ce402f813d0b5e 0x163c0f583270032 0x7d4372845b0426) (w 0x7d43b44069834e 0x10d2034c0690dca 0x1a40fa858f03d6 0x37606e82e080d3)) (q (w 0x163c4a585850ad9 0x16cc2db81eb12f6 0x16b44bb81f500d2 0x11e4296413d80d2) (w 0x414c54c82dc834f 0xd94109c3191d22 0x7d40f586ec864f 0x1a43548c410b1e))) (q (q (w 0x2442699066886b 0x2cc06280cb110e 0x12dc2c28a0c88b7 0x163c0fa81eb08b6) (w 0xba47a38c410422 0x2644049897309ba 0x4f42d686a9086a 0x24c280421180d2)) (q (w 0x1aa421a89910422 0x846034813d0b5a 0x57604986e702b9 0x57428285850889) (w 0x12641088929010a 0x25cc21a89910126 0x16b409e86a91882 0x7d40f5858f00d2)))) (q (q (q (w 0x146428e81f280d3 0x16743188487091a 0x18c44ef8a370d56 0x4f62858e7a810b) (w 0x57616f832f05c1 0xa943a18a7710dd 0x16dc1e8887c8423 0x21c414e8bb90b42)) (q (w 0x1c4438432f80be 0x1b6c44586310ec6 0x17c3568f010e9e 0x10d61b7804c80e3) (w 0x15443078343065e 0x132224cc50f10de 0x3a1c2c5847f1dca 0x134782853b1b12))) (q (q (w 0x204c37b8a370fa2 0x21f45ba85b71012 0x126434e854b1fe6 0x21bc2f5860f02f6) (w 0x21ec27c850f0aa2 0x17c33d83bf1056 0x152a24cc871111e 0x21ba28ec69f1ffa)) (q (w 0xdf40bd88771636 0x222c2a5876311b6 0x223c02f867b077e 0x134197886e8adb) (w 0x15b430a836f06e2 0x21c424c851d0686 0x223c02f867b077e 0x13e434b8fea865f))))) (q (q (q (q (w 0x14760c5888e8933 0x21d443e85b10a69 0xa9429782f508ee 0xd640ee804d10ee) (w 0x47c1a1805f06de 0x21ba08fc88b02f6 0x154208fc11f06e2 0x47a17ac69f1e22)) (q (w 0xefc2a582f51352 0x47e02f867b0d4e 0x17c35389a9065d 0x21f4080886e8a5f) (w 0x1a6c54584f90a1e 0x152c44582cf0c1e 0x17c33d86a7077e 0x8ca080c52f023e))) (q (q (w 0x80e10186450b76 0x1341528f7310ea 0xbd41a181010286 0x1a9c1df854b1116) (w 0x47c314805f0cf6 0x109422e41018a5e 0x2ac22e411f8a02 0x194408083590a02)) (q (w 0x47e08f804c8157 0x2ae02f80ab1661 0xd0c0a1cd010099 0x20a44e68fc31a52) (w 0x132167c37d1956 0x109c43a89a11d86 0x40428082cf10e2 0x20a44e6818b110e)))) (q (q (q (w 0x2ac43b837d1956 0x132055c33f0ca2 0x26a428042cf95de 0x1b6c5ab8b30867f) (w 0x26a4055888b00be 0x2ae02f833f00be 0x2d5a19fc6db0ef9 0x2b2444344258db6)) (q (w 0x33ac22784c88a5f 0x45411e82390cba 0xcc4318859902ce 0x1c3c1e381770666) (w 0x7744e687790e7e 0x1c44388829104a 0x21bc1be82a50ec6 0xdbc1b88877009a))) (q (q (w 0x21ec22e842b0686 0x222c055805f1056 0x14040c58887084a 0x1c60c588871592) (w 0x1a7208ac1210889 0xcba090c69f08ca 0x147444381011ce6 0x2ae05580710d4e)) (q (w 0x2e0c3628e711c8d 0x111430d813c8203 0xf2c148849882cf 0x205440989cd0fa2) (w 0x1b5c33a41778686 0x21dc38c8874865f 0xa9443883fb14f6 0x1b5c26f833f1116))))))))) (q (q (q (q (q (q (q (q (w 0x118c18f832f10f2 0x1c39143338dae 0x12dc23083fd0c4e 0x2f4119830905ae) (w 0xcfc443833309d2 0x14042958257111e 0x2ac3a784df08c6 0x1e36b832f10f2)) (q (w 0x1404003849703a1 0xcbc43c80ab111e 0x5434d40078dae 0x1c00ac04d0a02) (w 0x1c443c40078dae 0x1c636386df111e 0x22343a786790a5d 0x1aea003c071000e))) (q (q (w 0x1c35d815f0a4e 0x4004813407185fa 0x221a05ec30506e2 0x2dd443e86791822) (w 0xa7453b878b1452 0x187477d415f800e 0x21bc0af81d1809a 0x2ac44786c506d6)) (q (w 0xcbe07d886e82bf 0x2ee2199c0ab111e 0xaac1a5836b9352 0xf1e003815f1116) (w 0x108c2a882650855 0x13461b8c3d009a 0xd641d68b7b078e 0x41dc055888f10ee)))) (q (q (q (w 0x21c40af888b0cf6 0xdaa1e3c333084e 0xaac19983c7068e 0x21c40af888b20ee) (w 0xcce003867b084e 0x1d147158e810309 0x121c2378ca30992 0xc0c55d84e6830b)) (q (w 0xcce199887906ca 0x2cc21b5c60318f9 0x6f414a43338666 0xff61508df4878f) (w 0xccc44683131379 0x1f61d2807c8847 0x108c44786c300e1 0x1c6199888d0626))) (q (q (w 0x2f40268a4f0421 0x177c43e8343203e 0x221c03e88791d76 0x223c361851f1c8a) (w 0xc4c07c888b0846 0x1f60038333111a 0x1c41da8527000d 0x1a7205ec423111e)) (q (w 0x2f435b86b300fa 0x1b0c28f80710766 0xc4c07c8423111e 0xb32038c333111a) (w 0x138c221407d9fca 0x1a2c34480710aaa 0x223a05ec333111a 0x1c4418f090aa6))))) (q (q (q (q (w 0x1aea07cc87d1116 0x18a46fe42118ae6 0x149c3c686b70e7e 0x8441ba83b51d32) (w 0x1edc17a83431106 0x1a2c26382ab0a66 0x1c4438859d000e 0x223434485d310fa)) (q (w 0x3e443c856d0666 0x221c2e982f50686 0x1a2c34484c7017a 0x222c199888d000e) (w 0x2234184807110e2 0x156c5fc40bd8666 0x82c66840f98d76 0x3e41d983090816))) (q (q (w 0x1c055888f14f6 0x3e60388333111a 0x1034038801705e5 0x223407c8879017a) (w 0x2ac43c40178666 0x1b0c36c888f017b 0x27343e8871481f3 0x304c105c8051006)) (q (w 0x21dc34d83470bf6 0x223c003835b0946 0x1c443882ab0156 0x29ec263858f0612) (w 0x5c4f183dd10fa 0xcbc199888d01f2 0x84643c80ab111e 0x223c10880fd1115)))) (q (q (q (w 0x3e400b88790156 0xbea07ec333111a 0x8461d28acb08a6 0x612077c36901dd) (w 0x1f440578c9f08aa 0x200c2c087670fb2 0xdac3fc88050ff6 0x3bc02682a10692)) (q (w 0x21dc6d3862d0c6a 0x21bc44184090a32 0x20ac43d84bb000a 0x163c26383bf10e2) (w 0x1c43bf83c7110e 0x223c1ee887d090e 0x222c5678ce50422 0x5c07e830f001a))) (q (q (w 0x1c199888d01f2 0x363e88e1e800b 0x3d9435681eb0459 0x19da00bc9d7146e) (w 0x1c67bd8ef11dc6 0x2be1b28691150d 0x1a9c00283f510e9 0x223c44680ef800e)) (q (w 0x3f636480f98db2 0x1c077823f111d 0x3dac222869d0be6 0xf5a077c0fd06ca) (w 0xe74104827f0516 0x12c422182dd0466 0x2b3c34484e300e2 0x17cc077888d0636)))))) (q (q (q (q (q (w 0x3dac34e84450c16 0x1c6002836501fa 0x3be01d80f9150d 0x2d8c36c83f51119) (w 0x1c222860f1e22 0x1c4002887506ca 0x1c6077850b01de 0x1ed2077c2a10099)) (q (w 0x411443b40f988e2 0x275c3ae811d1e6e 0x3f60fa8809102a 0x222c07e89a90cf9) (w 0x21e4195800702be 0x83c174867b00e2 0x134c4bb40fd8b42 0x1fac3bb8c4482bf))) (q (q (w 0x19f2104c977030b 0x8244dd421182be 0x3f40fa85a10cf2 0x1404212897a8413) (w 0x8fe2d08398845b 0x243a13fc22d0411 0x2b5c6c589250ae2 0x25fc36386328517)) (q (w 0x9fc104828b8516 0x16840c285768413 0x4024404418583ea 0xb360fa85a104ff) (w 0x19f210ac6150429 0x61410484d9059a 0x24b207ec5a101fa 0x19f20c2c215064e)))) (q (q (q (w 0x21c1d342098b42 0xf641eb819d031a 0x21e36483650632 0x1962090c3590241) (w 0x3be2fd862101de 0x120a082cf0f0209 0x100c246879d0e16 0x8220c6cdfd0cba)) (q (w 0x6760fa85a104fe 0xb2c4bd86fd12fd 0x19e41cb81c714ee 0x27343fc8809031a) (w 0xe0c27f87eb13be 0x8643cc874b06ee 0x16840fa82a90022 0x4015837f08e2))) (q (q (w 0xe0407e80e901be 0x132c201879d0e56 0x26ea000c19d09aa 0xae2d087730e7a) (w 0xbc43f5875d0001 0xac0fa85a11376 0x37e062825e8003 0xb9a0c6c98d06b2)) (q (w 0xb2a0e3c6151fe6 0x388458d804d14ee 0x71e0e389908413 0x3882104c2090d8a) (w 0x1341ac8919038e 0x10da0e3c209053a 0x87c24680450e12 0x46155865d0022))))) (q (q (q (q (w 0x2dac00881c70319 0x1fe44048679072e 0x1fac4ef89cd0eba 0xe041bf80010af6) (w 0x1684174838306ee 0x135407e80e903ea 0xac5b7802b033a 0x460158b6e8003)) (q (w 0x6144c880871251 0x24a2015c6791a1a 0x37a0c2c679061a 0x61449280df86ca) (w 0x40ce84cb01fa 0x11d20c6c33f0003 0xddc5fd419d8002 0x1a6c48b876d1276))) (q (q (w 0xe0c00841c78046 0x24b428081c71a3e 0x636000818d033a 0x120a047c2ad011d) (w 0xf520cec48f1f36 0xa4400883750632 0xd8407e80010342 0x634150804d0023)) (q (w 0x1884115845c838f 0xa8402681c71252 0x19e40c680010556 0x113c20a819c838f) (w 0x1fe404786590cba 0x168433e89bb13be 0x407e80e903ea 0x3e6c126419d847e)))) (q (q (q (w 0x23c32e84110906 0x20444ef873f0af6 0x16840e3819d1012 0x407e80e903ea) (w 0x412000c23f031a 0x44494836f0cc6 0x87c15582a1009a 0x168433c823f0002)) (q (w 0x60c680fd03ea 0x2c8a008c22b0a55 0x364451408f86ee 0x13840c840fd90de) (w 0x4480141058342 0xbc406781050d8e 0x20244eb811d03ea 0x44283808e8023))) (q (q (w 0x20244eb8b6f06ea 0x41664288788023 0xbc408e801108ea 0x4640489d703ea) (w 0x1a74792860f1fd1 0x60a0c6c3651ed6 0x26c401784c9090e 0x5d40fa862b0446)) (q (w 0x674686818c833b 0x4447894509b2 0x1f4440a875d13be 0x3d945bf811d1026) (w 0xba45b581f505e2 0x20244eb8b6f0716 0x1ae20c6c5a10022 0xdd400086290d92))))))) (q (q (q (q (q (q (w 0x63440489d716de 0x7d4178811d020a 0xba082c80913ae 0x6360fa82231c56) (w 0x25601e80951b01 0x24920cec3e30af1 0xbc406c811d0d92 0x71e0fa880913ae)) (q (w 0x45c02180e10669 0x1cdc21e85ef0922 0x11b4235876b0f62 0x2540c6807308ae) (w 0xe2c3ae85390536 0x153c07e409583ea 0x1dac0e082a1009a 0x1cc236821f043a))) (q (q (w 0x144c04a817f01da 0x3e9426c81c70d7e 0x1d742c080010c52 0x47440987d1102a) (w 0x2dac1788f6516fe 0x2dbc1c5837505d2 0x277c0ce801113ae 0x4142d081f51012)) (q (w 0x21bc4b3887880e7 0x275c08e810500e6 0x2db417840739012 0x275c7b28073111e) (w 0x23a039c1f51012 0x20244eb8b6f061a 0xdd4043409580e6 0x202400889d716de)))) (q (q (q (w 0xaa043c09500e6 0x8ac172402b8542 0xac10c81bd0bca 0x7d42d0820f018a) (w 0x3d9408e8087009a 0x7d44eb8b6f06ea 0x20543ae801100e6 0x97c0c240119012)) (q (w 0x275c08e80c506de 0x4600880731012 0x132c33c80df12ed 0xd40de8a6e8057) (w 0x64429182e3019e 0x7d42d08319018a 0xae263802b0342 0x134c039c28b0459))) (q (q (w 0x1c42d0867d09b2 0x221c26c8474810f 0x19e433e802b010e 0x126a015c5a10022) (w 0x19f426c84d300e6 0x3f5a039c5a10022 0x1c4eb886f0f0e 0x1cc43c811d2036)) (q (w 0x83c174867b0656 0x289c4bb40738056 0x1e1c1b78fd70596 0x47439889d7009a) (w 0x4433e84cb0cf2 0x8ac12f40118b42 0x31400880879252 0x46039802b0cf2))))) (q (q (q (q (w 0xdbc57b82d105c9 0x1cc40434095818a 0x440628095009a 0x46039802b0cf2) (w 0x3122015c6310001 0x17244cd40738fc6 0xd8c55f9028810f 0x3b4c33b409586a2)) (q (w 0x130206fcf7b1c52 0xd443b88823163a 0x284161838d12f6 0x2864bd867b071a) (w 0x3861c48169086d 0x2d405887c1136d 0x53407086f10226 0x5d424481f903ee))) (q (q (w 0x131c445840118fe 0xf3c4c689530b1e 0x299c344868b178a 0x28475b839b08c6) (w 0x250443180951156 0x25ec0a883bf06a2 0x2c3428980868143 0x3eec4cd40878986)) (q (w 0x17d41138d4d0902 0x1c0441180f10166 0x5d404387c1142e 0x13440a88ce508c6) (w 0x1634200830d1116 0x25ec1a88a6712a6 0x22aa043c3bf1d8a 0x28447f8087012a)))) (q (q (q (w 0xe5c1a8833c810f 0xd444b54087810e 0x19ec39c84f11116 0x692043c087125a) (w 0x21c4cc83710a22 0xd1c15b897a812b 0x28604a88ab02e6 0x3643ba87330b49)) (q (w 0x22ac0b984d317e6 0x25ec0438999012a 0x24b448b842711fe 0x23fa04ac5151116) (w 0xc74182888b0142 0x37c4968917012a 0xb940ee81a4812b 0x157a050c0871332))) (q (q (w 0x12ac0bc40b1810e 0xd6405080b10aaa 0xd3c5d84095812a 0x36426983e88143) (w 0x37e01e829e8163 0x132070c2c10099 0x73c02640ed83c2 0x44e0e4804c820b)) (q (w 0x13208bc3550099 0x9b4026414d8c42 0x5a6312804c82a3 0x942033c0670099) (w 0x95c035417984ae 0x5fe12b81e880d7 0x189a0c2c2450099 0x994026418d84ae)))))) (q (q (q (q (q (w 0x676309804c8323 0x1320e0caf70099 0x95c36941c795ca 0x73e12b8c728393) (w 0x1320f0c2571a75 0x2a8402641e995e6 0x7e612b82c883ef 0x132104ce250099)) (q (w 0x2ebc0264215987a 0x7f60fe804c843b 0x13210fc2570bc9 0x1eac026422395ea) (w 0x8b6599804c844f 0x13211fc5c30099 0x95c09741ed83da 0x9162e0804c825f))) (q (q (w 0x132126c2d30099 0x95c17942519562 0x196032804c84cb 0x132136c6650099) (w 0x95c0cc427f8c8e 0x236046804c8333 0x132145c6630099 0x91c02641e583ca)) (q (w 0xa7e281804c848f 0x132154ce1b0099 0x95c010404d9836 0x95e12b83408043) (w 0x19613680650011 0x240c07f8e8b12fd 0x3b400440ff911e 0xb0611182e5055b)))) (q (q (q (w 0x24da032c11700c9 0xb262718009046a 0x21ba166c0c51de1 0x1112169c89d0d26) (w 0x17cc2f1419d833a 0xc4e21a82c085e7 0xc4c116c4ab0459 0x411c4624327886a)) (q (w 0x1b6448f432f9ae6 0x35cc0a685688667 0xcf604a88c8866b 0x9f21a0c6cb0ef9) (w 0x59e0b383410d96 0x3c3213ec6d513e1 0x17c0e643418b9a 0xc9a1a7c1670cf6))) (q (q (w 0xd3c4668043203a 0x255c447878b0eae 0x1ca402f827d1e86 0x59c33d83bf0682) (w 0xcec14e822e8683 0x22bc4bf8401064e 0x1bcc0c084d701fe 0x10c009860d1e1a)) (q (w 0x9f47a18957111e 0xd040b3867b00be 0x3fc1a788cc81ff 0x3fe0b3867b00be) (w 0x64057c6e3015d 0x1a7207fc65101fe 0x38544ab422f8eda 0x2bc00c805f0026))))) (q (q (q (q (w 0x1b840b3867b0ca2 0x135c06c8dfa8677 0x1ca44ab897f0386 0x240c36a84af030e) (w 0x3fc1938309053a 0xcec13e888f0302 0x1944057801900be 0x23320c3c1670cf6)) (q (w 0x17c0b38187063e 0x19ec32880af0032 0x112423c40af81fe 0x1b6c37a40ff8ac2) (w 0x61e0578bdc82cf 0x34c13ec0b501e1 0x16dc1e8895681a7 0xd2c14e8bb90b42))) (q (q (w 0x1bcc37d8615115e 0x13640e688cd0ca2 0x2644057899d02ce 0x2d40df4167830e) (w 0x6fe0e987ec830f 0x26740b3808d1fd1 0x79c0df4167815e 0xbe01782f0837f)) (q (w 0x22bc278896b10dd 0x19ec21c889900be 0x13c402f88ae8677 0xca4192886f1132) (w 0x18fa192c67b0676 0xc6c44c433b8466 0xd0633d88af00be 0xd3e45383ab05a5)))) (q (q (q (w 0xd3c0fa859d0a2d 0x224405788ab0d86 0xd041938895064a 0xd463618340869f) (w 0x10c434286110061 0xc61a7832506a2 0x14ac28082d7096d 0x156463a83e509be)) (q (w 0x1d543ab87d90ffa 0x180c0e188991942 0x2274193831b0542 0x16a41a7886f0afa) (w 0x2bc4558031114e 0xd0436183251122 0xd0619080318612 0xd3e7c584a50b11))) (q (q (w 0x1a4a1a8c34108c5 0x21bc19288910aa6 0xd86366841a86ab 0xda6457805f1131) (w 0x143421880af069d 0x1b643618368869f 0x177445543698cf6 0x229c1928891015e)) (q (w 0x118c1d1889d00fe 0x27c443783270682 0x336c3d3436f86d2 0x10c44c86530556) (w 0x21bc451835505a6 0x19ec20784871f66 0xc94448836f0b3a 0x37b426380af1156)))))))) (q (q (q (q (q (q (w 0x138c44e42d38682 0x118c1a08ded05a6 0xd42169c3690682 0x138c567432586d2) (w 0x22641b7834109d6 0x22bc192867b00be 0x512169c0af05a6 0x516362869d1ed6)) (q (w 0xc9616984171159 0x5121a0c417115d 0x12b4593414586b2 0x15fc0ee842d0ace) (w 0x22521a8c2d3115a 0x6dc7b043418682 0xb7c066800906ab 0x37aa1b4c35905c2))) (q (q (w 0x7ac1028219046a 0x1ebc44a837505f6 0x1d744e685b31342 0xb4c45682cb102a) (w 0xdbe1b48897053a 0x229c69f8ff31139 0x6f410c85ad0b6e 0x7ac102823505c6)) (q (w 0x22b416588150eba 0xdbc455829d05a6 0xdbe44c83511122 0xb4c4568d690595) (w 0xdbc17d437f853a 0xdfc1ba8377112a 0x22641b48897039e 0x2e217dc3511122)))) (q (q (q (w 0x15fa05cc2fb1a36 0x354c021889d0b8a 0xc1c43785950e9a 0x2e4c03d8d0f112a) (w 0x20543ae89cd105e 0xb4c45685b30596 0x31416042fb8556 0x88e11187fe86a3)) (q (w 0xcd40f28143096a 0xbec1a1857f029a 0xb4c45680b9112e 0x6142dc41439132) (w 0xb6406282350656 0x50c08b826d0446 0xb4c45580b9041e 0x1341228234822f))) (q (q (w 0x225c5f988a2809b 0x21bc44a804d0287 0x45c448831d060a 0x2e4165880913ae) (w 0x45e44c82d3115a 0xbec44a83051121 0x20544e683451342 0x53616988ad0596)) (q (w 0x8cc33c8459114d 0x24444a8205073a 0x22b41b38b43115e 0x61645182d705a6) (w 0x33c07e81b91129 0x6041e480f106ea 0x1c044e6842b030a 0x2cc15282cb102a))))) (q (q (q (q (w 0x22b445184d305ae 0x225c062886f05a6 0x2e44558117029a 0x1e5c13740fd9132) (w 0x45c0a6889701fa 0x2e416b88991156 0x3f41aa82e481fb 0x45c0a6889706b2)) (q (w 0x3f644c80b91156 0xb4c45681e70afd 0x3f411a82e50012 0x45c0a6889706b2) (w 0x3f605c88991156 0x45e11a814705c9 0x20244eb83590285 0x50e16988ad0596))) (q (q (w 0xc144378895022e 0xdf44574117863a 0xdd41ac8531112e 0x3f444c834306fe) (w 0xdf429888ae829b 0x225c0e7837f06ea 0x7e4127866a830b 0x228c0ab86690602)) (q (w 0x22741dc833709b2 0x2254183886f2076 0x1d7440487b70706 0xa7411a82cb102a) (w 0xb4c4568145115e 0x45c44881851dae 0x60419b889c82af 0xb2c40a875d2076)))) (q (q (q (w 0x6e611a82d3115a 0xb4444a80931145 0x6e4437824b039f 0x273419c81570792) (w 0xb4c45682cb102a 0x6f40a288af053a 0x45c448818505ca 0xc1c0e74157846a)) (q (w 0xdd41e481b910de 0xb9445781bd02ae 0x20544e68185028a 0x8d416988ad0596) (w 0x53408b8891053a 0x3f405c81171122 0x9bc0fe41179132 0x228a0abcf69047e))) (q (q (w 0x225c36288af19b2 0xb2c4048a371132 0x74436d82d3115a 0x45e07e811702ae) (w 0x225444b867f115d 0xc14026842f0402 0xb4c45682cb1012 0x55e68d828a809b)) (q (w 0x346c1378f690d45 0x55c1958205044e 0xb4c05c8105009a 0x10aa026c11701fa) (w 0x1134224866104de 0x24444a82551ec2 0x6140a288af1146 0xb4c4568899029a)))))) (q (q (q (q (w 0x136026811701fa 0x224418282010681 0x2e407e8117009a 0x1d3a026c2d3115a) (w 0x183c74f40918d8e 0x2bc2048c091092e 0x33f432c889706b2 0x20244088a370e7e)) (q (w 0x24445786310596 0x10944558599054a 0x13416988ad0a02 0x79c3ff40919132) (w 0xd0c7e640b983a6 0x2e47ee82e510de 0x27340488a2d1122 0x22b444c82cb102a))) (q (q (w 0xfcc5b040b985a6 0x20543808e97113a 0x8d40e980b30596 0x244062886f1132) (w 0x2b1207ec2d3115a 0x33c07e8891060a 0x21bc0c084d901e2 0x2e405980c5046a)) (q (w 0xb2c40a87010122 0x2e616988ad1132 0xfc455849507ed 0x2274739859f0072) (w 0x136455280f701e2 0x6b40e988910302 0x31411a80fd10de 0x244026889b0166)))) (q (q (w 0xb2c40a87011012 0x225416988ad1132 0x50c17240f78172 0x9ec01740fd83ba) (w 0x283c6c08043007a 0x168414e800103ea 0x60426c80fd1122 0x275c048804d105e)) (w 0x20544e6880913be 0xb4c45688990596 0xbe07b80b9112a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,544996034964021289),(1,27038940019215711862439869974381233780620670418950),(2,12282167320),(3,10201333784),(4,1327236),(5,111225344864161882049978409),(6,129665448186568840202346569),(8,544992183720534057),(9,1144051203006267465),(10,17180655660),(11,124828896357876883201155127),(12,136902083477568),(14,125357748953229),(16,10536615981),(17,17181671611),(19,1540282755513507847),(20,196819561537543),(21,4686017992406457573417),(22,77682671442750254937022566),(23,8449473562652356870169),(24,1121498022511050780),(25,6368840042372337305821100747309060),(29,17114562753),(32,2048704128861886609078791503609881),(34,9740205143287027277828),(35,9408596165900206874664),(36,60452268320356318015447137),(37,9482770505089715839049),(38,105563586084892),(39,7969898769482178044049),(41,70126147119322284827148440),(42,106389641527147773028442129),(43,8855504611853881311290),(47,8523808833),(49,12617973929),(50,1531948),(51,112710479093804),(52,57728051781671),(53,918813498284212269),(54,1384601),(55,9187509983534218674279),(56,12953255960),(57,4685981958111746310182),(58,11678236816),(59,869295895366516764),(61,11806208974139200823344),(62,75262421497080893100195943),(63,1153058409173942374),(65,16712040641),(66,1022576860013924956294701457414),(67,136905305170032),(69,871594416043372474616028250129),(70,139653345689644),(71,1144019862696714295),(73,572023679639806007),(74,16107511920),(75,1067474072463057044),(77,111225344837137533896089645),(79,125907571646617),(80,125907034923177),(81,1026875694313054231),(82,77378373754336014710923415),(83,6287710401841446289455214575616004),(84,614054529658479527425254596633),(85,83571407069208),(86,84931208228989204689395744),(87,2040049),(88,36573216056064773611266068),(92,8449473577503213068316),(93,614074478963672038512452149273),(94,105563317854232),(95,76774907085813264256581728),(97,120959769190533),(100,1121522215793721408),(105,84628054391811776824156179),(106,262472306053458114634186244126),(109,9150666052577034305639),(110,828743699592069148),(111,89464347776934416151158801),(112,132503030800428),(113,100616589533337),(114,10604445847),(115,12215107735),(118,11074052140),(119,111229920192623266858074153),(123,8449473562659336331292),(124,1517738365204692998),(125,17114259613),(127,8892407133596888637542),(128,140203907317917),(130,11074297900),(132,9371770240545506443329),(133,77380661380312226971779177),(134,154489504727128),(136,11584834534455803895837),(137,92919806844972),(138,132506856521957),(141,869295343665283174),(142,11437445232199628939305),(143,12617252908),(144,17181425851),(145,106389051217824414605484053),(147,58035265456556974279745576),(148,12953551001),(149,703177749821822150881258446868),(151,586850378894107461911445962797),(152,1917005),(153,96718234970215894344867865),(154,1153057856666140700),(156,14497120413),(158,140203907711181),(159,8412535022570846322785),(163,11342749858),(164,77380144844453266335596646),(167,1080925486911266839),(168,8707709976289287110700),(169,9408866389574497935401),(170,132506789388390),(172,846779545357148316),(173,14966546529),(174,105565734240320),(175,1026887242205569049),(178,84628054247696038992486420),(179,139654150995993),(180,15906480172),(181,14462540113055049785350),(183,14462684238689358585862),(184,381130873798179934302814576795383159128068),(187,62644757951409434040674467217976860704),(188,1053937981793255469),(190,124828675262674120730927126),(191,8412471993069535789101),(193,12986944727089064575008),(195,144294678931057040376681894124528865550342),(196,2292152473388800928571324677619744),(197,8523653185),(198,8855504637150434525229),(199,97020466443138347389263913),(200,130303604858924),(201,1693419985244069913),(202,2454451367926380991922908099354649),(203,88521223381088),(204,1080961228623568941),(205,465523227511554482182240438307168861601796),(206,15906471980),(207,65288783444719558284345440),(208,106113677860960),(209,66498889928031742979252372),(210,131956697145456),(211,132506856497254),(212,1143983582705688617),(213,9371972910223171813473),(215,136904567234708),(217,15237474508084322050083),(221,9150666054228248027304),(223,139653346009214),(224,10939957292),(226,89464348029139843910148101),(227,12349374508),(228,131403116462125),(230,17047036030),(232,17181843500),(234,15571132633),(235,16711680153),(236,1116993323170463772),(239,1157530670035050560),(240,864753254150807593),(241,9150666052578913353831),(244,15571132460),(246,140753260519468),(247,10920981453922304860198),(249,59485184133954048180570436418668724230),(251,125907034898476),(252,128654337433645),(253,10847144907794660253730),(255,855786745887121511),(257,125906363687014),(258,100616522457190),(259,140203907735654),(260,12349415468),(261,502299314043464542079626377854136451727389),(262,5192893617573557357046250717380705),(264,13872978430672056909849),(265,8855468585810742419568),(266,855787295844098092),(267,136350314700920),(270,125906699059244),(271,8412580081103282741285),(274,14094339362854837952574),(275,1058437182904361004),(277,1031429880468676672),(278,12617687084),(279,140750105739364),(280,1384613),(281,1638599),(282,1327253),(289,12349415572),(291,8670816488141465346092),(292,89464680084042320296747013),(293,104466155495577),(294,125905088454700),(296,16174817324),(297,299615645646431282466164056109),(299,70729171052466017311842349),(300,1067481769916465180),(303,15369470100),(305,12550865058),(306,75264044855603622352977965),(307,1693419987928809545),(308,1080956273908129837),(309,111225861386506744732852297),(310,12550447148),(311,15705284636),(312,72542928694254735662645351),(313,17181786300),(318,84628054144112147782877203),(319,869298092444262444),(321,16711639209),(322,100067035119783),(324,131957435752551),(330,12953510052),(331,15238037495424830152766),(333,12986944728738331992096),(335,17181745196),(340,120960037912620),(342,11074289708),(343,136354273886236),(344,855784545655701656),(345,12953550944),(346,111527207217517889363165209),(347,26296534923596183718068249),(348,136904567169193),(349,13221798050),(350,1876133),(351,11806353092076256993309),(352,12617678892),(353,1396163717401862169),(354,1876125),(355,36574175336290705454956569),(356,136903963254946),(357,206718655995932),(358,10872856600),(359,12349366316),(360,743183009226850400),(361,16711385116),(365,7379454300749256532008),(371,17248616520),(373,130857454583910),(377,1153061708246114401),(378,17181745340),(383,127556637737062),(389,11843836571016315199513),(390,1581209),(392,136351723749416),(393,1212460),(401,130857454321766),(402,85770430242844),(403,44),(407,90716420538408),(409,1157562006854238272),(411,110511791439968),(413,628948804444712779973511151718),(414,16107044904),(415,1974368),(423,1144051209919201382),(424,12617719852),(429,140752052510904),(430,103369946803119916732571718),(432,1148554806526419040),(437,111225344837136434384445481),(438,12684099642),(441,7464206539726112064183526400270375),(455,115460975891210235106287718),(456,136904567365734),(459,1523770),(462,130855172620390),(464,1720444884026663003),(465,136902688047206),(469,140754200338633),(471,136903694557286),(476,132506789159014),(477,58492846981491014088465040423315046416),(486,5608382222087343235096),(488,129757741654118),(493,11437553330685313736729),(494,136904835670118),(499,1153057860223844472),(501,1459208065542299652),(502,3911160153072286081028),(504,136904835407974),(509,17181401184),(510,111225344864159682825396265),(513,179226167279687),(514,179227241021511),(515,255035295314320597772304359449),(521,106390158035981836828803097),(524,381130873798179934303072853734261856043012),(527,16711688345),(530,132506520879200),(531,1499305),(532,12617851037),(533,15839494331),(534,128108473950310),(536,136904835899494),(538,1548332),(539,1783450743219552262),(541,163424709428498565612926271492),(543,277332120402588647808542720046),(544,136355147128952),(545,8855486619451510816871),(546,1917132),(547,1085497268340342886),(548,132507192090726),(549,578498801301793609075912408209317337104388),(552,140203773485158),(553,131407277252710),(554,7221280614359363798183568682098724),(555,1751925545827958790),(557,37886020273374390150922265363124510768),(558,15839232096),(559,17181548741),(561,140754199969888),(564,72846488485888830138253452),(566,1765436344710070278),(568,1841997538375368710),(569,1769972933713297474),(570,1581152),(571,125907571605606),(572,15705350341),(573,130870389401350765958996004),(576,106115624263846),(578,900812292571865191),(581,36573843362474464247210009),(584,12396716465226405969936),(585,114912724066400),(589,15301812310),(590,941364485729419361),(591,12617851028),(592,16711647385),(595,299615645498785259635716915229),(596,12953559084),(601,4649119985813453864985),(610,9445818463554232451112),(612,262470491963644309505084358662),(622,14564270176),(623,16711884896),(624,14563876960),(627,12953510036),(628,1153058407294222432),(630,14462819345579271913478),(631,1148550411500175462),(635,381130873798179934303072853734262124519444),(640,1810528),(642,14832738400),(643,106115624018016),(644,14832345184),(648,15369470109),(656,17181827260),(658,140202699120736),(659,14966571105),(660,110513200898201),(661,17181409376),(662,132506520682598),(670,215421515808933400127878594564),(671,136347495350312),(672,140200350294112),(673,132506520420454),(674,12953395353),(675,141301808111712),(676,9445732885817342951520),(677,9482770504547611181153),(678,828762948092756070),(680,1917149),(683,1116998823077412904),(686,1153049613080952997),(690,105561170247744),(695,129661094579312764018679833),(696,12953542752),(702,140754200109158),(703,125354795540508),(704,3383611),(705,11342651540),(707,855784545454309478),(712,1080989266169634919),(717,262470491963644302907209203716),(734,11585127268431583174698),(735,140754199847014),(738,15369576550),(739,21763063050494030152540164),(741,103366442385541),(748,106389051190802268360794143),(749,1148547110884655206),(750,34155881083305462564462617),(752,855785096552456294),(755,828762947690102886),(760,15495773987504701005869),(766,855785096552423587),(768,756671265435885612),(771,864748859594186816),(772,828762947690086502),(776,8560181062994285076582),(779,1117002665797935145),(780,14966841441),(785,279803768724151304958199013401),(791,153826074712310752356334116195437035700228),(793,17181745248),(795,1053963821054165046),(796,136902083084312),(797,7969822202239789465736),(798,1153049613080993975),(801,1031432078150107238),(804,104465886945382),(805,100616656568422),(806,6862652701919391621161),(807,129757943210201),(809,812122821726034709945124069384),(810,8377251694603658892753374852489241),(811,2040001),(819,631419545850621869154460926054),(820,1085478019638485079),(821,1085496718383431782),(823,32039854976034099578814468),(824,9187509983536232071320),(826,17181450336),(833,1117018614622527608),(834,140754200092774),(839,9445854472559773687904),(848,299615645461932303884944121881),(850,140753059487949),(856,240186664156287367314655092744),(857,1080995318114664551),(862,140754200043616),(867,17249067104),(872,9482743415871583944800),(875,17249017952),(877,17248952416),(879,17248559200),(884,140754200109249),(885,22972247214591635689095172),(887,14499438098204019703812),(892,1117018615159128166),(895,130857454600294),(896,3547417),(897,1860034479021023257),(902,103366736668787292517097497),(904,1211510086036922372),(905,2150123604822501335320604474130436),(907,1878015339741216787),(909,140753327726688),(910,136355616063552),(911,136352327573568),(912,17181802683),(914,3088713),(915,9187509983534218674278),(916,1144039662563557476),(919,3449113),(920,3800322045599231090729),(921,3514649),(922,84628386370159656615223316),(925,3416349),(927,3481969),(928,3514697),(929,96718234970215894344900633),(931,3514711),(932,247607956756579826726766428164),(934,3252519),(935,17181802592),(936,17181843676),(939,3449129),(940,1148550411500191846),(942,3547433),(943,3186987),(944,3219755),(945,36574175403855696391274537),(946,3416365),(947,3547437),(948,136902688120934),(950,15905718372),(955,3547447),(957,3416379),(960,3219773),(961,140754199961696),(962,141303955308640),(968,1085496718383685801),(973,3252551),(976,3449161),(987,3383639),(1000,3514721),(1001,109962035494984),(1004,3416421),(1007,1157562001888378944),(1011,92369849450536),(1015,125355198283876),(1018,58033125323460311863861312),(1030,3088753),(1031,100066430844982),(1035,89070643478552),(1037,131952268050544),(1048,4464621025928092917792),(1056,3772827801924709484113824456089625),(1063,8892375604548520706112),(1114,1720444883154198590),(1119,13208945173718607781929),(1146,140203907653852),(1158,1080973869852729385),(1169,1153027070340497472),(1199,1153057859753705592),(1201,14094726672420107149359),(1205,140204444156057),(1209,1026930674324283433),(1232,11806425149670093676589),(1233,89464311009550906924777497),(1236,83571004678233),(1238,109959283744857),(1239,106389051204313617468227613),(1240,106389641527145573267013661),(1247,136903694819497),(1248,17181802689),(1252,864796144299327633),(1253,1153024871182581804),(1254,3547457),(1255,591802740230241972905132351513),(1259,3383607),(1263,3383655),(1264,140754200363177),(1265,140754200363191),(1266,2097309),(1271,11806353092076257116185),(1272,17181909145),(1274,4685981958108659130390),(1276,12550701213),(1283,109961364316249),(1285,38387564223370525569056809),(1286,15705120965),(1287,11806353092076257017881),(1288,136355348521080),(1291,3449175),(1293,16175177932),(1294,2109588490735310581555671108599816),(1296,314470926117851349313292787760),(1297,129757741351061),(1298,15839232157),(1300,3449209),(1303,96718234826097956214775833),(1307,3383679),(1309,139653682012286),(1310,129757741818020),(1314,1630311),(1315,12953518228),(1317,16712007833),(1318,4685968426419526008880),(1320,279804977834438360324469268505),(1325,127558718529700),(1328,500914421643819640010762882085025894088710),(1330,1720444882952609847),(1332,8701393906630612214259998047576086),(1338,31132238197548901095252000),(1339,11806353092075317469213),(1341,140754200232119),(1342,115463853326537670055673911),(1343,101715094208552),(1344,101715093749800),(1346,120960776175769),(1347,17181671617),(1350,141295700672576),(1353,129757943210185),(1354,833258850064728128),(1355,855784545655677080),(1357,3088737),(1366,15839223965),(1369,36574175403855696391118880),(1376,1121523864054538393),(1383,136903694753976),(1386,136904768561336),(1389,36573843362462369485029408),(1396,17180762205),(1400,14765490285),(1404,136355617022072),(1405,103366643630143),(1409,136902688121001),(1414,103367843486943064869093398),(1416,1031445275444060308),(1419,7416311779893550694536),(1424,127558718398627),(1428,140204444451004),(1430,10604470301),(1437,756671264362012712),(1439,1026930674324349033),(1444,1085496718383685828),(1447,11806488200064943972400),(1448,84628054184646193965113349),(1451,140753663467740),(1452,127558718136453),(1457,17114693825),(1458,1080989268317249641),(1460,89464311135655545251635236),(1462,1143983578275848215),(1464,1693419987324706841),(1465,99136086609449551411879961),(1470,36573843362444225194147860),(1472,89464347790447414392070149),(1474,71636972302900499246719124),(1478,84628054328766330044620820),(1485,2292130184724847454198364400459796),(1491,129207985799332),(1497,257511175429753319072771342344),(1499,136904768495800),(1500,299612925157436709689146867741),(1505,12617973913),(1508,108203546837467422882717769),(1509,299615645498825792032363225113),(1511,299615645498785259636723654688),(1517,215421214094099937019488895001),(1521,299612924825291730821159657504),(1525,132506722279625),(1526,1143983582705623129),(1528,1143983582705557529),(1529,11437373174605591011353),(1530,1121523865061171369),(1540,84628054391824420939399176),(1542,26296534919090384597655577),(1545,111225344855152483302449200),(1555,102263104741439),(1568,1080989263015518249),(1573,7379517368187006689334),(1581,12215083159),(1587,89464237222574612355031048),(1594,111225344823623436009480237),(1596,3023145),(1597,10957874945921974403120),(1601,1860043275114045481),(1605,13577871053491303743536),(1613,141303955308608),(1615,742796666782169733297973993489),(1616,89464679944432381115793433),(1617,2576128492272046993798200480104454),(1620,3763460089245669244944),(1621,1720444884228038718),(1628,136901815623844),(1640,101167352037528),(1644,14093884482798926438459),(1648,1031445275443667077),(1650,1153058409375342775),(1652,129207985995964),(1658,1720444884228038750),(1660,136901479096343),(1662,14093884491596093202491),(1666,128656552034344),(1668,129661463554701342867070988),(1670,141295700803648),(1677,12683935772),(1680,141300197212256),(1681,106115490046100),(1682,12684099612),(1683,1261056276323049479),(1684,11806488200064876781609),(1687,11806353092076257107997),(1689,1116996069734285336),(1690,84628054292737532555853841),(1691,106115490046116),(1696,15906676848),(1703,1396148323769114649),(1709,89464347821974261319671843),(1710,540417582215828345356596821566431277760518),(1712,6715371517390891737128),(1721,15369281580),(1722,130307497345082),(1734,4685909891718998056985),(1735,4685909891718796730393),(1736,136901479923860),(1741,106115221397652),(1752,2576145825246207174060566898851862),(1754,31133566376633007266439209),(1768,11806488217657465602079),(1779,299612925157369155694736310301),(1780,89464679944441726964629529),(1785,84628386433217747979804692),(1787,100616656674968),(1789,2048741269480400219812491260272662),(1790,111225344864155832655675433),(1791,15369511081),(1792,140754200109225),(1811,1117025214645706872),(1812,131952268189808),(1813,106389641527148872540430368),(1824,2292179711696774774715384676401169),(1830,1121522215793655977),(1835,38387564223371075928965168),(1837,38386973864503724363726880),(1841,140204444418241),(1842,140754200338601),(1849,16175112361),(1851,1157562000948854848),(1852,136350784594040),(1859,106390158035981287140098077),(1861,3800421132487614603289),(1864,125906699354275),(1865,12550865053),(1866,105015105847459),(1867,84628386370172851560062996),(1872,299612925157436709688140177437),(1886,1026930674324283495),(1888,14093884491596093153335),(1899,12752216218),(1901,125905424031892),(1903,15369576617),(1904,89070912053276),(1906,1720444883556638767),(1908,1044961022195466404),(1916,4685909891719199416349),(1921,115460828326234054130933825),(1924,4685981958111478079561),(1928,140753260814524),(1929,50779570405772536815624232),(1932,74958086829595815662329929),(1934,136354811125880),(1938,139653681873022),(1942,1121517266111807552),(1950,136355146989688),(1954,9371977417125562359934),(1955,9371972910221762240575),(1957,1067482317055295675),(1960,869296445122871350),(1963,125906699182228),(1965,100066900877366),(1969,128657692999734),(1972,16175177772),(1973,17181548732),(1974,140204444328124),(1978,1080989268317118505),(1981,12953395363),(1982,2292179711696774707165239630397465),(1987,9150666049826107293801),(1988,136901815509155),(1989,136904768544952),(1993,56081804607560),(1996,1974509),(2002,1396146123604959251),(2006,136901815623828),(2010,11806208974138261184544),(2011,16175169729),(2015,105564459016256),(2020,140753327628475),(2024,12550865044),(2026,12617965721),(2028,103915123589160),(2029,103366375186580),(2030,100616321048724),(2032,12618036870511575359561),(2038,257522055946651336867326459912),(2039,11806208965891655467037),(2041,132506990715081),(2042,12550865060),(2043,1117018614018506872),(2044,125355600846888),(2045,66498889977560341146443816),(2046,132506520879292),(2053,837769594772398143),(2055,15369281576),(2060,12101532535098593320967),(2061,1507485),(2064,11806208975237772812317),(2071,125356540370998),(2073,11437553339481406758953),(2077,89464975092337560468619289),(2078,15237582624166152822822),(2083,11342749740),(2088,1612349146718330947),(2089,131956764614768),(2093,1153057860223467640),(2103,594282856124428834032363733037),(2104,900812292034994279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471845 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8640de835905c9 0xa7408e81f5112e 0x20244eb804d0b42 0x226416588150eba) (w 0x2e444a82d3115a 0x3b6c448404d81ee 0x3dc017886f009a 0xbc68d821c805f)) (q (w 0x121c26a841c809b 0xbc6b9824c8123 0x8a4113402f809a 0xbc2bf404d848e) (w 0x13a017c2d3115a 0x3a44770404f80f2 0xbc181836509ce 0x2e636f874e80f3))) (q (q (w 0x1e445783251129 0x1e6017860f16c6 0x1e413782590d45 0x15fc01783bf1a4a) (w 0x16f2017c2d3115a 0x12a41594079846e 0xbc18d8d9a81ef 0x3f601780cb133a)) (q (w 0x1a2c1b284b11e59 0x267418d83bf0db2 0x2edc2ae82dc822f 0xc6c1df83651936) (w 0x240c5b68dfa823b 0x131c374826512ae 0x26440e186d90d16 0x3f40ba8117023a)))) (q (q (q (w 0x2bc4cd82a10636 0x267419381cd119a 0x4ac12040fd81d2 0x1d7c22b80b509f6) (w 0x17bc3ca86eb0cde 0x327c1f582790362 0x15640f783fd04b6 0x180c63a81c508aa)) (q (w 0x1cec1a581c30b52 0x1d5c3c487d90eca 0x29dc3c6873f0f16 0xb642b341178542) (w 0x174c0d783f315aa 0x13f42ff8186823b 0x304c39a8de90306 0x16d4243862309ae))) (q (q (w 0x45c394811d12ae 0x1cbc3ab873f0fa2 0x29dc3c5878d0f1e 0xa844a2886b0696) (w 0x2674057899b064e 0x24c40c081cd119a 0x195419140fd81fa 0x15642f981b50fae)) (q (w 0xf94506868105ca 0xb2409c901b144a 0x3eb44ab890309c6 0x27941b8850f0096) (w 0x26440e185a90c06 0x3f401780cb058a 0x266c19381cd119a 0x240a025c99d015e))))) (q (q (q (q (w 0xc41cb83dd080e 0x27943438a7b12ae 0x1b5c009846307f6 0x3a419381cd119a) (w 0x4e4ce804b09be 0x4c49887df0d79 0x75a009c04b133a 0x4c4478031883e)) (q (w 0x12e33c8013933a 0x264207ec0c50625 0x3c4451d404b8096 0x4760258365150e) (w 0xb140178bcb0c65 0x12c14f811d1262 0x223c0b3899b0b66 0x47600981cd119a))) (q (q (w 0xbc0b98bf1094d 0x12c498808d058a 0x223c0b3899b0b66 0x4ae00981cd119a) (w 0x33a4351861f1e49 0x50e025812b06ca 0x50c51d81bf174d 0xfb20a1c04b07e6)) (q (w 0x24427d865f0bda 0x10c41884871bfa 0x5d44d8814312ae 0x1444150802f1702) (w 0xd940258555011a 0x1f443a088150eba 0x19f4408873f1026 0x16cc09586df09b2)))) (q (q (q (w 0x233444781671336 0x476009811d039a 0x12c1b283191e89 0x23c3b1412b823a) (w 0x255c1ac84cf1236 0x2c4412f899b12fe 0x4c2708501084a 0x7340848903119a)) (q (w 0xbc1a5811d018a 0x24c4025808d058a 0x2fb45dc408f8256 0xa74017834b011e) (w 0x24c40d4808d058a 0x4c0e688cd0256 0x32c01740138096 0x236284802e8097))) (q (q (w 0x672047c6d708c5 0x11fc264410982d2 0x3a420f8638823b 0x4ae009867b00be) (w 0xba0a1cf131175 0xe340394145832e 0x53604988c080e7 0xb8a0abcf6b1a09)) (q (w 0x13bc19e4167a01e 0x16ac24285b1118a 0xba0b4c2331176 0x3147fd418386e2) (w 0x133c26988bb10e2 0x2cec26385011182 0x60c77c88c0830b 0x5dc3208d04830f)))))) (q (q (q (q (q (w 0x9a447a8615027a 0x5ec1a18bb90cfa 0x4f45a48d0482ef 0x403c23b413d8c2a) (w 0xfcc09e833d0b32 0x60c0bb858f02d2 0x10d40c38013030a 0x99c45d413d9ff2)) (q (w 0x1e2c4628a291622 0x5a619e89a10cf2 0x1b6c3a7845f1435 0x5a628084b702d2) (w 0x5de36d8b571ff1 0x23020c3c13d0a02 0x5cc0c3826917b6 0xd0c0b480c510e2))) (q (q (w 0x4f421a81850306 0x30340bb826882d3 0x5a427088c110e2 0x4f428084350306) (w 0xc1c0b38ff882d3 0x16c44208871018a 0xdd42fe4177867a 0x27347ee83370786)) (q (w 0x21c440a80c5060e 0x9a41a188410cfa 0x22cc0bb88bb067a 0x61409e843502d2) (w 0x23120c3c183065a 0x61c33c85990b8a 0x60c19e81771176 0x22cc21a8185065a)))) (q (q (q (w 0x3f6409e833f02d2 0x13e027811a827b 0x46e09e8365116d 0x4c4658321008d) (w 0x46c1b288b700be 0x5a60238012827b 0x5de00983430415 0x4c09e896b008d)) (q (w 0x232c1b288b700be 0x50c295411b8236 0x2bc19e834f0756 0x4c02f88b70db2) (w 0x9946b0413d8cf6 0x5d426684f91cb6 0x21c42958a870a32 0x84017811b0942))) (q (q (w 0x22dc36c88c1064e 0x46c09e867b00be 0x4c02f88b70636 0x172c3f3413d8cf6) (w 0x61608d8e91201e 0x2d8c7b682f30319 0x398c367818509be 0xc9c057811b0636)) (q (w 0x11c45b4185827a 0x128433d813d030a 0x1f9a023c3970236 0x3a4c16f80cd02b2) (w 0x11e023811b05c2 0xc6c0938169116d 0x11c093c67b0612 0x22ca023c11b0942))))) (q (q (q (q (w 0x17c497413d829a 0xa740f0892c829b 0x5a60578af882b3 0x6162c985a11189) (w 0x1112072c0e50b0d 0x281a0c3c5490926 0x19ac08a419d81d2 0x2fac4bb41158466)) (q (w 0x16dc2c7894b12f6 0x4c02f85b30b5a 0x6e619f890c8353 0x163c2e281151219) (w 0x456009805f0b42 0xbc4e68d2900cd 0x244c66c8ef91052 0x283428584690856))) (q (q (w 0x19e7cc833f088a 0x2ab414e8a77005d 0x208c66c891300ca 0x12f43e08a17139a) (w 0x3e64033866b07fe 0x17c19f84cb0cd2 0x253c0098067931a 0x16b42d981a9022a)) (q (w 0x163c02f85b70b42 0x1ecc1dd41158026 0x32a43cd816d0bb2 0x1464586808b080a) (w 0x13e272804e8117 0x34dc2f380cd02fd 0x6ac181804f1a46 0x83c36e836503a2)))) (q (q (q (w 0x26342db894f0b42 0x4542d689290b66 0x5b419f898c82db 0x24b20b6c5b30b5a) (w 0x132c7c941a9909e 0x6fe3b68a928357 0xfe4224820d0291 0x1b742968615034e)) (q (w 0x6a40df890d0372 0x16842d685b302da 0x52608a858f0b6e 0x83c2d1907112a5) (w 0x25542d7898e82db 0x389a0d4cf75015e 0x6e60a481a9015e 0x1bfa0dfc2850bf1))) (q (q (w 0x2bc30b81b901fe 0x3fe0a481a90b1e 0x6e64aa85b51331 0x7161a7830f0675) (w 0x45410785b5123e 0x6a407f816d0372 0x7142b241cd8292 0x6a408a820f039a)) (q (w 0x3fc0b681490372 0x24b42da891e81ff 0x4ac393892882db 0x83c2ce85a90636) (w 0x163c07f8ad5022a 0x1d1c3e8808a838b 0xe4c17887750e66 0x25ec2668d8d01b2))))))) (q (q (q (q (q (q (w 0x4ac445840f0026 0x1642045c0af11fe 0x23fc034808b00de 0x7142b28e77061e) (w 0x163c1078ad50d0e 0x138c0578149022a 0x1c74037c12b01fe 0x263a045c1150292)) (q (w 0x22c4cc85a90df2 0x22e03780ff0292 0x266408ace271fe5 0x22c2cb859d131e) (w 0x1be0a480ff00de 0xba045c0f90921 0x3a541db40f98276 0x52662d810681ff))) (q (q (w 0x63e14e818f14ed 0x1ca20e2c20d0cd9 0x221a0e6c98f1652 0x2acc26984cb032e) (w 0x231419c837512ee 0x27e415d81cb036e 0x143c1df81cd0eda 0x3ec2a5419782c6)) (q (w 0x4e408185470656 0x1a7c74981970852 0x19ec556876d0ca2 0x3ee28783bf039a) (w 0x5ac0b784e1110d 0x86413a82410ec2 0x20543b3875d04ba 0x216c2638ab30cfa)))) (q (q (q (w 0x2fa081c5b3054a 0x2c5c19540bf8d8e 0x2fc2a583ad18b6 0xdd40818139003a) (w 0x3d2c04c809d118a 0x1ac0d681cb0bd6 0x119c08c87ef088a 0x4ec09b80590036)) (q (w 0x19440e6867b01f6 0x1a7c0de85fb0eda 0x244c4fc8aad1d26 0x143c01083bf068a) (w 0x2d3c00dc0cb0686 0x12e44bb40598042 0x28a433e86af05de 0x1e1c3c589d7146e))) (q (q (w 0x8414e8f4700b2 0x86009806f05d2 0xddc3b184d50355 0x1a8c01d876d1252) (w 0x4428783710a82 0x48201dc0131226 0x1d8a02cc6c9073e 0x3d2c4bb83750996)) (q (w 0x1644948a250eda 0x4c1b885410076 0x3ec5c2818c8077 0xd7c28780cb144a) (w 0xee35386510076 0xd7c01d81011319 0x19f426589768077 0x28a4176806900b3))))) (q (q (q (q (w 0xddc3c3878b13ae 0xec017406980f6 0x27341e18a771e8e 0x244c1748059102a) (w 0x42a01dc29d00d2 0x310410386c50eda 0xec03785a10b66 0x6c017403b877e)) (q (w 0x41bc34e401b8696 0xcfc2a086c71ed6 0x116c04b405986b2 0x131c010897720de) (w 0x3d1c3b1850108ba 0xba41ac80590026 0xec19f898d053a 0x10842ed40218036))) (q (q (w 0x4c25b8667141a 0x221c4a78a65018a 0x131c5f984cf0972 0xbbc28081eb12ee) (w 0x1d8c4eb8a3705da 0x4403d83770f0e 0xcfc4c680211226 0x4614e801b0076)) (q (w 0x1fba00dc36505b9 0xf404540218396 0x22a01dd03b0442 0xb940598e971a6a) (w 0xee26c803b037a 0x1be202cc357005d 0x1a64cc81b90b3a 0x1a408a86170eb1)))) (q (q (q (w 0x29417e406980de 0x4a03dc3030902 0x142c154408b8d8e 0x250c0578940812f) (w 0x2234057888a814b 0x219c0578862817f 0x3ee1bd81108197 0x4064aa80af12a5)) (q (w 0xd82081c4e11509 0x2bc043410b8652 0x4464b981a8810f 0x4aa08ac0951f0d) (w 0x182c223411992d6 0x4ee254827e8273 0x4aa093c31f024d 0x42c095416b86c2))) (q (q (w 0x4ae057905a8217 0x1ba0b7c5d10f21 0x17c259406f82a6 0x65e04a827082a7) (w 0xff20d4c4db1719 0x16a41b541ab8b52 0x2462d880908373 0x129a07dc34701f5)) (q (w 0x13640ca41cf82e6 0x2e2d9800a832b 0x4ba026c1130099 0xa40f9411386a6) (w 0x9e013819a825f 0x4a0bbc2a502ed 0x1b24009419b8d86 0x776362801283a3)))))) (q (q (q (q (q (w 0x4a0f0c3ad0025 0x81c00941e58d6a 0x7f6320801283e7 0x4a100c3a50025) (w 0xecc0094207876a 0x8361d480128417 0x4a10ec3b10025 0x1494009422388a2)) (q (w 0x8a635c8012844f 0x4a11fc6bb0025 0x1b0400942458d6e 0x91e35383bc8027) (w 0xba126c6a70a95 0x143c017424f86c6 0x31e063802e84ab 0x19b2017c137005d))) (q (q (w 0x7f4339413783e6 0x8a430c824484b3 0x7ac63d821a84cb 0x642438233073a) (w 0x10c05781590c0e 0x1f210dc91f10f2 0x6aa03eccb90612 0x7ac31481ef18f2)) (q (w 0x462133c2ff05d6 0x2a5408c426f862a 0x273c11441198cf6 0x15bc3ba423f847e) (w 0x23b411f83750586 0x9c61b6815c847f 0x380448f84d1047d 0x46443c8c9b124a)))) (q (q (q (w 0x278421383f10b1e 0x3a2c1c841199936 0x3241d5891f124a 0x18e408c88b71936) (w 0x196c3148264847f 0x1ff464d84df090e 0x56431c8ca10eae 0x642d48603015e)) (q (w 0xc9c08c821f116e 0x952132c23f1252 0x2cc25b850102ea 0x3642688a1d01e6) (w 0xf9413289250086 0x1d6c3ec87330ab2 0x56431c8ca10eaa 0x22dc2d4821f015e))) (q (q (w 0x8fc49486030232 0x22fa132c019064e 0xdd43a9822913be 0x247c2be8db516d2) (w 0x8fc494821f04ca 0x326c057832702b2 0x29ea11fc119116e 0x8fc4768c9b09c6)) (q (w 0x9d6184835c84cb 0x3f8431485130489 0x277c13a81eb0af6 0x1004329879f0f6e) (w 0x131c43c804300fe 0x249400c848714f6 0x114c10d407f8612 0x87c221860319a2))))) (q (q (q (q (w 0x278c047807f1252 0x247c0b683270612 0x8fc476826f04ca 0x2bc64d8119116e) (w 0x5d40c1407f8032 0x200c3e8815d1c56 0x23c24385190372 0x1344193807f0032)) (q (w 0x3640be408f8c72 0x1774476875307f6 0x64047830918ce 0xc9c057815900fe) (w 0x18e42df88b70086 0xf6c476408f924a 0x1fac53d89050eee 0x3c245e484df07f6))) (q (q (w 0x1fc00c808f124a 0x1a3a047c9290c72 0x644fa88b7024e 0x23b42be81d700fe) (w 0x57208cc4e314f6 0x36c41b681f5024e 0x36408c8d8f099a 0x18e40eb807f0032)) (q (w 0x138c53d88ed0afa 0x24a4047891f124a 0x180c0ac8a20811f 0x4644df88b68233) (w 0x1fc00c80af124a 0x23c36b8929064e 0x49427b411989c6 0x9746ad834d0246)))) (q (q (q (w 0x1d9c3ae87cb04b6 0x8dc3e087b70e02 0x13b419c8b0d0f02 0x3904482836d1952) (w 0x363c1ba83950726 0x14642668d8d01b2 0x23b4492891d1086 0x87c18481590b52)) (q (w 0x4641d783a3116e 0x1fc057891f09c6 0xc9c49486030c72 0x46604786d70032) (w 0x18e419385dd0031 0x46404786d71252 0x23b46c782708247 0x48c45b81270a9a))) (q (q (w 0x18e40eb807f124a 0x4643fa808f0dae 0x1fc00c808f0dae 0x24947848390811f) (w 0x32427184df123e 0x6603f8019011e 0x4a03fc15b0025 0x1344604408f83c2)) (q (w 0x23c14483388193 0x6438f408f83c2 0x24b2091c9290233 0x192c47d4125867e) (w 0x5f61b28d3282db 0x55435284490389 0x55619f81a70c2a 0x4aa0d3c1690d35)))))))) (q (q (q (q (q (q (q (w 0x3eda0dcc6dd06ca 0x2a6c20941c59f32 0x86e105822883af 0x4647d80111251) (w 0x2cc02581730351 0x2b6c1a1803a8353 0x1e201dc18109b2 0x126c02f40798b02)) (q (w 0x3fe210fc05f0126 0xe0c02f87871906 0x26404e8432847f 0xd0c1a580f900d6) (w 0x8fc1e483c302c6 0x17c33d81e3148a 0x52204ec2690706 0x3e4017806b0132))) (q (q (w 0xf0c0b183430696 0x1084191402f8792 0xb942f981b5073a 0x42035c33708ba) (w 0x274035811b0cf2 0x40c06183ef141a 0xba410f833f0a02 0x1394062805f077e)) (q (w 0x10841ce409981fa 0x814526838f0c52 0xe5c008837d060e 0xefc3c38a370cf2) (w 0x19e4489409d80be 0x28dc67e81a48293 0x5246948787013a 0x17c1a183590236)))) (q (q (q (w 0x3f419f8269066e 0x27606285010206 0x2740d2cfdb205d 0x27604c80c500be) (w 0x26406281a500bd 0x6961be82248133 0x1e1c51b86791e05 0x60c08d817b1fde)) (q (w 0x3f404e809906b2 0x57c56d409980be 0x244c0d2833f1882 0x3fbc3c38a370cf2) (w 0x60c08d8173053a 0x17c1a18359086a 0x84204ec0990156 0x2ac02f833f1882))) (q (q (w 0x25da0d2c8c50132 0x16cc0c2806780ce 0x69426c867d0b1e 0x231404c80ab00be) (w 0x12dc0358a0c834b 0x8b2035c50109ba 0x134c035804b039e 0xaac32c863112ee)) (q (w 0x1174620898d0bf6 0x264055805f067e 0x204439f88c5013a 0x484489406b834a) (w 0x2acc126837506fa 0x17c33d83bf0ca2 0x26341dc806683c7 0x17c26c818103c6))))) (q (q (q (q (w 0x283c1c3803a80cf 0x13e43518f69053a 0x19a420985390536 0x1d744e6885b013a) (w 0x13640c081e3131a 0x1ac03381851dca 0x205438088130fa2 0x28dc02f80990156)) (q (w 0x25dc46281a51012 0x19e7cc824c8077 0xee02f86790075 0xcdc035c1cb05c9) (w 0x2760c1804b0133 0xc7406280510c75 0xadc489405189ba 0x2cc04c834306b2))) (q (q (w 0x14405581730162 0x27402f88fb0706 0x1460c5842712ee 0x60c04cc04b05c1) (w 0x28a453e867c813b 0x1e1c3c589d7146e 0x17a058c38300be 0x17c33c8051027e)) (q (w 0x19e414b413f8076 0x14a405589ef0f0e 0xd0c1ac8c2700be 0x14409f830500c6) (w 0x7fc1cb403b8076 0xdf41ba83050bc2 0x1461c1805f205e 0x6dc7cc824d05a1)))) (q (q (q (w 0x10ac7e882e50656 0xefc80583390046 0x9541ba805f0cf6 0xc0209fc04b0306) (w 0x6dc7a581f904ae 0x95419c842b0322 0x60c02582e51fb6 0xdd402f813f0292)) (q (w 0x6a4055413f86fa 0x17a0c8c05f018a 0xab20d2c37d0292 0x6a61ac8339036e) (w 0x17c4e68fef1ff1 0x64c46241cb82e6 0x17c0e588150cf2 0x5e47a5869d05ce))) (q (q (w 0x6dc0d48b2d0102 0xd6419c8ed705ca 0xdd40d2824b0156 0x25cc5f14179827e) (w 0x8d410a834b1ff2 0x2ac0ce817302f2 0x17c0d283590496 0x144817813f06ea)) (q (w 0x14601d805f0706 0x4fe4a784cf12ed 0x1e2c51486790cfa 0x25cc0328179a042) (w 0x696028803b00be 0x19e4462806b028d 0x51e02f835905ca 0xf0c19f82a50679)))))) (q (q (q (q (q (w 0xcfa0d4c34b057e 0x19f45b28679044a 0x51c06280ab033a 0x1e1c3c58a371452) (w 0x694032805f0352 0x47a0a3c0510076 0x13544a7411f886a 0x1e2c51486790cfa)) (q (w 0x47c12689cb1a5e 0x17c33d83bf16ca 0x1e43c3411f886a 0x34bc1a388fb02a2) (w 0xcbc031830501c2 0x3da433c88c51226 0x17c21a811f067e 0x10fc09c813080c7))) (q (q (w 0xcc44b182370bde 0x3af45b286ad127a 0x19f433c8397167e 0x26b402f88b50696) (w 0x1e1c51b858100be 0x18c0d4878b1452 0x19f40c5813e80f3 0x28a403c833f16ca)) (q (w 0x17c03181a90f16 0x17c4b9817880c7 0x6741a880bc80f3 0x1e421a805f077e) (w 0x1d8c4a940e180c6 0x24246978347067e 0x47c0c882c0823f 0x19f440a89cd0e02)))) (q (q (q (w 0x25cc03c843501c2 0xec02f814700c6 0x19c34f406380a2 0x95402f867b077e) (w 0x95435180678306 0xd140a440798306 0xb9411882690786 0x19f440a89cd0582)) (q (w 0x12c0c1833f16ca 0x231203cc05f00f2 0x2ac33c894f2076 0x58c07c801d0206) (w 0x20544e6875d0792 0x9a45b2824d0cfa 0x1940de82311f32 0x1e4011842b05ca))) (q (q (w 0x95402f867b077e 0x3e2032c04b0306 0x1a8c00e8067028a 0x131c0ce84b7017a) (w 0x9540c1804b00ca 0xefc01d805100c6 0x6fc1ce401d80be 0x1c940c9403b8446)) (q (w 0x8a2028c0430122 0x169c4aa406383e6 0x1965b28115131e 0x19e0a982a51819) (w 0x23c408b8079867a 0x1cfc63a89331092 0x2461a387430f1a 0x912055c1fd0451))))) (q (q (q (q (w 0x4345a840e183e6 0x5d40eb867c821b 0xdd411441158996 0x3b408287ee823f) (w 0xc840c182e081db 0x60c7ed41058096 0x12c46283270022 0x416082898f077e)) (q (w 0x412010c1db0041 0xb92082c04b0b06 0x12c01081318306 0x60c12a81cc827f) (w 0x7e454b4145877e 0xce47a581479dae 0x2acc0ca83751226 0x13640c0898d1882))) (q (q (w 0x1a8c34f808b03ba 0x221c00e818304aa 0xefc0a28011020a 0x41609f88c5064e) (w 0x61428981dd01c1 0x7475085371882 0x1e3c3e8820f09b2 0x4da070c17b1fde)) (q (w 0x61423e86970d32 0x14ec00e858f1882 0x3f6c4bb84cb1d42 0x1f440708887018a) (w 0x83c7f780110f1e 0x5ec27c8327077e 0x1b446240e1820a 0xadc4bb413781c2)))) (q (q (q (w 0xc9c1a583591226 0xf1209fc10502f6 0x17dc03f41458616 0xddc489833915f6) (w 0x4fc00e814506ea 0x142c222842711f6 0x3844628137110e 0xc9c082834b02f6)) (q (w 0x109c47d407f8a02 0x13840888bb881c3 0x67a088c4c709ca 0x88433e80350996) (w 0xf0c3c587571452 0x17f403783750416 0x44425b82bb036a 0x441838fdd037a))) (q (q (w 0x25dc03688c5053a 0x4141a583bf018a 0x4600e807f064e 0x144c198823b004d) (w 0x8c12283751226 0x31040f981dd0452 0x134c33e8b51030a 0x160400e807f127a)) (q (w 0x64c39787870f6e 0xd2c7da878b1452 0x23140828173064e 0x9e4bb8011110e) (w 0x1be008815f110d 0x26343b681dd0d35 0x33c06c816c8223 0xf2c3c387b7097e))))))) (q (q (q (q (q (q (w 0xc9c1a582a50b32 0x414008888702e6 0x4de4bb806f004e 0x44600e807f0221) (w 0x4141938137039d 0x4440378011110e 0x1ac0e441378a26 0xdd405980130672)) (q (w 0x4e1ac82c31be6 0x4c47d81e10c91 0x9c03f80230116 0x740e78599026e) (w 0x1e1c4eb806f12ee 0xa941e5878b0e5e 0x4444381730222 0x4e19381050696))) (q (q (w 0x4c48982b701c1 0x221c0b9802712ee 0xc9c082834b0022 0x44137898e8023) (w 0x304c57481888027 0x278c271858f129e 0xd2c266819b14f6 0x2bc4c682a500be)) (q (w 0x5cc1938011131e 0x1e142314027820a 0xf2c3c6873f004e 0xd2c009888702e6) (w 0x2634152805f020a 0x263c1848327015e 0x263a009c9770022 0x912013c0110062)))) (q (q (q (w 0x48410e85270a42 0x30341cb835907f6 0x9c443801311f6 0x263c057898d054a) (w 0x4402f8105064e 0x263c02f819b12ee 0x83429340118022 0x2b3a009c2450452)) (q (w 0x44494831b0962 0x1b6418d8a87148e 0x6a013c0111252 0x93c04c406b819a) (w 0x1ee100807a80df 0x1fe26e8235096d 0x29a04ccc411189 0x9b43f740a7807a))) (q (q (w 0x357405a84f6819b 0x3863ae87011ab6 0x4160bf801f148d 0x18241ba8cab0401) (w 0x10ec47d811185f2 0x291c05980f1019e 0x86406f81eb020a 0x221c26c8175021a)) (q (w 0x231462082a1061a 0x24f416f81bd0042 0x2634008892906ca 0x202451b8027131e) (w 0x37e40a875d0e02 0x2a1c4bb809303a1 0xc0c47d8027131e 0x25da082c0111252))))) (q (q (q (q (w 0x41406f41219be6 0x146c4bb40df89f2 0x166c2ff800b0c5e 0x25da005c93d10b6) (w 0x26c402a800b135e 0x2e26c81750a6e 0x356c00580d104f9 0x5d462082a116a2)) (q (w 0x221c47d88c509b2 0x24a418c8303062e 0x2634013898f0022 0x1f4440a875d0e02) (w 0x37c408873f1026 0x2c05a841880ab 0xa8449e8d5b03e2 0x2e0ba84d9021a))) (q (q (w 0x3c43f780cf0221 0x23ec27380b3003e 0x5d410c81eb0016 0x6f4013898f09b2) (w 0xb7c01088c50542 0x2e008892906ca 0x2c00fc30d110d 0xb7c01088c51882)) (q (w 0x44494836500aa 0x28dc013898f131a 0x20543ae87011012 0x204439f88130fa2) (w 0x26433e400b81be 0x44494831700ab 0x19f204cc027131e 0x8402a40cf9882)))) (q (q (q (w 0x24a41b2809905be 0x2c013898f0022 0x7e26c801e8017 0x263c00889290016) (w 0x1db44e0400b804e 0x4449486dd0ca2 0x7c067400b8016 0x9c4c780111252)) (q (w 0x24a418b8208803f 0xb3c3f740218022 0x4449483190276 0x3443a4821880ab) (w 0x13dc5be829903e2 0x2d440d681c10166 0x29e07580a68133 0x2d405380a301e9))) (q (q (w 0x20244eb8d4f0242 0x1c0426c817516a2 0x221c462801f102a 0x263c005802100aa) (w 0x244a051c93d004e 0x1d7404c80a3019a 0x23ec00f88150e02 0x24a449e885b052a)) (q (w 0x221c0ba84d90022 0x8430088c500aa 0x9c4c7800b131a 0x2c128800b01da) (w 0x24a2005c0111252 0x41200fc011148e 0x12c00f800b04aa 0x24a41b282b30016)))))) (q (q (q (q (q (w 0x44c7e4400b8022 0x22c00a40118046 0x7e0ad808e802b 0x2a010c32102d5) (w 0x6449740238cf2 0x1560c1869e804f 0x22046c08b011a 0x19e4465408f818e)) (q (w 0x43c17b80e68133 0xd41e08163020e 0x8a4110822706ea 0x17cc4e6875d048a) (w 0x117c2ac84450fc2 0x14043a7810307ca 0x70c1a586030116 0x16a415580c501fa))) (q (q (w 0x1384091808d0016 0x28e19f8998806b 0x2c33c80350042 0x283428284b68043) (w 0x23fa01ac4dd088a 0x1e32053c9990f06 0xf402180370896 0xa740e18fed0796)) (q (w 0x37ea063c6030b52 0x1044a540cd89a2 0x5cc0058377181a 0x102067c29d000e) (w 0x2c06788f1023e 0x3fa068c00702e6 0x91416482d5044e 0x344280852b0452)))) (q (q (q (w 0x3461fd84df0d16 0x63416b845f096d 0x33c31b874f0a56 0x1a2c32884e90446) (w 0xb5c01a40cf89be 0x110c3a7852b0be6 0xfec1cb80d1019e 0xc9c26f86870d16)) (q (w 0x1944091808d0042 0x24041fd80ba806b 0x30344bd40bb853a 0xd405383fb072e) (w 0xc9c14e80bb015e 0x48c010808d000e 0x1e1406386d0806b 0xc9c1a58035014f))) (q (q (w 0x8400381730016 0x1c5a01ac08d0246 0x1bac389853d016a 0x92411d8239047a) (w 0x1d5c12d84550ab2 0x1e2c04487650fb2 0xf0402080750f12 0x86c1148375040e)) (q (w 0xd2c14e81c302e6 0x14f203ac6030b52 0x2dc64f825b0476 0x1d541bc8b9b0eca) (w 0x37a402084d1019a 0xd2c14e81c302e6 0x79407240898c06 0x13740c3807f044e))))) (q (q (q (q (w 0x63422f808912aa 0x2c4be80750be6 0x14043c188671286 0x19443a783fb072e) (w 0x250c03a897c80ff 0xa3c158407590ce 0x1d43598081051a 0x1e0c005865100fe)) (q (w 0x28c1fd83970e9e 0x29c00a80070f06 0x2c01a80150696 0x48c010800702e6) (w 0x860058679011a 0x2c0108099008e 0xd67df82e48043 0x118a03ac06d0041))) (q (q (w 0xb9203fc785024e 0xfec1cb40819cf2 0x1d4003808d00f2 0xcfc0458021041e) (w 0x1fa00ac123002a 0x83c00a853f0216 0x47c1e040158042 0x2c33c80148043)) (q (w 0x1d67a88076802b 0x1de47f82c312f5 0x1a747b585f30319 0x54690852a80f3) (w 0xce200ac01506ca 0x2bc47f405980b2 0x1c44030407f9202 0x1f64130855908aa)))) (q (q (q (w 0x1e2401e80370eca 0x266201bc1331766 0x99a01ec19b03ba 0x8cc63a880508f6) (w 0x2c0e189550bd2 0x68c1cb40618ca2 0x2734017837506ee 0xf941f785590fc2)) (q (w 0x139406184b705ca 0x22340ec890100c2 0x95402580550336 0xa7400a85a90c06) (w 0x2c19381c30246 0x95402a402f8306 0x19e40178061807a 0x3ec120402f8016))) (q (q (w 0x1c1c382876108ae 0x17bc02e81b1008a 0x9840f7865904ee 0x1d5c39f8c9f04b6) (w 0x1e3401285810eca 0x2ecc3c387890f16 0x70c14e83cb031e 0x180c2d4834b02f6)) (q (w 0xc9c01780150016 0x4e41f340458246 0x9140b083b7050e 0x240453a81f300c6) (w 0x4ac1ac839713e2 0x149c0fe824480bb 0x38c0d380638882 0xc9c4f8899900ba))))))))) (q (q (q (q (q (q (q (q (w 0x48c00a802f02f6 0x19e4022803d017e 0x51c02c402f8016 0x1160c181e11e96) (w 0x70c7be8181006d 0xde30185a90556 0xe5a00fc01f1dad 0xcac01b8345008a)) (q (w 0x15435182e10336 0x3a40c182550096 0xf842ac4037804e 0x1e2401287d9022e) (w 0xdc1a58a771fda 0xaac19381c30c06 0x540c0800b0b52 0x37ea012c02f004e))) (q (q (w 0x15f408084d7029e 0x8201bc0af0016 0x1d5c1ac878b00f2 0xdc53a8b69072e) (w 0x70c14e80150302 0x2bc005803d064e 0x33467c80408043 0xd6c4bd8101072e)) (q (w 0x23fc53d830909c6 0x540c080af0042 0xf419381c3053a 0xa7405440218016) (w 0x7f41038228806f 0x69c020c44100c6 0xe5c01b8901002a 0x844cc812b06b2)))) (q (q (q (w 0xf403083270696 0x8c0178027004a 0x9602388ca8043 0x1a72010c0230042) (w 0x1112017c1dd098a 0x71c1728235009a 0x10d40108097208e 0x60c025849e806f)) (q (w 0x7743a840458042 0x110424e8258808f 0x2aa026c69b0a16 0x1a6c02684411392) (w 0x1660368020809b 0x171c20781690099 0x3d46f9800f14d2 0xa4416187750e66))) (q (q (w 0x3641cb8bdb06ee 0x4ac0a98359099a 0xf405f853f0622 0x5ec1078095010e) (w 0x66c700400f8696 0x2234033853e809b 0x2cc6f9815280bb 0xd2c3a1878b0e5e)) (q (w 0x3c026888d0a7e 0x83c01b804500b2 0xd6404080150042 0x83c026805d072e) (w 0x840228059001e 0x2552026c037002a 0x31d202ec88d14a2 0x3e24048887d02ee))))) (q (q (q (q (w 0xd2c02e86511bee 0x8d41214061872e 0x1a2c14184c700c2 0x13402e831f0336) (w 0x840058059001e 0x11401b834b002a 0x8600581190046 0x4a201bc41f1331)) (q (w 0x23c5234045849e 0x4b2026c3171ef6 0x1e4009405980b6 0x540e88365038a) (w 0x2a045e140138042 0x255200ac11b077e 0x9ca02ec88d1efa 0x840e881ed0952))) (q (q (w 0x11cc27640138026 0x18612782b28043 0x4c02f81b90ac9 0x17c2b2803700c7) (w 0xc6c03740378026 0x2664009805f0aca 0x2d44019406780c6 0x1d943bd8733193e)) (q (w 0xe3403b876f0eea 0xce1a4833d05d2 0x139c03e85e71c51 0x25ec266803300fe) (w 0xd9404185fb00ae 0xc6c04a80cb014a 0x4c02f85651332 0x2c031833d0386)))) (q (q (q (w 0xdc05f806702ea 0xde1e688748067 0x21c408d8fd51165 0x8e011803280af) (w 0x4c00e84750249 0x134013401d8046 0x3e2011c01300be 0x3d2c1e98f3d08ce)) (q (w 0x363c1ba839701ba 0x4d4351888d1b1a 0x1d4157897d008a 0x9c127804b1a46) (w 0x1ca019c01300be 0xe8c06e802503ea 0x1d4019831b0046 0x2c127804b1a46))) (q (q (w 0x4c02f8027003a 0x4c02f802700c2 0xce1b285568047 0x116009805f004e) (w 0xf7c0cc8281048d 0xd940d083190a0e 0x28844be404d8dbe 0x114150800b0c06)) (q (w 0x17c01383650566 0x1c32030c013003a 0x10dc65480e10f82 0x36347208393072a) (w 0x146426680d902ea 0x180c186897d111a 0x219c4a18023081e 0x2c02285a90542)))))) (q (q (q (q (q (w 0x17c01383650566 0x18e0308013003a 0x139c02785e7042d 0x18403189010606) (w 0x13e009805f004e 0x138c01285df17e9 0x4c02f8027009e 0x16c684888280c3)) (q (w 0x395c4ef814b025e 0x1fe44018a211416 0xa8430186310356 0x4c00e800b0b52) (w 0x17c3b4802680b7 0x11d2031c04f0026 0x103c030806300b6 0x17c013841f0046))) (q (q (w 0x141a011c04f0026 0x1b7c18c804d0022 0xa84094805c8023 0x19402281c30c06) (w 0x2c011801d0ca2 0x4c02f802706ca 0x4c02f802708ea 0x17c32b8026803b)) (q (w 0x2c33c801d0026 0x3d6c035880e8017 0x2492009c3171ef6 0xd200ec9d707b6) (w 0x7ec7d2402386da 0x11b421b86ef0e9a 0x562a28014806b 0x2412022c33312a9)))) (q (q (q (w 0xd2026c8ed003a 0xd60b28171007e 0x24e2013c05f004d 0xc9a01fc8ef0126) (w 0x4c459400b8016 0x13e2aa800a8027 0x2a02dc1f70015 0x186025805f84be)) (q (w 0x18e005804b1fed 0x17a032c5c50015 0xec23c40678236 0x2a035c00b0ad2) (w 0x46c037cd37201e 0x1d62e9800a80e7 0x2a03bc5d70015 0x1754005407987e6))) (q (q (w 0x1fe2e8800a80fb 0x2a040c56b0015 0x158c00540838ad2 0x22630f800a810f) (w 0x2a046c5cf0015 0x79c005408f83a6 0x25e307800a8123 0x2a04ccb590015)) (q (w 0x37fc00540a39a82 0x29e6ba800a814b 0x2a054ce4d0015 0x39cc00540ab9cca) (w 0x2de508800a816b 0x2a05dce910015 0x28f400540bf88f2 0x31e52d800a8187))))) (q (q (q (q (w 0x2a065cff30015 0x338400540cd9e3a 0x346338800a819f 0x2a029c0530015) (w 0x193c00540dd9dbe 0x38615e800a81bf 0x2a071c6430015 0x2c4400540e58862)) (q (w 0x3ae23b800a81cf 0x2a076d0530015 0x150c00540f5885a 0x3ee15c800a81f3) (w 0x2a07fc1d50015 0x3ff4005410182de 0x416115800a8207 0x2a083c1bb0015))) (q (q (w 0xf44005410b9e22 0x4460d7800a821f 0x3e4a089c63d0015 0x84c0054117809e) (w 0x47e17a800a8233 0x2a090c6830015 0x3bc005412383d2 0x496774800a81df)) (q (w 0x2a04fc09f0015 0x59c00541278406 0x4ae7ab800a8253 0x2a050c0a10015) (w 0x1a4005412d9642 0x4be511800a80d3 0x8ba099c6330015 0x554005404f809e)))) (q (q (q (w 0xcf448682da8017 0x1fc04a4135921a 0x4de7bd800880ff 0x3d40438097017d) (w 0x20a071c23101c6 0x3e44bd40839916 0xa841f280828273 0x2304028c48700a2)) (q (w 0x204439f81391296 0x3e409a80930cfa 0x2034028408381d6 0x22cc47888ff0326) (w 0x4d44d483270106 0xdc07180eb01f2 0x25c222408381c2 0x6a4173805481d7))) (q (q (w 0x247c1c187030f0e 0x12c09841399296 0xe401a4131839e 0x8d41c980f3035a) (w 0x36438180b30096 0x2494421801d0046 0x20544eb87010262 0x4e42d88b711012)) (q (w 0x3d404a8099026e 0x67419f8501041e 0x12c171401d80ca 0x24b448b8159181a) (w 0x2022011c33d12f6 0x8c098867d009a 0x7409a832b1fea 0x194003819d067e))))))) (q (q (q (q (q (q (w 0x760418475064e 0x23fc47685b10261 0xcfc193801d11e2 0x11d40038065033a) (w 0x43a00ec0e10106 0x5d40564023816e 0xb94059804b0192 0x7144cc897d0a32)) (q (w 0x255402184d706ca 0xd60a680330046 0x2bc43ad800d12f9 0xd40de805d1942) (w 0x1a4150802312aa 0x2404193803306ca 0x5340e28999111a 0x2dc05c400d803a))) (q (q (w 0x3600e814d001a 0x13a00ec0a3021d 0x2a011c1d106ca 0x3a8404e400b83ba) (w 0x26a4011892d0656 0x25409a833d064e 0x47a00ec01d0016 0xd60e8802386ca)) (q (w 0xd445b8051123d 0x4d409888110e7e 0x4d433e80e10ca2 0xc9c4d4806501c6) (w 0x2bc200ec01d0ca2 0x3a8412982550306 0x21e4438888b090e 0x38c005813510fa)))) (q (q (q (w 0x26a40328071064e 0x28c3a7401d803a 0x73c08240398116 0x4d401c847500aa) (w 0x14ac19f850101c6 0x1d3c0848065033a 0x22407540398116 0x13604581328097)) (q (w 0x257a028c00d003a 0x1560e883650216 0x1ac405b808b0e9d 0xcac031834b12fa) (w 0x26641508055125e 0x255400588cb0086 0x34032832701c6 0x2e028888d1202))) (q (q (w 0x36005803f1285 0x24742d883830915 0x2504499819d1272 0x3419f806508ea) (w 0x2c43d894311de 0x3400e8038801b 0x2e005894310f6 0x41c006c0e101f1)) (q (w 0x12c005801d824e 0x76025801c8017 0x37a01cc611018d 0x1a34175802d0be6) (w 0x3941878ce51f16 0x1a1c3428038805b 0x39407d802d0db2 0x3fc343402d8016))))) (q (q (q (q (w 0x39401680270336 0xc34005c00b0cf6 0x379c2658116805b 0x9541a181051772) (w 0x564025869b0d3a 0x4f4006824d026a 0xc9c005806500da 0x5c47b400d805a)) (q (w 0x19f41738397099e 0x40843c3878b1452 0xd640c1811b2016 0x24095813303be) (w 0x8cc0718135018a 0x138419f8065019e 0xc9c005800d0a02 0x25c01d4009805a))) (q (q (w 0x384044806a801b 0x2c036800d088a 0x24032800d8466 0x5340064009803a) (w 0x2400580650242 0x3945254009803a 0x6a004c00b0012 0x2e18c80910182)) (q (w 0x363e982c7102d 0x2200bc0890e35 0x93c037401b9d82 0xb658180d0803b) (w 0x25ec47f80931331 0xee1b280608073 0x1cfc69380850cb9 0x202440a88110e02)))) (q (q (q (w 0x18c40ba84d90cfa 0xdc01fc0090b32 0xde01c813d0542 0x38a401cc2a1007d) (w 0x139c03980bb059a 0x37419380370606 0xd401d81c506ca 0xc26680d2806f)) (q (w 0x1cb43a983950726 0x7d44be903d1b1a 0x1a402a894310ce 0x7144cc80330542) (w 0xd940308175064e 0x2ec10b40038012 0xc480830309ce 0x11d401b888d06ca))) (q (q (w 0x2b040164003861a 0x240018a4500ea 0xb678c89988007 0x17fc15380211955) (w 0x121c135865d0c0a 0x22ec00486310742 0x2431890710002 0x328c0a08e2a8043)) (q (w 0x17fc1538cab0992 0x406432e809b0c0a 0x18c41d0848704d6 0x2fc04040338012) (w 0xee0858156806f 0x252a021c56f12f9 0xcfc4bd40518006 0xc0e2895280ab)))))) (q (q (q (q (q (w 0xc0e2819680bb 0x71408c40638012 0x48a031c06306ca 0x194400180a501b6) (w 0x196004867b00c6 0x204451b873f0041 0x22e44388b711012 0x14403280a51066)) (q (w 0xac2cc80030126 0x29a010c00900c6 0x27040858d050142 0x6c1b286df002e) (w 0x67433e8809146e 0xc0158021000e 0x8600480630b32 0x270436f80330245))) (q (q (w 0x1d043e8873f01de 0x20244098811146e 0x4c107819301b6 0x312c47888ef10ea) (w 0xc33d85990042 0x2403186310ca2 0x4c05280248027 0xefc02280228043)) (q (w 0xad46fe40238006 0x18c444683270542 0xe5a015c00903ea 0x1fe451b801b04c6) (w 0xc6c15080bb1bfa 0x8c1b2802b064e 0x19d200dc0090c62 0x8e00183bf008a)))) (q (q (q (w 0x275c8198571072d 0xa8401189a30ea6 0x7d400d800701ee 0x2400980630042) (w 0x2a1c0858f62800f 0x1c48086d906ca 0x4e00a80078026 0xd9400580bb101d)) (q (w 0x18c31880130002 0x600480070632 0x3a401280fb02f9 0x4405d80488027) (w 0x194400183650016 0x83c07e831900c6 0x2400380010026 0x3440d4001806a))) (q (q (w 0x2ec0de8091038a 0xc00e824f1a6e 0x1e000830300b6 0x22ec43e803900b9) (w 0x4181805b0006 0xb1c4414007800e 0x1c71481431e12 0x139c14a80bb037a)) (q (w 0x16c0e28365014a 0x2400180010606 0x25540e2802c800f 0xe0048003000e) (w 0x44c67240078db2 0xc340008003000e 0x1e0668fdc8007 0x1ea005c00303a1))))) (q (q (q (q (w 0xc000800b06ca 0x954081400188ea 0x4140ae40038306 0x454492400b8656) (w 0x401385a109f2 0x77c3a8400d8012 0x22dc001800d0206 0x405e8027016a)) (q (w 0x4047cc8036801b 0x14ea008c23100fe 0x1f446e88e87023a 0x22ec14982a3139a) (w 0x205440988331172 0x121433e8ea11772 0x142c22285eb0196 0x9c0c084d909f2))) (q (q (w 0x2d4001834b1f32 0x24193800d017a 0x168475040138002 0x4c081811b002b) (w 0x3405a83270006 0x2405e802709b2 0x182001c33f0002 0x12c22e400d8306)) (q (w 0x67448f8033020a 0x24742cc80bd01ba 0x202451b88110e7e 0x9c40987d10e82) (w 0x241938003125a 0x3740ce867d0002 0xc4968599017a 0x4e0048001004e)))) (q (q (q (w 0x43a781df08b9 0x4013804b0037 0x4c45b8159007e 0xc05e8027125a) (w 0x4e0008327001a 0x2b6c26c84d300a9 0x2419e81590b42 0x13d402c401d8002)) (q (w 0x1e7406a847109e6 0x1964201844f0bfe 0xa42ba8cf50cba 0x28dc39d873f20a2) (w 0x1e341c2838713be 0x134c52687870f12 0x2f3c5e583cb09b6 0x743188599054a))) (q (q (w 0xc9c00981730696 0x9c05e8003001a 0x248a001c0010012 0x644978d0d020a) (w 0x2492009c0030002 0x19f440988ed0ade 0x37448f84d90b32 0x240008019125e)) (q (w 0x2c497401d884e 0x166a005c0010032 0x28a440485f10366 0x78400f40218012) (w 0x34c010890506da 0x210c48e8925135e 0x26c440a87010ca2 0x5d408688130fa2)))))))) (q (q (q (q (q (w 0x24bc26c85990cfa 0x2c00080090032 0x3400e88b7064e 0x443c80130006) (w 0x24bc075801a8017 0xc54680170032 0x202005c00b0002 0x14a009c07900ee)) (q (w 0x54004401781fe 0x663508008802b 0x44001811b005d 0xc9c00a8019067a) (w 0x46006800b09b2 0x222c0808551008d 0x21f42cf8de7054a 0xc9c1a5800301ba))) (q (q (w 0x24008800b001a 0x21c44d480148033 0x3400883270032 0xc02640118016) (w 0x3a008c011002b 0x194400683270006 0x5c00080110016 0x5e004808d148a)) (q (w 0x4411880b70025 0x1cc47e883968027 0xc9c00589010656 0x40048011004a) (w 0x6600880b7020e 0x35c2cd85ff14c1 0x2cc10b80f1035a 0x940348b510032)))) (q (q (q (w 0x25f406989af0026 0x1cbc39f87d11362 0x1d0c3c5878d0f1e 0x60400b8999054a) (w 0xd2c008894310ce 0x240058327001a 0x1d0c021878e8027 0xc107853f001e)) (q (w 0x2c193800d0696 0x24008801312aa 0x104480400f8002 0x11c390839714ea) (w 0x4400181dd1f32 0x240058181064e 0x268c1b98b72802f 0x1d5c3d0873f0033))) (q (q (w 0x26643a1878b0f1a 0x3c012829d002e 0x341a5801312aa 0x2419380110016) (w 0x2a403e8124801f 0x8d2009c231063e 0x5e0888075025a 0x29d447f80e11b21)) (q (w 0xf40278359072e 0x2bc193800b0006 0x240088013004a 0x23c41ac864c8037) (w 0xc9c0058d9105ca 0x4c01280e10012 0x1cfc00c80170022 0x1e2c3c687570f42))))) (q (q (q (q (w 0xd2c0c0801b145e 0x2bc1938269001a 0x2c0088013004a 0x4ba007c009001e) (w 0x3c11a808f0096 0x1334008897c801f 0x5c4a54013801e 0x3c26b84cd0026)) (q (w 0x46c3988876801f 0x47c055887506b2 0x2c001819b000a 0x24008888d064e) (w 0x3a4001c015001e 0xc18e8128800b 0x1e00380028017 0x39a007c0310005))) (q (q (w 0x17a008c00309ca 0x400180c5020a 0xe0c05882be8027 0xec45d81dd09aa) (w 0x3e6402b811b0196 0x34062833d0016 0xc0048013064e 0x32c4bd4005800a)) (q (w 0x379c26580a31296 0x142d0829d1d42 0xc9c00680130696 0x27c03340058012) (w 0x22ea00ac003018a 0x16640628de70b06 0x4c152800d0696 0xc00a8005064e)))) (q (q (q (w 0x38406140158012 0x314008805f0d32 0x379c265894b0006 0xd2c15280151d42) (w 0x3400285990026 0x4a2002c009064e 0xc00280c514fe 0xe5c1ac805e8027)) (q (w 0x4c003890114ea 0xc9c002892f02f6 0x2400780c5001a 0x19a000c0030002) (w 0x1600180c50016 0x3b400880db010d 0x83c19f85010146 0x4062800f000a))) (q (w 0xa002c0030012 0x12c043400780da 0x140400880db01c2 0x3140028651000e) (w 0xc0048001001e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h64 h73 h90 h105 h107 h109 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,Z1773,Z2765⟩,⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2023,Z3096⟩,⟨⟨Z587,Z4047,Z587,Z587⟩,(R (R Z1393 u89 89) u123 123),(R u126 (R u106 Z2367 106) 126),Z3339⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1559,Z2639,Z3599⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),Z1847,(R u126 Z2797 126)⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1195,Z2061,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z659,Z4068,Z659,Z659⟩,(R u90 Z1436 90),Z2401,Z3401⟩,⟨Z803,Z1584,Z2656,Z3654⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,(R Z1049 u5 5),(R u101 Z1889 101),Z2834⟩,⟨⟨(R u90 Z480 90),(R Z3991 u107 107),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1221,(R (R Z2194 u41 41) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4095,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1499 u89 89) u125 125),Z2467,Z3467⟩,⟨Z876,(R Z1627 u28 28),Z2678,Z3724⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3930,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1102,(R u101 Z1937 101),Z2887⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u106 Z2262 106),Z3307⟩,⟨⟨(R u71 Z751 71),Z4120,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u90 Z1537 90),(R (R Z2588 u113 113) u122 122),Z3519⟩,⟨(R u90 Z907 90),(R u37 (R u1 Z1666 1) 37),Z2695,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R (R Z1813 u97 97) u107 107),Z2780⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u71 Z1171 71),Z2029,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z595,Z4053,Z595,Z595⟩,(R u90 Z1424 90),(R u126 Z2371 126),Z3353⟩,⟨⟨Z787,Z4152,Z787,Z787⟩,Z1564,(R (R Z2644 u113 113) u123 123),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,Z1864,Z2806⟩,⟨⟨(R u71 Z370 71),Z3975,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1199,(R u106 (R u105 Z2148 105) 106),Z3231⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1440,(R (R Z2434 u107 107) u109 109),Z3424⟩,⟨Z808,Z1589,Z2660,Z3661⟩⟩,⟨⟨⟨Z181,Z3915,Z181,Z181⟩,Z1058,Z1905,Z2853⟩,⟨⟨(R u106 Z484 106),Z3995,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1227,Z2228,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z723 7),Z4104,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1508,Z2482,Z3488⟩,⟨Z891,(R (R Z1631 u28 28) u64 64),Z2682,Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3934,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1121,Z1957,Z2897⟩,⟨⟨Z546,Z4016,Z546,Z546⟩,Z1341,Z2266,Z3315⟩,⟨⟨Z762,Z4124,Z762,Z762⟩,(R u126 Z1541 126),(R (R Z2592 u113 113) u122 122),Z3545⟩,⟨Z913,Z1728,Z2699,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,Z977,Z1825,Z2786⟩,⟨⟨(R u7 Z342 7),Z3960,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2034,(R Z3104 u122 122)⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,Z1428,(R u126 Z2375 126),Z3375⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,Z1569,Z2648,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,Z1868,Z2811⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3980,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1203,(R u106 Z2156 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z685,Z4078,Z685,Z685⟩,(R (R Z1469 u25 25) u61 61),Z2450,Z3436⟩,⟨(R u1 Z823 1),Z1595,Z2664,Z3689⟩⟩,⟨⟨⟨Z187,Z3919,Z187,Z187⟩,(R Z1072 u69 69),(R u37 Z1909 37),Z2859⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,Z1232,Z2232,Z3298⟩,⟨⟨(R u71 Z736 71),Z4109,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1528,Z2486,Z3505⟩,⟨Z897,Z1650,Z2686,Z3762⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3940,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z2908⟩,⟨⟨(R Z569 u28 28),Z4038,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2274 u107 107),Z3321⟩,⟨⟨Z769,Z4130,Z769,Z769⟩,(R u126 (R u90 Z1545 90) 126),Z2604,Z3575⟩,⟨Z922,Z1750,(R (R Z2722 u49 49) u61 61),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z992 u28 28),Z1842,Z2792⟩,⟨⟨(R u71 Z361 71),Z3965,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1189,Z2054,(R u126 Z3204 126)⟩,⟨⟨Z628,Z4062,Z628,Z628⟩,(R u90 Z1432 90),Z2388,Z3386⟩,⟨⟨Z798,Z4162,Z798,Z798⟩,Z1580,Z2652,Z3644⟩⟩,⟨⟨⟨Z156,Z3902,Z156,Z156⟩,Z1025,(R u37 Z1879 37),Z2824⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z3985,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,Z1213,Z2177,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z703,(R Z4087 u107 107),Z703,Z703⟩,(R (R Z1495 u89 89) u125 125),(R Z2460 u64 64),Z3446⟩,⟨(R u65 Z849 65),Z1603,Z2674,Z3718⟩⟩,⟨⟨⟨Z247,Z3926,Z247,Z247⟩,Z1087,(R u101 Z1932 101),(R Z2881 u64 64)⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,(R u90 Z1328 90),Z2242,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z745 71),(R Z4116 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 (R u90 Z1533 90) 126),(R Z2564 u49 49),Z3512⟩,⟨Z903,Z1655,Z2690,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3945,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,(R Z1388 u89 89),Z2329,Z3327⟩,⟨⟨Z773,(R Z4142 u107 107),Z773,Z773⟩,Z1555,(R (R Z2618 u49 49) u59 59),Z3589⟩,⟨Z935,(R u106 Z1755 106),(R (R Z2748 u113 113) u125 125),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3831,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z1787,Z2766⟩,⟨⟨(R u71 Z331 71),(R Z3952 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1165 71),Z2025,Z3097⟩,⟨⟨Z591,Z4049,Z591,Z591⟩,(R u90 Z1421 90),(R u106 Z2368 106),Z3341⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1560,(R (R Z2641 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z998,Z1853,Z2798⟩,⟨⟨(R u71 Z367 71),(R Z3972 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1196,(R u106 (R u105 Z2144 105) 106),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z664,Z4069,Z664,Z664⟩,Z1437,Z2404,Z3403⟩,⟨Z804,Z1585,Z2657,Z3656⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,Z1051,(R u101 Z1892 101),Z2837⟩,⟨⟨(R u106 Z481 106),Z3992,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1222,(R Z2195 u59 59),(R u126 Z3291 126)⟩,⟨⟨(R u7 Z714 7),Z4097,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1500,Z2468,Z3469⟩,⟨Z877,(R (R Z1628 u28 28) u64 64),Z2679,Z3735⟩⟩,⟨⟨⟨Z290,Z3931,Z290,Z290⟩,Z1106,(R u101 Z1938 101),Z2888⟩,⟨⟨Z525,Z4012,Z525,Z525⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u106 Z2263 106),Z3308⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,(R u90 Z1538 90),(R (R Z2589 u113 113) u122 122),Z3524⟩,⟨(R u90 Z908 90),(R u37 (R u1 Z1672 1) 37),Z2696,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3859,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z966,(R Z1814 u97 97),(R u126 Z2781 126)⟩,⟨⟨(R u7 Z339 7),Z3956,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2030,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,Z1425,(R u126 (R u106 Z2372 106) 126),Z3359⟩,⟨⟨Z788,Z4153,Z788,Z788⟩,Z1565,(R Z2645 u123 123),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,Z1865,Z2807⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,Z1200,(R u106 (R u105 Z2150 105) 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z675,Z4074,Z675,Z675⟩,Z1445,Z2435,Z3430⟩,⟨Z809,Z1591,Z2661,Z3663⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,Z1060,(R u37 Z1906 37),Z2855⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z3996,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1228,Z2229,Z3295⟩,⟨⟨(R u7 Z725 7),(R Z4106 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1514,Z2483,Z3489⟩,⟨(R u90 Z892 90),(R (R Z1632 u28 28) u64 64),Z2683,Z3758⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3937,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1123,Z1958,Z2898⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,Z1358,Z2267,Z3317⟩,⟨⟨Z764,Z4125,Z764,Z764⟩,(R u126 Z1542 126),(R Z2593 u122 122),Z3550⟩,⟨Z917,(R Z1734 u42 42),Z2700,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z1831,(R u126 Z2788 126)⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,Z2048,(R u126 Z3198 126)⟩,⟨⟨Z605,Z4059,Z605,Z605⟩,Z1429,Z2382,Z3382⟩,⟨⟨Z795,Z4158,Z795,Z795⟩,Z1571,Z2649,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,Z1869,Z2813⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,Z1206,(R u106 Z2158 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z687,Z4079,Z687,Z687⟩,(R (R Z1470 u25 25) u61 61),(R Z2456 u64 64),Z3437⟩,⟨(R (R Z833 u25 25) u49 49),Z1597,Z2665,Z3691⟩⟩,⟨⟨⟨Z188,Z3920,Z188,Z188⟩,(R Z1073 u69 69),(R u37 Z1910 37),Z2862⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1233,Z2233,Z3300⟩,⟨⟨(R u71 Z739 71),Z4110,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u126 Z1530 126),Z2487,Z3508⟩,⟨(R u90 Z899 90),Z1651,Z2687,Z3763⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z2909⟩,⟨⟨(R Z570 u28 28),Z4039,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3322⟩,⟨⟨Z770,Z4131,Z770,Z770⟩,(R u126 Z1546 126),Z2613,Z3577⟩,⟨Z924,(R u106 Z1752 106),(R u101 Z2729 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z993,Z1843,(R u126 Z2793 126)⟩,⟨⟨(R u71 Z362 71),Z3966,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,Z2055,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4064,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u90 Z1433 90),Z2389,Z3388⟩,⟨⟨Z799,Z4164,Z799,Z799⟩,Z1581,Z2653,Z3645⟩⟩,⟨⟨⟨Z157,Z3905,Z157,Z157⟩,Z1028,(R u37 Z1880 37),Z2829⟩,⟨⟨Z477,Z3987,Z477,Z477⟩,Z1215,Z2188,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z704,Z4089,Z704,Z704⟩,(R (R Z1496 u89 89) u125 125),(R Z2461 u64 64),Z3452⟩,⟨(R (R Z859 u89 89) u113 113),Z1604,Z2675,Z3719⟩⟩,⟨⟨⟨Z261,Z3927,Z261,Z261⟩,Z1098,(R u101 Z1933 101),Z2882⟩,⟨⟨Z509,Z4007,Z509,Z509⟩,(R u90 Z1331 90),Z2243,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z746 71),(R Z4117 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1534,Z2579,Z3514⟩,⟨(R u90 Z904 90),Z1656,Z2691,Z3778⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3946,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),Z3052⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,(R (R Z1389 u89 89) u123 123),Z2333,Z3328⟩,⟨⟨Z774,(R Z4143 u107 107),Z774,Z774⟩,Z1556,(R Z2619 u59 59),Z3591⟩,⟨Z940,(R u106 Z1758 106),Z2753,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z1788,Z2769⟩,⟨⟨(R u71 Z332 71),Z3953,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1167 71),Z2026,Z3098⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,(R u90 Z1422 90),(R u126 Z2369 126),Z3351⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1562,(R (R Z2642 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,Z1859,(R u126 Z2799 126)⟩,⟨⟨(R u71 Z368 71),Z3973,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1197,(R u106 (R u105 Z2145 105) 106),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z666,(R Z4071 u107 107),Z666,Z666⟩,Z1438,Z2418,Z3410⟩,⟨Z805,Z1586,Z2658,Z3658⟩⟩,⟨⟨⟨Z163,Z3910,Z163,Z163⟩,Z1054,(R u101 Z1896 101),Z2839⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z3993,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1224,(R (R Z2196 u41 41) u59 59),(R u126 Z3292 126)⟩,⟨⟨(R u7 Z720 7),Z4101,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1502,Z2470,Z3472⟩,⟨Z880,(R (R Z1629 u28 28) u64 64),Z2680,Z3742⟩⟩,⟨⟨⟨Z291,Z3932,Z291,Z291⟩,Z1109,(R u101 Z1939 101),Z2890⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4013,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u106 Z2264 106),Z3309⟩,⟨⟨Z759,Z4122,Z759,Z759⟩,(R u126 (R u90 Z1539 90) 126),(R Z2590 u113 113),Z3528⟩,⟨Z909,Z1712,Z2697,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,Z969,(R (R Z1817 u97 97) u107 107),Z2783⟩,⟨⟨(R u7 Z340 7),Z3957,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),Z2031,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z597,Z4055,Z597,Z597⟩,Z1426,(R u106 Z2373 106),Z3372⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,Z1566,(R (R Z2646 u113 113) u123 123),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,Z1866,Z2808⟩,⟨⟨(R u1 Z389 1),Z3977,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1201,(R u106 (R u105 Z2152 105) 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z676,Z4075,Z676,Z676⟩,Z1447,Z2437,Z3432⟩,⟨Z811,Z1592,Z2662,Z3665⟩⟩,⟨⟨⟨Z183,Z3917,Z183,Z183⟩,Z1064,(R u37 Z1907 37),Z2856⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z3998,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1229,Z2230,Z3296⟩,⟨⟨Z728,Z4107,Z728,Z728⟩,(R (R Z1523 u26 26) u62 62),Z2484,Z3501⟩,⟨Z894,Z1639,Z2684,Z3760⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3938,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1124,(R u37 (R u7 Z1962 7) 37),Z2906⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2268,Z3318⟩,⟨⟨Z765,Z4126,Z765,Z765⟩,(R u90 Z1543 90),Z2594,Z3572⟩,⟨Z919,(R Z1737 u42 42),(R u37 Z2703 37),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,Z1836,(R u126 Z2790 126)⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,Z2049,(R u126 Z3199 126)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,Z1430,Z2383,Z3384⟩,⟨⟨Z796,Z4159,Z796,Z796⟩,Z1572,Z2650,Z3632⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z1021,Z1870,Z2815⟩,⟨⟨Z441,Z3983,Z441,Z441⟩,Z1210,(R u106 Z2161 106),Z3257⟩,⟨⟨Z690,Z4081,Z690,Z690⟩,(R (R Z1472 u25 25) u61 61),Z2457,Z3439⟩,⟨(R u65 Z840 65),Z1598,Z2666,Z3696⟩⟩,⟨⟨⟨Z189,(R Z3923 u107 107),Z189,Z189⟩,(R Z1075 u69 69),(R u37 Z1912 37),Z2865⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,(R u90 Z1325 90),Z2240,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z740 71),Z4111,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1531 90),Z2541,Z3509⟩,⟨(R u90 Z901 90),Z1653,Z2688,Z3764⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3943,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1141 7),(R u101 (R u71 Z1988 71) 101),Z2910⟩,⟨⟨(R Z571 u28 28),Z4040,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1372,(R u37 Z2291 37),Z3324⟩,⟨⟨Z771,(R Z4140 u107 107),Z771,Z771⟩,Z1553,(R (R Z2615 u49 49) u59 59),Z3578⟩,⟨Z926,(R u106 Z1753 106),(R u101 Z2736 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z994 u28 28),Z1844,(R u126 Z2794 126)⟩,⟨⟨(R u71 Z364 71),Z3968,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1193,Z2059,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4065,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R u90 Z1434 90),Z2392,Z3390⟩,⟨⟨Z801,Z4166,Z801,Z801⟩,Z1582,Z2654,Z3651⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,Z1032,(R u37 Z1885 37),Z2830⟩,⟨⟨(R u90 Z478 90),Z3988,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1217,(R (R Z2191 u41 41) u59 59),(R Z3261 u125 125)⟩,⟨⟨Z705,Z4091,Z705,Z705⟩,(R Z1497 u125 125),Z2464,Z3463⟩,⟨Z864,Z1605,Z2676,Z3721⟩⟩,⟨⟨⟨Z264,Z3928,Z264,Z264⟩,Z1099,(R u101 Z1934 101),(R Z2884 u64 64)⟩,⟨⟨Z512,(R Z4009 u107 107),Z512,Z512⟩,(R u90 (R Z1335 u89 89) 90),(R u106 Z2260 106),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z748 71),Z4118,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u126 Z1535 126),Z2580,Z3515⟩,⟨(R u90 Z905 90),Z1657,Z2692,Z3780⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3948,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),Z2011,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z583,Z4045,Z583,Z583⟩,(R (R Z1390 u89 89) u123 123),Z2344,Z3333⟩,⟨⟨Z775,(R Z4144 u107 107),Z775,Z775⟩,Z1557,Z2627,Z3593⟩,⟨Z943,(R Z1761 u97 97),Z2754,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z961,Z1791,Z2772⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),Z2028,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z594,Z4051,Z594,Z594⟩,(R u90 Z1423 90),Z2370,Z3352⟩,⟨⟨Z780,Z4150,Z780,Z780⟩,Z1563,(R Z2643 u113 113),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,Z1860,Z2802⟩,⟨⟨(R u71 Z369 71),Z3974,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1198,(R u106 (R u105 Z2147 105) 106),Z3211⟩,⟨⟨Z670,Z4072,Z670,Z670⟩,Z1439,(R (R Z2430 u107 107) u109 109),Z3413⟩,⟨Z806,Z1588,Z2659,Z3660⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,Z1056,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2843⟩,⟨⟨(R u90 Z483 90),Z3994,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1226,Z2223,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z722 7),Z4103,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1503,Z2480,Z3477⟩,⟨(R Z889 u26 26),(R Z1630 u64 64),Z2681,Z3754⟩⟩,⟨⟨⟨Z293,Z3933,Z293,Z293⟩,Z1112,(R u101 Z1941 101),Z2896⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4014,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R u90 Z1340 90) u122 122),(R u106 Z2265 106),Z3310⟩,⟨⟨Z761,Z4123,Z761,Z761⟩,Z1540,(R (R Z2591 u113 113) u122 122),Z3534⟩,⟨(R u90 Z910 90),Z1724,Z2698,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,Z1818,(R u126 Z2784 126)⟩,⟨⟨(R u7 Z341 7),Z3959,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2033,(R Z3103 u123 123)⟩,⟨⟨Z598,(R Z4057 u107 107),Z598,Z598⟩,Z1427,(R u126 (R u106 Z2374 106) 126),Z3373⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,Z1568,Z2647,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,Z1867,Z2810⟩,⟨⟨(R u1 Z392 1),Z3979,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1202,(R u106 Z2154 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z679,Z4076,Z679,Z679⟩,Z1461,Z2444,Z3434⟩,⟨(R u1 Z814 1),Z1594,Z2663,Z3666⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,Z1067,(R u37 Z1908 37),Z2858⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,Z1231,Z2231,Z3297⟩,⟨⟨(R u71 Z733 71),Z4108,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u90 Z1527 90),Z2485,Z3503⟩,⟨(R u90 Z895 90),Z1645,Z2685,Z3761⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1126,(R u37 (R u7 Z1971 7) 37),Z2907⟩,⟨⟨Z564,Z4036,Z564,Z564⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2269,Z3319⟩,⟨⟨Z768,Z4127,Z768,Z768⟩,(R u126 (R u90 Z1544 90) 126),Z2601,Z3574⟩,⟨Z921,(R u106 Z1749 106),(R u37 Z2716 37),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z991 u28 28),Z1839,Z2791⟩,⟨⟨Z360,Z3964,Z360,Z360⟩,Z1187,Z2051,(R u126 Z3200 126)⟩,⟨⟨(R Z621 u5 5),Z4061,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1431 90),Z2385,Z3385⟩,⟨⟨Z797,Z4161,Z797,Z797⟩,Z1577,Z2651,Z3635⟩⟩,⟨⟨⟨Z155,Z3901,Z155,Z155⟩,Z1023,(R u37 Z1873 37),Z2817⟩,⟨⟨Z451,Z3984,Z451,Z451⟩,Z1212,(R (R u106 Z2169 106) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z701,Z4082,Z701,Z701⟩,(R (R Z1473 u25 25) u61 61),(R Z2458 u64 64),Z3443⟩,⟨(R u65 Z843 65),Z1600,Z2667,Z3716⟩⟩,⟨⟨⟨Z190,(R Z3924 u107 107),Z190,Z190⟩,Z1076,(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨Z500,Z4005,Z500,Z500⟩,(R u90 Z1326 90),Z2241,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z742 71),Z4113,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1532 90),Z2560,Z3510⟩,⟨Z902,Z1654,Z2689,Z3775⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3944,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1997 71) 101),Z2911⟩,⟨⟨(R Z572 u28 28),(R Z4042 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1373,(R (R Z2299 u41 41) u61 61),Z3325⟩,⟨⟨Z772,(R Z4141 u107 107),Z772,Z772⟩,Z1554,(R (R Z2616 u49 49) u59 59),Z3579⟩,⟨Z932,Z1754,(R u101 Z2742 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z995 u28 28),Z1845,(R u126 Z2796 126)⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2060,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z652,Z4067,Z652,Z652⟩,(R u90 Z1435 90),Z2394,Z3397⟩,⟨Z802,Z1583,Z2655,Z3652⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),Z2833⟩,⟨⟨(R u106 Z479 106),Z3989,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1219,(R (R Z2193 u41 41) u59 59),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z707 7),Z4093,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1498 u89 89) u125 125),Z2465,Z3465⟩,⟨Z865,Z1606,Z2677,Z3722⟩⟩,⟨⟨⟨Z267,Z3929,Z267,Z267⟩,Z1100,(R u101 Z1936 101),(R Z2885 u64 64)⟩,⟨⟨Z515,Z4010,Z515,Z515⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R u106 Z2261 106),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z749 71),Z4119,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u126 Z1536 126),Z2586,Z3517⟩,⟨Z906,Z1658,Z2693,Z3782⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3949,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),Z2022,Z3095⟩,⟨⟨Z584,Z4046,Z584,Z584⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2354 u42 42) u62 62),Z3335⟩,⟨⟨Z776,(R Z4146 u107 107),Z776,Z776⟩,Z1558,Z2630,Z3596⟩,⟨Z945,Z1765,Z2757,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
