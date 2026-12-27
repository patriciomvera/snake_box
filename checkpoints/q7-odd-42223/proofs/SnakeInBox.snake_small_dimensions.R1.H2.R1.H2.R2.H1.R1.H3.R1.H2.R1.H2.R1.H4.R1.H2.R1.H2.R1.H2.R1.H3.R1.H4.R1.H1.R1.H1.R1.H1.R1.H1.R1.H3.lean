import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2461467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274879016) (lf 57349) (lf 57349)) (lf 1417261) (lf 53331750363153) (lf 14093884496544902398014)) (node (node (lf 1695889) (lf 1695811) (lf 1695889) (lf 1695889)) (lf 132504104607889) (lf 1585320401457348640) (lf 3309867)) (node (lf 120409073868947) (lf 8389091381) (lf 1941613) (lf 3440993)) (node (lf 55528357437477) (lf 55531042054213) (lf 1085498367919390896) (lf 12885426183))) (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 12544308438262509879316) (lf 3293443)) (node (node (lf 14027202705) (lf 17047249022) (lf 14027202705) (lf 14027202705)) (lf 1466515) (lf 1876069) (lf 3277117)) (node (lf 2214846487) (lf 1564735) (lf 130307900350637) (lf 3359083)) (node (lf 99517145063557) (lf 1477220814650114056) (lf 111830139851395718072385586) (lf 15436144742))) (node (node (node (lf 188423) (lf 12080283700) (lf 188423) (lf 188423)) (lf 12819226791) (lf 14832853147) (lf 3244303)) (node (node (lf 29138736029701) (lf 15435874383) (lf 29138736029701) (lf 29138736029701)) (lf 12819259559) (lf 61029808136231) (lf 3227975)) (node (lf 35736342749209) (lf 140200686117023) (lf 69826572574827) (lf 3359091)) (node (lf 11745435815) (lf 1794243) (lf 8389615675) (lf 647192))) (node (node (node (lf 92918464454789) (lf 138550948364346) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 105181121517887267174711324) (lf 3277083)) (node (node (lf 1302679) (lf 16107044960) (lf 1302679) (lf 1302679)) (lf 4228341787) (lf 1876137) (lf 3211601)) (node (lf 2617548835) (lf 12953567392) (lf 9372026984762365821102) (lf 3408255)) (node (lf 10920724719606218145800) (lf 15906611405) (lf 8389501021) (lf 10469572636)))) (node (node (node (node (lf 548883) (lf 11275075624) (lf 548883) (lf 548883)) (lf 97318390292621) (lf 1728595) (lf 140203773386943)) (node (node (lf 1695903) (lf 1597524) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 6913040483) (lf 3309873)) (node (lf 88521223397525) (lf 4362510381) (lf 68727060930661) (lf 3539297)) (node (lf 55528894341157) (lf 97926090784102505085681668) (lf 958547) (lf 1597575))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 7449468971) (lf 1827027) (lf 3449251)) (node (node (lf 10403094675) (lf 786504) (lf 10403094675) (lf 10403094675)) (lf 3557187621) (lf 59930162274341) (lf 3277119)) (node (lf 6375858207) (lf 69823216705583) (lf 139104396091597) (lf 3162479)) (node (lf 125905692565637) (lf 630851) (lf 1859763) (lf 16912539772))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 53332555817045) (lf 3277077)) (node (node (lf 46732801122309) (lf 16912449615) (lf 46732801122309) (lf 46732801122309)) (lf 104465551376534) (lf 13208400238163494748198) (lf 3424585)) (node (lf 35736342732825) (lf 17114325167) (lf 69826572574767) (lf 3449251)) (node (lf 15503581351) (lf 1679437) (lf 8255135803) (lf 15301640216))) (node (node (node (lf 95118293082253) (lf 12885491776) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 1826911) (lf 3309861)) (node (node (lf 10330320810210796666888) (lf 131956697071716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 138001260044443) (lf 7449976939) (lf 3375445)) (node (lf 11476967587) (lf 1597507) (lf 62129856946257) (lf 3539327)) (node (lf 792726454291169416) (lf 663631) (lf 16980590828) (lf 10469769244)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 130304007577765) (lf 1728659) (lf 140203706269886)) (node (node (lf 2214731789) (lf 15302418532) (lf 2214731789) (lf 2214731789)) (lf 3959840803) (lf 6913024035) (lf 3473717)) (node (lf 88521223348365) (lf 8389140525) (lf 68727060930605) (lf 3457381)) (node (lf 95119098552483) (lf 1630279) (lf 974931) (lf 1105999))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122169894) (lf 14161600663) (lf 3522821)) (node (node (lf 12013756563) (lf 16912449608) (lf 12013756563) (lf 12013756563)) (lf 3557072917) (lf 13134604253569890156580) (lf 3440961)) (node (lf 14966595743) (lf 12953575611) (lf 139104127590573) (lf 3309935)) (node (lf 8412526037914533249156) (lf 876635) (lf 8389566549) (lf 11274616856))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446959) (lf 53332555767885) (lf 3326231)) (node (node (lf 85771907383428) (lf 786516) (lf 85771907383428) (lf 85771907383428)) (lf 12752044182) (lf 16040911015) (lf 3162443)) (node (lf 53330676293657) (lf 4362592305) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 31338833174565) (lf 6241755205) (lf 16980598971) (lf 17046683672))) (node (node (node (lf 253969) (lf 12885688384) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 17114587295) (lf 3408169)) (node (node (lf 10330428900450345582600) (lf 138553901154406) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1126004372998013082) (lf 16040960235) (lf 3490133)) (node (lf 12013887651) (lf 811075) (lf 1657386792662171696) (lf 10470088732)) (node (lf 10994736881380318609451) (lf 1712335) (lf 2089087) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 105564659515436) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 51132995510293) (lf 3195139)) (node (node (lf 5436219409) (lf 16107724912) (lf 5436219409) (lf 5436219409)) (lf 12148170915) (lf 15772475619) (lf 3391803)) (node (lf 990879889489084556) (lf 8389042205) (lf 110016824868412175078228012) (lf 3408231)) (node (lf 125906229436579) (lf 40136939708425) (lf 1007667) (lf 786439))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 104576584825608357357961242) (lf 3326217)) (node (node (lf 46730922074131) (lf 786511) (lf 46730922074131) (lf 46730922074131)) (lf 12148162708) (lf 15369789605) (lf 3547567)) (node (lf 12819095703) (lf 12953575599) (lf 8855504637150434525356) (lf 3457393)) (node (lf 56628003282983) (lf 1794253) (lf 7852433461) (lf 12885426200))) (node (node (node (lf 40134926016521) (lf 12483035194) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672337) (lf 53332555702301) (lf 3473689)) (node (node (lf 1237015) (lf 16912449620) (lf 1237015) (lf 1237015)) (lf 31339638497305) (lf 1892581) (lf 3293515)) (node (lf 106113677893777) (lf 35737953509409) (lf 140203773485287) (lf 3506557)) (node (lf 89462576903014139050622984) (lf 14832771277) (lf 16846250171) (lf 102265050841116))) (node (node (node (lf 9961593105864873607174) (lf 138551351017536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607917) (lf 53332689952801) (lf 3522857)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362559517) (lf 16846282987) (lf 3277149)) (node (lf 55528088969251) (lf 1859779) (lf 1657386792527724592) (lf 11543830572)) (node (lf 129205167022243) (lf 1712209) (lf 69826975096895) (lf 102265856147496))))) (node (node (node (node (node (lf 155655) (lf 11274936360) (lf 155655) (lf 155655)) (lf 3288703013) (lf 62128917192721) (lf 14093884496544365527102)) (node (node (lf 1302663) (lf 1597519) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 1585320401457250336) (lf 3391789)) (node (lf 981871590655615122) (lf 3959791645) (lf 62129722712165) (lf 3473761)) (node (lf 29139809902597) (lf 46734143692805) (lf 974965) (lf 12886007872))) (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 12544308434414017740820) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 647240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 59930162520101) (lf 3309885)) (node (lf 4228128799) (lf 69823350956091) (lf 139104127639725) (lf 3391851)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 2056419) (lf 16107044871))) (node (node (node (lf 319495) (lf 12080382004) (lf 319495) (lf 319495)) (lf 16040452263) (lf 14967070875) (lf 3260687)) (node (node (lf 46730922074117) (lf 15436734566) (lf 46730922074117) (lf 46730922074117)) (lf 12819259543) (lf 65427854647335) (lf 3342663)) (node (lf 53328528793625) (lf 12819325103) (lf 62129856929839) (lf 3391859)) (node (lf 15503532199) (lf 1925315) (lf 8523833451) (lf 1695768))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 91880723694654925561987088) (lf 139103053766813) (lf 3211553)) (node (node (lf 31338296188949) (lf 16912449632) (lf 31338296188949) (lf 31338296188949)) (lf 94905178124557991190806554) (lf 1974441) (lf 3244369)) (node (lf 2885984291) (lf 106115624206496) (lf 9372026984762097385646) (lf 3441023)) (node (lf 10920724719606218129416) (lf 14832738445) (lf 14020088513050675347548) (lf 10469629980)))) (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (lf 130304007577771) (lf 6107603027) (lf 140204511707358)) (node (node (lf 1695919) (lf 786499) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 7181475939) (lf 3375413)) (node (lf 88521223397517) (lf 4362510365) (lf 62129722662989) (lf 3375461)) (node (lf 55528894275589) (lf 97926681079912863791333380) (lf 958515) (lf 589831))) (node (node (node (lf 78582687194285503361908741) (lf 126455380754476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 1728663) (lf 3482023)) (node (node (lf 12013707411) (lf 15301640264) (lf 12013707411) (lf 12013707411)) (lf 3825639461) (lf 13134604257418382426180) (lf 3350935)) (node (lf 10805829787) (lf 69823216705567) (lf 139104396091565) (lf 3211631)) (node (lf 125906229436549) (lf 876621) (lf 1728691) (lf 17046683655))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 62125695688749) (lf 68725987057755) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 16913129596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12752142502) (lf 13208400242012120989734) (lf 3457353)) (node (lf 53328528777241) (lf 17114325151) (lf 69826438324327) (lf 3187075)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 17114833147) (lf 15435874328))) (node (node (node (lf 112711552868493) (lf 12885549120) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 69825498701915) (lf 3211559)) (node (node (lf 10330428900450345598996) (lf 138553766936676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855786745484361882) (lf 7315742763) (lf 3391829)) (node (lf 12013838499) (lf 565315) (lf 62129856946225) (lf 196615)) (node (lf 1400875) (lf 647239) (lf 16980590812) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 792728653582860428) (lf 51132995625029) (lf 1148555359906676926)) (node (node (lf 2214731785) (lf 15435874371) (lf 2214731785) (lf 2214731785)) (lf 3959840787) (lf 15504023779) (lf 3506485)) (node (lf 121506840682645) (lf 8389140509) (lf 68726792429645) (lf 3506533)) (node (lf 99517145063587) (lf 12027628456416746422278) (lf 974899) (lf 1695879))) (node (node (node (lf 11074117765) (lf 102266661453876) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 122059885166742) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 17046683720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568007182266614972436) (lf 107598678076771388835266596) (lf 3473729)) (node (lf 10671579287) (lf 106115691405487) (lf 130307497500845) (lf 3375473)) (node (lf 1368103) (lf 12175328519692063703106) (lf 8389566517) (lf 11543085080))) (node (node (node (lf 40134925950981) (lf 12482838586) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 68725987057749) (lf 3375385)) (node (node (lf 98966516703378) (lf 15301640276) (lf 98966516703378) (lf 98966516703378)) (lf 104465551376534) (lf 15503777959) (lf 3195211)) (node (lf 53330676293649) (lf 4362592289) (lf 140203907735787) (lf 3416479)) (node (lf 22542605918217) (lf 7315497029) (lf 17114816747) (lf 92369446043676))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 1144036915530023070) (lf 3424553)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 1126002723126591642) (lf 15906726115) (lf 3539285)) (node (lf 8338730055520019054755) (lf 1614019) (lf 13577312605488510795824) (lf 11274616839)) (node (lf 102816082665643) (lf 1695943) (lf 69827243663455) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 1062944631225090188) (lf 64327672045589) (lf 3227907)) (node (node (lf 10805715085) (lf 16912449603) (lf 10805715085) (lf 10805715085)) (lf 12148170899) (lf 15504007331) (lf 3506491)) (node (lf 990878240020267148) (lf 8388976669) (lf 139104396091627) (lf 3424615)) (node (lf 99517413531813) (lf 44535120437257) (lf 811091) (lf 1106016))) (node (node (node (lf 7231862348606289805445) (lf 12080185396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745452199) (lf 14967087323) (lf 3260685)) (node (node (lf 46732801122323) (lf 1695840) (lf 46732801122323) (lf 46732801122323)) (lf 99517749035156) (lf 15906676901) (lf 3178821)) (node (lf 14966579351) (lf 12953575583) (lf 9298226494919463764140) (lf 3482023)) (node (lf 10847144907794593103878) (lf 1925325) (lf 8523800679) (lf 548888))) (node (node (node (lf 40134926082057) (lf 125356808634426) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 68725718556749) (lf 3490073)) (node (node (lf 17044108140563) (lf 17046683732) (lf 17044108140563) (lf 17044108140563)) (lf 35737953443865) (lf 1974503) (lf 3342667)) (node (lf 88521290514576) (lf 11806208975238511067168) (lf 140203773452463) (lf 3539325)) (node (lf 10920724719606218145828) (lf 15906513101) (lf 16846119099) (lf 105563585773596))) (node (node (node (lf 1187975) (lf 139650862661696) (lf 1187975) (lf 1187975)) (lf 132503030833297) (lf 53332555735073) (lf 3195179)) (node (lf 102815008792731) (lf 8389140539) (lf 16040943787) (lf 3318163)) (node (lf 55528357404707) (lf 1613893) (lf 16175194349) (lf 12080021511)) (node (lf 1053937981860438178) (lf 53331750395977) (lf 69826438225983) (lf 105564391079976))))) (node (node (node (node (node (lf 286727) (lf 13892911144) (lf 286727) (lf 286727)) (lf 90673421184014633310388236) (lf 101553901283135817486237712) (lf 14093884494345342271550)) (node (node (lf 1433735) (lf 1695939) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 1585320401323032608) (lf 3457327)) (node (lf 981886983952621714) (lf 8389091373) (lf 68727060930667) (lf 3490145)) (node (lf 55528894308389) (lf 55531042086981) (lf 1007733) (lf 1597447))) (node (node (node (lf 2483101701) (lf 11543412780) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 102762974726246480931749908) (lf 3350935)) (node (node (lf 1204243) (lf 1695816) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 55531981545509) (lf 3326269)) (node (lf 4228112407) (lf 69823350956079) (lf 139104396091621) (lf 3178861)) (node (lf 99517413499013) (lf 1477224663142137864) (lf 2056403) (lf 16107233392))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 16040583343) (lf 9224371956933029675162) (lf 3293455)) (node (node (lf 46732801155093) (lf 16107044943) (lf 46732801155093) (lf 46732801155093)) (lf 12013854871) (lf 13208400242012121219142) (lf 3375433)) (node (lf 53330676293663) (lf 12819325087) (lf 69826572574823) (lf 3506547)) (node (lf 127005338427555) (lf 1925339) (lf 8523833435) (lf 688152))) (node (node (node (lf 9887652997286160605188) (lf 12885450816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 91882494582086001678942224) (lf 139103053652125) (lf 3522851)) (node (node (lf 31337759285257) (lf 17046683744) (lf 31337759285257) (lf 31337759285257)) (lf 105015911211163) (lf 131956832239784) (lf 3260753)) (node (lf 87650737709102135901454371) (lf 106115624206496) (lf 9372022478413690945710) (lf 3473791)) (node (lf 11342766245) (lf 15906480269) (lf 139105067180253) (lf 13892812828)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125925) (lf 5704933395) (lf 140204511707326)) (node (node (lf 927837191354318982) (lf 1597536) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 6778806307) (lf 3391797)) (node (lf 121506840682651) (lf 8389140533) (lf 62129722662957) (lf 3391845)) (node (lf 88253503491431971867082756) (lf 112163408068740) (lf 1007735) (lf 1105992))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1826967) (lf 3490053)) (node (node (lf 14161191059) (lf 15435874376) (lf 14161191059) (lf 14161191059)) (lf 3825639445) (lf 13134604257418382426148) (lf 3375425)) (node (lf 10805829783) (lf 11732417495893935505438) (lf 132507057627309) (lf 3244399)) (node (lf 6641602578041397330052) (lf 745551) (lf 137454121795762) (lf 17046757502))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 53332555816989) (lf 3227927)) (node (node (lf 99516339626131) (lf 17046683727) (lf 99516339626131) (lf 99516339626131)) (lf 12752142486) (lf 16040911075) (lf 3490121)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 69826438324271) (lf 3219847)) (node (lf 1384489) (lf 6241787981) (lf 16980599019) (lf 16107044888))) (node (node (node (lf 95118293049477) (lf 13893107776) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783081) (lf 69825498701855) (lf 3227943)) (node (node (lf 10330428896601853558792) (lf 139653278580836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1126004372998078634) (lf 7449960491) (lf 3424597)) (node (lf 15235063971) (lf 581699) (lf 62129856716849) (lf 1105944)) (node (lf 10994520702001000833058) (lf 778319) (lf 139105000063196) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (lf 1062946280693907620) (lf 51132995624981) (lf 3162371)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 1482931) (lf 15772459235) (lf 3522869)) (node (lf 720662262378037388) (lf 3557138461) (lf 68726792429613) (lf 3539301)) (node (lf 99517413499043) (lf 12027736546106338197510) (lf 1007715) (lf 688135))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 1794139) (lf 3178761)) (node (node (lf 1220629) (lf 688207) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 13134604257418382180388) (lf 3506497)) (node (lf 12819095707) (lf 106115691405471) (lf 139104127393965) (lf 3408241)) (node (lf 25841275035683) (lf 1695949) (lf 7852564565) (lf 12080021528))) (node (node (node (lf 22541666230281) (lf 13893058618) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 53332555767837) (lf 3408153)) (node (node (lf 98966046916740) (lf 15435874388) (lf 98966046916740) (lf 98966046916740)) (lf 35737953542185) (lf 127008828350631) (lf 3244363)) (node (lf 87045020344130017658339344) (lf 4362543153) (lf 132507192058031) (lf 3441021)) (node (lf 26940786663433) (lf 7315496973) (lf 17114816731) (lf 94568469331996))) (node (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 53332690051153) (lf 3457321)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 4362559541) (lf 15906726059) (lf 3359067)) (node (lf 1351717) (lf 1630403) (lf 13577312605488510795824) (lf 11275395112)) (node (lf 102815948431523) (lf 1827023) (lf 69826975227999) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 1062946280693858444) (lf 12544308438262509879364) (lf 3252619)) (node (node (lf 11879456909) (lf 16913031292) (lf 11879456909) (lf 11879456909)) (lf 1532083) (lf 15772442787) (lf 3195197)) (node (lf 990879889489035404) (lf 11658900736126495326236) (lf 132507057873069) (lf 3457383)) (node (lf 95119098552453) (lf 1477224663142154308) (lf 811059) (lf 15301640199))) (node (node (node (lf 1105927) (lf 12080242740) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 14832853203) (lf 3162383)) (node (node (lf 29139004497941) (lf 15301640271) (lf 29139004497941) (lf 29139004497941)) (lf 99517749035156) (lf 1062975421309026468) (lf 3227973)) (node (lf 14966841503) (lf 17114341567) (lf 1957999) (lf 3506545)) (node (lf 11342766243) (lf 1794255) (lf 2056315) (lf 1597464))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 68725718556701) (lf 3522841)) (node (node (lf 1252017190627065862) (lf 15301640288) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1531963) (lf 1892521) (lf 3457357)) (node (lf 105563922088080) (lf 106115624206496) (lf 9372026984762366017742) (lf 3359103)) (node (lf 10920688686960707141640) (lf 14832738501) (lf 9372081034554964132026) (lf 10469531676))) (node (node (node (lf 1302673) (lf 589891) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 1585320401457348688) (lf 3244331)) (node (lf 102814874558611) (lf 3959857197) (lf 15772442795) (lf 3375457)) (node (lf 55528894275619) (lf 46734412161093) (lf 16175194289) (lf 12080701492)) (node (lf 1053944579064430763) (lf 62128917192781) (lf 14093884496544902529118) (lf 11274838056))))) (node (node (node (node (node (lf 286739) (lf 11274977320) (lf 286739) (lf 286739)) (lf 97318390292645) (lf 132505178579089) (lf 140204578824383)) (node (node (lf 1433759) (lf 688195) (lf 1433759) (lf 1433759)) (lf 8855301943827497287824) (lf 1859683) (lf 3178801)) (node (lf 1286173) (lf 8389091357) (lf 68726792478821) (lf 3514795)) (node (lf 55528088969221) (lf 55531042021381) (lf 958563) (lf 1105987))) (node (node (node (lf 4630585349) (lf 11543511084) (lf 4630585349) (lf 4630585349)) (lf 4228243499) (lf 12544308438262509764628) (lf 3416479)) (node (node (lf 10134659219) (lf 688200) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 64328745918501) (lf 3211583)) (node (lf 6375596055) (lf 69823350956063) (lf 132507057823917) (lf 3309933)) (node (lf 125906229502117) (lf 647245) (lf 2056371) (lf 16912449543))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 1810525) (lf 3326223)) (node (node (lf 46732801187861) (lf 16107823216) (lf 46732801187861) (lf 46732801187861)) (lf 12819161239) (lf 13208400242012121219110) (lf 3408201)) (node (lf 18143888220177) (lf 17114325179) (lf 62129856897071) (lf 3252619)) (node (lf 15503515811) (lf 1053962173398220994) (lf 8523833403) (lf 786456))) (node (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 97318524526761) (lf 121510666272924) (lf 3227941)) (node (node (lf 31338296188937) (lf 126459138850916) (lf 31338296188937) (lf 31338296188937)) (lf 102816351084699) (lf 1925227) (lf 3342673)) (node (lf 11208532131) (lf 12953452704) (lf 1974385) (lf 3506559)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 139105000063196) (lf 10469670940)))) (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 130303739125901) (lf 1794259) (lf 140204511576254)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 7181492323) (lf 3424565)) (node (lf 121506572230805) (lf 4362444829) (lf 68727060930637) (lf 3424613)) (node (lf 88255274414894044227608580) (lf 125357547602052) (lf 974947) (lf 1695751))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 1630359) (lf 3514795)) (node (node (lf 10403111059) (lf 16107044936) (lf 10403111059) (lf 10403111059)) (lf 31339638464533) (lf 13134568224772871192612) (lf 3408193)) (node (lf 12819112095) (lf 11732696719070832476190) (lf 139104127590605) (lf 3285391)) (node (lf 8412490009117514285188) (lf 876623) (lf 8389566565) (lf 10469212184))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 68725718605909) (lf 3277079)) (node (node (lf 99516339626117) (lf 17047347326) (lf 99516339626117) (lf 99516339626117)) (lf 11946737814) (lf 15504007335) (lf 3539273)) (node (lf 53328528744465) (lf 1581121) (lf 69826438291503) (lf 3375485)) (node (lf 26940786663461) (lf 7315529805) (lf 16980599003) (lf 16912449560))) (node (node (node (lf 112711552966797) (lf 12885590080) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 17114587355) (lf 3375401)) (node (node (lf 10330428900450345598984) (lf 131956831289446) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1126004372998078618) (lf 109412288176133265261609002) (lf 3473749)) (node (lf 11476983971) (lf 680003) (lf 1657386792662171728) (lf 10469212167)) (node (lf 10994736874783114616866) (lf 909391) (lf 16980476124) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 46734814781461) (lf 3187075)) (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 12550840499) (lf 15369789603) (lf 3359035)) (node (lf 990879889489084564) (lf 8389042221) (lf 110016382146554406048989228) (lf 3359079)) (node (lf 125905692565667) (lf 1035941177349128326) (lf 1007699) (lf 1106004))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 6376104027) (lf 3211529)) (node (node (lf 29138736029715) (lf 1695828) (lf 29138736029715) (lf 29138736029715)) (lf 12148162724) (lf 15906676963) (lf 3522881)) (node (lf 14966579355) (lf 140200686117051) (lf 9298240007368016167116) (lf 3441009)) (node (lf 56627600613411) (lf 1679555) (lf 7852564533) (lf 12482723864))) (node (node (node (lf 40133852274697) (lf 12482936890) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 68725987057741) (lf 3424537)) (node (node (lf 98966516703364) (lf 16107044948) (lf 98966516703364) (lf 98966516703364)) (lf 35737953542169) (lf 1071983720075411622) (lf 3260747)) (node (lf 106113677910173) (lf 4362477601) (lf 140203907735727) (lf 3473789)) (node (lf 26940786647049) (lf 100344827939109294114897932) (lf 17114816699) (lf 98966515908636))) (node (node (node (lf 647215) (lf 131954281152576) (lf 647215) (lf 647215)) (lf 106114751766673) (lf 53332690051105) (lf 3506473)) (node (node (lf 10404224882845128286226) (lf 139654083887216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362559533) (lf 16040943843) (lf 3490139)) (node (lf 29139809902627) (lf 1728707) (lf 1657386792661942320) (lf 11543085063)) (node (lf 129205167038635) (lf 1958095) (lf 69826975227967) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 11543314476) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 12544200348022960848916) (lf 3285391)) (node (node (lf 11879587985) (lf 17046683715) (lf 11879587985) (lf 11879587985)) (lf 1466531) (lf 8634112179769926238370) (lf 3244349)) (node (lf 1302559) (lf 11658900732827557789724) (lf 139104127639781) (lf 3506535)) (node (lf 125905692598437) (lf 12101424440460528091144) (lf 679987) (lf 15301927012))) (node (node (node (lf 73735) (lf 13893009460) (lf 73735) (lf 73735)) (lf 16040452267) (lf 16846135515) (lf 3211535)) (node (node (lf 46731190542357) (lf 15302516836) (lf 46731190542357) (lf 46731190542357)) (lf 12148048020) (lf 1892455) (lf 3211591)) (node (lf 1318945) (lf 140200686117039) (lf 62129856929895) (lf 3539313)) (node (lf 127004935774371) (lf 1925327) (lf 8523849851) (lf 589848))) (node (node (node (lf 79791760605864921497911300) (lf 131953878499386) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695639569) (lf 105181121531399715726917660) (lf 3195163)) (node (node (lf 1237139) (lf 15435874400) (lf 1237139) (lf 1237139)) (lf 4228341803) (lf 1974501) (lf 3178833)) (node (lf 1335331) (lf 12953567408) (lf 8855513644349823500462) (lf 3383707)) (node (lf 10920724715757726105608) (lf 15906480325) (lf 2072701) (lf 13087506460))) (node (node (node (lf 1433745) (lf 1597512) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 12986944728738600452128) (lf 3260715)) (node (lf 120409073885339) (lf 3959857181) (lf 9224444023324234498218) (lf 3408225)) (node (lf 29140078370853) (lf 55530505183301) (lf 16175177905) (lf 12483354682)) (node (lf 1053944579064422562) (lf 62128917192777) (lf 14093884496544902529086) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ee1fe84590909 0x23f62318465078d 0x107e20f8589084d 0x10721e1c3c30041) (w 0x216c42b84278702 0x684010458990a6 0xb9410c48ff8326 0x240e0cd82b69203)) (q (w 0x1a1e31e874b0d0d 0xbca482c7530d19 0x18a4347490781fe 0x186c3a386d48c53) (w 0xaf2347c00d0766 0x1d4c3754909816a 0x1ada486c6af1217 0x1cec38846b78c66))) (q (q (w 0x12b4488c691121f 0x3430e861a9227 0x18643a6863e8c37 0x1ac230ec00d00f2) (w 0x5b424f49158e92 0x4400d81ae922f 0x246e06f82ce9233 0x840e580a7059d)) (q (w 0x247e3af8716923b 0x1d4c3a849218e16 0x8640b481fe9247 0x18bc3784925843a) (w 0x249e05a82b88de3 0x191a486c90d0841 0x1b0c323c0790c4a 0x24ae034821c9253)))) (q (q (q (w 0x17c31e874b0c69 0x1d042d0492d80f2 0x24be37886928e83 0x1a34498c7530ca9) (w 0x1a5631986949267 0xb2a49ac5010bd1 0x11a42fe49378486 0x6640d580209273)) (q (w 0x24f62a285709277 0x16b238bc717098d 0xa54166493f8ba2 0x250e16d835a9283) (w 0x1c6a3aec75f0eb9 0x1d74399471b8e92 0x251e4918734928b 0x1d444a4c7530dfd))) (q (q (w 0x1c1638387048ea3 0x172c2f4494b8d6a 0x18fc3a686d2929b 0x40a4a7c0790766) (w 0x12ec15b4951826e 0x255614a82b692a7 0x1bf24abc5e90976 0x256e2fe89598eba)) (q (w 0x19fa4aec40f0b59 0x1dfc010467f8e5e 0x1d24387485190a2 0x1e5c45b808c8e1f) (w 0x2226444802092bf 0x1aba33dc74d0cf5 0x14c42f44961920a 0x206413f882c92c7))))) (q (q (q (q (w 0x9c413a887692cb 0x2524375496592ca 0x1d4c3414949890a 0x197e3a6865e8d07) (w 0x17a24b3c48910e9 0xcdc17749698a56 0x25b60c982b692d7 0x1cd44b7c7530e19)) (q (w 0x25ce2bc84b512e3 0x1a424bac26d0119 0x4bc04649778c56 0xb424bdc23712f3) (w 0x1bba4bec1c10672 0x2324bfc7110e76 0xcf43064981866a 0x6f414f82ce9307))) (q (q (w 0x261e39d8756930b 0x26262db85b911a5 0xada4c5c4470bcd 0x8f4046498d832a) (w 0x21042da8844931f 0xc3441749919312 0x16cc46c49938612 0xc343e749958b72)) (q (w 0x26664978422932f 0x12124cdc3310599 0xd04046499d88a6 0x1d743a74341867e) (w 0xc2417a8816933f 0x17342e783c69343 0xadc06688fe9347 0x99c04648ff8572)))) (q (q (q (w 0xbcc097898e934b 0x269e095898f85de 0x1b6a4c0c3331301 0x189632883b30c4a) (w 0x26a614e83450599 0x26ae2e885d711f1 0x21824d6c1f505e5 0xd0c17649af85ee)) (q (w 0x26ce36983b29363 0x17b24dac9710af1 0x15142b749b78b46 0x26c60f989b09373) (w 0x26ee07d834505dd 0x1bb24dec9b1011a 0x26fe3aa86ed8e92 0x27062c985990c01))) (q (q (w 0x180e302858d0c05 0x24e04a809306b5 0x1584122823f05d9 0x100c2bc460589e2) (w 0x1d3430c49c384c2 0x271e24484ac938b 0x185e30b86d10765 0x1b4604f82390119)) (q (w 0x2726140826f0119 0x4c44e5c09f0119 0x190c39786a8939b 0xcbe03c832f0d53) (w 0x40a4e7c297056d 0x274e05489d18882 0x275614e833105dd 0x86a4ebc3ff0745)))))) (q (q (q (q (q (w 0xe4426b49d983ee 0x276e2bb839d0a7a 0x196a4eec9150cad 0x4cc08249df8e0e) (w 0x278e037821c93c3 0x187e1d9861f0dad 0x17ba36bc1bd0595 0x1fcc41888fd0a6a)) (q (w 0x233c45082ff05fa 0x2796062842291fb 0x107a4f3c05b01e1 0x52c4f349e986f6) (w 0x27b619082ca93d7 0x108a4f7c381083d 0x27ba4f8c4b10b36 0x27d606389f388aa))) (q (q (w 0x3aa4f0c0af13c1 0x6cc0ed49f782a2 0x27ee1c084b493f3 0x218c2e688fd1099) (w 0x228446789a30ba2 0x16c40948fd8b96 0xe943f987d111fe 0x107c47283ff08aa)) (q (w 0x189c31586c70dde 0x12d447b870d0e22 0x1eb445085010a52 0x1f42386c3810b6a) (w 0x23dc1ff83a500b6 0x23cc26e84db1026 0x1b1c38884b10912 0x1bac37786270c56)))) (q (q (q (w 0x17bc472844713de 0xadc05a81750e1a 0x233c4d185a70572 0x16d447e85cb1142) (w 0x122425546278702 0x23fe0ba82b68e1b 0x12d44d1c96f0ce1 0x27fe49886ea93fb)) (q (w 0x280633a873b0cb1 0x28160f18a0381e2 0x54412e82db00b6 0x28264a489ee940f) (w 0x1b541d94a0b88aa 0x28361ff84848dab 0xe941ad89150d91 0x19ca507c3ff02a2))) (q (q (w 0x78c1ad8915922a 0x2d450388e49423 0x169c15b82b902ea 0x18bc33b4a078b96) (w 0x204a317c65b03c2 0x137c47b84e1140e 0x172c31388ed11fa 0x281e4a584848cb7)) (q (w 0x196e2e5865b0fa1 0x21c09e828506bd 0x10cc2398a1380fa 0xae449d81a7014e) (w 0xe5c32d887b056e 0x169427084d909be 0x233c3d685cf0b4e 0x189c47688fd1142))))) (q (q (q (q (w 0x2fc4f546278b96 0x23f60d182b68cb7 0xada339c7490ce5 0x904166493b8b4e) (w 0x6c053891d059e 0x189c459491d8b4e 0x70c16546278b96 0x18ae3158674942b)) (q (w 0x86a4f6c5a713d9 0x2a40824a1780de 0x286e24484c49433 0x21ea31fc63f00f1) (w 0x189c46d4a1d85ae 0x18cc32e4a1f8b96 0x19763a486568c67 0x1d24510c7011419))) (q (q (w 0x261c38846578cae 0x12124c3c5e30e23 0x1c442554a238296 0x1a1e34380788e23) (w 0x9a4046426384c6 0x25dc33a4a2584ee 0xacc2cf84208ceb 0x1a3634686eb12ef)) (q (w 0x1bae02d83ff0749 0xb3a386c3810e19 0x165c2104a278366 0x16c422984209453) (w 0x123c248868e9457 0x28be4bf84aa945b 0x28c6026817503d1 0x2752519c7010909)))) (q (q (q (w 0x9044bc4a358bb2 0x27924bcc2cf059a 0x24c434649e58b72 0x16cc062845301e2) (w 0x24c60c281e28d1b 0xeca51bc2970579 0xc3443d46db8db6 0x28ee138835e9473)) (q (w 0x3235ec7470d79 0x178a30ac74b0c2a 0x7d40b94a3d8eaa 0x6440fa8212947f) (w 0x290e27d81fa9483 0x15e2522c77f0119 0x14444744a4787fe 0xa741774a498a2a))) (q (q (w 0xd241a5808c9497 0xb2c0e1855e949b 0x183c1fb85a709f2 0x9f44ba44f98c22) (w 0x6240bf880a949f 0xcec19c808c94a3 0x166c20b84b094a7 0x1b40ce821a882f)) (q (w 0xacc33a81da94ab 0x1c5e3af87168ceb 0x45252bc33706c5 0x11041774a5980d2) (w 0x6144144a5b887e 0x297e28085e294bb 0xbae17885a705d5 0x1e2178c72f0c85))))))) (q (q (q (q (q (q (w 0x14f42bb46438d52 0x105e20b841c8d53 0x178c29e85010b01 0xc043ec4a618bfe) (w 0x13c43064a638632 0x299e0c288e894cb 0x29a61ec83e10b01 0x29ae3d881850f91)) (q (w 0x29b62ec81f705d9 0x21545224a6f853a 0x11c02482c8948b 0x2914046829d0593) (w 0x7042d382ca94e3 0x862539c4f90c1e 0x183a53ac3e107c6 0x183a53bc43f0876))) (q (q (w 0x3841664a798b4e 0x1b4c3a6872a94f7 0xbb2369c3b30aa2 0x7d41764a7d8bb2) (w 0x9ec135808c94ff 0x1d063af874084d7 0x2a06256859d0565 0x25ea541c0df0599)) (q (w 0x1d7c34b497b813e 0x2a161c083a08d2f 0x32543c06103d1 0x190c19646198c32) (w 0x15c4094825f0c87 0x17fc2b8824f0bfa 0x2a262eb86128253 0x271600689c50c95)))) (q (q (q (w 0x193c178c2f100f1 0x2a3624484c69517 0x43c4e94a8f8a8a 0x290e11f8a4293a7) (w 0x15921bac375072d 0xde424f439787ee 0x15961bc8916893f 0x15822b1c3f70ac5)) (q (w 0xfdc2ae456187ee 0xe3e1b9838e8abb 0x157a239c3f508e5 0x1240e5455f87ee) (w 0xe361b9838c8397 0x273248bc2991319 0xfdc36849cd87ea 0x2a261a38a888da3))) (q (q (w 0xe4a06ec04101b9 0x1141ca4393808a 0x17601f805c872b 0xe2202fc03f00bd) (w 0xfbc2a8438986d6 0xe2e1b5838a8aa3 0x6ea202c3e90809 0xa744d841bb8086)) (q (w 0x276629189d89363 0x27ea548c29d0599 0xfc49649fb8b6a 0x269e04489a6925b) (w 0x28b2302c3f70c09 0xfbc3694a2d86e2 0x26f614e89bc8da7 0x24724f8c5b513e1))))) (q (q (q (q (w 0x188c006491d803a 0x36310800c8c47 0xaa310c62d0055 0x190403c402b8c62) (w 0x18c631e80788c5b 0x59203cc64500f1 0x1a1411841658cca 0xece36c83b28463)) (q (w 0x10e21ebc6dd07ad 0x1bd421c463d8dee 0x190639184ee8873 0x1682277c72109dd) (w 0x1d142d046458e86 0x10e63af84388b43 0x1b2a277c75f09dd 0x1cec38e46658e76))) (q (q (w 0x1b2e39d87388d0b 0xf5a118c73b0461 0x1c1c36643d78e76 0x188638386208d9b) (w 0x1a6231ec7070c79 0x1d4c32046998ea6 0x19163a986448c83 0x19e2364c7490d91)) (q (w 0x1ae401546798d72 0x59635c81648057 0x18c235cc74b0e51 0x1d3434e46318e96) (w 0x18663a686188d3b 0x1b0236cc74d1365 0x1d1c32646c18e8e 0x199e3a386668c9b)))) (q (q (q (w 0x18ea336c7470cd9 0x1cbc372463b8e5e 0x3637d800c8dbb 0xeca03cc6fb00f1) (w 0x1aac31c43b38df6 0x194635586508c73 0x188a352c6ab0d49 0xde401046238d56)) (q (w 0xdce1b9802086f3 0x821dbc3b70041 0xda4010437786ee 0xf061e0802086d3) (w 0x82355c7850041 0x221401046e59106 0x1bde43f80208deb 0x8237dc81d0041))) (q (q (w 0x228401047078ffe 0x1c8644880208e3b 0x82391c7df0041 0x20e40104729912a) (w 0x1ce643380208e5f 0x8239dc7bd0041 0x22340104743913a 0x8644c80208e8b)) (q (w 0xf1a00ec01d078d 0x7c1e34015802a 0xf1e3c483c6803f 0xe521c9c36d0725) (w 0xfac1c9439586da 0xe561f583948727 0xdd237ac7930de9 0x1e1c1b4437587e6)))))) (q (q (q (q (q (w 0xf601e86aa86d3 0xf1a355c7910dc9 0x1e3437b43c78f26 0x1bde3bc86fa8dcb) (w 0x1c7237dc7750e0d 0x1e7c39047078f5a 0x1c863b887228e3b 0x2222391c7a10e51)) (q (w 0x1df439747298f2e 0x1ce63c187388e5f 0x1d0a39dc76d0e75 0x1e6c3a247438f52) (w 0x863d280208e8b 0x24723a3c083134d 0x7439c4749802e 0x21b40fa81f70e97))) (q (q (w 0x1d3643681f7002a 0x149c00f80150361 0x6c610c82130a3a 0xf023a9c01d0e51) (w 0xa94179475f8202 0x176c1e0875f0ee3 0x1f4c0c287ea8ef3 0x1e1e15182f28f0b)) (q (w 0x1de622085db0ef2 0x260404680fb05d5 0x202c284880e8f13 0x9a413b87888f23) (w 0x1ef62eb896a8f27 0xbb23efc0610145 0xa741a387ff8bae 0x3ec1a282ea903b)))) (q (q (q (w 0x176c3af82ee868b 0xa34147861a8ebf 0x3fc2ed89d49073 0xa9415183c090cf) (w 0x220e2ed844490ff 0x22161528a6d0039 0x22260fa8a7d003d 0x2236139826714e1)) (q (w 0x1aae1b486ab0c39 0x22461288505129d 0x222c45c87990c39 0x22660348212912b) (w 0x227640187fd0c39 0xa12450c18103c5 0xc3c40b491d80fa 0xbdc3ec496b85f2))) (q (q (w 0x12b24b5c96b0faa 0x95c2bc49a78a02 0xfac49483949367 0x15e4339873694db) (w 0x28ce32e8a3294e3 0x1d4a549c383083d 0x173c29a8753803e 0x2a562f585ef0b9a)) (q (w 0x1c8254bc05b13ad 0x214254cc01f003a 0x14d454dc01f003a 0x17ac2f785cd0b9e) (w 0x7c00e873a953b 0x17342e78535153f 0x196a550c5eb0bde 0x2a8e0a584550cae))))) (q (q (q (q (w 0x78a484c1751211 0x9741ad4aa59346 0xbdc413882d02a2 0xe9420c8484954f) (w 0x2aa602d83ff13ce 0x2aae00e801f0ded 0x2aa2556c1511551 0x52554c6c90e0a)) (q (w 0x17bc2e685cf0a6a 0xff44a74aaf8bd6 0xa6c06682b89563 0x245c55ac7451567) (w 0x2acc0104ab79086 0x2a8255cc849122e 0x2abc54e4aa1955e 0x2aee3328658953b))) (q (q (w 0xae405882990e85 0x1cc42a840b1822e 0xb8c11484ed00f2 0x283a114c5c70bfe) (w 0x27ea276c05b04ba 0x215454e47318a1a 0x2a763e18aa0941f 0x1d2a550c4510909)) (q (w 0x148c4368aaf003e 0x17ac2e785ef0a6a 0xd9c10882b68e97 0x17bc2f585a70e96) (w 0x7c00e872e957b 0x2abc29185350b9e 0x2afe41f85ef0bd6 0x7c00e80150e71)))) (q (q (q (w 0x7400a872e9583 0x14a42e78ac3803e 0x20fc2f785eb0a36 0x2b1e2068420958b) (w 0x1c72564c25503c5 0x2abc00f8acb803a 0x2b362f585cf117e 0x14bc555c0151555)) (q (w 0x17ac41485cd0b9e 0xacc41181850bde 0x2b3e06285b905fa 0x208c41685291555) (w 0x22dc5578a9495a3 0x2b4e02d81e2952b 0x2b5602a814f01e1 0x2b5e235846d129d))) (q (q (w 0x19840f780f905c5 0x7be03c82f10d02 0x17ba56cc5010bdd 0x5454d4adb8a56) (w 0x47401982be9537 0x2d405f87f10162 0x2b761c089f08163 0x1cda56fc1b303bd)) (q (w 0x15142ff4ae18d92 0x150436c4ae38b76 0x97455e87b295cb 0x25c44fd4ae784aa) (w 0x2ba656c88ff0af2 0x2bae39e87050909 0x17ba576c6270bd5 0x2b9c57487c912a6)))))))) (q (q (q (q (q (q (q (w 0x1efc3e3829507fe 0x10340a680ca92a7 0x11444f7841d090a 0x14c1788ad70c92) (w 0xe042da83a500b2 0xfec56b40cb88da 0x153c2a580cb0802 0xc8c2dd86010bfe)) (q (w 0x1dac3dd8aed0b8e 0x15fc1b340cb8f82 0x1c1406587b90bde 0x1c4c3ae86cd0de2) (w 0x122447f84b10e16 0x1f2c3e485b50702 0x254c3e684db09be 0x1ed414a87c70f7e))) (q (q (w 0x114436d40cb8f6e 0xe0425846498892 0x254e11c855e91ff 0x95428683ff12e5) (w 0x2a7417e87b292e7 0x2ec064868e95cf 0x1edc57380ca95d3 0x2b9e0d382b68197)) (q (w 0x1b2432e82db1559 0x2ab635a87050d62 0x2552576c5c715c5 0x4c0684aef82ea) (w 0x9040e54af18036 0x2bd616682cf15e7 0x108257bc05b10d1 0x1ce257cc0bf08aa)))) (q (q (q (w 0x37c57a4afb819a 0xa540cc81ab0e72 0x2bf6382873c95eb 0x21a2575caeb0aed) (w 0x25c42b84aff8702 0x1cf43198aa89603 0xffc2bb873f0e6e 0x9040b381ca9553)) (q (w 0x24540ed4b03859e 0x2ae43f7491586b6 0x277c35a82f9154e 0xae405a803513ce) (w 0x212414a82db12aa 0xc8c45788e102a2 0xd6a55cc87711ee 0xb6c12e8151155a))) (q (q (w 0x54455b87e8955b 0xb6c1ad82f9154e 0xb3c06c89f6954f 0x76c02d81b31152) (w 0x1ac432e867303c6 0x5d405a8035154e 0x2a9e16d89550572 0x2afc55bc2f71029)) (q (w 0x169c50f8323154e 0x2a9e12e85670bd6 0x2c160a881490fd1 0x245c583c0cd0dc9) (w 0x157a584c81f0fc2 0x3640764b0b89e2 0x6cc15d82cf016a 0xa540f181e102ea))))) (q (q (q (q (w 0x2c3e0c084ac961b 0x15e2561c83f1585 0x147c5614b118a16 0x2a9c0654b138a5e) (w 0x59c01a81ae954f 0x17bc4aa82b90976 0x2ab419082cb141e 0x20cc14a885910a6)) (q (w 0x462553c0cb154e 0x59c06882cf13c2 0x14e40d783e50036 0x17342e784bb006a) (w 0x17bc2f589550572 0x18cc5864b15852a 0x2af458a4b178cf2 0x25ca553caa70ace))) (q (q (w 0x604421883b0702 0x173c5898991108a 0x2afc40a85ef0bd6 0xbdc5684aa7954e) (w 0x2ae61a78ab90a56 0x215442f85291535 0x172c2e685cf1572 0x27ba55cc5ef0bd6)) (q (w 0x32a55fc6551216 0x21b400f4ab99572 0x12ec01a8367035e 0x15fc28d85290b9e) (w 0x17ac4aa82b9162a 0x2af614a8abd0bde 0x2af258ac96f0d8d 0x2afc32d4ab99572)))) (q (q (q (w 0x1b7a55fc0bf08aa 0x212258cc4050c2e 0x2a9e5538ab9158a 0x280e16c8a031261) (w 0x2ae619283270c59 0x268258dc46d01b9 0x2b4a58ec2f5141e 0xfc0764b1f82fe)) (q (w 0x14c42f74b218082 0x29760bf8a5c9647 0x207a54cc0151531 0x230a592c82915ba) (w 0x2b8c0d983f309ae 0x1d7433a856114a6 0x92413482770642 0xacc1b383610d16))) (q (q (w 0xa2c56683c7030a 0x16f42e585cf143e 0x283c29185350b46 0x159c2f7874b0bd6) (w 0x2b364fd88688ceb 0x1bc44878add10d1 0x19d2593c6930d22 0x3142dc82d91646)) (q (w 0x2b064368ac08ceb 0x287a594c0d905a5 0x17bc2f58501127a 0x1b2c56988ad1657) (w 0xa2c56786910c56 0x1cdc5954b2d85b2 0x214c42e8ad30ce6 0x2cae26c82d9165a)))))) (q (q (q (q (q (w 0xcf4596caed1061 0x3640d982d10642 0x277c31580ed03c2 0x1a2c34986910eba) (w 0x20ac145805b159e 0x5fc40c8817103e 0x136406282d91656 0xcf43ae8b2c9657)) (q (w 0x2b3c1b2868b0642 0x206440b882b0516 0x1364595824904aa 0x462595c67505b2) (w 0xf9419d811d1432 0xc5429c83610fb2 0x213c40b85cd0b9e 0xacc14585ef0bd6))) (q (q (w 0x135c21782ce9433 0x169c2b8853d09ca 0x17bc2f585010b46 0x29740ed81b30ace) (w 0x1a44365862b05b2 0x19d45958a5d1432 0x16e40628b1d0ace 0x2c92596c0cb05b2)) (q (w 0x1bc44878b2d04aa 0x297450c86930d22 0xb642b386751656 0x32c58e80c50b72) (w 0x286619d8a248ceb 0x231c592c36706c2 0xaca3d2cadb0f4a 0x21cc1458185164e)))) (q (q (q (w 0xb6459187a5109e 0x20b23d2c0c50b72 0x207a591c4df05fa 0xbf44144b2785fa) (w 0x1bc40628b2715ba 0x1a4c3488b23121e 0x2b3e16c828b159e 0x1bc4159859f13c9)) (q (w 0x12c438a87130d2a 0x21741c084891647 0x137c26d885310b6 0x16e416c8acf10be) (w 0x137c4164acf818a 0x1e94567817f14ba 0x32c5538b1d0cea 0x2a5417b88248197))) (q (q (w 0x1d4a33ac857157a 0xbf44124753802a 0x19d44208a950f4b 0x17b2065c0cb10ae) (w 0x15c233ac5cd0a3e 0x1ac4924aa7928a 0x2c763828676959f 0x15c2595c32b0c01)) (q (w 0x180a596c5410a06 0x1082597c57708f2 0x12b2598c40b0892 0x180a599c5030916) (w 0x17f259ac4830ada 0x22c259bc5450b76 0xbd443c4b3987fe 0xbf4592882e9677))))) (q (q (q (q (w 0x2cf659d87a91196 0x1d0a59fc8611096 0x6ac0cc8b41819a 0x2d0e14a89550572) (w 0xae40b380351681 0x242c4b78adc968b 0xe041ff83a50d8e 0x2d025a3c8b100b6)) (q (w 0x1fc45a0c1a5032a 0xbe44aa82b9105e 0x2d2e14a8b4985ee 0xffc5044b4d90f2) (w 0x2bbc5a388e2969f 0x2bae1ff8aea968f 0x238c5a8c14b08aa 0x23c43f888b10a8a))) (q (q (w 0x2d1c47584d91686 0x9241b34b438162 0x2d4e19e8360968f 0x1f3c5a38b4311f2) (w 0x218459f8b4d11b2 0x2d0e19d89c8967f 0x3a406c894106ce 0xe9420f88e308f6)) (q (w 0x1c4c31986cd0de2 0x16c24484b10e2a 0x23c42da8aef0702 0x137c26d88eb1162) (w 0x2d343d488cb0162 0x2cfc47a8b3d1096 0x32c46c87cf10c2 0xd9c50c87f48163)))) (q (q (q (w 0x20143ba82fd06c2 0x11ee1918aec8197 0x32e06582f50ff5 0x5400f801d0df5) (w 0x2cf628586d49433 0x1bea59fc46d14d9 0x1f4c01a80cd122e 0xbe44aa82b90fea)) (q (w 0x2af45a3c29505ee 0x32e3fc80cb0fee 0x173c01a801f035d 0xae4295851b0a52) (w 0xa542f789550bd6 0x69415f4abd89be 0x201450c4b4d819e 0x2c406588109433))) (q (q (w 0x32e4db84bc8163 0x2ccc25a83850db1 0xca42a485fe936f 0xff45724b558b8e) (w 0x2caa572c5790ae2 0x17f2595c5c708da 0xe2a5abc3ef07da 0x1034210842307a2)) (q (w 0x18c431f86bb0c32 0x10344e280dc96b3 0x11242358438938b 0x10dc21044398816) (w 0x49c07544378816 0x14c42f64b5b8282 0xdbc1b5842296bb 0x2d861908ae296bf))))))) (q (q (q (q (q (q (w 0x117a5b1c0cd0041 0x108a22fc61f0df2 0x120a1e8c42107a2 0x1a8a5b2c3e907da) (w 0x12a42b846a3801a 0x93c115822f03b6 0xddc1bc85ac96cf 0x1014382848286f3)) (q (w 0x12b435e838a96d3 0x14c44744b6b8dc6 0xf341e5841e96db 0xfa41f7857696df) (w 0x2dce202848496e3 0x3ba5bac2950571 0x12025bbc041007e 0x150c36a4b798892))) (q (q (w 0x2dee30c861b0c7e 0x2df606680cf0e75 0x10dc21083d108bd 0x2b94201863e88bf) (w 0x173c54f4ae58af2 0x214254fc7c30b9a 0x2e060668b7f819e 0x20625c1c1790959)) (q (w 0x2b0a5c2c25504ba 0x1d2c40c4b878a46 0x17342e78ac28e97 0x20b429288289713) (w 0x2e360d984c69717 0x2b2a5b6c52b16d9 0x22fc294801f002a 0x740104acb91d2)))) (q (q (q (w 0x2e3e463801f002a 0x2e3a292c5250a5e 0x3c25c8c52b0a6a 0x289a0a3c055028e) (w 0x2e4e0ef8a2781b2 0x2e56560852910ed 0x2b02565c5251595 0x2a7a5cbc5cd0b9e)) (q (w 0x173c2e687c3002a 0x1d4e45b8752953f 0x1d0a5ccc4690c01 0x232c00f8015003a) (w 0x15c429e84fe9737 0x103405c8422973b 0x140c25486db0c46 0xcf41654b9f8a16))) (q (q (w 0x142c36c4ba1852a 0x15c24dbcb33136e 0x5840f045438a86 0x125c25e416183c6) (w 0xd9c5a18360892f 0x2e8e02b80f09687 0x28625d2c1670595 0x17bc294851b0b9e)) (q (w 0x14bc50c4ba78bd6 0x253a5d4c6750b9e 0x2eae45e888f0f3a 0x2eb65908b5f129d) (w 0x14042f089e90979 0x27a62468b828bc3 0x2e0e1b7836b0839 0x2ebe1f483ed08f9))))) (q (q (q (q (w 0x66437b80cd0fa9 0x2dd415b81ab034e 0x143c2f14bb1852a 0xe8a5dac45b1767) (w 0x33c3a24bb780b6 0xb325dcc7e9019a 0x29ec5124bbb867a 0x15042ff4bbd86ba)) (q (w 0x2f062a685fe977f 0xece28b83b30e4d 0x145e17d83011069 0x27c2393c29b0e75) (w 0x25bc4858387030e 0xa6c14c8b7e9787 0xe4a5bfc2b7057e 0x186a5e2c6d50d82))) (q (q (w 0x150a5e3c6d5091a 0x122c2554543849e 0x8b411281da9793 0xa4c20686449797) (w 0xa4424686448527 0x33c0668728979b 0x4840938480979f 0xd9c13b8340824f)) (q (w 0x10342114bd186c2 0x2f5613b892a97a7 0x2f5e3f680cd0e45 0x2f663aa86ed083d) (w 0x2d8a07ac0f50871 0x255415c81a5032a 0x2d42114b63852a 0x12ac0ba859b057e)))) (q (q (q (w 0x2f6e376870f096a 0x28aa5eeca5306c1 0x5d405a84ad0b36 0x16c414a89550572) (w 0xd40ca8afa97bf 0x2bee14a89550572 0x178c1d286c90ea9 0x2f862d8845307fe)) (q (w 0x1d54376870f17bd 0x2f7e2d884530bc6 0x93c12f8545167d 0x275c2bc856f08fa) (w 0x1d6436486cb0e0a 0xffc2f187550eae 0x16c1c08be0967f 0x53c4ce4be38a12))) (q (q (w 0x19943774be58806 0xaee14a82ba97cf 0x16c42298bd90bc5 0x2fa606786e497b3) (w 0x2f5e3f680cf17ad 0x2fae3ea8ab30ded 0x12e406887490b59 0x13644aa8b750356)) (q (w 0x6ac37b44b9852a 0xafc14d8299034e 0x6645f54bed8572 0x11f25f7c1a70356) (w 0x25142bb495b92b6 0x2ee25f8c24f16aa 0x209c4aa82b9032a 0x166c20e4bf3852a)))))) (q (q (q (q (q (w 0x3b25fac3810956 0x14545874bf793fe 0x2fee13c836697f3 0x107c598837d129d) (w 0x6cc0ba81d897fb 0x36405a82cf0576 0xaee14a80ef01e2 0xae44aa8195179d)) (q (w 0x6545c04bff852a 0x300614a89550572 0xc4c41988170fb2 0x1c02601c30d0622) (w 0x2c541d24c058cba 0x2f8c1c085950956 0xffc02d85b10a12 0x16c42298b3e97c7))) (q (q (w 0xdc4284b3f8b7e 0x16a414d8299097a 0xde57381a7057e 0x22c2603c9ef1161) (w 0x3026384863313ce 0x12c259ccb390909 0x243c4258c0b95de 0x16d455f86ef05b2)) (q (w 0x23ac24489ef0702 0x137c40888f11162 0x115405f84e309b6 0x23e45768860981b) (w 0xc8419e833111e2 0x36447582cd09b2 0x18cc48580e913de 0x1bf438486ff0eba)))) (q (q (q (w 0x23d402d83ff090a 0x212c43c82951162 0x52c05f82d905b6 0x301a607cc0d08aa) (w 0x22c447583ff1292 0x2502603c8f509c2 0x302459c4b039606 0x2fc6038811181e)) (q (w 0x303447a84550296 0x166c57c4b3991c6 0x24a41c94c07898e 0x24a626384c50372) (w 0x2c8e2da81851645 0xaca604c4bf09c9 0x2c8c2ce859b1332 0x26662da82d9030a))) (q (q (w 0x212a4cdc29d1335 0xa541654b2392aa 0x303e01a80d0981b 0x273a608c19b12a9) (w 0x5bc0fd4c138336 0xa9407e82ee982b 0x29fe1518a7e982f 0xaca60ccc170e86)) (q (w 0x305260dc5b70316 0x25fc25a4c158476 0x30762da838113de 0x183260fc6bf0725) (w 0x2062610c2410486 0xc143ed8c2395f6 0x309642783070a2e 0x2d2e5a582f51095))))) (q (q (q (q (w 0x2102613c6cb0d65 0x300a614c30d056e 0xbec4194c0385f6 0x6ac4284c2b861a) (w 0x147c2978a9a985b 0x9745694c2f90aa 0x19943814c3185b6 0x121457e85789867)) (q (w 0x30d6579894095fb 0xa6c14c8c2d057d 0x16d442d8c2d8572 0x30de42b85b91066) (w 0x3aa61ccb751065 0x172c2d64c3b8296 0x216c2da8856987b 0x17ec2414c3f89c2))) (q (q (w 0x1ac4380857706b6 0x3c432c865d0d96 0x54412e805b07fe 0xffc0a68afc9883) (w 0x66415b4afd88aa 0x20cc42d8c438532 0x3102622c5b90b6a 0x311442b4c4185b6)) (q (w 0x311e6138570988b 0x215c2da84df10b5 0x312e2e68a9a9893 0x313641985b910ad) (w 0x12e2627caa310a5 0x2e0461f85eb087a 0x16d442d8c37188a 0x215c2d888610b9e)))) (q (q (q (w 0x16c44308c2f189a 0x314642b85b510b6 0x954429854516a1 0x1364431881710ba) (w 0x1fe442c894d006e 0x1edc624885f187e 0x30dc6228b810fb2 0x16d442d85b110c2)) (q (w 0x30de6288c4d10ae 0x107261fc0c51331 0x9545694c4592fe 0x31362318a9a9893) (w 0x12b2351c6a30639 0x19e4564456b8ad6 0x205c28d871510be 0x14040d28015096a))) (q (q (w 0x17a4428846308ca 0xa640ba83810bd6 0x1f6442d85a70536 0x2fc61682b9057e) (w 0x16c61b8855016a 0x12ec60e885a90a3 0x2a6c2e685e90a02 0x2154223846308ca)) (q (w 0x2a8c42f4ac982ea 0x216455f885b09be 0x30b40cc8b8098a3 0x17342f44c2d92aa) (w 0x11946178a9b18a7 0x30ba62ac85508c6 0x31542f585ef0b9e 0x2af44b9885e98ab))))))))) (q (q (q (q (q (q (q (q (w 0x30040ba8ac9102e 0xe044cc883312aa 0x31443ec8c5510b6 0x73442c8c3710aa) (w 0x31442888329333 0x214642988571332 0x266605a80c51871 0x2b260ac827d06cd)) (q (w 0x294c0ab897506bd 0x35a4bacac917ba 0x282a069c0d30022 0x1dfc4ba87d90296) (w 0x138c42f83ff10aa 0x138442d885310b2 0x119462540d79332 0x21542f785e908c6))) (q (q (w 0x1fe406b88569417 0xd04532485190a2 0x118c2328ac91536 0x1dfc62a85eb09ca) (w 0xcfc5854a6590aa 0x11fc234860f0c16 0x29943ec814b08aa 0x12fc4dc88630c4e)) (q (w 0x214c42c83ff0ace 0x20ca23fc7370e02 0x103c16c85ad052a 0x30bc25b87f90b9e) (w 0xffc42f4a6589c2 0x1b3455e8ac9874a 0x12d460e8713088e 0x20cc4cc895502ea)))) (q (q (q (w 0x21543fc82d900b6 0x2af61c08859186e 0x217423f870f0e19 0x2af427184dd10be) (w 0x215c61b8a6510b6 0x2af223fc85110a6 0x16942f44a6581ae 0xb644198c2d0972)) (q (w 0x216c55ec4e10ff2 0x214c42b847f14ca 0x1994564447f90a2 0x27bc3a486ef09b6) (w 0x282c01a844701a2 0x25545ba85ef0bd2 0xb6402d88331332 0x216c1c088590ff2))) (q (q (w 0x140406b8857157a 0x214442b885308fe 0xcfc2af40d78f6e 0x21460a8894288ff) (w 0x30c415d82b11065 0x1cfc319867901e2 0x9741ff805b0af2 0x20ca15dc2db02a2)) (q (w 0xaec429494392aa 0x1edc06b884f10b2 0x215c62787d88577 0x216415d85011416) (w 0xaee06b884f05b6 0x1eda532c90b0841 0x283c40b42bb8576 0x283c29a8c4c957b))))) (q (q (q (q (w 0x14342b84a0f90aa 0x2f761ff85769593 0xd6a600c4690c15 0xc84241894b9296) (w 0x30b6305860d08d2 0x1f645058523141d 0x35c427830b1342 0x1b2c49a8578941f)) (q (w 0x182c23484830e06 0x14f42a28863143e 0x214c26e885d07fe 0x1edc0a882bb0ff2) (w 0x30be06b884f10b2 0x1c343ec85011415 0x1cd44b7885716a2 0x216c3db8c2f0aee))) (q (q (w 0x21641ff8c3709c2 0xaec3fc84dd10ba 0x30444194c2f90a6 0x30bc12b8817141e) (w 0xaec3fc80d7109e 0x11242288ae88577 0x2ba60c289c6941f 0x12ca617c0bd13d5)) (q (w 0x138c3fc4c398b36 0x2afc4294c4b85b6 0x69c626c7f910b6 0x169c3ec82b709c6) (w 0x312c42c85e91416 0x215c06b884f0f6e 0x313e15d885f0a56 0x313627184df1899)))) (q (q (q (w 0x5d41298aa50959 0x282c5bf88170a02 0x16c61f8833189e 0x214c42e83810912) (w 0x136c3fc87d910b6 0x30dc2718c4d09be 0x213c15d885f1896 0x21643db885701ae)) (q (w 0xaee2018ab081af 0x16b2505c5c50bf9 0x9240f44aa58932 0x15dc0ba81e9809a) (w 0x1b3436584b1074a 0x1d843b3876512de 0x18fc34e831e9563 0x29b41bf839c8d3b))) (q (q (w 0x17144a74b7f95ae 0x26e44b884aa9897 0xffc244850b06fe 0x180c2e18ad6989b) (w 0x2cf2627c54515c6 0xd6a59ec6c10a06 0x1b12628c32504a2 0x31561ce84c5123e)) (q (w 0x15d2625c5c31895 0xae262bc35b184e 0xac40f14b819702 0x3166339865d01e2) (w 0x15b415d85c30bfd 0x317623c857698b7 0xd7a62fc3ff0905 0xcf40ab8c61944a)))))) (q (q (q (q (q (w 0x29e41664c6396a6 0x16ec2a28a1a94f3 0x178c3a8847c9437 0x267438287128ea3) (w 0x319628483ff0e1a 0x2f82532ca650dfd 0x14241c08bd901ca 0x38c0a18bfc97c3)) (q (w 0x2f9424285490a82 0x1bb436587050ade 0x178c3aa87570eb2 0x50e1ff84530b7e) (w 0x107c5f3cbe70749 0x205c01b885a98cf 0x218428085110a12 0xffc4dc403781ae))) (q (q (w 0x15242a0894e98d3 0x31b62a3857698d7 0x3192637c18503b5 0x10b41664c65827e) (w 0x30fa639c60f18e3 0x114c42c4c758702 0x31de06b8861083e 0x31e61af815914a5)) (q (w 0x213c40b8279164a 0x1dfc6018a63062e 0x31ee06b886110aa 0x1d5425585950bc5) (w 0x162437786ed121e 0x14242508c3708a6 0x165c5ec45898702 0x1edc42c80c50b12)))) (q (q (q (w 0x31ec42f85090702 0x162642980d710c2 0x4fc519ca3301e1 0xc5c4278817164a) (w 0x16c22983ff1806 0x1edc42c80c505b2 0x216c42984e10ff2 0x1dfc63d885f0b12)) (q (w 0x162606b886110aa 0x5640ab8a5318c1 0x4b40988a788eff 0x16262c4885694f3) (w 0xde2c480371065 0x21824a1c5891285 0x1f62630c0d70636 0x20cc14a8c611702))) (q (q (w 0x6640d388170b12 0x250e2c488331286 0xe044fd897f18ed 0x255405a817510ae) (w 0xdc2c4883316ea 0x214c42f894310b6 0x217e06c82ce806f 0x27bc377890f1815)) (q (w 0x215c1c0899908a6 0x214c06b8861186e 0x216c26d885d0912 0x1624419803709be) (w 0x26e201bc7b710b2 0x35e2df85e3128e 0x16262558b150739 0x2a9a4a1c75d15c5))))) (q (q (q (q (w 0xe924cccae30a8a 0x1862553c57915c2 0x12aa570c0b90186 0x1a3a58ac76112de) (w 0x12025c0c50702f2 0x12024acc60112b2 0x30de0a88c0b88a6 0x15e4630c6cb0cb1)) (q (w 0x31de0a7825f01de 0x2246130850f1121 0x13e263dc50515ad 0x9fc1a08361139a) (w 0x182a13fc27d04da 0xd0621d8a7708fe 0xd841af8a790da1 0x25c2bc447f867a))) (q (q (w 0x55c0464c7d812a 0x9d613a89e298ff 0x7fa63fc15918fd 0x320610e82130a3a) (w 0x320e23285290bd9 0x131a642c17d0c35 0xe22643c2250442 0x322625884ad07a6)) (q (w 0x322e2ad833f0c19 0x131a646c46b08f9 0x122c5e34c8f8a8a 0x32461ff847c978f) (w 0x1136226846b0901 0x12a45cf840b0845 0x108c2cd84aa9927 0xa3c05b82b2992b)))) (q (q (q (w 0xcf41af4c97830a 0x326e51485e29933 0x25324aec5d512b9 0xc1c3f94c9d8a62) (w 0x176c5cd4c9f90c6 0x2e642224ca18ba2 0x272a222c4090b2e 0x1f9454c49cb8256)) (q (w 0x236c4fa884c8fcb 0x27c254cc8ed1166 0x1cd45ccc90b12de 0x246a651c3810aee) (w 0xc2c43c491b8542 0xb643dc4ca58632 0xb5c3d84ca785aa 0xb3a653cca70ff6))) (q (q (w 0x279a654c29f038e 0x1092655c15105b6 0x2a32212c36f06d6 0x32b62a2874f123e) (w 0x32be06c813f01d1 0x32c61fb83f50c15 0x32ce41f82d710d9 0x32b62f185bb1959)) (q (w 0x213265ac2d710f1 0xb5c4244a1d943a 0x16ec5474cb790ee 0x14242df8cac951f) (w 0x32e61568a2a995b 0x1802532ca650901 0x14244e34cbb88da 0xcc41af4cbd8b5e))))))) (q (q (q (q (q (q (w 0x330616b886e997f 0x31fa661c23d03f5 0xd72662c35d048e 0x95c4144cc798fe) (w 0x95c4154cc990e6 0x95c4124ccb90ea 0x68415f4ccd90de 0x174414b82ee999f)) (q (w 0x1c7406687ea99a3 0x33564b884ac99a7 0x333a66bc3c508cd 0xa644b64ccf819e) (w 0x336618d87e692db 0x336e0c981a10e0d 0x1c9a66ec9cf1805 0xafc15c81930342))) (q (q (w 0x16fc28489988e4f 0x53422a8a6499bf 0x338629881fa94cb 0x16ec192854f0bfd) (w 0x15c44a385e299c7 0x21ca4a3c50908a6 0x2a32672c84505ae 0xb2c48f8ce78366)) (q (w 0x337c2b883210e66 0x33a62dd85450a12 0x1e240998a3503f5 0x331c138827d011a) (w 0xb3416581c1037a 0x21d251ac29d0662 0x2102663c84705ae 0xc5c40c4cc19982)))) (q (q (q (w 0x33b60e182ce99d7 0x21c2483c1fb120d 0xb32677c84305ae 0xa7c36b4cf1814e) (w 0x157c27b85ac8daf 0xb2c16681c10856 0x175c1a3829d1512 0x21a416b883a89ef)) (q (w 0x33d648484b099e7 0x33de0e083490595 0xb3a67cc3070fb5 0x212a67dc0470092) (w 0xc343da4cb5996a 0x304c3d94cfd8f9e 0x326267fcc030622 0x300462f4d0184fe))) (q (q (w 0x15e42b783590a7a 0x1c4c38787050e6e 0x16d4386435987fe 0x172c1ac87c50e1b) (w 0x9fc1a3835e86b3 0xc3418087b9006e 0xd9a600c7c30eda 0x1ee413f87c518ca)) (q (w 0x16bc60087b519fe 0x1f2c3e387c30eda 0x1f2427187cd09ba 0x1ee2600c7bf09c2) (w 0x17a4680850106b2 0x1db460087cf0b96 0x13743e587c70f86 0x13843e484e30f9a))))) (q (q (q (q (w 0xabc4fd43598f7e 0xe04376870f192a 0x23409d82d0855f 0x13e464c827d03ce) (w 0x4ee27c83f5067a 0x169c3b6c42d0c1d 0x4ec19e897d19ee 0x124168413b867a)) (q (w 0x4ec600c04712fb 0x31962b3813b867a 0x32661a38b4b006d 0x32644a0842d09f1) (w 0x32d443c829519ee 0x13e6632856706b2 0x111c4f780e30909 0x1c0425585010bce))) (q (q (w 0x1b1c364890b12de 0x335a64cc38107fe 0x111c5044cb58776 0x28261ff85cb0bce) (w 0x27bc67fc4470bd5 0x140438687130de2 0xe9407280e71412 0x33041ff83811932)) (q (w 0x331c2448cef1322 0x2552504c5cb19e6 0xa5421682cf03ca 0x157c27885e89933) (w 0x33dc64c860b1983 0xd642708a09052a 0x28262e584dd0ace 0x183c30582451981)))) (q (q (q (w 0x2f9c4f74cc18b96 0x33de1c083ff19df 0x13e66328a0909f1 0x3394504cc991981) (w 0x23ac26e856706b2 0x159c09d84e109f2 0xd7c19f8c7e89f3 0xd1c306433f86ce)) (q (w 0xa746384c998bae 0x21ba27bc4f7068e 0xdc2e08be11806 0x31c4601887098e3) (w 0x31c4601886898e3 0x13742b3835909ee 0x300a638cc6509f2 0x334a27bc56709ee))) (q (q (w 0x21ca680c7eb019e 0x13e46328c7109ee 0x4ea27bc4e109ba 0x304441644f989c6) (w 0x138c43b8cb70622 0x13e627b835909f2 0x13741ac8a09196d 0x4ec27b84f911ea)) (q (w 0x16fc2fe413b89c6 0x39c0718cee86b3 0x32cc3e144f78702 0xb3c09c82ca89f3) (w 0xe042da84b08273 0x319607e811a9413 0x100620081530909 0x10ca638c3111029)))))) (q (q (q (q (q (w 0x1212659c41101be 0x2cc459e4cef88aa 0xdb41f58395192a 0x1c3c1d2839d01ca) (w 0x16d41ff86c90dda 0x2fc4f940e58702 0x52c22a8949167b 0x2f862df8be09a07)) (q (w 0xd7c1b0826d18fd 0x2ac43428ce69a0b 0x2bb4558c4890eca 0x341e576803699cf) (w 0x15dc2cd8c8715ad 0x1a143658cb917ca 0x1414287890b0e0a 0x256c3b087670eca))) (q (q (w 0x16ec2a28ae301ae 0x114c2d985bf07fe 0x342618080369973 0x1afc30c817d136d) (w 0x2cc450d83870726 0x25bc1498685083e 0x2bb43b087651216 0xc8419880370b8e)) (q (w 0x342e24485bb0b6e 0xa7401b8a3b164d 0x24842564b278596 0x6cc0c4850d151a) (w 0x342c51d8b27103e 0x1e2c45180c508aa 0x15142dd85b710fa 0x22ac26e88ad0912)))) (q (q (q (w 0x1e344ba87e109c2 0x14344e34b27914a 0x229a685c5b70312 0x2c9e679883b164e) (w 0x33ce40082d91075 0x24d42b74b27964e 0x9241af4d0d87fe 0x17a42318b129a1f)) (q (w 0x343c5a887d70bd6 0x1ccc3ae8ae30642 0x17ba688c5451a1a 0xc844a14d1388ca) (w 0x121468786fd1a2b 0x1f5c0a5845516a2 0x173c5c48b131a26 0x34462a283ff1a22))) (q (q (w 0xa7448f8b8d0595 0x343401b87330662 0x34442de85950b8e 0x16ec2a284e51082) (w 0x2e360e68567097e 0xe94686c3811081 0x2a9a688c7370d92 0x2102553c3ff1a1a)) (q (w 0x1dfc686c7d71a06 0x2a9c12a8815164a 0x1df402d83ff126a 0x211c26c8845107e) (w 0x2c9c41a884b171a 0x2b3a68bc2d905b6 0x205419c8a530a6a 0x1df412482551a1e))))) (q (q (q (q (w 0x28945674d19907e 0x2a9c280850d102a 0x1df419c833b14a6 0x344c6864d1b907e) (w 0xd8404f82849a1b 0x724686853506be 0x174468c8d1b0596 0x345c2d385cd1712)) (q (w 0x2e3442384d9108a 0x7341ff85671096 0xb6c41a8b2700b6 0x31ec59f4b8d85b2) (w 0xd641d2837d17ca 0x1d7436487051082 0x2fc439987370e7a 0xffc2dd854517ba))) (q (q (w 0x1dec41b883d00b6 0x21142848aa686b3 0x16c1ac884709b2 0x21145f0884086b3) (w 0x28aa553c2d9164e 0x131c4ce859b01c6 0x247c48587051082 0x2f7439987350e7a)) (q (w 0x136442385bb0a8a 0xcc416581b3154e 0x2c9c1ff8359006e 0x2e3416c82db106a) (w 0x14142878ad681c7 0x21042298b3f12b6 0x20f41ff85bb0a8a 0x2cfe2df877b106e)))) (q (q (q (w 0x2cfa5f3cbe70839 0xda59fc25f049e 0x2cfc1ac80e3053a 0x2c9c02d84d9108e) (w 0x2e345538b8d05b2 0xd662e885ec81c7 0x1212553c2f7006d 0x2cfe39e87051316)) (q (w 0x38c5c6c4e10fed 0x31ee26e884697e3 0xb2a686c0e30fee 0x345e14e81c10686) (w 0x317c41a825115ad 0x1f5c02b80e712ea 0x21041c08d03074a 0x26e42bb85030a16))) (q (q (w 0x247c36687050e66 0x20dc41e83ff0e3e 0x1fdc41f877d0ef6 0x2fc44228b2701c6) (w 0x1c32073cd0d0a8a 0x1cd459f896f0a02 0x170c56b82510aee 0x2345718603011e)) (q (w 0x345c16581390642 0x11ec01b829d0ba2 0x1f5c4ba883502a2 0x340c626884b1562) (w 0x21044c88be10702 0x1dec41b883d07fe 0x38c3fb883f0efa 0x39c26381b3164e)))))))) (q (q (q (q (q (q (q (w 0x343424485bb0a8a 0x232073cbf1108a 0x32f259fca5314f6 0x26e439a82ab12de) (w 0x25c44dc42ab8a12 0x34362868d0b17e3 0xffc68189750fd9 0x239a68cc8c30f42)) (q (w 0x331c46a8d1909c2 0x10ca68cc4dd164e 0x872162c5ab058a 0x6741628b3f00ce) (w 0x20a465982710e3a 0x256c280851108d2 0x1e7445e84530286 0xaac46988bf111e))) (q (q (w 0xffc68c85bb0a8a 0x1241ba81bd0382 0x16cc2df81c3164e 0x234a162c4e101ce) (w 0x346e1ff88d50556 0xb1466382ab19c9 0x39c59383ff09c2 0x5f464942c58386)) (q (w 0x27c4028c0511a3b 0x3141c0870d074a 0x21bc485896f0d9a 0x151454687190e3e) (w 0x1e044358cc70b76 0x6cc16b83ff10ca 0x39c2db8b270386 0x1141f58050998f)))) (q (q (q (w 0x2d7c62a83a513e2 0x12242db80c50702 0x236454a882480a3 0x27c61ff8485088e) (w 0x347e45b89750fcd 0x26e402889f10296 0x25bc36687050e66 0x1c6438f891f1216)) (q (w 0x16ec2a28d0d151a 0x39c6638d2187fe 0xb1459380490366 0x242c60342c59a32) (w 0x121437e86ff123e 0x2624469814b08aa 0x22fc43989750fd6 0x39c16b83ff058a))) (q (q (w 0x15142dd80490366 0x1bf2162cb271a32 0x2be4242859b0e2e 0x13841624c0788aa) (w 0x12144c588ea858b 0x234c1b2813f133a 0xb2c2d384e110e6 0x140412485ff0642)) (q (w 0x131c4dc85770b2a 0x1d743658701151a 0x1ba437786ed123e 0xb1407382d707fe) (w 0x262e59385450b76 0x2be4663c9750fd5 0x301c6634d23917e 0x17fc1908365027e))))) (q (q (q (q (w 0x166c263871b0ec6 0x26244698d230b2e 0x21cc45f85450b76 0x21bc028870c980f) (w 0x1c6438f896f0d9a 0xffc1558d21151a 0x34862a285bb05ae 0x294c04680e105a1)) (q (w 0x21cc603827d04da 0xb5c1ff8d21117e 0x1c6c3b18aec84db 0x266c5468321006e) (w 0x11c3c1879f05a2 0xb5c13685450b76 0xb14073898b09c2 0x364074426d964e))) (q (q (w 0x242c64982ae84fb 0x1cd439b818b02fa 0x3142db85771946 0x1b2402882ae8e37) (w 0x1cd439b890b12de 0x27b457140518b6e 0x108c22385970bda 0x12c23b1c38113de)) (q (w 0x243c4c5c3a51462 0x14043b186ef0cca 0x1c6c12480511372 0x21bc06283811562) (w 0x16dc155848910f2 0xffc432886b19ca 0x16ec16280e705ae 0x9b40218b270a8a)))) (q (q (q (w 0xe044c542ab89c2 0x1154663471b8912 0x1d8e45f879f090a 0x22fc3b1814b198d) (w 0x15dc124871b0f3e 0x199448786cb0e02 0x15141ff86ef0dda 0x3641cc80e88e37)) (q (w 0x247c3198433098a 0x256c37e870908d2 0x52c22a8485083e 0x165c2cd89750fd6) (w 0x22fc69183750812 0x16ec25f83ff0f3e 0x3a23b1c0c50a8a 0x15c06e83a51576))) (q (q (w 0x2b5c23684770ca2 0x140c11085fd0c92 0x15dc2cb840d07d6 0x2ac42118c551372) (w 0x31341c0805113de 0x1c6c5af87630912 0x15142dd83ff018a 0x1d7468340518086)) (q (w 0x28ec37e83210662 0x34340a5882513e2 0x1e5c4698d1b1a3e 0x12fc1ff898900a2) (w 0x2c9c13684e10556 0x14668c82c501ce 0x1212110c44713dd 0x92463c426d89ee)))))) (q (q (q (q (q (w 0x14042e885790162 0x9b422385ef0bd6 0x1f4c07287010e6e 0x201c5f08d031022) (w 0x329c402877507fe 0x15240a78b7e81cb 0x1c142b784850a82 0x1d6423686c90d96)) (q (w 0x178c3a887550eae 0x9b61ff85bf0a12 0x159c60480e51015 0xd94657843281cb) (w 0x131419084690732 0x166c1248ae312b6 0x10842bb84090b2e 0x18cc48586cb083e))) (q (q (w 0x1bfc381891f0eba 0x16ec1ff86fd0e12 0x147c2f442ab8a8a 0x118c50c82c58b9a) (w 0x12140a587d308ca 0xaae1ff84470556 0x177c058833106c1 0x17bc5d485ea86cb)) (q (w 0x201c06285b90556 0x1dd426c880d06ea 0xa7419480368557 0x4fc0a78bbd15ae) (w 0x321c19643998642 0x108418085770b36 0x1c0c48f890b0d96 0xcb62d986fd0dfe)))) (q (q (q (w 0x1a9c19683990909 0x11ac23687f50db2 0x256c28285110a1e 0xffc2298cb90286) (w 0x1dcc3ba880305ae 0x16cc2df88050ffa 0x329c07282ab1022 0x201c06285450b76)) (q (w 0x50c26c880c8287 0x38c073805101ca 0x11ac5e24051964e 0x3960ce8a8681c7) (w 0x39e198829d0595 0x1c2a0a1c3810845 0x14c410e42ab89de 0x1d7c66182f2865b))) (q (q (w 0xa9400d8011078a 0x2d413e41018202 0x9f614a82b9059e 0xccc179816903f5) (w 0xf9c08681028733 0x81c10682ef0146 0x19c0088039005e 0x25b46678706805f)) (q (w 0x1ac41ad40399566 0x7c00e870689ef 0x277407546a7919e 0x1d4629185e88e37) (w 0x7623afc1f705e5 0x72a3b1c0ef1402 0x54353477582de 0x3f438346a7919e))))) (q (q (q (q (w 0x1e5e08e811700da 0x3282025c04b06e9 0x215454d43758bb2 0x26264118aaa8f3f) (w 0x14924c5cb6d1715 0x148c5c845258a3e 0x1d1e03e874693db 0x29b24f8c9ed15a1)) (q (w 0xbec5a54a31808a 0x10e62e2843894db 0x392543cc031849 0x176c08040e584e6) (w 0x4600887488203 0x2ed207ac5c901e9 0x16bc5fc45c98b62 0x9d629682748e93))) (q (q (w 0x31b253cc34b14f1 0xb6464b4a9b849e 0x25e667d89789557 0x2272444c2a31111) (w 0x734058489d8ee6 0x271602089c48163 0x38a55dc5af1959 0xfb456b40e387da)) (q (w 0x1aae01e86aa95a3 0xaea56bc5b517e9 0xfbc63542bb87d2 0xd061e28340964f) (w 0xaba5a5c5b11935 0x16d464a42af8b6e 0x11162c8844496db 0x26da4bbc5b912ed)))) (q (q (q (w 0x16d45ed49b78b6a 0x2e2e16c8c5896ff 0x12e25bdc3ef16f5 0xfb422f44b989c2) (w 0x2e462018c7688bf 0x2d62212c42517f9 0x129c5cf4b5996be 0x4a65ab8128894f)) (q (w 0x175c2e985d50f3d 0x40600b8100973f 0x2ba2555c5b71555 0xdbc4e24ae98b6e) (w 0x38e1b680e2938b 0xd02276c2db09d9 0x6044b943418baa 0x2bd60d18af492e7))) (q (q (w 0x117a4a3c5b5128d 0x1545c8445f96be 0x2ea61f48c5a9723 0x46a441c0ff1105) (w 0x14745cd4bb581fe 0x33d42114bc58a5a 0x2f6e2da86f30e2a 0xa8c24d8191147d)) (q (w 0x268e4d189fa947f 0x2acc4b68ccf0e85 0x94c31588a097c3 0x654655882f0cb2) (w 0xae415b88eb016a 0x16c16d82991886 0x2fe60678b7497eb 0x2f844088bf50e86))))))) (q (q (q (q (q (q (w 0x11a45444bf59566 0x310438088f918be 0xdc42580c51716 0x1fc402d8a6d17ea) (w 0x974554853d1546 0x238c47a82db02a2 0x60c0bb861a9513 0xf0c1e085dc97eb)) (q (w 0x193c06e43c186f2 0x146c2f445dd85e2 0x29f627a8a7c8c9f 0x176c5fec0ff05dd) (w 0x30960f98212980f 0x25da3c3c5d90f0d 0x248c5a54c4d9216 0x1540774b4b9216))) (q (q (w 0x8bc2fe4c59829e 0x1b410e4c5b8c02 0x31b6229841e98d7 0x1e1a63bc0ff0231) (w 0x12c2194c7983f2 0x16d41c08972990f 0x32562a28b009927 0x1ffa64bc33305d5)) (q (w 0x19ac0dd47ff866e 0x11f40a78ad09937 0x32862b48549090a 0x328e12f824f15a1) (w 0x2f0a656c0b9158d 0x3142104bc38186 0x306c68e82b2995f 0x21fc4d64c1b818a)))) (q (q (q (w 0x17b24d6c0ff0bb6 0xae265cc5310b9e 0xf842f54cc3852e 0x33962e58cc78bd2) (w 0x5bc0e288990f11 0x27f456941c582ce 0x1fec65385b30a12 0x21a441a887910e6)) (q (w 0x21123c4c8770f72 0xc3442449fd861a 0x341e299801e99eb 0x6c610c852d0361) (w 0x346629a8523003d 0x1a400f85d91379 0x6400989ad00de 0x33f60a88cfc9a37))) (q (q (w 0xd6a683c5211a0d 0x2b4c3fb4cfd99fa 0x238268ec7b51076 0x1fda68fc80904ba) (w 0x86a690c84904ba 0x2032691c1971a0e 0x202c407881319be 0x349e18687fa9a4b)) (q (w 0x21ca694c7f71022 0x1d8412e896f197a 0x34ae2df8ae31332 0x34ac43d830d1099) (w 0x203c53388489a57 0x14040ba84ac94cf 0x2692696c2190426 0x269600c8a4104e6))))) (q (q (q (q (w 0x5ca0dfc1bf147d 0x76c25681b3090e 0x34be68c8bc4947f 0x1ac439b8b2f06b5) (w 0x34ce30a86349a63 0x1f1c69acc751151 0x31d44594d3791a2 0x17442f44d398fa2)) (q (w 0x1f3463a88ae9a77 0x235c424880f1a7b 0x350663a88689a7f 0x35164378d438f72) (w 0x23644588c750f9d 0x26b46a3cd2311d6 0x65442580190026 0x7d410d81911022))) (q (q (w 0x15826a4cd3b1a36 0x175c2b042398472 0x20742b14d4b8bb2 0x121c0e381729a9b) (w 0x25bc57484ad11e2 0x23e26a7c1850ce2 0x126c478881d127a 0x6cc38781730e6e)) (q (w 0xb546a781db147e 0x2c8c0fa82a3030a 0x23ac46c85b511ea 0x46216ac8790492) (w 0xbcc4bd837507c2 0x20444d280fb05d6 0xa8c3c9821105aa 0x348c6a48d190a02)))) (q (q (q (w 0x644d681f51a36 0x325457442d58026 0x29046a38810927b 0xb5410981951096) (w 0x352468c81f51a36 0xb5600c8013135a 0x86451fc34504d5 0x4c4d682d51a5e)) (q (w 0xb5668d81f50032 0x28fe0fa8019147d 0xf9c4fd8447130d 0x14244c8838f1076) (w 0x34f4424438f9082 0xe043c443e791ae 0x177c186886f10d2 0x348c10c82490322))) (q (q (w 0x1e260fa8175032a 0x2e72520c2a30595 0x7c38785d90e6e 0x4c41d838f13f6) (w 0xa1c05088410a12 0x21342df8a41046e 0x28fc40e83e70f12 0xb5410c82490f26)) (q (w 0x6540c8816d02ea 0x26b40fa8d1b1a46 0x1ed2050c0190026 0x27ec38a86791862) (w 0x64641a88411076 0x39c0c8830d1a89 0x65405081918a02 0x23a21c7c2d502ea)))))) (q (q (q (q (q (w 0x1bb44bb43e79a7e 0x178c3ad87550d2a 0x229a3c4c0c508a6 0x1e5444384bf04da) (w 0x31842b7426d916a 0x28fe45383ff13ce 0x2ccc24581ed0555 0x188c30d86db0cfa)) (q (w 0x112c51f80c1016e 0x22d43ca888704da 0x236c46982d90f12 0x20ea136c2d90f12) (w 0x9b4422884117c6 0x163c2fe426d9322 0x1c3c5998d2d1946 0x178c3a787550eba))) (q (q (w 0x1f143dd8453128e 0x9b43b587c90fa2 0x5d410c85010402 0x1e22136c9910426) (w 0x1fdc40987b100a2 0x864280826d100e 0x9b64c8821302ea 0x23744218d371011)) (q (w 0x16f41e483e704da 0x91c53f88890a7a 0x4fc63f821f0666 0x1ffc16a82dd02be) (w 0x6c469181c50546 0x6fc68d8213032a 0x4c4d681f50f26 0x1d842ff415f8032)))) (q (q (q (w 0x87e599861e838b 0x222406a8a750239 0x84c0ca815f0662 0x4c4d6801b0f26) (w 0x57e68d81f50032 0xe3c123c30d10e5 0x4c4d68d1b1a46 0x5cc0af82d50032)) (q (w 0xa8c0fa849b038e 0x23a469e88d684db 0xb540af8d2704da 0x71c0b981950362) (w 0x346c69182a30936 0x6400989ad03ea 0x6443fb426d837e 0x5d40df88451092))) (q (q (w 0x126c0e38173032a 0x9b40fa82190546 0x5cc0ca81b105aa 0x348c0df81c70936) (w 0x4c4d681f51a36 0x91a0c8c2a30032 0x6fc16a8d270142 0x26b468d8d2302be)) (q (w 0x71c0b982110026 0x640c882a30936 0xe3c3fb40a183ea 0x348c05088451092) (w 0x6fc00989ad1a36 0x126c0e38173032a 0x640c8826b0546 0x3b2050c1f5068a))))) (q (q (w 0x64602d81e11402 0x84c0b98235050d 0x91e18688468363 0x91c136c81d1a55) (w 0x22241908175032a 0x28416a834f0a02 0x6400989ad1a46 0x91a155cd1b03ea)) (q (w 0x211a123c34f1a56 0x21321c7c8e7030a 0xe3c186884519be 0x20744aa8247071f) (w 0x348c12e80a10556 0x346c0fa88890642 0x6400989ad0a02 0x2ab85aa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(8,1130529961582698643),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1080952980809744496),(21,130868728892618215167950853),(23,22838394147670992534588661047346903572227323732101),(27,1523770),(28,1144013822497103998),(30,89070240825351),(37,1884359),(40,6641399885817031630873),(46,9740205143287027277828),(47,9740205152083120300036),(60,14942214005766452543494),(73,11806208975238510813193),(80,8523323606392999534749),(88,990894183341326377),(101,9335115476717939490980),(105,12080873621),(107,314474553190503138225136828496),(110,152834129715218),(113,38387305919409498479984711),(114,779215655408902277),(115,12953542822),(122,124826276785104381853261853),(128,120409074008211),(147,1585320401322631191),(148,4259943249667425820696730748161613571557761030),(156,11946737823),(157,17114144825),(161,102762974766778877578125332),(163,84626873593023827017891857),(175,69823067010600747205419165),(176,10920724719606218121224),(178,130869835760325128897200163),(200,180756172468212224496955998228),(216,326708626829645251645669820472368083107980),(221,1324114368627269666),(223,1040434329870999715),(226,15348263093557152038974),(229,1035923583082487970),(244,761199607496974345),(247,15768827496442123310264593983873584913044992463107832351424518),(271,66634774113774053119234260910639431716),(272,12544781321171186032660),(276,285875019621617887318861433984877724999413681929453574),(280,128452426897000134244384806),(284,1144046262788374705),(291,345765104721387381039959492704914653913124),(305,1582186420220897410657437207363590),(309,8892258482369632387206),(310,2542546320564641975013474042926078023489101860),(314,8892253976570713374877),(318,10330991924071515758600),(319,9408767325229861380230),(329,1032478869355459468289701797907),(341,39382558056642544672692375929343189033),(343,127243427466069938408988725),(349,2292174757820739162940200003551238),(354,16980467941),(356,12752142471),(362,7600900826617349382268),(373,104466155389082),(376,14794640053176776130566),(406,9335083922380335382668),(407,311984466277949301900057903110),(415,9408767325229794173062),(416,9408920467961110290625),(418,102815747006621),(428,139104060407995),(434,1139531664957178016),(436,89070240825411),(441,887298196832829572),(442,138002401026172),(443,950348591616016516),(444,9224173766658688598148),(452,11953868503918762827780),(453,11953940561512800755716),(454,13691822212),(455,345765104721387381039959299048480470016037),(457,21878079559),(458,21878325319),(459,1144045712696983726),(460,5071181815189021458868478737162394),(473,2271899778577775274351287710793772),(475,923326993851793540),(480,628949709146599426510627586180),(481,1058434982672908420),(483,128657491853447),(488,12544308434414017814548),(491,128452353245149422426816524),(512,12986944727637813633041),(514,12396716465226405969936),(523,7221379653189284155017187784163349),(527,1531274456545656852),(530,31058203380799044118089469299689727936318880743430),(531,102762974766782726070222921),(539,12544308439912179998740),(540,15237582615369187237914),(546,945861755995310209767865737278),(550,12987079838376621506589),(559,56494705126883906596175131822382088212),(569,139652943790238),(573,14093884491596093202491),(575,140203773141126),(587,1062975419295498403),(591,1053968771944571042),(595,31058169933765299298639091808047630361364256571396),(604,125908175724700),(630,279803768023152512159233417241),(631,124826092376219787239112746),(635,15495557789980421390368),(636,113812339851321),(651,105565196886075),(658,1139541013222342768),(673,13577312604388931788841),(680,13503521126143666995246),(686,1144046262788374758),(687,1080995317913796782),(688,1144046262788374702),(689,1144046262788341934),(690,1053968771944571045),(693,881448370989423695723153989668),(708,287234733838021518402490253380),(720,129359564235807841105625138),(740,14020088513050473832525),(750,23575750718060684598444038),(752,841868446055898504834054791188),(769,1720444884026638398),(770,76776013998561125484421298),(778,14351864145614343290884),(779,14352044320389790793794),(780,14499438098204019703812),(781,14647012050793696116740),(782,1582191371073917402547305542893572),(783,14794766178158820032578),(784,129659803073003585993244677),(785,15089733908562725355524),(786,10293760624173689438274),(787,139105066270805),(788,3449141),(789,3481897),(790,14610172612439680614406),(791,10367322397394931597320),(792,14351918195407746891782),(793,3547417),(796,3350793),(797,3285261),(798,129661795582611912733114394),(799,14462598659850004201478),(800,126035018195834416413818922),(801,193137991266184144307630505990),(802,126035018231867610875183154),(803,15089787958356128956422),(804,123314344747336099095494722),(806,3252503),(807,139105000104171),(808,3350807),(811,10367579129515149434912),(813,693275741587213894793495289881),(814,3449113),(815,3219739),(818,3481929),(819,3252517),(822,3252519),(825,3449129),(826,139103993372892),(828,3547433),(829,3219755),(831,3285291),(833,3416365),(834,3481959),(835,11252865191024542220294),(838,2535541386515820107624435880763400),(839,2150158270771006118228631549427716),(842,3547445),(843,3383611),(844,3416379),(846,20604616106232043150359809046951886854),(849,20604372732173893116636693531193294852),(850,3350845),(851,1144042962843959422),(852,1657456062095818800),(853,3286111874179291240596150509764612),(859,3547457),(860,3187055),(862,3252549),(864,3252551),(868,3449161),(869,3481969),(870,3514697),(872,1076457628526428294),(873,277332120402588647808542720046),(874,14610298737421724516418),(875,12752068771),(876,14499618272979467206722),(877,15053020595190753755202),(878,3285329),(882,89070240825416),(885,99136086609449551277662233),(886,3449173),(888,3514709),(890,113810326306948),(891,774708206148550700),(893,756693807639068712),(898,3514721),(899,1144003375592931454),(902,13134568225872584286281),(903,3449189),(904,14056941461103860006980),(907,15237542090120171896870),(909,11843061914494528831508),(910,1026909785281298532),(912,729668911339962396),(913,1035916984536039526),(915,99517144924184),(916,89070240825428),(919,810737003167514676),(920,107598567364772951415431204),(924,864780198695960640),(925,89070240825368),(928,124826092412252981700476978),(929,1134996176338190460),(930,89070240825440),(931,1126002723126517919),(932,13134644785966536302633),(933,1139531664889217068),(934,65893984305373307922112576),(936,139105000054957),(937,128657491853396),(942,3383679),(943,9224430485583491866778),(945,1135933792441156705994167803887624),(950,140204511314071),(952,1126002722589589651),(954,1035923583283822759),(956,8154447271713762754692),(959,7600927848214979387526),(962,8412471988114417819676),(963,1058448728179105946),(964,20771662175345689708302712703713312793),(968,8855464068462991482920),(969,510089633756252594936701231238),(971,5152276789468475225108085965226110),(975,1053962173263855674),(978,94563637616693),(990,1148524020402372762),(1007,62870636635070970534658181),(1010,1053962173263609884),(1023,1148524020402372778),(1038,17114292394),(1052,14647012061241271173124),(1064,96717644530288697490612249),(1071,11946737687),(1075,120409476784285),(1087,986391134744920196),(1089,8191345281055680061597),(1090,65894058146394448495747219),(1092,65894058146394448495747235),(1094,62266690270133665270054970),(1096,20771479616322655426023469252228661254),(1098,29015916924344762684801028),(1100,6494033130150792765585),(1102,415961757322706005379592093700),(1104,89464237146013418689732616),(1149,12987016787980898795549),(1150,125906229543081),(1151,107598678045244541303857188),(1152,71333670855769177309012108),(1153,99517749108905),(1154,3416373),(1155,5071181823046891671876383026725021),(1156,99517747994645),(1157,3416405),(1158,11843332163461546917908),(1159,3481957),(1160,2924853),(1161,11400610314489684574244),(1162,160950945523554994069216460832),(1163,12148121763),(1164,1026915284316102803),(1165,1360019),(1166,8855234388183685071007),(1167,3383655),(1168,2941285),(1169,3416445),(1170,71335257271255916770336908),(1171,12148162581),(1172,487303957775041808860014900882886717734918),(1173,8707655931444088512657),(1174,193140408490553001469529890820),(1175,2793781),(1176,89464237146016167670128648),(1177,2531609),(1178,16980590701),(1179,131404391661743),(1180,14094316844858177667182),(1181,16845807780),(1182,314470926117851349310339678249),(1183,1139534964633067698),(1184,12752167062),(1185,15237582629114559127614),(1186,3137905),(1187,309521886228302927063826473008),(1188,1535780805421957152),(1189,13023694084103341473824),(1190,17114833132),(1191,2150158270771006118235229424582662),(1192,1004422574141300882),(1193,1080995317913796785),(1194,1482916),(1195,139105000005813),(1196,314473646569853338256736239648),(1197,314473646569911886701293961296),(1198,140202900938930),(1199,95668115996756),(1200,2629941),(1201,139105000005805),(1202,797230050293841964),(1203,1035933474190286912),(1204,139105000104109),(1205,102266125385793),(1206,12148088995),(1207,3416421),(1208,3023205),(1209,287236244995291529240704819241),(1210,927847637453086854),(1211,841892317396752659698623479828),(1212,927839390578950288),(1213,927846538478362758),(1214,12751913095),(1215,2924885),(1216,7600927858112328761478),(1217,140204511707329),(1218,11342733462),(1219,13171538285660035973212),(1220,1053962173263740972),(1221,1139541005369638956),(1222,99517749108899),(1223,619032286222284303674125713542),(1224,15302295669),(1225,138550008356917),(1226,16912392245),(1227,138542827610136),(1228,38387896287284599861002288),(1229,12953542806),(1230,12987070831176964505632),(1231,3137917),(1232,102266124640309),(1233,10957852424074271727652),(1234,62266579571652625077354636),(1235,13135149197371340767268),(1236,12550660246),(1237,138001259675772),(1238,66195588485396870957416580),(1239,1135009369000779821),(1240,137451504263341),(1241,13577312604387119996973),(1242,1607847196626649136),(1243,7971868421698958719153862389284900),(1244,13577375657532561612880),(1245,1126002723126501533),(1246,75565464626740940365758598),(1247,3121493),(1248,1720444882952634419),(1249,13577312604388260847633),(1250,3136320309993406652420),(1251,13134604257418516668452),(1252,8892258491165993844870),(1253,7600855791170697257094),(1254,1004400035360940166),(1255,12550840484),(1256,995382389537726610),(1257,121506639339669),(1258,137451907014810),(1259,12101573072442572193800),(1260,9335110950025413558412),(1261,61151141008452736484956076237912571952),(1262,2629913),(1263,3514649),(1264,119859250946199),(1265,8707786537483153735837),(1266,12544168821175362166809),(1267,84627500849882925092773908),(1268,13134604257418381959203),(1269,693275741144415467583658205204),(1270,1139541012483776624),(1271,12544240884268099248148),(1272,9335119983066211024940),(1273,102762421346442267177754644),(1274,102762421346442267177951261),(1275,84628386334139105665007636),(1276,10921224623563372568612),(1277,13134568224771998818340),(1278,1026919679476400193),(1279,2793753),(1281,250079907973828805620891025416),(1282,138663793022593127563430887432),(1283,1445708812874547232),(1284,13134536697925339783204),(1285,14093884494345342271579),(1286,12987016787981905764384),(1287,17614238568164229386743450646725435398),(1288,160950945523554994069082210312),(1289,8855441564211904577695),(1290,127006345150633),(1291,8707786535833684967581),(1292,1053962173263708200),(1293,13208440776058035019846),(1294,9371810779537410039833),(1295,16980598910),(1296,15495773982006404784160),(1297,12986944727638283100185),(1298,7600927850414807957638),(1299,11945697303),(1300,12544339976654510792724),(1301,12544348973407935283220),(1302,255045572327589054522597621764),(1303,12581201935207095877700),(1304,459406197741830160),(1305,240188175866946180767973277704),(1306,7600927855912097652870),(1307,102816485245076),(1308,1144019866925113397),(1309,106115624181929),(1310,15495828038947439476828),(1313,131403183644834),(1314,837765198806908986),(1315,13577312604388260913200),(1316,1080989263283986477),(1317,137451705688218),(1318,1148531167496110214),(1319,7600927850414539522182),(1320,1026913077574344741),(1321,927847638929375366),(1322,8707642418996274503813),(1323,1148524020402356384),(1324,6383294111765882896529),(1325,995415926924337330),(1326,1026915276597567525),(1327,14020592917858611003484),(1328,4259959602164281396509218573616645756223717438),(1329,102265051390005),(1330,287231409033704615444144693268),(1331,8855464075062946955301),(1332,1085498366912733360),(1333,1026913077574279192),(1334,16911966267),(1335,129205368479917),(1336,1337631218984419376),(1337,1148549861274534057),(1338,995408229403304106),(1339,140202565394622),(1340,17114079391),(1341,12752142495),(1342,1067482317055287474),(1343,1126004372998037667),(1344,7221300425027028185613078895034388),(1345,12752142483),(1346,12101519022649973981192),(1347,12886425725),(1348,623994319924183912684473098265),(1349,10293634499191645536262),(1350,13208400242012121243686),(1351,13208440776058035019814),(1352,12752216214),(1353,12544200348022356475909),(1354,139102986281044),(1355,99136086609449551411879961),(1356,102768066640152603845730333),(1357,13577312601638340780073),(1358,139102986280984),(1359,139105066909720),(1360,12986944723789992796192),(1361,279803768465896882977187799065),(1362,1126029114962755762),(1363,12482781229),(1364,18777576745704398377020355856252010521),(1365,11363649242107258019859),(1366,279803768465896887926399508505),(1367,1139531665829634181),(1368,521340668457900251849929461494952183275588),(1369,12147990675),(1370,815240603533082720),(1371,810742495289237556),(1372,119688341966159519812812806),(1373,38388006967746293205270566),(1374,1139531664486514732),(1375,250093207523047756379608817689),(1376,1053962173263904832),(1377,1053962173263806516),(1378,1139543211641307188),(1379,12544308438262509371411),(1380,13577312605488040771629),(1381,9335119983066211024996),(1382,107601481981870591814664228),(1383,584378428267149782079415623825),(1384,2576128492272046993798200480104454),(1385,89463204128345290686365721),(1386,84628386293598462681448465),(1387,107606942218116410311876681),(1388,16980344941),(1389,139104395952301),(1390,107606942186582415551791124),(1391,10921224623562902765576),(1392,118780098020886115820675078),(1393,14093884496544566927422),(1394,4103509998749566675668713971934376837274386438),(1395,125906229543085),(1397,34156213124709236575961120),(1398,14093884491596093177915),(1399,1482789),(1400,10940022933),(1401,1035932928931324066),(1402,8486533703786325909568),(1403,864726315578892297),(1404,102762974748764479068282905),(1405,864790645868568640),(1406,279807093454676733519435530269),(1407,864746659497156672),(1408,1607847196761096240),(1409,8486317523306758316182),(1410,85766269313049),(1411,6678451024144154787912),(1412,6678392463599935520796),(1413,1080995318115123374),(1414,732945134742291729435532140552),(1415,107598678076771388835078185),(1416,13577312600538829398064),(1417,9335119980317432512564),(1418,14130728437398698213444),(1419,130872897946866261183111176),(1420,2271892346101135253292025345753104),(1421,10256961715467876229138),(1422,2892073),(1423,732882568219427143149739647001),(1424,1261038683667202055),(1426,927847637721546886),(1427,2576145827663652890332513010057222),(1428,104465551376407),(1429,14093884494344469569567),(1430,13577375657532494487600),(1431,7748791630851416374204599888117793),(1432,12544308441011691626516),(1433,13134604260167564173348),(1434,7748752016770159183487358692892704),(1435,14093884496544566927454),(1436,1134975281522778137),(1437,1135012667535614005),(1438,102762421346442267177754649),(1439,7600927850964630765702),(1440,76169005136289776645873788),(1441,1085480772847272070),(1442,76169005158808874831290492),(1443,815243895893352488),(1444,9297974262547024977979),(1445,15385147566806989971476),(1446,99517413433477),(1447,279804977834523939713377894420),(1448,279807697917586540832881877017),(1449,17114341536),(1450,14093884494345543311407),(1451,1720444884832141391),(1452,31058203372630273186007338237769100807082520657924),(1453,84628312547162811229478932),(1454,1139548160047939757),(1455,1531287650685181972),(1456,14094172729670101770343),(1457,1080963427982352496),(1458,193520556695584),(1459,7464659628802952618334504932991017),(1460,8701985649526468428358170804748304),(1461,59157481271699920684394254776274288644),(1462,107606942218116409841975316),(1463,1531270607986597908),(1464,202317723459632),(1465,7140240110045289796707033200984080),(1466,1482900),(1467,1261038684137005063),(1468,12986944728738533384224),(1469,153826074712310752356334116195437035700228),(1470,815240603533221912),(1471,15532973720976403112004),(1472,1393944954803470532306562123364968728857985028),(1473,1531287651155091523),(1474,864785694038827049),(1475,76473302829213114661445684),(1476,1139548708125704244),(1477,127241398085506858100137992),(1478,125906161401896),(1479,1080992568060772464),(1480,279807093454546111535371173905),(1481,89467077944596921065857032),(1482,76473302901278406085574720),(1483,1139548708125802560),(1484,15385039467769938346004),(1485,1135035763589218428),(1487,140204578537530),(1488,140200686035110),(1489,84627500849877976820645905),(1490,104465551368355),(1491,1139543211641208872),(1492,34894767849227468366422464835095647484215759716358),(1493,564532698138107373520033136656),(1494,254443782598804386995855790819634961150088868746395664),(1495,193520556802127),(1496,125906228445212),(1497,114852565098911132782657613),(1498,8117553783565471350924),(1499,12101424440460527869977),(1500,815240602995916828),(1501,140200686010518),(1502,62266801009147651730702470),(1503,115457101795695841719967806),(1504,115457101795695841316945967),(1505,15385039467768126316549),(1506,9298244510966569345148),(1507,2048768509300306193827614299308036),(1508,13134604257418785103940),(1509,10920972421984172711972),(1510,1032478869355459469938767912995),(1511,815240603533221972),(1512,9408767325229592871046),(1513,12544308434413077823507),(1514,8707732492637753811089),(1515,8486317514509389709340),(1516,37783433354953238614933524),(1517,1069634904403401927167738265668),(1518,13577312605487772540976),(1519,54708505573078932489248853),(1520,1135006623242363004),(1522,106390084321065884673318929),(1523,287229897544375191933047832584),(1524,6678451024144154902600),(1525,6678496062888065990684),(1526,125906229297196),(1527,1031423831543480348),(1528,13171547287910951477328),(1529,99512245125148),(1530,119988322805682997972582406),(1531,12580931673594418855944),(1532,12147990661),(1533,132504104575136),(1534,9224358429639325401245),(1535,99517413433428),(1536,1556615),(1537,12483272769),(1538,2892057),(1539,986392784549593245),(1540,131956697530471),(1541,12987070831177568526368),(1542,12752167078),(1543,90720179495058),(1544,12148121769),(1545,102816485318825),(1546,128654404575399),(1547,1126004372997906579),(1548,623997344674162589130818617468),(1549,254446340226679247139477459419668195892767560025972742),(1550,32644723786275776908001300),(1551,26307264583),(1552,140204511191207),(1553,864790644794064940),(1554,6899875013320668119180),(1555,3023169),(1556,801730902014722113),(1557,102266662002753),(1558,5172633490885483943988442264109088),(1559,693275741144415474181533311001),(1560,89464679944441726964629529),(1561,2892105),(1562,8486317517809133043862),(1563,106390084249006641368277017),(1564,107598678076771387828633636),(1565,84628386293591865611698196),(1566,1148557008368713906),(1567,3726625146244608368665),(1568,314470925711887851907893633044),(1569,15369412771),(1570,13171497736768634634308),(1571,1445717610175758384),(1572,732894658104826097096957657113),(1573,2576170576490284032236265043787782),(1574,1032535083446701222033088610324),(1575,4259615215139179625607818890244983145778774022),(1576,96718751551107551981854752),(1577,16980476139),(1578,292187098531859823111512309828),(1579,2292184664665230442981362846007328),(1580,84628386293598462681464849),(1581,14093884496544902397999),(1582,111225344864155834132070433),(1583,12987016787982039982112),(1585,9408767325229592846470),(1586,8117409651884117090444),(1587,27808430157957108569636872),(1588,111225861386506744732852297),(1589,8707655931444088512645),(1590,12544348973407935168532),(1591,89464237146016167670128678),(1592,810742499315818548),(1593,140204511314098),(1594,3726625148993387438105),(1595,8117553783565672751244),(1596,129205166956698),(1597,98967388733492),(1598,1657386792527208457),(1599,7600927848764735201414),(1600,596743320480203008157689331852),(1601,1139548160853123229),(1602,982954919004746136508650536964),(1603,126458737082518),(1604,7221340039108027049869439289032708),(1605,1148555359436677295),(1606,12987079838376689098832),(1607,108203546859990918712016934),(1608,12987016787982040137801),(1609,34155881083312061513310249),(1610,13171547287910951477296),(1611,869297544165146778),(1612,17114710203),(1613,1765467132109578274),(1614,140204712960173),(1615,1144016570403504253),(1616,3925104037161382567480636527985430687037726726),(1617,21103786607843360405955800021114101766),(1618,138551350435869),(1619,105564391022645),(1620,15503483030),(1621,84628386370172851560062996),(1622,12544308438262509412371),(1623,102762974726246480931627033),(1624,17114808527),(1625,14899789971),(1626,15772393628),(1627,8855301945472603070489),(1628,1139536614571860141),(1629,115457101795695840645857311),(1630,13134644792563942072356),(1631,12953542832),(1632,1148557009308401886),(1633,12550840468),(1634,4827723575302964489453575601365126),(1635,16980590797),(1636,8412580083305594781745),(1637,8486367059600433004593),(1638,864785694039113777),(1639,99517144998021),(1640,1139515171880214682),(1641,68915450169053607925415964),(1642,13614219603334830768164),(1643,129207448993948),(1644,85770296262701),(1645,9371761233896812986494),(1646,99516809191489),(1647,38388006967746293205024816),(1648,76473302901284452192051362),(1649,14093884496543895527471),(1650,17114833101),(1651,15438527302260322052902407753393971750454786768955),(1652,53801885008857803241857072),(1653,864785694844256309),(1654,127005539770518),(1655,12986944723789992427549),(1656,104465551237267),(1657,810740296735727641),(1658,1080962875004944449),(1659,279804977834523939713377796104),(1660,864776898751234107),(1661,1458311),(1662,792357794110543849011028623408),(1663,16980590685),(1664,8412530538214551486492),(1665,30528955996469640005132313),(1666,7600927857561365094534),(1667,8744788135113588580515),(1668,12483272757),(1669,13134590743870720876589),(1670,38387564200851426981093421),(1671,12953567281),(1672,111530048142223624534130696),(1673,139104060285085),(1674,15237870862240093970535),(1675,12550791337),(1676,9335119974269313196195),(1677,7600900826617349382285),(1678,89467152235984621580714020),(1679,1080956275988635697),(1680,8855247895676850700337),(1681,69219046881190300020400268),(1682,5152326320068028370026803543539752),(1684,1135012671294603304),(1685,345764771684221689079531131511939258458148),(1688,69792217973647604457163102731517755440),(1689,9777071615334374490116),(1690,3726674695186358280217),(1692,9371513498528542793769),(1693,16980476091),(1696,58032165966646245971009561),(1697,7084004634600371822633),(1701,1130535463905878190),(1702,8855513642147914301610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461467,get4 s2461467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c124881d1a49 0x34a21f3c32103ea 0xd3c2ef83e7032a 0x348c16a82ab0142) (w 0x1e1c07d89a51112 0x7c28e8d1b03ea 0xaae00c8013135a 0x33d21f3cb631091)) (q (w 0x147415582d516c6 0x6400989ad003e 0x222419888768557 0x4c4d6801f0a3a) (w 0x1c2a225c2ab0032 0xcc4444451d9286 0x250e00c8013135a 0x250c050826d10e9))) (q (q (w 0xb540fa8d1b1a46 0x4c4d688890642 0x112c15585010032 0x21cc0c2883484db) (w 0x250e0ba82130f26 0x26b41558d2304da 0x346c0fa80190026 0x21ec674887484db)) (q (w 0x21cc151881d038e 0xaac2258d2305aa 0x5cc68d82130492 0x7c24e826d032a) (w 0x7d400c8013135a 0x65410987930546 0x346c0fa801904da 0x16fc28e8cbc82e7)))) (q (q (q (w 0x84c409880d02ea 0x1fec3c987ff02be 0xaac22581731016 0xc8416a8d230546) (w 0x1e1c07d89a51112 0x6400989ad003e 0x35320afcd1b03ea 0x13fc13582370142)) (q (w 0x176407d815f0432 0x7c444849d0f0e 0x4c4d681f51a36 0x142449e415f8032) (w 0x9241358d2482e7 0x84c0b38cc4846f 0x7d468d80190f26 0x21d4695887684db))) (q (q (w 0x9b6198826c8557 0x34a4155824719e9 0xe3c4a142478bbe 0x299c1098249046e) (w 0x14244fe423782ea 0x337c43b42ab99ea 0xaac439887510f6 0x91c28082190492)) (q (w 0x15741368917046e 0x6400989ad1a46 0x20740af83bb05aa 0x346c0fa8345134a) (w 0x9ac2968218846f 0xa8c5d28212848f 0xd1412382370642 0x640fa8d1b02be))))) (q (q (q (q (w 0x21dc0b988348557 0x5ce439887510f6 0x14241c7cc95138d 0x5ca225c847109a) (w 0x112c422451d99ea 0x9240b98991061a 0x9242ef8d290a3a 0x27c06a811c82e7)) (q (w 0x5d410d81b107c2 0x29fc2d182a30036 0x157413682370642 0x57c12382ab0776) (w 0x346c40e8345134a 0x5cc00c81f50026 0x4c4d68d23134a 0xeec2ae826d0556))) (q (q (w 0x346c0af8345048e 0xb540fa881d0032 0x5ce09280ea82bf 0x286050891702bd) (w 0x1cdc0afc3ff0add 0x2320d8c9fb0e1e 0x313a10dc1391a2e 0x1384475423787fa)) (q (w 0x28d2155c50d04db 0x342a1a2c8cb0032 0x1514136844b9602 0x21e412b82ab11f2) (w 0xd3c0de82cb068e 0x232c050882f0546 0x1374478896d1096 0x9b41a2887884db)))) (q (q (q (w 0xaae286844a84db 0xd1c42683091061 0x6f44b682a30596 0xfd430588ce868b) (w 0x10a4305444b87ee 0x7c24e84f10b5a 0x33942f485eb08c6 0x14762e8844b0546)) (q (w 0x174422580a10689 0x138429c434584da 0x174400f84630bda 0xffc4da455d8142) (w 0x22b40c489fb0f0f 0x211c66588d511be 0x1c3441d48899056 0x1c3440f493d9082))) (q (q (w 0x25bc49e82ab104a 0x209a49ec5710e6a 0x1c34387873718d2 0x24f412b8ccd103e) (w 0x22261a788890a8a 0x222441483091089 0x24f62e88cc69113 0x25b4280851f1111)) (q (w 0x159c49e855d0142 0x158e12285629113 0x2fc249ec5d10bd5 0x22fc452870d07fe) (w 0x230c45d88b709c2 0x2d3a444c5011112 0x1f0c4528151018a 0x20fc45d88b7117e)))))) (q (q (q (q (q (w 0x13fc2b182ec9287 0x250c2ae849d03f2 0x17b4223846509c2 0x25b415185671112) (w 0x220a0fcc5f10ba2 0x7e41a244ff88c6 0x8da0fcc26d09ba 0x3434385824b0eba)) (q (w 0xc844398d0b0556 0x86c36b84e1011e 0x21c41518545037a 0x1e04050881910ea) (w 0x28d441a886510d6 0x21ea0dec96d0032 0x6451a81bd0a3a 0xbcc0868366837b))) (q (q (w 0x138429c81f504e2 0xefc43685e90bd6 0x17440fc81bd076a 0xa8c2b384dd04da) (w 0x7e602b83a4837b 0x8de2328463003d 0x232a136c955107d 0xadc41f43458602)) (q (w 0x7fc0b88169068a 0x5c604583bf10aa 0x25541a2c30d107d 0x157626d88c28a3b) (w 0x5c428e8cbf10d9 0x1476465820b041a 0x39c411831110d9 0x5c428e83bf182a)))) (q (q (q (w 0xc2413641719196 0x9b4073886c84db 0x7f40fd8c1502d2 0xefc0b889ed13e2) (w 0xae20b8c3bd0116 0x172c65841fd93a6 0x201427188c684db 0x158e19e86108a3b)) (q (w 0x65415c80110de9 0x22262d38955034a 0x233c65881cd097e 0x250c180883e9287) (w 0x32c45cf84db1186 0x1c324a1c3b5119e 0x261e2d78453130e 0x250c2df88b71176))) (q (q (w 0x2f142ae8501114a 0x147446383bd13da 0x250e16c87c28abb 0x269614e85d105d9) (w 0x2694198830910d9 0x269641f82fd006e 0x17442f581fd05e5 0x19544b7870c83fb)) (q (w 0x4fc02d827d116e 0xb2c1a683670f86 0xae401a81af02ce 0x734045808912aa) (w 0xa540fe82950942 0x230c452826d134a 0x208c29d857f09b6 0xefc1da84a10aba))))) (q (q (q (q (w 0x5c428088c70112 0x137c45f41718a3a 0x1bd20b8c8c702e2 0xfdc2b141fd806a) (w 0x1476467826d87ea 0x14ee4aa8c0f16e9 0x15760ca81a50de9 0x1bd22b1c19d18d5)) (q (w 0x15fe06680cf131a 0x17a237ac4df118d 0xfdc2c082831112 0x231c045808107e2) (w 0x15fc3f2408182e2 0xefc1da83130572 0xc444118295077a 0x31d445b4283868a))) (q (q (w 0x1f0c37a88bf114a 0x232c26d8081107e 0xd3c46388050506 0x17fa040c8c709c6) (w 0xb2c42a83210b8e 0x9b414a80e7119e 0xe840d984c30982 0x1d7433c86cd03ba)) (q (w 0x20fc38587150e26 0x16d41c08c750962 0x9243e1805b116e 0x136c4618489114a) (w 0x160413c88230302 0x138c40286f5117e 0xfc40b8808110da 0x2292040c8c707ee)))) (q (q (q (w 0x97439b857907fe 0x27ec45241718102 0x22fc0c281710e1e 0x17a445b85010a62) (w 0xc2401b882306ea 0x22ec46583b505ea 0x309c2bb4171861a 0x5c428e886c83bb)) (q (w 0x170c1be8ca284db 0x180c57183a517ba 0x19643ae86650d96 0xffc440878f0ca6) (w 0x2f721a2c0810a8a 0x1bbc1be86cb1946 0x11dc2e1842117ce 0x22043c7860315c6))) (q (q (w 0xfc6040854507fe 0x1084465844706c9 0xfc43b0890b1456 0x36409f84330812) (w 0x230c1a280ed01e2 0x16c63a88bf09b2 0x9b40e688a51176 0x21b43e180c50b72)) (q (w 0xfcc1fa88b702e2 0xfc609f8360868b 0x17a436585011371 0xc0407688cb0cb2) (w 0xa74219885501b2 0xfcc1fa85a70b56 0x642260c081018a 0xb2c06c81b31a1e))))))) (q (q (q (q (q (q (w 0x136446184c1059a 0xffc02d8c75117e 0x22dc45d88a5018a 0x9b40b8886d0102) (w 0x5c63e183450642 0x6462bc82af0e6d 0x7f20b8c94302e1 0x9b65ba89551886)) (q (w 0x324c411855d12a9 0x22dc452826d117e 0x2041f983f51966 0x178a0b8c171107e) (w 0x142420e826d937e 0x22ea157c5b10702 0x59c073417182e2 0x13065fa86d4868b))) (q (q (w 0x6ea261c1b301cd 0xbba28ecc6f13d2 0xcdc30943998732 0x1e7c1fa83f7173e) (w 0xef61df83bd076a 0x230c0b884dd1009 0x5c60b888048abb 0x3600686690319)) (q (w 0x230a0c6c3bd119d 0x14244c343bd89ba 0x114c2d880d68aff 0x138445f40d787fe) (w 0x5c404088a50afe 0x16ae45b85bf0aba 0x20fc41185a71205 0x63418083050c16)))) (q (q (q (w 0x21b41fa83f7119e 0x1c320c6c1710506 0x16ac45d42839242 0x16a426b418d831a) (w 0xfcc1fb81c30596 0x9449643f782e2 0x2dd40fe89548b53 0x25b41f983f51966)) (q (w 0xc8c42a41fd82e2 0x232c2e585d1119e 0xfdc46143f3831a 0x2242f8847b069a) (w 0x215443680810116 0xadc0d185388113 0x5c41df83b51826 0xfd614b80810ace))) (q (q (w 0x232c46785cb0895 0x79c1af43f7831a 0x5c40f3c0e70662 0x16ae2858ad08897) (w 0x184e13082510a06 0x22ec1c083ff19cd 0x13744618545116e 0x215404083f702e2)) (q (w 0x343441f444b8896 0xc8451d882303fa 0x22fc1ff85b50896 0x22dc27088a51176) (w 0x5c404084dd1186 0xdd42f441fd87ee 0xe04558847b10aa 0xed427088bf0b6a))))) (q (q (q (q (w 0x21b40c688cb02e2 0x22dc1fb854503fa 0xef4452808107fe 0xd6a1dac1711176) (w 0xa7417641dd83ba 0x1b5c42a81fb077b 0x77419083f30646 0x22c1df882304ae)) (q (w 0x2041ff815102e2 0xfd445f84f90a62 0x1d744b780890e1a 0xffc2b787330e6a) (w 0x1f0c436818d1196 0x22ec04085450a02 0xed426e88c3114a 0x22dc0fe83f702e2))) (q (q (w 0x1c344b8856e8103 0x22e14a88fc8113 0x2041fb85bb0ab9 0x5c627188ee8103) (w 0x23540c6c38113c9 0x7f627088e7115a 0x3641dac29d059d 0x12c428c8570877f)) (q (w 0xec402d8389080a 0x1c9406e846101de 0x1af432686f90dbe 0x160c55c82f10c62) (w 0x5445bb896f0b1e 0xf3419383250bee 0x163c2c18c888713 0x18640f8816487e7)))) (q (q (q (w 0x163c2c983a90756 0x120c235846082cb 0x7540b28405090a 0x1a0406e80ef00b6) (w 0x18fc32686f90dbe 0x18b4178863100f2 0x7c65b2863316ee 0xea62e8898b0bd9)) (q (w 0x235a1fac93d11b1 0x23642e8882512d2 0x112e01b80c507ef 0x10142a886b90dbd) (w 0x37223dc4830c06 0x2b4431680090c9a 0x11ee5b2847b08da 0x1be436f846116e5))) (q (q (w 0x13e65b282f10c62 0x118420286dd0df1 0x13e423681270906 0x10142748b6a88c3) (w 0x163c2c184830c06 0x14041ac88b089f3 0x1af41c584ad0a33 0x111c27c846d0c5a)) (q (w 0xec423089e5195e 0x32ac0758b6508f6 0x1bc4382890f16ee 0x1a4c348875d13be) (w 0xdc22582b30d16 0xc3418582f506a2 0x16442c785930b06 0x94c0a882d90b76)))))) (q (q (q (q (q (w 0xec612d825d049a 0xf3624083cd0905 0x112e458898b0bd1 0xfec1d143f387e6) (w 0xe540b281d507e6 0x1cac35e86c10cf6 0x154406280b70e5a 0x1b2430182b316ee)) (q (w 0x1d7434a863312de 0x1bf438486ff0e02 0x16ec2c98583079a 0xdc1ba83ab05b2) (w 0x75407743ab8792 0x193434080dd02ca 0x2ddc31680790c7e 0x111c24287090c66))) (q (q (w 0xb6406280b707ea 0xfca0b2c037074e 0x32ac1e8862d0d7a 0x277c378890f16ee) (w 0x59415986930d22 0xe9c2c885930b06 0x11b41e4803706ea 0xc3417a83510756)) (q (w 0x97412d83b105b2 0x5960a88253049a 0x1a4448784b30895 0x163c2c985830566) (w 0x7c20eac3c906ea 0x12cc38a87130e0a 0x75406280b70896 0x5941fd83cf0796)))) (q (q (q (w 0xdc1ba83ab08da 0xc3418582f506a2 0x163c2c183b10792 0x934129815105b2) (w 0xaca0b2c25b04ba 0x13c06080f11266 0x30616c85930b06 0x17444128b5d11a5)) (q (w 0x6ec6378b591162 0x19b422380dd000e 0x17e455c84810c9a 0x2d941ad8325064e) (w 0x2ddc65580eb15aa 0x1bc4382862b0d62 0x1a44314830913be 0xacc18680370d26))) (q (q (w 0x16ec2c9858305ea 0x544060816505b2 0x75661888a68377 0x120424184030711) (w 0x2d941ad830d0bf2 0x277c38286b10e6e 0xb6433886770ce6 0x3140a880c102ca)) (q (w 0x2de0dd80b7017a 0x1204060c5f906b5 0x31405b81d482cb 0xc3418483f70376) (w 0x6ec06282f5006e 0xbd41fb8036816f 0x229a0ddc0b702fe 0x2dc0dd82b11882))))) (q (q (q (q (w 0x75c06041bb861a 0x18cc38080f10902 0x32bc37986ed0d6e 0x160c22381bb018a) (w 0x2dc0a882d90b22 0x1adc38081648183 0x160c65786f30dda 0x15c20b2c1510b22)) (q (w 0x18c436f84050a32 0x5445bb8cab15aa 0x100c3c58b5883ab 0x136c47a41d79552) (w 0xe261d481f191e2 0xb642dd858303ae 0x1b2c0ea41d7818a 0x75c37986ef0c66))) (q (q (w 0x5fc0c28b650906 0x30405b81770306 0xbd401b830d018a 0xc942fb816508a2) (w 0x5441ad85f9064e 0x2dc41c441d585b2 0x2ddc6558ad516b2 0x1c0c319890b0d96)) (q (w 0xc9c0ea87090dfe 0x16ec2c1835b064a 0x5dc0c1817f030a 0xc3406280c1016e) (w 0x54417a803705b2 0x13ac2a1838883ab 0x36c5ac854d0462 0x1af430b86151572)))) (q (q (q (w 0x2d941c581d30d76 0x32ac07580f115aa 0x1c145af89e516ee 0x1ad4485865d0d96) (w 0x75435786b10d66 0x160c0b284510892 0x5fc0c285bb0b22 0x30405b81770306)) (q (w 0xdc16c830d018a 0xe220b2c15105ea 0xc3401b816504ba 0x5fc0c285bb05ea) (w 0x2de0dd80c1016e 0x160c0628bf7195d 0x31d446b40c18b22 0x31d426c88dc82cb))) (q (q (w 0x16ec46f88d11152 0xbd401b40b7816e 0x74e29e8c468377 0x75632680a501b9) (w 0x163c2c1850d161d 0x23a40b288ae83af 0x8c626c84db02cb 0x239c1c4cc751159)) (q (w 0x8c446a88ef09be 0xea649782b28463 0x22a434986f11455 0x31463a82b31162) (w 0xb642c885930b06 0x2e4c07643ab830a 0x1a4c34889df0c56 0xb642c985830566)))))))) (q (q (q (q (q (q (q (w 0xdc06c899a8763 0x16ec11843f38182 0xfd620788828463 0x13641fbcd4110e5) (w 0x2dc2dd887510de 0x112e1d588ea816f 0x22ac0c28ad90959 0xd92230c58f0b06)) (q (w 0x112c23089e7027e 0x111c06282d9039a 0x1bc44878a2b195e 0x160c349869113be) (w 0x118606280b70b22 0xb64229830107e5 0x93c59743f380b6 0x49c51885f90bea))) (q (q (w 0x2b544f389d708fa 0x18cc33286cb0e02 0x1bcc37786ed0eba 0x160c65780c10dd2) (w 0x31416c85bb0b22 0x1dfa060c3ff00b6 0x17ac1b285a719f6 0xfcc47580c1088e)) (q (w 0x29744558aa30f0a 0x160c23082b3030a 0x8c416c81cd0b26 0x49e04080c5016e) (w 0xaca1b2cd3511b9 0x160c0c285091226 0xd92230c58f0b26 0x39a093c4d9024e)))) (q (q (q (w 0x1c5401b867915be 0x160c28484ad0602 0x257a1b2c1850b1e 0xd7c0ac81570672) (w 0x2f412487e706ce 0x1a5433c82b31262 0x61416c85930b06 0x1b642238c8c88f7)) (q (w 0x209435f8a950967 0x75c599839506fe 0x1c2438a89d7074a 0xd9446c847b0d9e) (w 0xffc26c88d3030a 0x16ec2c188a700b6 0x221c45a823105b2 0x49c46880b7024e))) (q (q (w 0xec40bf882a824f 0x17ac2f785a70a62 0x3041f9844711e2 0x239c46f88ad00b6) (w 0x49c46a80c50712 0x2de2dd8231016e 0x202a060c4dd1001 0x2042093c4dd09b2)) (q (w 0xe0451741d7861a 0x202c3c88231831a 0x160c40388011022 0x32ba1b2c5910b1e) (w 0x3141d485910b06 0x28aa1c4c5930b06 0xc3443a426d84da 0x118c2e68a188763))))) (q (q (q (q (w 0x140456c8d130bd2 0x1bbc3e9890f0956 0x49c0c683811a06 0x16442c7858307fe) (w 0xfce05b8801100e 0x20241f984db101d 0x2ef21f9c4dd016e 0xcc467d81c918fe)) (q (w 0x1fe43fa829d01ce 0xc0418b87fb0fa6 0x2dc408830d0632 0xfce26e808107e6) (w 0x140c35f84b30bdd 0x12ac1ca85010a16 0x19944878701073a 0x239c37786ed0702))) (q (q (w 0x5c427081fd07fe 0x20342c8858f0b06 0x235444988c1016e 0x16ec1f988ad11be) (w 0xa7467d8a3482e3 0xc0443a87ed006e 0x2042dd830d0632 0x7f40b888f083fb)) (q (w 0x2dc2dd83f3101a 0x5c648784aa816f 0x180a0fec501145d 0xb5c4fb43f388d2) (w 0x541bc44b3818a 0x13ae0408a6f110a 0x1f6c27cc2ff006d 0x29dc23183470a33)))) (q (q (q (w 0x153617e80368a87 0x148c27a8819103a 0x17ac2f485431582 0x150e43d85cb19ca) (w 0x7400a83c706f1 0x23e22a8c08114b6 0xc343ed455d9472 0x22c22facca50fe2)) (q (w 0x204446c85f99512 0x2a1c59d4669861a 0x33ac43c466d806e 0xd408e467b9326) (w 0x1a06037821314ea 0x45408e84410209 0x20c418b88f88d73 0x118c29186a68d83))) (q (q (w 0x1bd622982ae8dbb 0x21e21d8c3b111e1 0x175c01b82f50a2e 0x23228bc2a70b96) (w 0x2044c0408d8102 0x1c9604089bc8df3 0x2722395c081131d 0x2044bc472d8102)) (q (w 0x9ae040826a8f1f 0x25ea3c8c0811499 0x20452947c38102 0x7e040801e8ff3) (w 0x22323c9c0810f25 0x20451248058102 0x20fe0408aae9047 0x5200ec0810039)))))) (q (q (q (q (q (w 0x20459240158102 0x21b60408b4290ab 0x2f42440c0811779 0x20463f48838102) (w 0x22260408c62910b 0x1dfa13fc08104fd 0x2044ba477f8102 0x224e0408b3e911b)) (q (w 0x3412452c0811469 0x2044e548b78102 0xb5604082d49177 0x341a19fc081067d) (w 0x20468c48bf8102 0x230e0408a4e9183 0x282123c081048d 0x20410d40a18102))) (q (q (w 0x20604082368437 0x1fd211bc01d0e89 0xde2463ca5114ba 0x232e00e83c7002a) (w 0x12b4467c5011299 0x163c2c188b11156 0x2b4c43448fd9222 0xd62489cb851223)) (q (w 0x121401b8501088e 0x243c38082f50e1a 0x5440c686ef0dda 0x23b437a88b29243) (w 0x2dc2c8858d11b6 0x23b463a88da8deb 0x2dc40988b3125f 0xb2c268860c9267)))) (q (q (q (w 0x145c01b829d068e 0x1364499834f05ea 0x1cdc5ee44d189ba 0x16c6168b8b0a7a) (w 0xffc0a882d704ba 0x118c2918a189287 0x25d650f896292bf 0xc3418488f91062)) (q (w 0x145c4a14979816e 0x258c40f4943869e 0x258c3fa497b9162 0x145c4bd89431022) (w 0x250e1a7830d0612 0x172c18489631059 0x25e44a18cf511ea 0x182a4a1c2a709be))) (q (q (w 0x15ec28d89f10876 0x25e62b385e90bd6 0x25e446c844b1021 0xd3c18683090a2e) (w 0x13444a1893309ca 0x1bd449088f89287 0x23dc45983ff11b6 0x2dc2c888f311da)) (q (w 0x250c27084e309a2 0xa741a38c7289a3 0xd3c17a8517006e 0x1d4a268c4d10deb) (w 0x17ac291892188c6 0x260626888a89287 0x148c2318015046d 0x8de46387850142))))) (q (q (q (q (w 0x237a3c2c963104d 0x1374463c8dd0e1a 0x1bbc4878785046e 0x26044688caf0712) (w 0x331c2f58501088e 0xb5c2c885830bd2 0xc2c17a80371356 0x2dc268830d0612)) (q (w 0x8de268830d11c6 0x1346468818d11b9 0x31423088fd0565 0x22bc4558185114e) (w 0x160c67980c11166 0x137405b82a70b26 0x2222230c4d909b6 0x204a2c9c99b008e))) (q (q (w 0x11ec38a4785925e 0x21bc4698185095a 0x2d4a23dc58f0b06 0x1bcc31989e7027e) (w 0x31463a8caf10e6 0x16442c1805b08f6 0x13642308785046e 0x111c2f4850109ba)) (q (w 0x222605b8a1f0bd6 0x160c0938231100d 0x8c626e85910b1e 0x140411882d91111) (w 0x118405b8a1f0bd2 0x2364284847a8463 0xfc44f3447b91a6 0x1bcc01b8633066e)))) (q (q (q (w 0x112c51588730602 0x59423d80c50756 0xd9416c859100b6 0x2dc23087850462) (w 0x136426d84dd046e 0xa741a385508463 0xbf41a08037003e 0x147c4bd88691166)) (q (w 0x331c2f485df09be 0x260a1b2ca1f0bd6 0x21a427283ab8af6 0x287c2f482371266) (w 0x1e3444643f1816e 0x21a4459834108ce 0x8dc1b283f109c6 0x287c2f58cc70462))) (q (q (w 0x5fc1c44365816e 0x204c46d88310713 0xe244c443f1816e 0xfc41a087531432) (w 0x138426f89630a3e 0x17ac2238cc70bd2 0x24ca1c4c0b7143e 0x287c2f484e50756)) (q (w 0x6321d5c389016e 0x23b446d870d12fe 0x13c41e343f191e6 0xd042338983111a) (w 0xe241d584e307e2 0x17ac663859106ca 0x150c50f85e90a02 0xd9605b82370462))))))) (q (q (q (q (q (q (w 0xe26459813b1001 0x164440984e107e1 0x13c450c43ab816e 0x4ec19e898314ee) (w 0xd9416c83890756 0x331c2f585010a86 0x8dc05b8a1f0bd2 0x2dc45943658462)) (q (w 0x1f842c9881e8713 0xc0418c8317006e 0x8dc1c488691162 0x1dfc42a438986ca) (w 0x1b0418c87f30757 0xfc63d6887b11f2 0xb2c306823f0ee9 0x145c14e8347103a))) (q (q (w 0x10b44be444b8cda 0xcf44c1860f08fe 0xb2c11a889288c3 0x27c23085a719f6) (w 0x118619e8b5306be 0x2dc11b83f10896 0x21bc2bf88748897 0x118443b887310f2)) (q (w 0x112c2c684e309c2 0x2dc1b2838907e2 0x72a118c231046e 0xb34168829f1842) (w 0xd9619e860f085a 0xe264758c7511b1 0x8c4472846110e1 0x260a05bc0b7046e)))) (q (q (q (w 0x155c046423188fe 0x1e44307860d08e2 0x9b6229826c846f 0xfc643b851b1729) (w 0x1c8a225c01f0dc9 0x11ee00e801f002a 0x6b223fc40508f9 0x7c3a241ad802a)) (q (w 0x17aa2a1c01d002a 0x26c0ae455188c6 0x155e08b811b025a 0xb4a2bdc1c10119) (w 0x150a2bfc347053a 0x147c25e459381fe 0x229402480e68e47 0x21bc18688d88eff))) (q (q (w 0x1ea418687388f0b 0x1e3600b800f0032 0x1e4646c830110ad 0x1f62118c5cb0461) (w 0x146628c830b05ea 0x1f2a444c3810f7d 0x1ee247ec7d10b76 0x148c465492f932e)) (q (w 0x17ac66385e908c6 0x1edc05085d1053a 0xc2417a87af0f66 0x2dc3dc88cb8616) (w 0x1fcc36e88309267 0x1b762f58cc70bd2 0x24ce49980b7125d 0x23fe2c7858311fd))))) (q (q (q (q (w 0x1a9a4bdc4dd0095 0x160c213497d88c6 0x9745ee44278b22 0x7400a873a9303) (w 0x18324c3c5231182 0x114c51e498b8b96 0x209c2918542931b 0x1f4c4af87f4931f)) (q (w 0x7400f871c92bf 0x7439d4997802a 0x1754237860a934b 0x23e42dd88f08bab) (w 0x10742238a9c935b 0x25cc38987b30de2 0x1ec453587cd11fe 0x16442c184dd09b6))) (q (q (w 0x1f143df83810f8e 0x25ce05b84d90f92 0x243c26e8a6b11fd 0x1f3c22984270dde) (w 0x1f243e287bf12e6 0x25ce05b84d90f8e 0x2dc4b9846111f9 0x175c60b40b79266)) (q (w 0x25ce23886109267 0x2692275c3c709d5 0x2aa24d2c015003e 0x21246908aad0bee) (w 0x54405b87f705b6 0x1f2464987b28bef 0x2a924dacc43122e 0xd0c16949bd8b9a)))) (q (q (q (w 0x150432441c98392 0x27263768a20937f 0x272e615866d1095 0x27ba4ebc1450901) (w 0xe044b7890b082e 0x122c2468a0e882f 0x1236258841715ba 0x26864d08ab71065)) (q (w 0x212a0ebc1d70fed 0x12324c9c99318e2 0xe044b7890b030a 0x2ae4126835a891b) (w 0x4d408a49fd8c5a 0x118c08b4a018d72 0xc2418587d4941f 0x205418787d69443))) (q (q (w 0x14644194a219442 0x29640464a2585f2 0x2c62517c01701fa 0xd6c1e6848304b6) (w 0x28e623286a6946b 0x1dd21a9c3530901 0xbb4165823b8476 0x146c4be4775853a)) (q (w 0xed457982cc92fb 0x118c2a14a3f853a 0x71632281c49483 0x12241c08c450961) (w 0x16542f984c6949b 0x338c2a58ad08be7 0x15ec168454b8bfe 0x68439c457b9802)))))) (q (q (q (q (q (w 0x6843a24a4f8326 0xbd43eb4a518326 0x27244fa4a5385f2 0x11ac5bc49c988aa) (w 0x1d26244874894b3 0x2ec252ec08f0e49 0xe32543c2f905ee 0xed41a6438d802a)) (q (w 0x12404180851802 0x5344e44a89808e 0x6ac0cc86fa9393 0x20a41c0881e952b) (w 0x2a9605086e4953b 0x5c6377859502e1 0x148c00e80150dc9 0x174429a89429553))) (q (q (w 0x146c50c4aaf9a76 0x17ac66385e908c6 0x24fe14b893e9563 0x283a55bc4bb0bd1) (w 0xf2c20e4a0f81fe 0x191c625864908fa 0x11945c44ad982a6 0x2ba62238ad695bf)) (q (w 0x3482369c5c30da5 0x330a510ca2112d2 0x2994579c037016a 0x137c4704a658b8e) (w 0x9744a58c5e9603 0x28d40a28ad89297 0x170c2e2854f0a8a 0x153e30086030b2e)))) (q (q (q (w 0x1b9251ac0970909 0x69415e4ad9834a 0x2ea43448264857b 0x18fa03cc09900f2) (w 0x15240a989b7028a 0x1804301835b0b8a 0x1bfc3ae86b712de 0x1472344c6fd0e12)) (q (w 0x28c228ec50d1a16 0xe7402c85490a8a 0x1b1c39a83a50aee 0x16e4246838107fe) (w 0x6a44ec801480b3 0x2d74231846500da 0x1d7c00e448d8ba2 0x118c3afc2a501fa))) (q (q (w 0x118c28d89f0961f 0x2c8e41685eb0bd2 0x17a4231851b1585 0x82592cc830bd6) (w 0x137c41680a1091a 0x23a44b48828965f 0x20ac4b488ee9677 0x2b7e56f8ac4967f)) (q (w 0x2d0e40a884912d2 0x17a4231851b0ea5 0x2baa5a7c5eb198e 0x4d40814aeb84ba) (w 0x16e405d8ac6826b 0x2d4e59a835a958f 0x180c30085c5164d 0x2c9c62585fe96d7))))) (q (q (q (q (w 0x16142cb8a6496e3 0x299622a814d12b2 0x2dce23183150fb5 0x2de641782fb102d) (w 0x1f5c0a68a2106b5 0x28863eb8a250ba2 0x4d6176813505e5 0x12be25785870969)) (q (w 0x309225ac50113f5 0x1e1c398426784ce 0xaaa2c3c50d04ae 0xfb430142ab8a8a) (w 0x2ec5e9478787de 0x2642424a258b72 0x1e25c5c15306b6 0x2e4e1ad8485044a))) (q (q (w 0x26ca4ebc46d13ad 0x10724d9c50d07fe 0x2e5638786ed1872 0x4c42394b9d8eaa) (w 0x2e966618c02973f 0x1c8a5d8c64f11c1 0x331c5204723892a 0xafa520c5eb1762)) (q (w 0x5442424bb18356 0x2ef61c283cb0f8a 0x171423583530c01 0x1e54259876a86a7) (w 0x3742594bd18082 0x2f4e34a86331556 0x37434989df0965 0x2f4c3798cad12ee)))) (q (q (q (w 0x5444eb89fd0c9a 0x27943dd4bd3818a 0xdbe1b7836b110e 0x1cec29181f714a9) (w 0x1194231875f134a 0x29562ef82d50ba2 0x28bc08e806d0e75 0x17c03880dc945f)) (q (w 0xe1c30c86370c96 0xa34147818d13ca 0x170c36c40718b3e 0x17c25286370e82) (w 0x120a5f1c18d13ca 0x1aec1c5839b1636 0x9c30c86150c96 0x167c146828f13ca))) (q (q (w 0x192432880dc8c2b 0x894545464b8b86 0x192e32585ff01ba 0xd6a328c0710c29) (w 0x17fa0f4c0f103d2 0x18dc02f46bb9726 0xa34147818d0c32 0x11b43254a8b8b3e)) (q (w 0x2f8c37e4b1b9382 0x2fc60c58445166a 0x24b402f80db1a65 0x2fc43b3870518be) (w 0x62c0be835b18a2 0xb5c06280f113ee 0x11145f14bf182a2 0x3c45f886ad0eba))))))))) (q (q (q (q (q (q (q (q (w 0x62c062815105ae 0x1ac43808b5297c7 0x2d4e329865d0eba 0x1aea5f8c09301e1) (w 0xb5c65789d70b2e 0x2fde0628b3102a2 0xe6c04b81771259 0x32bc20f8485138a)) (q (w 0x2d62610c025018a 0x24c41c54c2782ee 0x1b5431b86bd00ba 0x165c2e1841d0db2) (w 0x28341fe8b270bfe 0x1c141a989d7090a 0x1ad43ae890b0ce6 0xd6c35686af0d62))) (q (q (w 0x2ed21c5c5b904ba 0x148c0ae89a500d2 0xb542f68a2f0a6a 0x26c414e89bb0bbe) (w 0x3c52e46bd8ba2 0x1d7c3d8873b0716 0x1af4232846314aa 0x1eec3e080b50192)) (q (w 0xc243d982d50ed6 0x17442ef830b0f5e 0x24c64828c4c8717 0x29644eb8ba90909) (w 0x1bfc3b08c5106b6 0x1eec1c589310d5e 0x25bc540438b8ed6 0x9741ad86af120a)))) (q (q (q (w 0x1f3467f838a945f 0xbd401b85d112d2 0xbaa1c5c3090f66 0x1a4107815d025e) (w 0x297607f8a0f0236 0x582540cb270bfd 0x188c02c867300ba 0x1b6436d8d310c6e)) (q (w 0x2e5439b4059964e 0x2ef41fe850b0af2 0x6d433c8c6e80bb 0x1b6c02c86230ed2) (w 0x18f43b34059929e 0x171423583530816 0x1f042dc805d00b2 0x1620b0c76b0f76))) (q (q (w 0x10e436584791622 0x58437e87030d12 0x1b43e4811501e6 0x1ec4273873b091a) (w 0x119452a89a50ebe 0x2ec35e8a0f088e 0x1eec3e080b50192 0xc243d982d50ed6)) (q (w 0x17442ef830b0f5e 0xd5c0a98145027e 0x118c3af873a80b3 0xb545ae848d08ca) (w 0xe2a05dc5d10bbe 0x1f341568059055a 0xbd401b85d112d2 0x317202cc3090f66))))) (q (q (q (q (w 0x1741a98b6b164e 0x24c437f87350ec2 0x5143b587bb0b72 0x1cea02ec35702a6) (w 0x464036820f0ee2 0x14d429189a501fe 0x17442ef82d50bda 0x3cc223805c81e7)) (q (w 0x25a43e6838b027e 0xdc05d87c90ba2 0x1ebc18487b305ea 0x64202cc0590616) (w 0x1efc2f683ff0a02 0x1f34653835514aa 0x2ec3e485d112d2 0xc243d982f5006e))) (q (q (w 0x17b202ec30b0f5e 0x10820a2c4650a6a 0x1abc3ae890b088a 0x275c03c41538d5a) (w 0x10843768701090a 0x18720b0c435088a 0x242c3828ac713ae 0x9840b087610ece)) (q (w 0x16e40a98c5106b6 0x1114444842282a7 0x1ab4357875d1216 0x1f2a0b0c13f06b6) (w 0x1eec3e08c4f09ba 0x64612882610ed6 0x253c593848b0c81 0x317c3df41b59896)))) (q (q (q (w 0x1d9c38281b508da 0x84c0f581910ec2 0x584124826104a2 0x1f042dc815308a2) (w 0x5d43d9876b0f76 0x4fc0c2818b02fa 0x44408489a5086a 0x1af407985010a46)) (q (w 0xac45358a550bda 0x1f244b487cd00b2 0x17440a2805d0176 0xc243d982f5006e) (w 0x5202cc30b0f5e 0x1cec14e8a6f17fa 0x51402c8321182e 0x1ecc01b82d50ba2))) (q (q (w 0xc2c18482f50f5e 0x146c4d240598bbe 0x320c2f585e908c6 0x2ee31189be80bb) (w 0x3ce23284631349 0x17fc088c46d164d 0x25dc2cc89c108a2 0x54e2dc8b310566)) (q (w 0x5864eb89c50841 0xc240628c41103d 0x27dc32880f08323 0x1da43b386330e0a) (w 0x24c4159815308a2 0xb5c2dc89051216 0x2a82107c151018a 0x2cd42368b7100f2)))))) (q (q (q (q (q (w 0x1d84628835b14b2 0x1ddc40d86af0dfe 0x137441540799042 0xab6210859715c6) (w 0xd6c5b8846d1669 0x11d462b42b198a2 0x313c301835384a2 0xd6428083558a8a)) (q (w 0x544156844708a2 0xab641087771036 0x6cc54684e11991 0x18cc342835b03d2) (w 0xab43b487650d6e 0x5d426e882b0a8a 0x23c03c890b041e 0x26ec5448d17011a))) (q (q (w 0x31416b85b9053a 0x54417a80370ba2 0x1e63fa87771036 0x2c9c5b8835316d5) (w 0xc240c88078855b 0xbd401b85d11646 0x36c05d40798612 0xd6428082ad0ae2)) (q (w 0x27dc0b0844708a2 0x1ad432e86cb0e0a 0x5dc42886b10d66 0x54416b825d0306) (w 0x16e40628b310f0e 0x2b441c2880a8177 0x20342a485410926 0x16b457185ff0c02)))) (q (q (q (w 0x108420f84090b2e 0x3fc5a98be281b7 0x148c1568a1908da 0x2d741ac880b0a02) (w 0xb5c06d844708a2 0x1e1c2e8814502a2 0x36e2dc80c51662 0xd5447383811159)) (q (w 0x102465789e507a2 0x14c426e849f0b5a 0x9cc49589d90a02 0x36c544872500d2) (w 0x54c0ba82a90176 0x1e405085d105ae 0x54417a8037053a 0x36e2dc80c50f0e))) (q (q (w 0xffc1cf83810f39 0x9743b9878b09c2 0x197433286b106b6 0x11401f8bd10cb2) (w 0x241448580da82c3 0x11441fe848481b7 0x29641a9c2b10323 0xb5c06d86af0dfe)) (q (w 0x177206dc78702a2 0xd6c4fb8b3508da 0x1adc319870118a2 0x245af86f30dda) (w 0x31416b85b901b6 0x1c9206dc78702a2 0xd5e14e808f19f6 0x2d942dc89d71841))))) (q (q (q (q (w 0x9741078cff02a2 0xd6c4fb80f106de 0x18cc485870518a2 0x1da43b087670d6e) (w 0xb5c0b0835701b6 0xdc2e88079018a 0x36e02c815105ea 0xd6423483f513d9)) (q (w 0x24c415984471382 0x2d720b0c9050b72 0x17440a28b2f161e 0x2cfc38688ae8717) (w 0x9cc10e84dd0a02 0x25a4544872500d2 0xe7e2e8838b1676 0x299a23ac385083d))) (q (q (w 0x58423cc175073e 0x31416b82a712de 0xc2403c838b12d2 0x58617a80370ba2) (w 0x16e41598aab1635 0x180230ec0c505ae 0x12b42ca848b15a2 0x140430e8691121e)) (q (w 0x2f4c223845106b2 0xb5c1ad85b9049a 0x834179461d82a2 0x27b448780ff073e) (w 0x111c15983590d22 0x1e8c2dc8bf700e2 0xe2c59d88c5112e 0x3c44fb86ff0d5e)))) (q (q (q (w 0xa7416b80c50caa 0xdc2e88969101e 0x2e4a038c15105ea 0x27042ff846d0c96) (w 0x1a541598599051e 0x16e430e80710de6 0x25a446288970f46 0xdc2e8838b1676)) (q (w 0x27dc357835b05ea 0x296416b80c50caa 0x632038c1510dfe 0x111c17289ed088a) (w 0x2fdc44c892b115e 0x2a2416686f10e4a 0x299c0c2839f0e26 0xa9c14e807102ea))) (q (q (w 0x231444b87a30b72 0x17441c58b3b12d2 0x92437f82f5006e 0x27dc06c86af06b6) (w 0x54416b80c50caa 0x996343826480e3 0x1e4184816100e1 0x1abc32a8bf080e3)) (q (w 0x31416b807102c2 0x269c1ac407182a2 0x24c415984470b3a 0x11e44b780c50b72) (w 0xe2c59d8969054e 0x1d8434a896f0ba2 0x1e406d80710ed2 0x16417a803705ae))))))) (q (q (q (q (q (q (w 0x9440ee40718612 0x11b41e8894f07fe 0x180c2cb85c30fc2 0x13743f6854515c6) (w 0xb5c0a980bb0fa6 0x1dbc0a882f5006e 0x24143f787dd0fc6 0x16e4062890b1662)) (q (w 0x3c402b87e080f3 0x9841ad86b10cba 0x54406282d700f2 0x17443ea89690fde) (w 0xd4a03cc2f5006e 0x1bfc1ad8a5904c2 0x1dbc16b80790d5e 0x25a43f787dd0fc6))) (q (q (w 0xbd401b85d10faa 0x2a343f5407982a2 0x1fb40d984e10a8a 0x9743e984dd03d2) (w 0x984107817506b6 0x18cc342835b04ba 0x1da43b087650d6e 0x1f544b487ef00f2)) (q (w 0xc24038876f0fba 0x174406282d70616 0x1640a882f5006e 0x2c9c280864080e3) (w 0x19242cc859d0bda 0x24c4159844708a2 0x16e44858b31120a 0x6140c18c2680f3)))) (q (q (q (w 0x2ee06285b91882 0x139c3248425103d 0x1fd40de8d1703f6 0xbb40f580790176) (w 0x177c4108647053a 0x242c06282d70b72 0x1e617a80370ba2 0x29bc17780ff09d5)) (q (w 0x17440a280a1053a 0xc9419380790177 0x1e617a80370642 0x13f44fb8c151651) (w 0x102438485ad0c66 0x36e0a88421090a 0x17b453e8c150595 0xa7417680db088e))) (q (q (w 0x174406282d70b72 0x150432040db9216 0x1b5428081eb02a7 0x167441c85ed05da) (w 0x111c22882890b32 0x24142e889310566 0x5862dc890b1662 0x1e420180bb01b5)) (q (w 0x1c4190890b06de 0x1e602c82f5006e 0xdc03c80bb0eed 0x1e6038832105ea) (w 0x4cc05789d10bd5 0x174414e82ef059a 0xc8403c82f5006e 0x119a03cc0710612))))) (q (q (q (q (w 0x36454840db94b6 0xb5c03c865513ee 0x16417a8037018a 0x262202cc0710642) (w 0x20b407f8c830c9e 0x174414e80bb05de 0x1f544b487ee80f3 0xc2c184805900f2)) (q (w 0xc8417a80370ba2 0x1854078405980e2 0x54c36a407193ee 0x150c23484fe80f3) (w 0x10242cb89d90c02 0x16e4498842102ea 0x134445441539216 0x148c2a180ff088a))) (q (q (w 0x54c22385ed16ba 0x242c0a280c505ae 0xdc2e8872500d2 0xc2c3f4879b05ea) (w 0xcb20a9c309104e 0x151454688dd033e 0xb3c0d981c311be 0x3ac1248d1f01b2)) (q (w 0x31da0c1c56706b6 0x111c498419f88c6 0x27641ac817503d3 0x4fc0cf85430a46) (w 0x1adc31986850306 0x1a40a987690eca 0xb5c3cd829d0e4a 0x17440a287c7018a)))) (q (q (q (w 0xc2c3f482f5006e 0x54e02c8309104e 0x852107c48d0785 0xf0a172c52303ee) (w 0x150c3af89d900da 0xcb62e880a10f36 0xa342ff85491129 0xd4e1598aab0b32)) (q (w 0x117c21b85971501 0x2dac1a986930de2 0x23744048c3f070a 0x5d40d48023033a) (w 0x1d7c19684e70786 0x4fc0a0819f0a86 0x1c9404780690306 0x222c2dc85df053a))) (q (q (w 0x31416b879b0f32 0x1fa42e881450142 0x1abc38c86550ec2 0xbd4413803702a6) (w 0x1643e3830b0612 0x1fa405d88268283 0xc8c01b830b0612 0x50602c81410642)) (q (w 0x20220a9c5d11481 0x237427181839a6a 0x36a196c8e10f8e 0x2c0419640db998e) (w 0x209202cc0590282 0x2aba0a0c0590612 0x15ba0a0c14100b2 0x165430185ab19aa)))))) (q (q (q (q (q (w 0x2b8c62783fd0b86 0x1a40ae432d8a8a 0x57607f8a0f0236 0x1f9a0a0c1410375) (w 0x16602c81410616 0x22c20a0c5d1169d 0x34c21a9c30d155a 0xacc314832d04a2)) (q (w 0xcb657185990a8a 0x313c1aa890d18a1 0x7dc28085370792 0xcb40ba88991256) (w 0x165c1ab872504e6 0x3142b38ae30b7a 0x23243d3889b02a2 0xcb616b830d11d6))) (q (q (w 0x1a144fb8a27098d 0xcb43b487650c66 0x13741d885450912 0x31414e84e111d6) (w 0x19ec16b878d061a 0xa9c497835303ae 0x238a196c059132a 0xcb42fa4353861a)) (q (w 0x19a2196c05906a6 0x1a1432c43578ace 0x6cc2a284b3151a 0xb3416583b101b2) (w 0xd5c27084dd11d6 0xc84497830d053a 0x1641a9832d00b2 0x1802196c0590cda)))) (q (q (q (w 0xacc345875d0a96 0xe141c38c4b1072 0x31426f88eb187e 0x1e9c464862d1136) (w 0x27921abc2d7061a 0x13c1c380f113fe 0xdbe062859f1072 0x23d44ca835703e1)) (q (w 0x1c06e4357861a 0x10343a0400796b2 0x2b544ee8cfc8717 0x13c078439f84b6) (w 0x3141cf835687a3 0x23aa1abc2a705ae 0x117e0c2843789be 0xd5e18688f506ae))) (q (q (w 0x1b8c3b3845116d1 0x16641b789c112b2 0x153c1e686d288f3 0x180430183cd9662) (w 0x1a4c3ae86f10e0a 0xe2423c82b30d16 0x544062899511d6 0xc3446487a71136)) (q (w 0x1c14038438985ae 0x1d9c22886331216 0x27044ac87690ec2 0x54406282d70b32) (w 0x180c65583cc80e3 0x277c37887050c02 0xacc34586930eba 0x26541c484a100e2))))) (q (q (q (q (w 0x1e9c44d8151018a 0x1c616b830d1192 0x1d7448289c10565 0x265403886ad0d5e) (w 0x11b422f80c505ae 0xe7c18688f506ae 0x1c615382d7018a 0x1ac432e8cab1161)) (q (w 0xa9c038824d19fa 0x1c616b830d018a 0x75c18684e311e9 0xcb449782a700e2) (w 0xe2c06e407180b2 0x11443248c4b0916 0x3c4027800717a6 0x1bc438284b31956))) (q (q (w 0xacc345869313be 0x191c0a880c505ae 0x226c1b78436800f 0x1a1abc8f50f4e) (w 0x19341ab82b312c2 0x1e9c44d80c51572 0xc9419381511192 0x78a003c2d7061a)) (q (w 0x2b5402a86590c56 0xb5c0628995000e 0x1e18688f508be 0xd4400384e303ad) (w 0xc3447a82a700e2 0x1e02c832d125e 0x1c6392827b1255 0xd4a0f1c3130fd1)))) (q (q (q (w 0x1643c28059000e 0x13c1fe8b7a800f 0x11b407884850bfe 0x195437f876108d6) (w 0x1664062893112b2 0x1a7a02cc28f051a 0x2d7418e887306de 0x219402c844708aa)) (q (w 0xb7440c85df0f02 0x8c1bc40598ba2 0x1a7c0cf88390ebe 0xc740a280a100d2) (w 0x16409f814b0fb6 0x1e0c3c08865011e 0x174416e88190bbe 0x24c432a8146833f))) (q (q (w 0x1f6c0a5845500b2 0x3143c1819f0e4a 0x16614e85d11032 0xc74439821f0d41) (w 0x111c22a845116ba 0x20642ef886510d6 0x124c1c28872828f 0x15042368875175a)) (q (w 0x17fc3008ae30a92 0x107c20485970b5a 0x2b5459881470842 0x1d744ef86f1121e) (w 0xacc34586930d22 0xb742e8829d00b2 0x1662dc80c510d6 0x2b545188a9710d1)))))))) (q (q (q (q (q (w 0x1b345958b5515da 0x1a2c349875d13be 0x164427828b0566 0x1ee443885b9018a) (w 0x67e338891080b3 0x4c03180d50235 0xd0c0f581fb040a 0x3fc08082ef05e6)) (q (w 0x21cc33a852f1582 0x111c1ac8501095a 0x67c341896f1262 0x16e406282a70b3a) (w 0x174412a82010f72 0x18e003886f053a 0x4462ff81110c01 0xacc348862b1221))) (q (q (w 0x9543ed884f00c6 0x31402c831505fa 0x1c3dc886f0b72 0x21dc26f83f680b3) (w 0x1c3dc886f00b2 0x2b8c26e887480b3 0x21cc1c3883880c7 0x206418e8b5d0d3e)) (q (w 0x17442ef878110ca 0x2b020cfc28b109e 0x174433a852f120e 0x3b40e1885e840b) (w 0xe1c4e38a8b10ea 0x67c100820510e6 0x6f4280808d011e 0x111c3ed83591376)))) (q (q (q (w 0x25bc4988af913ca 0x1da43b086331216 0x213c2e88d1700c6 0xa242cc859f0516) (w 0x1e0c3c088650566 0x21c42ef85b9018a 0x10920cfc7fb0f72 0xaec4348485029e)) (q (w 0x17fc23685490a82 0x21ac21085970c02 0x87e598878110ca 0x814439818d10d1) (w 0x345c352831d0402 0x213c324829d037a 0x165c2e385c30bda 0x219443580630b7a))) (q (q (w 0x1f6c223875d0bbe 0x1bc4382821f08aa 0x67c34586930eba 0x1ee443885b9018a) (w 0x138c43b419f8ff6 0x1643fd819f040b 0x21a202cc00710de 0x9ee4ef819f93d6)) (q (w 0xfc2146c4e30ff5 0x25a42f4881916e6 0x2b02147c8770bd6 0x173428c83f11a26) (w 0xa3e14785d10b9e 0x14465384e3196d 0xc7215dc7b9054e 0x17fc34f876704f6))))) (q (q (q (q (w 0x1084656859717ea 0x16e4062878110ca 0x73c5ee427b82fe 0x16542f9846d1252) (w 0x1b2c571860315aa 0x1bbc48f875d0c66 0x73e2a286e90de6 0xcb623284631581)) (q (w 0xb7439180cb0a32 0x73c20f827b06f6 0x14c426c88750a8a 0x6140bf88731032) (w 0x177c062878110d6 0x165c03140cb82ea 0x624351427b8842 0x41c270887302fa))) (q (q (w 0xb742ef878110ca 0x12141ff88688687 0xd5e3ed814b06a7 0x9ec3b387050686) (w 0x31420f8cad0052 0xaec06587fb0b72 0x1ce2014c7b910e2 0x20644ec875f00da)) (q (w 0xcb427088730312 0x17440ba846508c6 0xf5c0a7806484f7 0x1bbc1fe8385090a) (w 0x1682032c6ed0e02 0x103436d85c30916 0x186c31d8065086a 0x1a7c35086a51582)))) (q (q (w 0x206418e81450a46 0x21cc0be818b0312 0x9ec1ac850109c2 0x21ac3dc8107037a) (w 0x177c2dc878110ca 0x174416e82a910e2 0x185c31a40658de2 0x9ee088805f0b86)) (q (w 0x23ec012840307fe 0x52c22680f1090a 0x18cc38080650fb6 0x1ba437986ed0eba) (w 0x1e04432886b0052 0xaec06587fb018a 0x14c7b910e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,9371810750399815098421),(6,1338767792904755849467804898082820),(8,1130529961582698643),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1080952980809744496),(20,2821305635545199667824285344796465533255327781),(21,130868728892618215167950853),(23,22838394147670992534588661047346903572227323732101),(27,1523770),(28,1144013822497103998),(30,89070240825351),(37,1884359),(40,6641399885817031630873),(44,5152358495020528036057468044222500),(46,1139548160852729880),(47,9740205152083120300036),(49,945844224688943553367614423102),(56,619042866131027389897327747206),(60,4650244402266806858400601722957756355960127530),(64,1139539363417579677),(68,279807698323495990643430916169),(69,15369412777),(70,95668115996806),(73,11806208975238510813193),(80,102815948365981),(88,990894183341326377),(91,974901),(93,1139515171880149149),(96,15502737448),(101,1551029170415220845843622110422237480508948169861150056473),(105,12080873621),(107,314474553079800153035560886345),(109,76473782458062133880307868),(110,152834129715218),(113,38387305919409498479984711),(114,779215655408902277),(115,12953542822),(121,1139539363417530392),(122,124826276785104381853261853),(128,120409074008211),(136,4259615216634865396629728193647335842953428998),(147,15502966824),(148,4259943249667425820696730748161613571557761030),(154,75565907348601459046580370),(156,11946737823),(157,17114144825),(160,1139543209426526292),(161,102762974766778877578125332),(162,1139548158436941981),(163,266413939222073137559437402382155583893223528653488164),(169,1139513520598941792),(174,5131994389536931200473110651576468),(175,13577312605488510935113),(176,20941962416929285303868536828879697890148041034082346470522884),(178,8855464037671833509913),(184,12581233464803003768900),(185,84627131914996503032307732),(193,6198560925111036583961),(198,102762421292397422382063641),(200,12987016787981436035104),(207,5679550087316365865851105000497172),(214,579421832369809290518511001762),(216,279807698323486981245152862244),(218,312048047506082533172891877976110935578258321090674694),(221,12482781237),(222,6899843481525132689521),(223,1040434329870999715),(226,2576168112700939595334878153392178),(228,1040434330206593174),(229,1035923583082487970),(231,255178095850021107795864046197786414484042185382723590),(233,1445786879609634864),(234,218262923362327),(235,1135006073418686504),(238,279807697290307164287432785952),(241,85770296361025),(243,12953542825),(244,126038670538542429294067732),(247,15768827496442123310264593983873584913044992463107832351424518),(248,138546787516518),(252,12101424440460393521169),(254,12581746875160054218820),(258,105564458582080),(263,5132031530760239780420751302213766),(269,6899884017220918050950),(271,2341916615173215337922881411844738756973162514838951501844),(272,12544781321171186032660),(276,285875019621617887318861433984877724999413681929453574),(280,140204712665222),(283,1148555360107364486),(284,1144046262788374705),(285,126455314186407),(291,72845344576067833320013958),(305,1582186420220897410657437207363590),(306,2271823009066154195719340926566406),(307,6899870508621260685452),(309,1085464828586475654),(310,309521886338974382107000455188),(314,8892253976570713374877),(317,19183601499384862143828355468007417829643749763393986341421060),(318,10330991924071515758600),(319,1148524019731210374),(321,13245248690314841595977),(326,132504036573224),(327,1139516266357719093),(329,1032478869355459468289701797907),(341,38387564200851425169113133),(342,1287389704052414805500742342134789458121681622567113921073143768809478),(343,309521886228262389718572482633),(344,157163363504351361689468761310919961621949775220552581364737769478),(349,7084121734787753254965),(350,815249400699977861),(354,16980467941),(356,12752142471),(362,842268249014116476),(370,9335110950025614958756),(373,104466155389082),(376,14794640053176776130566),(406,9335106465118758871104),(407,311984466277949301900057903110),(415,1148524019664003206),(416,9408920467961110290625),(418,106115422789795),(425,106392556184771762223317024),(426,19183601495642961299911344084452768527408960799678288137158662),(427,871567821852142326817130807321),(428,139104060407995),(434,1148555359369568424),(436,89070240825411),(441,887298196832829572),(442,138002401026172),(443,950348591616016516),(444,9224173766658688598148),(454,128657491853509),(455,314471832996706020120185929764),(457,21878079559),(458,21878325319),(459,1144045712696983726),(460,619040748924423076706566578330),(468,103065206019002957306298388),(469,106114483200134),(472,1135033562820296757),(473,2271899778577775274351287710793772),(474,12550717590),(475,923326993851793540),(478,137451705688234),(479,12550717463),(480,628949709146599426510627586180),(481,1058434982672908420),(483,128657491853447),(488,84626873593025476285333509),(499,1080959028861730868),(504,9335119974268373172288),(505,1720497661725753406),(506,999920078253678749),(512,12986944727637813633041),(514,12396716465226405969936),(523,126034796794364337683243044),(527,1531274456545656852),(531,12544321954009664102473),(539,138554639351908),(540,15237582615369187237914),(546,945861755995310209767865737278),(549,8634058123374821933128),(560,2089153),(569,139652943790238),(570,12544240884268099280916),(573,1053968771273293926),(575,7140240110045289805723028817510416),(582,9335083928427649278085),(587,1062975419295498403),(591,1053968771944571042),(595,31058169933765299298639091808047630361364256571396),(599,1603340847750348836),(601,84628386424216047893815318),(602,13135149189123929612324),(604,125908175724700),(608,17614096554156082120614530692296097798),(609,12953542695),(630,279803768023152512159233417241),(631,124826092376219787239112746),(635,15495557789980421390368),(636,12482682909),(651,140204578439221),(652,105565599793205),(654,3969935588512367194748756732765959849028984873),(658,1139541013222342768),(669,12147982482),(673,128657491853408),(677,34894767854672817126366638836999545505940800405510),(678,12482682925),(680,139104999923869),(683,8117432169882656628884),(686,1144052856703139893),(687,1080995317913796782),(688,1144046262788374702),(689,8707655931444424056965),(690,1053968771944571045),(693,881448370989423695723153989668),(701,855776848537370768),(703,140200283259030),(707,279804977834492407918379769892),(708,287234733838021518402490253380),(713,8633995063634928296032),(724,193140408490553005318760169481),(740,14020088513050473832525),(746,17114710235),(750,23575750718060684598444038),(752,841868446055898504834054791188),(762,138551351279669),(763,39880491123262374473213044596916363289),(764,76171181631370105991798809),(769,1720444884026638398),(770,76776013998561125484421298),(777,21103786615272209641360240988515606534),(779,14352044320389790793794),(780,14499438098204019703812),(781,14647012050793696116740),(783,14794766178158820032578),(784,129659803073003585993244677),(785,15089733908562725355524),(786,10293760624173689438274),(787,139105066270805),(789,3481897),(790,14610172612439680614406),(791,10367322397394931597320),(792,14351918195407746891782),(793,3547417),(796,3350793),(799,14462598659850004201478),(800,126035018195834416413818922),(801,193137991266184144307630505990),(802,126035018231867610875183154),(803,15089787958356128956422),(804,123314344747336099095494722),(806,3252503),(807,139105000104171),(811,10367579129515149434912),(813,693275741587213894793495289881),(814,3449113),(815,3219739),(818,3481929),(819,3252517),(820,9298239969423522177049),(822,138551351525429),(825,3449129),(826,139103993372892),(828,3547433),(829,138551351410741),(831,3285291),(832,61963942288379895728021637),(838,2535541386515820107624435880763400),(839,2150158270771006118228631549427716),(842,3547445),(843,3383611),(844,3416379),(846,20604616106232043150359809046951886854),(850,3350845),(851,1144042962843959422),(852,1657456062095818800),(853,3286111874179291240596150509764612),(859,3547457),(860,56220954281838906400981132),(861,10547054787196078964357039433131095343661250574817344738619079752673378310),(864,1144052855360962613),(868,3449161),(869,3481969),(870,3514697),(872,1076457628526428294),(874,14610298737421724516418),(875,12752068771),(876,14499618272979467206722),(877,15053020595190753755202),(878,9372085537597586505756),(882,89070240825416),(885,99136086609449551277662233),(886,3449173),(888,3514709),(890,17113292853),(891,774708206148550700),(892,869299743993495686),(893,756693807639068712),(898,3514721),(899,1144003375592931454),(902,13134568225872584286281),(903,3449189),(904,14056941461103860006980),(907,15237542090120171896870),(909,11843061914494528831508),(910,1026909785281298532),(912,729668911339962396),(913,1139539913710534820),(914,9224214305103387164806),(915,99517144924184),(916,89070240825428),(917,75564763609927145485369478),(918,1085473624947933318),(919,810737003167514676),(920,107598567364772951415431204),(924,864780198695960640),(925,89070240825368),(928,124826092412252981700476978),(929,1134996176338190460),(930,89070240825440),(931,1126002723126517919),(932,13134644787066249257001),(933,1139531664889217068),(934,65893984305373307922112576),(936,139105000054957),(937,128657491853396),(942,3383679),(943,75565907425167600715538579),(945,1135933792441156705994167803887624),(950,140204511314071),(954,1126026363432034472),(956,8154447271713762754692),(959,106115422822557),(962,138551350689845),(963,210015244378174),(964,20771662175345689708302712703713312793),(967,97867340628112),(968,138550948036661),(969,58337570675921678262050950),(971,5152276789468475225108085965226110),(975,1053962173263855674),(978,94563637616693),(990,1148524020402372762),(993,105015240040582),(1007,62870636635070970534658181),(1010,1053962173263609884),(1020,106115691053190),(1023,1148524020402372778),(1026,7010559980262772686906),(1038,17114292394),(1041,869292046472691846),(1052,14647012061241271173124),(1055,139102986281093),(1064,96717644530288697490612249),(1066,106114483224710),(1075,120409476784285),(1078,132504104468614),(1087,986391134744920196),(1088,7121298994249233334406),(1089,1148524019462701190),(1090,869290396399935622),(1094,106114214764678),(1096,20771479616322655426023469252228661254),(1097,869292596295499910),(1102,415961757322706005379592093700),(1104,89464237146013418689732616),(1106,869297543762387078),(1115,869299193029828742),(1117,797232802361991302),(1119,1067479020399337635),(1120,1139541012483776675),(1121,869292046204256390),(1123,107602884474855998054113353),(1125,139092583424024),(1127,17114833005),(1150,139653412741144),(1151,13134617764367899893796),(1152,71333670855769177309012108),(1153,99517749108905),(1154,3416373),(1156,99517747994645),(1157,3416405),(1159,3481957),(1161,6004068663643959527364825744441369),(1162,160950945523554994069216460832),(1163,12148121763),(1164,1026915284316102803),(1165,1360019),(1166,8855234388183685071007),(1167,3383655),(1168,9335106465119564177492),(1169,3416445),(1170,71335257271255916770336908),(1171,12148162581),(1172,487303957775041808860014900882886717734918),(1173,8707655931444088512657),(1174,193140408490553001469529890820),(1176,126033911278571412229750804),(1177,1148522371134759059),(1178,16980590701),(1179,131404391661743),(1180,14094316844858177667182),(1181,16845807780),(1182,16980345019),(1183,1139534964633067701),(1184,12752167062),(1185,76473782530127423559934036),(1186,3137905),(1187,309521886228302927063826473008),(1188,1535780805421957152),(1189,2292152473992710400025981423525920),(1190,17114833132),(1191,2150158270771006118235229424582662),(1192,1004422574141300882),(1193,1080995317913796785),(1194,1482916),(1195,139105000005813),(1196,314473646569853338256736239648),(1197,314473646569911886701293961296),(1198,140202900938930),(1199,626469296887594293143093444636),(1201,139105000005805),(1202,797230050293841964),(1203,1035933474190286912),(1204,139105000104109),(1205,102266125385793),(1206,12148088995),(1207,3416421),(1208,3023205),(1209,140203706007711),(1210,139103590260862),(1212,1148557009979580460),(1213,1630377),(1214,628950013407461923093472321662),(1215,2924885),(1216,111225344864155832655814697),(1217,140204511707329),(1218,11342733462),(1219,9335119974269178978328),(1220,1053962173263740972),(1221,140204713033918),(1222,126941823295057424194216021),(1223,9335119974269178347564),(1224,15302295669),(1225,138550546104385),(1226,16912392245),(1227,1053967671761666148),(1228,38387896287284599861002288),(1229,12953542806),(1230,12987070831176964505632),(1231,3137917),(1232,102266662387777),(1233,10957852424074271727652),(1234,128657491853336),(1236,12550660246),(1237,138001259675772),(1238,1144052859253260407),(1239,1135009369000779821),(1240,137451504263341),(1241,111225344823623436009480237),(1242,448183562117858012208709312536),(1243,7971868421698958719153862389284900),(1244,13577375657532561612880),(1245,1126002723126501533),(1246,1139539913844867250),(1249,13577312604388260847633),(1250,3136320309993406652420),(1251,13134604257418516668452),(1252,279804977834492407918379835421),(1253,1135012671697354817),(1254,1004400035360940166),(1255,12550840484),(1256,995382389537726610),(1257,121506639339669),(1258,137451907014810),(1259,12987079838376688885791),(1261,61151141008452736484956076237912571952),(1263,3514649),(1264,119859250946199),(1265,8707786537483153735837),(1267,84627500849882925092773908),(1268,13134604257418381959203),(1270,1139541012483776624),(1271,12544240884268099248148),(1272,9335119983066211024940),(1273,102762421346442267177754644),(1274,102762421346442267177951261),(1275,84628386334139105665007636),(1276,10921224623563372568612),(1277,13134568224771998818340),(1278,539060440898657080717902982357675717820422),(1280,57733070796056225020788876),(1281,250079907973828805620891025416),(1282,138663793022593127563430887432),(1283,1445708812874547232),(1284,13134536697925339783204),(1285,14093884494345342271579),(1286,12987016787981905764384),(1288,160950945523554994069082210312),(1289,8855441564211904577695),(1290,127006345150633),(1291,8707786535833684967581),(1292,1053962173263708200),(1293,13208440776058035019846),(1294,9371810779537410039833),(1295,16980598910),(1296,435603470388836284293503783558105470009396),(1297,12986944727638283100185),(1298,1531270607113986067),(1300,12544339976654510792724),(1301,12544348973407935283220),(1302,255045572327589054522597621764),(1303,1293597047091251033811835731627890179962044436),(1305,240188175866946180767973277704),(1306,12986944727635061776393),(1307,102816485245076),(1308,76776124651994073097543806),(1309,106115624181929),(1310,15495828038947439476828),(1311,1035930729908027542),(1313,131403183644834),(1314,837765198806908986),(1315,13577312604388260913200),(1316,1080989263283986477),(1317,137451705688218),(1318,287233222680719981267640721444),(1319,7084364968756828586048),(1320,815244452360765536),(1321,98966516015163),(1323,1148524020402356384),(1324,12987079838376621940768),(1326,5132036479801494505011790556143764),(1327,14020592917858611003484),(1328,4259959602164281396509218573616645756223717438),(1329,102265051390005),(1330,3671430610697821603691235746758685),(1332,1085498366912733360),(1333,1026913077574279192),(1334,16911966267),(1335,129205368479917),(1336,1337631218984419376),(1337,1148549861274534057),(1338,995408229403304106),(1339,140202565394622),(1340,17114079391),(1341,12752142495),(1342,1067482317055287474),(1343,1126004372998037667),(1345,12752142483),(1346,12101519022649973981192),(1347,125906228617275),(1348,17047224455),(1350,13208400242012121243686),(1351,13208440776058035019814),(1352,12752216214),(1353,12544200348022356475909),(1354,8449424029661579591720),(1355,99136086609449551411879961),(1356,102768066640152603845730333),(1357,13577312601638340780073),(1358,1026915278745280556),(1359,139105066909720),(1361,279803768465896882977187799065),(1362,6899861492624369156168),(1363,12482781229),(1364,76473302829213114191593544),(1366,279803768465896887926399508505),(1368,9335178533706302464040),(1369,12147990675),(1370,815240603533082720),(1371,139105000005797),(1372,119688341966159519812812806),(1373,38388006967746293205270566),(1374,1139531664486514732),(1375,250093207523047756379608817689),(1376,1053962173263904832),(1377,1053962173263806516),(1378,1139543211641307188),(1379,1531274456545533971),(1380,13577312605488040771629),(1381,9335119983066211024996),(1382,107601481981870591814664228),(1383,584378428267149782079415623825),(1384,2576128492272046993798200480104454),(1385,89463204128345290686365721),(1386,84628386293598462681448465),(1387,107606942218116410311876681),(1388,6678500568138974904392),(1389,139104395952301),(1390,107606942186582415551791124),(1391,9335183037306735140916),(1392,118780098020886115820675078),(1393,14093884496544566927422),(1394,4103509998749566675668713971934376837274386438),(1395,125906229543085),(1396,107606942727027017099419721),(1397,279807697917618066031414419488),(1398,14093884491596093177915),(1399,1482789),(1400,10940022933),(1401,12147179541),(1402,8486533703786325909568),(1403,864726315578892297),(1404,102762974748764479068282905),(1405,864790645868568640),(1406,279807093454676733519435530269),(1407,864746659497156672),(1409,8486317523306758316182),(1410,85766269313049),(1411,6678451024144154787912),(1412,6678392463599935520796),(1413,1080995318115123374),(1414,732945134742291729435532140552),(1417,9335119980317432512564),(1418,14130728437398698213444),(1419,130872897946866261183111176),(1420,2271892346101135253292025345753104),(1422,2892073),(1423,732882568219427143149739647001),(1424,1261038683667202055),(1426,9335178533707107770420),(1427,2576145827663652890332513010057222),(1429,14093884494344469569567),(1430,13577375657532494487600),(1432,12544308441011691626516),(1433,13134604260167564173348),(1435,14093884496544566927454),(1436,1134975281522778137),(1438,102762421346442267177754649),(1440,76169005136289776645873788),(1441,9334863235549139206188),(1442,76169005158808874831290492),(1443,815243895893352488),(1444,9297974262547024977979),(1445,15385147566806989971476),(1446,99517413433477),(1448,279807697917586540832881877017),(1450,14093884494345543311407),(1451,1720444884832141391),(1453,84628312547162811229478932),(1454,1139548160047939757),(1456,14094172729670101770343),(1457,1080963427982352496),(1458,193520556695584),(1459,7464659628802952618334504932991017),(1462,107606942218116409841975316),(1463,1531270607986597908),(1464,34894767849227468224415885537433830870050612051974),(1466,1482900),(1467,1261038684137005063),(1468,1135009372222005292),(1470,815240603533221912),(1471,15532973720976403112004),(1472,1393944954803470532306562123364968728857985028),(1473,1531287651155091523),(1474,864785694038827049),(1475,76473302829213114661445684),(1476,1139548708125704244),(1477,871606505301559601066620157969),(1478,125906161401896),(1479,1080992568060772464),(1480,279807093454546111535371173905),(1482,1042380575912010649777996333092),(1483,1139548708125802560),(1484,15385039467769938346004),(1485,1135035763589218428),(1486,943345372769180227786066395172),(1487,139652943790241),(1488,140200686035110),(1489,84627500849877976820645905),(1490,99515735449665),(1491,1139543211641208872),(1493,564532698138107373520033136656),(1494,254443782598804386995855790819634961150088868746395664),(1495,193520556802127),(1496,125906229297285),(1497,114852565098911132782657613),(1499,12101424440460527869977),(1500,815240602995916828),(1501,140200686010518),(1503,115457101795695841719967806),(1504,115457101795695841316945967),(1505,15385039467768126316549),(1506,9298244510966569345148),(1507,2048768509300306193827614299308036),(1508,13134604257418785103940),(1509,10920972421984172711972),(1510,1032478869355459469938767912995),(1511,815240603533221972),(1514,8707732492637753811089),(1515,8486317514509389709340),(1516,37783433354953238614933524),(1517,1069634904403401927167738265668),(1518,13577312605487772540976),(1519,54708505573078932489248853),(1520,1135006623242363004),(1522,106390084321065884673318929),(1523,287229897544375191933047832584),(1524,6678451024144154902600),(1525,6678496062888065990684),(1526,125906229297196),(1527,1031423831543480348),(1529,99512245125148),(1530,119988322805682997972582406),(1532,12147990661),(1533,132504104575136),(1534,9224358429639325401245),(1535,99517413433428),(1536,1556615),(1537,12483272769),(1538,2892057),(1539,986392784549593245),(1540,131956697530471),(1541,12987070831177568526368),(1542,12752167078),(1543,90720179495058),(1544,12148121769),(1545,102816485318825),(1546,128654404575399),(1547,1126004372997906579),(1548,623997344674162589130818617468),(1549,254446340226679247139477459419668195892767560025972742),(1550,32644723786275776908001300),(1551,26307264583),(1553,864790644794064940),(1554,6899875013320668119180),(1556,801730902014722113),(1557,102266662002753),(1558,5172633490885483943988442264109088),(1559,693275741144415474181533311001),(1560,89464679944441726964629529),(1561,2892105),(1562,8486317517809133043862),(1563,106390084249006641368277017),(1565,84628386293591865611698196),(1566,1148557008368713906),(1567,3726625146244608368665),(1568,314470925711887851907893633044),(1569,15369412771),(1572,732894658104826097096957657113),(1576,96718751551107551981854752),(1577,16980476139),(1578,292187098531859823111512309828),(1579,2292184664665230442981362846007328),(1580,84628386293598462681464849),(1581,14093884496544902397999),(1583,12987016787982039982112),(1586,8117409651884117090444),(1587,27808430157957108569636872),(1588,111225861386506744732852297),(1590,12544348973407935168532),(1594,3726625148993387438105),(1596,129205166956698),(1597,98967388733492),(1598,1657386792527208457),(1600,596743320480203008157689331852),(1601,1139548160853123229),(1602,982954919004746136508650536964),(1603,126458737082518),(1605,1148555359436677295),(1607,108203546859990918712016934),(1608,12987016787982040137801),(1609,34155881083312061513310249),(1611,869297544165146778),(1612,17114710203),(1613,1765467132109578274),(1614,140204712960173),(1615,1144016570403504253),(1616,3925104037161382567480636527985430687037726726),(1617,21103786607843360405955800021114101766),(1619,105564391022645),(1620,15503483030),(1621,84628386370172851560062996),(1622,12544308438262509412371),(1623,102762974726246480931627033),(1625,14899789971),(1626,15772393628),(1628,1139536614571860141),(1629,115457101795695840645857311),(1631,12953542832),(1632,1148557009308401886),(1633,12550840468),(1635,16980590797),(1639,99517144998021),(1640,1139515171880214682),(1641,68915450169053607925415964),(1643,129207448993948),(1644,85770296262701),(1645,9371761233896812986494),(1646,99516809191489),(1648,76473302901284452192051362),(1650,17114833101),(1654,127005539770518),(1655,12986944723789992427549),(1656,104465551237267),(1658,1080962875004944449),(1659,279804977834523939713377796104),(1660,864776898751234107),(1661,1458311),(1662,792357794110543849011028623408),(1663,16980590685),(1664,8412530538214551486492),(1665,30528955996469640005132313),(1668,12483272757),(1669,13134590743870720876589),(1670,38387564200851426981093421),(1672,111530048142223624534130696),(1673,139104060285085),(1674,15237870862240093970535),(1675,12550791337),(1678,89467152235984621580714020),(1679,1080956275988635697),(1680,8855247895676850700337),(1692,9371513498528542793769),(1693,16980476091),(1696,58032165966646245971009561),(1697,7084004634600371822633),(1701,1130535463905878190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc032c9ef10d1 0xd0e3fd80c509c2 0xd0c374875d00c5 0x1fec014884f0b8e) (w 0x21c415d87b90196 0x8cc04f82868053 0x2b040588a1713c6 0x14c433a8cb90ba2)) (q (w 0x5fc439881916ba 0x5d42ef81cd030a 0x122c2a081c48197 0x186c30f840d0b86) (w 0x62418e869f0d42 0x1384439817d0316 0x1e04432886b05ba 0x114415485df0b72))) (q (q (w 0x21c401484550892 0x47445d811a838b 0x7fc00d801301aa 0x1bc50b89e30466) (w 0x17b42e785cd1582 0x129451240138f06 0x12aa06ac5b90526 0x3545e386450826)) (q (w 0x1e04432886b094e 0x25bc22484510b72 0x5f40c580630ec2 0x1d8448587fb0b8e) (w 0x171c270887300c6 0x32c3fd81c5109e 0xa422384550fb6 0x16443787b90552)))) (q (q (q (w 0x1c43885670576 0x17c31c86e68053 0x25c5b7839b080a 0x16620f848501e2) (w 0xa3a031c19f0fb5 0x17b2014c0070052 0x2ec489419f8a5e 0x1ee406289310ce2)) (q (w 0x37457b80ec838b 0x1a4c32686f1195a 0x2d5419582b30c5a 0x21ac0e2884f0516) (w 0x1d8432a83210f02 0x16e43dc80c51262 0x195456a806310de 0x31443882bb1262))) (q (q (w 0x21d2031c86f0f72 0xb2c18e81c31a16 0xacc14488390d3e 0x1bcc3778695121e) (w 0x6f439c802300ca 0x219416e85d1182e 0x41c06285df0f02 0x16e43dc84e110e6)) (q (w 0x1bc403241c58576 0x213c14582b30d26 0x3142708873038a 0xaec2dc87b90642) (w 0x1bfc03187fb06ae 0x21bc3dc80c51262 0x1c01488710576 0x2b0407f8a4a80c7))))) (q (q (q (q (w 0xc842e883590a5e 0x75439c41c58cea 0x3ac0d481970c5a 0x14c44ef801315aa) (w 0x4fc15988190d26 0xa2c17e83290656 0xa9c0e2884f0162 0x1ee4062878110d6)) (q (w 0x111c01485df0b72 0xaec03184550fb6 0x716003886f10e2 0x20e409485410da9) (w 0x1472094c2b30b32 0x51c4db82550cd6 0x2d9c0948691121e 0x140433887350ec2))) (q (q (w 0xb742e8835902c2 0x3143c0886510d6 0x114422383210b72 0x30fc1c382bb0892) (w 0x2eb2094c7b910e2 0x277c378848b15aa 0xacc34586930e82 0x171c14583290656)) (q (w 0x30fc2098129109e 0x31443581c510e6 0xa415d85b90f72 0x21c4031844908a2) (w 0x7ea094c00710de 0xbb453e80bb1a2e 0x51e2e882b30512 0x51c348890f1599)))) (q (q (q (w 0x3140de83590a02 0x51e2ef85b90f72 0x1ce44f080a70aad 0x169c2e7819d059a) (w 0x58636b85ed0026 0x243c0b085011599 0xbf415988190d22 0x21cc0a3884f0516)) (q (w 0xa9c09487fb09c2 0xc842dc87b9018a 0x11543ed84470052 0x21bc43882bb00c6) (w 0x18e003828f000e 0x83a094c5351581 0x21cc40c832d0142 0x1e0c0c2817f0196))) (q (q (w 0x62405d8818828f 0x51c3fd84e110e6 0x17442b38321182e 0x21c45518868828f) (w 0xd4a0b0c7db10de 0x13843fd41bd8dfe 0x190411381ec838b 0x186c33e86d50a82)) (q (w 0x306c2cb859b070a 0x2cc4210841f195a 0xaa42dc80c51216 0x62c0c481bd120a) (w 0x5840e2887302fa 0x51c3ed814b08aa 0x1e04432886b05ba 0x21c415d87b910de)))))) (q (q (q (q (q (w 0x21a433286ea828f 0x1c8c1bd841f0dde 0x3140658447065a 0x5d42b387b910de) (w 0x32e28c818510e6 0x128c170843915c9 0x98c30c840d0e82 0x1b2c0de814f0c7e)) (q (w 0x19437486ef1216 0x3143c0886510d6 0xca414585c70b72 0x6240c5817d0656) (w 0x186c5e3807880cb 0x5f42e3890b01aa 0x25457240798316 0x3c44e2818d125a))) (q (q (w 0x62c0be80c501d6 0x17f206ac7350caa 0x5860a78477164e 0xb443a081c312cd) (w 0x35406c89c50dd2 0x19543b0816101d6 0x3143c0886510d6 0x62c0be87fb0b72)) (q (w 0x1e206ac44908a2 0x4c28080d505be 0x19422384510892 0x138443981891032) (w 0x1e04432886b054e 0x5d419087b910de 0x32c3fd828b0b8e 0x213c15d83290656)))) (q (q (q (w 0x1c43881470a32 0x1c14780630052 0xa62878b268027 0x18b2015c04f0055) (w 0xacc01588391796 0xf5420f86f30d2a 0x19c42dc83b307a6 0x350427480c51262)) (q (w 0x1804235846d0052 0x1e04432886b0bfe 0x16e42df8789062e 0x24c432a8ad50ec2) (w 0x190a014c0c508a6 0x195456a878110d6 0xae3dc80c51262 0x88c1158af703b1))) (q (q (w 0x11b40918c0a809f 0x19c4027802a80c7 0x1ee406282bb1262 0x2b44373847e8057) (w 0x18c015404f8c8e 0x24c437f83010052 0x21c415d887908a6 0x21ca014c7b9018a)) (q (w 0x1e24284802b89c2 0xaec43c85b90b7e 0xa43fd87b910e2 0x53c51a868c80cb) (w 0x31422989310dfe 0x1fec032820480f3 0x1bb410f40298052 0x2d2c3aa86ff0ec2))))) (q (q (q (q (w 0x19622985bf0bc6 0x32e5988cad0981 0x21cc26c8875039e 0x1e04432886b030a) (w 0x1fea06ac5b9018a 0x143c06a85090056 0x16e406280650a0a 0x137c439402b88a6)) (q (w 0x2f6206ac18500cb 0x354146414795fe 0xae43c802b10ee 0xffc1be8b270add) (w 0x2b5403188691662 0x195437f87350dda 0x2f642f18b4b0eaa 0x114c2df878110ca))) (q (q (w 0x16e406280ca81ab 0x328c5ee88688197 0x1bbc3ae86cb166e 0x21d42a280cb0dd2) (w 0x354282850f09b2 0x2194435818510e6 0x16fc2dc80c50f02 0x14240a340d588a6)) (q (w 0x3543fd84e110e6 0xac43c85bf018a 0x21bc15d80130052 0x35600387b910e2) (w 0x1b6c117822709dd 0x53c30c86230c7e 0x164031840b081a 0x195437f87410dda)))) (q (q (q (w 0x12941c2874f0eaa 0x16fc5ec85e31696 0x21fc177405988a6 0x1d3403685db01fe) (w 0x1642808215043a 0x62c3fd896504ea 0x137c439818502fa 0xac19080d510ee)) (q (w 0xc5c01481750552 0x21e42fa867b0cda 0x3142dc82bb0026 0x1e04438878310de) (w 0x1c3dc886b10ca 0x4e4b68b7c800f 0x1cea014c37d16e1 0xadc0538167006a))) (q (q (w 0xa544a082cb0572 0x4c393402b8642 0x119429485ee8027 0x18e02e8a9f00b3) (w 0x34206ac4e30f61 0x26d43df41479236 0x1f1c5be80630f9a 0x10cc26981ca80c7)) (q (w 0x11a44a082cf0482 0x299400d80a7015a 0xd403187af01a2 0x2dd401587c7056e) (w 0x1c3da8295039a 0x29c61a891a8057 0x63627087c882c3 0x283437f890b13e6))))))) (q (q (q (q (q (q (w 0x1ebc3df814d08aa 0x1ec427180130f9a 0x1f1c5ba80b50056 0x20ea015c0070f6a) (w 0x2b7c592414d80b6 0x716556883a837b 0x2c7450641cf9092 0x2124690883b1a3a)) (q (w 0x734421815103ab 0x1c0de802b05b6 0x2b940da873483b3 0xb4c42280d91722) (w 0x3fc0f58c151626 0x140453e82ef05da 0x174405d8359053a 0xc8c1938325006e))) (q (q (w 0x114422481cf0642 0x348442481d9088e 0x20f441b877b037a 0xb6c0e680071086) (w 0x2afc41d41b58056 0x75416d84df108a 0x5440da87d708aa 0xb6c0e680071086)) (q (w 0x118c1fa41b58056 0x76611f839683ab 0x7ae1ad82610561 0xd6c62882570d39) (w 0x283441d420582a2 0x211210fc151041f 0x20ec2708991082e 0x89e424821f0dfe)))) (q (q (q (w 0xd640ea8145170d 0x25bc59941d58ba2 0x7ac130894f0ec2 0x442115c35b18a2) (w 0x1ac43ae86c903f2 0xdc2e3822b0d5a 0xe042c3881503aa 0x11b45c68991108a)) (q (w 0x1dec1ff8c5f08d2 0x1440a8883d106e 0x112422884471092 0x6d43fb84e3044e) (w 0x20ec00388430056 0x15ac42241d5800e 0x13842c285950c06 0x9845b8811108da))) (q (q (w 0x1adc4b7835b18a2 0x1bf438486ff0eba 0x89c228844903aa 0x54441e88370ef6) (w 0x1fdc271884900a2 0x1c421802b036a 0x7e622a821e83ab 0x2cc41c285970221)) (q (w 0x13844c8884515f2 0x242c1ad841f04c2 0x1c2437f875d0d6e 0x2fc22a81f90dfa) (w 0x20dc3bd81d50fae 0x138c424805102a2 0x210c01581b50fee 0x161c42241d5800e))))) (q (q (q (q (w 0x20ec05d84e1102a 0xd646708844843f 0x40c4e88d03078a 0x20ec1ff821f0fae) (w 0x1b5c1778133015e 0x174417682cd1a2e 0xc841918037053a 0xac271884903aa)) (q (w 0x1c0da87f71086 0x75612988a0836b 0x1b6431885c31781 0x87e20286e10dbe) (w 0x89e1e583cf1729 0x171418f86a50db5 0x28a2131c5c70b86 0x44410f42878b0a))) (q (q (w 0x174455e428f8736 0x2d45ba42938bd6 0x2dbc1b5828e8553 0x1e1c078841f050e) (w 0x2964154828f96ee 0xaa407842b1890a 0x275c24282b1012e 0x1d74485865d0e0a)) (q (w 0x1ab435786b10d6a 0xa3a158c15106b6 0x1ac43ae890b0cba 0x121452c86ad0d5e) (w 0xb7e26a8cb28577 0x2b41da8a3f127e 0x41c068801b014e 0x93417886a1063e)))) (q (q (q (w 0x8aa170c2dd0bbe 0x203c40581910b6a 0x1fd43fe8969034e 0x120423482bb05c2) (w 0x17440a88b6514b2 0x2dd44aa80350552 0x24b401482648457 0x11a423582e1044a)) (q (w 0xdac01389590bfe 0x1e1c078841f050e 0x1bfc3ae86331216 0x54411586fd0e12) (w 0x2dd44aa80350552 0x24fc27e8c148053 0x2a405683b505e6 0x25b44818379014e))) (q (q (w 0x255454480350052 0xac414b85d116ea 0x8ae48582868053 0x11b44eb89590dfe) (w 0x1dcc12e87a284cb 0x17443bb8c1312d2 0xc7660280f085c3 0xa404c80951465)) (q (w 0xac4154826505c2 0x162c0f7402982a2 0x4440058b83012b 0xfb42a481910a82) (w 0x17fc4ac846d08d6 0xa6c37b41ef8b8e 0xafc15c81a10336 0xaa415d42b192da)))))) (q (q (q (q (q (w 0x256423686b50e0a 0x3343f742e18b8e 0x6bc1bc89690653 0x10ac2d6432b806a) (w 0xcac0b3816d059e 0xcae4aa8b75052a 0x242c1148b6f0a95 0x194c32a86970eba)) (q (w 0x3e430d89f70522 0x11ac1f685c701ba 0x17ba114c64d08da 0x1b92040c1af0102) (w 0x136c2da8bd7149a 0x2040ca8b6319a6 0xd4052840d01a2 0x8a2040cb7512aa))) (q (q (w 0x2dbc1b5821f0706 0x19543ae890b083e 0x20406e89f70ca6 0xcac2e785cd13e2) (w 0x27f4178864d0cc2 0x2a24543824d04ba 0x11b423583ed168e 0xbe41ad85c712b2)) (q (w 0xaa401b815105c2 0x2060a884850052 0x2554608803517d5 0x2c2210fc2b112da) (w 0x8a615887e1199e 0xdc17c821f0101 0x16d438e40818052 0xd40528cad02ce)))) (q (q (q (w 0x255454380dd059e 0xac606c829516ea 0x974593837d00bd 0xac2013c36b004e) (w 0x3ac112862d0c9a 0x1d74319890b0bfe 0x20437e87090dfe 0x256423683ed0552)) (q (w 0x544170835b0b8e 0xf2040c029006e 0x2dd448b8ab3019e 0xbe404087770ede) (w 0xd6a014c029006e 0x2061308403140e 0x173c2e684651431 0x203c4b4852b0bde))) (q (q (w 0x3c2158c7d30fea 0x1ad432e8705146a 0xc745c542e18d62 0xa415482e10126) (w 0xaa40da402982a2 0xbc606786fa8127 0x1fd4050831d819a 0x33c010432d8fa6)) (q (w 0xd4e22382928687 0xda21abc21f168d 0xda63ee80cd019e 0x5441ad825d06ad) (w 0x24005809486af 0x2ddc2a08b27175a 0x1e1c59585ff16aa 0x1a5c3ae890b0cba))))) (q (q (q (q (w 0xd5c35686af0d62 0x17ba004c5c702a2 0x2e2e785cd13e2 0x87c5438a890656) (w 0x111c04983530012 0xa4224845108aa 0x26003802b036a 0x2b5402b82291001)) (q (w 0x1ac432e82a901e2 0x11540a8826106b6 0x96c32e84f68127 0xd0a04ac15115aa) (w 0x138c4164229819a 0x33fc2d389030657 0x2dd405a80950562 0xa422a80090126))) (q (q (w 0x2601581b5000e 0x2a2401a816906f1 0x33445ba80a912aa 0xa614b85d105da) (w 0x24e1908323006e 0x1f4a004c1b50012 0xaea158c80f1562 0x1ad4382815104ca)) (q (w 0x14bc080801c8577 0x59c0d783790a3e 0x25541678a89006a 0x3641a1c2970ba2) (w 0x174422383538bda 0xb3c0e18bd686af 0xd5c4b6836906aa 0xaec22385ed0a02)))) (q (q (q (w 0x1d743c382970ba2 0x1c140c88b770d5a 0x197407580d90d6a 0xd560a880b50d62) (w 0x25b45eb81c30769 0x140462b85450686 0x20420184470bda 0x197407580d906aa)) (q (w 0x54412b835b0d62 0x2dd405a85d10402 0x111c1a980ea8687 0xd6c35882bb0cba) (w 0x8040a882b104a6 0x821a9c0b50ba2 0xca64b684e30652 0xca4158809506a5))) (q (q (w 0x17441a18955006a 0xd0e5538b75016a 0xd0a170c2e10575 0x6d40048093061e) (w 0xc745ba40098056 0x87c3fa87d3122e 0x202c2c38800863b 0x1f4c0668a950687)) (q (w 0x161c3f043539986 0x68c1bc8cd3019a 0x1744544835312da 0x330c14b82b7006a) (w 0xd4c19482b086a7 0x2dd44aa80350ba2 0xd4e16d831d154e 0x7ec60982df147d)))))))) (q (q (q (q (q (q (q (w 0x1744179893f09fa 0x90405680a90036 0x29c4a08295059e 0xffc68142df96ea) (w 0xda1abc80106ab 0x11a416f836f85f2 0x29c4a0832114ca 0xd41a9810701a2)) (q (w 0x6d40048b7512aa 0x1c6c1ad40098056 0x237c30284d685bf 0x43c218838f0bda) (w 0xbcc49f85670a1a 0x21620a9c5d102a6 0x2024129815305ee 0x66416788dd0b6a))) (q (q (w 0x2ee40b4816702da 0x1fa414a8b7512aa 0x67e232819e82a7 0x240da815317e5) (w 0x25b46678ab482a7 0x6d43f4815306a7 0x347c48a41538012 0x9040d981cb09b6)) (q (w 0x3440538941059e 0xadc48b8b75006a 0xc3c14a8809104e 0x24920a4c149020e) (w 0x29d41f18a69047e 0xe261878826870f 0xe220a4c1491822 0xb6c14a88091206)))) (q (q (q (w 0x240a980930292 0x1aea004c02b036a 0x1c1461b402b93ae 0x178c4a387590bf6) (w 0x16c422985bf0a12 0x144c1138a3c8293 0x2e742f141538b62 0x101428381b58702)) (q (w 0x29642428153129e 0x1b9c2d884530b7e 0x10e44a742278c8e 0x178c07b85130a0e) (w 0x1bfc4858923195a 0x18fc32f82270dfa 0x3de2d884530b7e 0x1424088899f0bc5))) (q (q (w 0x16fc4ac846b0102 0x1d744918a608713 0xe2e2df86ad0d5e 0x26a21cbc0cf0e85) (w 0x137c422439b81c2 0x33f4112825b01ee 0x1c243ae86b70bfe 0x20f441b877b0dfa)) (q (w 0x5444ac846d0626 0x73c2b385bf05f6 0x8963da884b08a6 0x33f45c5824d044d) (w 0xe6c135439f88a6 0x137c422839f0716 0x20f441b877b0efa 0x2564188881508da))))) (q (q (q (q (w 0x16c40e785670b7e 0x114c112848507f2 0x1fdc3da81511096 0x138c42442259396) (w 0x33f42f188910717 0x1c2437f86b71246 0x16fc41e88370ef6 0xe241c5439b9096)) (q (w 0x1214270884502a6 0x11ac23682250736 0x54441b877b12b2 0x16c422985bf0f6a) (w 0x16c3b141539096 0x1fdc0a883511076 0xb2c0d982cd01b2 0xc8c01b829d0642))) (q (q (w 0x2aec1c542258f6a 0x21140d981c3108e 0xa7411284e10596 0x54c1908323006e) (w 0x1fda0a9c84b08a6 0x14416d884909c6 0x54e3da8153044b 0x2df40ca83110f65)) (q (w 0x1ebc14a82b716ea 0x1c0a983898626 0xa3a1c5c0090f9e 0x1ab43ae8151012a) (w 0x1ac432e86af1216 0xe7e06183d0851f 0x334a1d9c5b5082d 0xf2e3f588290142)))) (q (q (q (w 0xf3640d819506d1 0x1dbc0ca8ab30d55 0x400180050eee 0x2144126825d044e) (w 0x11b41f68095051e 0xd405a895908d6 0xc442df8ba5079a 0x114c0a884850626)) (q (w 0x304c4b68bea8003 0x97459080f68007 0x1c244288633049a 0xcb404a80010576) (w 0x2fbc1e583cd0006 0x2e9415b80b5006a 0xfb42368037052e 0x544188895905f6))) (q (q (w 0xd3c003800902a6 0xc4c22985bf0be2 0x62f8834f0716 0x3741e985070c49) (w 0x2cc44fb841f0796 0xadc05a803517de 0x178c1888313174a 0x248c5ab8b83195a)) (q (w 0x1bfc3ae86331216 0x16fc2d886fd0e12 0x1c72002c29708a6 0xb34053803d044e) (w 0x2d9419383250642 0x69c15c803502a2 0xdc14b82b7032a 0x33c438e403d8646)))))) (q (q (q (q (q (w 0x52401e40f78642 0xd40d3819501ee 0xdc14b82b9056e 0xda201ec3510646) (w 0xae40ca803d0626 0xc8c01b8297056e 0x16c1a88762807b 0xb2c06c81b3103e)) (q (w 0xa5c190803d059a 0xf60a88323006e 0x65416680df0df5 0x304c15b82b9006a) (w 0x283419540f7852e 0xf407b87f5103e 0xc8c01b832108a6 0x281201ec31102a2))) (q (q (w 0x52614b82b9016a 0x3dc113c311103d 0x26404b84010292 0x5440028485007a) (w 0x114c003800902a6 0xc8c01b83270642 0xe2c2f8834f0002 0xa000c5f1069e)) (q (w 0x300c15b832d006a 0x161888313174a 0x1201ec0410bb9 0x54c16d8041852a) (w 0x17c41a780070012 0x240a983890002 0x62f8834f000e 0x23ac2c38903105d)))) (q (q (q (w 0x138c45888f509c2 0x1f3c16d82951022 0x20bc57388ea812f 0x1d8c32a82530766) (w 0x544458805b01de 0xb2c0d982cd01b2 0xc8c43082970642 0xa5c5a282b68133)) (q (w 0x1fc422a809881ef 0x218414b82cb01ee 0x279a04cc3210646 0xae41d980b50caa) (w 0x52614b8ae711d6 0x94c4288927051d 0x12144588149105e 0x2640a88a5913ae))) (q (q (w 0xa5c00087cf012e 0xd3c003800902a6 0x29401e41498be2 0x2d43a1826513ee) (w 0xae44178035032a 0x96c129824d056e 0x1c2435b863306b6 0x2640a888c90292)) (q (w 0xa5c00087cf012e 0xd3c003800902a6 0xefc16f403d8be2 0x1d0c16a882f04a6) (w 0xadc15c8035016a 0x11543f880f71566 0x2640a88297007a 0x54c00087cf012e))))) (q (q (q (q (w 0x17c41a78009000e 0xd40ca83c0807b 0x25e15b82b91566 0x2acc14c8b4d0e85) (w 0x1ea417b882f012e 0xf401b82f90fe2 0x24000800702a6 0xae201ec5f1069e)) (q (w 0x1fc204bc2b71682 0x304c4178be1061e 0xf4408800702a6 0x17c41a780090002) (w 0xf45a48036807b 0x24000800702a6 0x54c14a85f1069e 0x17c41a78009000e))) (q (q (w 0x40ba8cdc8003 0x2d2c254841e807b 0x2664fb86551216 0x2baa052c2250f69) (w 0x1364423883b0a8a 0x52626f884901ef 0x18ba04cc4530131 0x2b8431f8c5900aa)) (q (w 0x211202ac1790132 0x114c1a880550292 0x54441e88370ef6 0xb2c0d98327064a) (w 0xa7419082cd01b2 0x2b0a02ac3231066 0xa745378275180e 0x2fc67a87d71326)))) (q (q (q (w 0x138442280991576 0x6cc22985df02ea 0x70c42382cd01b2 0x1ed405280550fee) (w 0xa7419082cb0002 0x1c01e83231066 0x27f202ac5f1069e 0x1ac4380861b1716)) (q (w 0x3bc04c865d0172 0x5e40c3815108a6 0x1d5452f892a8133 0x72413586ed011a) (w 0x271451f89a9083a 0x5e41c0809901b2 0x16c26f8845030e 0x1dec22981751076))) (q (q (w 0x28441e88370efa 0x264c2d883130fae 0x30ac14e81cd0bbe 0x29400081cf0b7e) (w 0x54402a895908da 0x1c22985bf0f6a 0x26601e85f1069e 0x544424839b1419)) (q (w 0x20ec27180a50f6a 0x11ac23685df0b62 0x1ed40a8805512b2 0x2643fb84530b7e) (w 0xf42f8834f000e 0x1562718810807b 0x1fc204cc7cf05b6 0x2bbc0004149872e))))))) (q (q (q (q (q (q (w 0x18cc2d480f082a7 0x28340c881eb0ed2 0x54404082bb18a2 0x3c4013841e82f3) (w 0x1d74319890b0bfe 0x5e437e87090dfe 0x18d41ad895908d6 0x20415d8c510c62)) (q (w 0x80c1ad402782a2 0x544170417982a2 0x2fc620883a830f 0x2ec4b487d71092) (w 0xc8c41985d1102a 0x111c07b41c98642 0x1f5c07f8b1306b2 0x211426f8849061e))) (q (q (w 0x54417781c90302 0x20cc14e85d10642 0x340c3eb40f78646 0x8c40a818f0176) (w 0x174417780af0e5e 0xffc36b829d059a 0x8e3fb84e31092 0x1cf432487051419)) (q (w 0x95c0fd857709ce 0xffc33380230402 0x23c41d8ab90c8e 0xbbc1768133011a) (w 0x20f441b877d0ef6 0xc9c19287b502a2 0xb3436b8d170ba2 0xb2c0e188470a8a)))) (q (q (q (w 0xc8c419829d0642 0x3dc3fb84e31092 0x25415d40238f6a 0x41c05f84551442) (w 0x73a04ac1cd069e 0x8c04a87d7037a 0x212c3da80a50002 0x17c41a78007007a)) (q (w 0x8ac013409582a6 0x11540fc82650dfe 0x20f441b877b017e 0x118c0ae40af82a2) (w 0x92408f82e51586 0x212c1a7835b040a 0x1ed40a8883d0ef6 0x3de16e87d7014a))) (q (q (w 0x3dc35a8705041d 0x5140a881750102 0x212405787d70ba2 0x8c04a87f709c6) (w 0x212c00087b5014a 0x17c41a7800702a6 0x297456140f7807a 0x3dc22383590a46)) (q (w 0x2bc3eb85d1028a 0x2543fb84e31092 0x29401e884b0046 0xd3c00380010f6a) (w 0xaa07bc1530be2 0x1a6c34c87050ec2 0x3e4148816305c6 0x314431f865f15c2))))) (q (q (q (q (w 0x11ac23680810172 0xae2e3815112b2 0x1d74485870503dd 0x1ab435786b50d2e) (w 0x2e40a880810056 0x1bfc3b081ea8057 0x21140068bcd0d5e 0x114420a841b09c2)) (q (w 0xdc2e3802b0892 0x2d405c80c301ee 0x54441e88370ef6 0x1fdc2718849015e) (w 0xf44258023012a 0x205400087b5014a 0x54c2f8834f000e 0x61c0408204801b))) (q (q (w 0x7b2015c15104ca 0x1504245864102c6 0x44433f861f0ec2 0xc7c13182610d42) (w 0x2060a8835b18a2 0x941c089c304f5 0x1b2c22280f10846 0x1acc3ae890b0cba)) (q (w 0x20435686af0d62 0x26444228ac301fe 0xd6427085010a46 0xac223844908a2) (w 0x1dec16e85d1028a 0x1f5c0a8883d106e 0x1fdc2718849015e 0xf44258023012a)))) (q (q (q (w 0x205400087b5014a 0x54c2f8834f000e 0x994013402b801a 0x140c0af402782a2) (w 0x2064a78b27125a 0x2be2368c5f1075 0x1b2c07880250102 0x1d9c3b286330e0a)) (q (w 0x314413081110ed2 0x20f441b877b06b6 0x442040c5c702a2 0x1d7432e883b1746) (w 0x211404086ad0d62 0x9c224845109c2 0x3401580370b8e 0x54441e88370ef6))) (q (q (w 0x8c2718849014a 0x1ed404a87f70002 0xd3c003803d1096 0xab2006c1530be2) (w 0x20f441b877b015e 0x83c0c88a590eba 0x5e435686b50e0a 0x1fdc2718849001a)) (q (w 0x44258023012a 0x1ed40a880a5007a 0xd3c2f8800702a6 0x21140bd8622804f) (w 0x15d42a08b8d0c92 0x20dc3bd80270806 0x1acc3658257107a 0x5e435a8705041e)))))) (q (q (q (q (q (w 0x1fdc2718849001a 0x44258023012a 0x2e40a880a5007a 0x1c0a987b50186) (w 0x2112013c34f0be2 0x206286802b89c2 0x185c62f863500bd 0x44415685c308da)) (q (w 0x17c02b883a80bf 0x20401380f1004a 0x1c1452c8191041e 0x1ac435a875d0cba) (w 0x212400681790d5a 0x8c04a87f709c6 0x1dec01e884b0002 0x1ed40a8883d106e))) (q (q (w 0x17c40038153014a 0x59c3a24001869e 0x2dd41658035014e 0x2dd2006c9551282) (w 0x41c41380a11772 0x210c00488e303c6 0x17c41a780070002 0x400488e30622)) (q (w 0x238c601834f0be2 0x17c41a780010012 0xd3c003884315de 0xea000c0010be2) (w 0x65437d400987be 0x1bda011c7f5034a 0x8c0cd81930342 0x960d18a948047)))) (q (q (q (w 0x9e0c0850d071d 0x330c056803506ed 0x139201dc93f139e 0x131201ec4bf0942) (w 0x1fba02fc36d06e2 0x1440840818626 0x29601a8020812b 0x25546218b751566)) (q (w 0xc4441540af8fde 0x25545ba8bd7032a 0xafc14c82f081ef 0x3e65598023056e) (w 0x4463af85d90039 0x47e1ba8bfd1735 0x334a099c5db182d 0x25545ba81a5032a))) (q (q (w 0x30c20aec82902a7 0x2acc552415f9346 0xf2c0af87e1103e 0x25545ba8175006a) (w 0x58e1968a3682bf 0x5e632e86731619 0x5263f880cd0291 0xe046188b990ce1)) (q (w 0x61e0bc86b082f7 0x63e40f88c11551 0x64600e80150895 0x2f1a0d1c52f1311) (w 0x2db425580b90186 0x13cc24f41c98702 0x78e2958d3a839f 0x16c422d85130bc5))))) (q (q (q (q (w 0x2b8c2448b1483d7 0x7be2958bc483db 0x32e20fcc34f1395 0x172c2f5420388c6) (w 0x89614e89ba840b 0x257a115c5b9195d 0xa54006424d87c2 0x96e0508796801b)) (q (w 0x2f1a10dccfb0435 0x3004440426186e2 0x9962dc878884c7 0x3282017c07d005d) (w 0x16d40e442758a82 0x13e5d7804e8393 0x86a13dc29715cd 0x172c4bc421b853a))) (q (q (w 0x9e12a8026851f 0x1ed2017c3b9005d 0x405b87cf0712 0x246c267803a8523) (w 0x273c01a80d10036 0x2a2466180631986 0x2dd2156c5f1069e 0xdc17c87af00c6)) (q (w 0x2dc3da88fd055a 0x18e00082910be2 0x23f403184dd0f61 0x3da031c0010be2) (w 0x16ec2f889ad0626 0xc4c59c40f78002 0x54c284815e8523 0x1fc418887d504f6)))) (q (q (q (w 0x34020a9c0630522 0x3b406c8ca909b2 0x5ec618867713be 0x57e05a82db00b6) (w 0x1b9418880a1103d 0x5d4067815f1162 0x54c559895516ea 0x3de07b80630522)) (q (w 0x3de07b8a6d006d 0x42f880051359 0x252002c0f7052a 0xa5407b800509ba) (w 0x142fb8842800b 0x7342b38001016e 0x2dc002883b00c6 0x116c0e440958002))) (q (q (w 0x1fda07bc509055e 0x14423809509ba 0x1600080b70b76 0x36451f8167059d) (w 0xc8446f815105be 0x237204ac5d10eea 0xb3a0a9caad02f6 0x1ac406c867313f2)) (q (w 0x22a40a8885105be 0x54e16d825d02a6 0x54c2498c430075 0x2d404a80290642) (w 0x7344e78cc302ea 0x2a2414a82db04ba 0xbdc5f94029869e 0xdc19182f9155a))))))))) (q (q (q (q (q (q (q (q (w 0x18c00085bb0052 0x2b6204ac0050be2 0x207c5598955122e 0x242c57c82f70fc2) (w 0x25445488510d5e 0x16ec01480370646 0x17c400085830b22 0x16031825d000a)) (q (w 0xa600a801f06f1 0x24e2f8834f0125 0x1fb4608830f1055 0x11544a44095901a) (w 0x20243e983ff15f2 0x2c1404a84dd1002 0x20344b68bd6812b 0x13741a1880882a7))) (q (q (w 0x2dd4012817502a6 0x41c559831d12aa 0x160c2c885bb012a 0x1600280630002) (w 0x9616d82d70fed 0x25600085bb18f5 0x210c2b385f71075 0x18c00080b7000a)) (q (w 0x2dc2dd884709ba 0x1322002c0050002 0x1f12021c0450086 0xa74419404580c6) (w 0x20945ff87e680c7 0x54e46c83110626 0x30a20afc0011082 0x5d442088d9052a)))) (q (q (q (w 0x1060e6804082f7 0x4420800111b2 0x9745388c308393 0x5ec46883ff0a12) (w 0x2364469880711ae 0xf9c416417b914e 0x1447a83110102 0x243c47f408182f6)) (q (w 0x109c66e86ef02ea 0x89c188882708a6 0x160c154842282f7 0x2bbc47f42278b22) (w 0xe0411386ef121e 0x2840d28b06844f 0x300c66e8ba50fc2 0x5ee0bd82270626))) (q (q (w 0x5ec188831302b9 0x94c58b8bda82bb 0x2afc3f88097105e 0x238c14a805b0702) (w 0x23ac40888b10132 0x16442c7804502ba 0x2e45c0409782a6 0xe7c47f84ab14b2)) (q (w 0x18cc48787011956 0x1bcc37786ed07f6 0x114c0a8842717ce 0x1fdc421805b0702) (w 0x20f4422884b1076 0x94420877b106e 0x160c2c78591012e 0x206022808102be))))) (q (q (q (q (w 0x1040f840978392 0x2352020c5bb000a 0x16ec020809989ba 0x2102020c081012e) (w 0x2040208095812a 0x2dc00087848083 0x2a3a020c34f0082 0x2bc42440818366)) (q (w 0x209204bc0050626 0x54e420831104f6 0x300c0a984df012d 0x2dc00340978082) (w 0x17c41a7809702a7 0x5762ed85ac812f 0x17c44d6800111b1 0x10604b804109b2))) (q (q (w 0x21240de80db1589 0x1744420829d000a 0xc842f8834f02a6 0x445340938126) (w 0x25204bc83b016e 0x2562f8834f02a6 0xda003c0071081 0x24e02083230126)) (q (w 0xd6a06dc2531055 0x1f5a0a9c2db030e 0x17c4003415f9686 0x57e17b815e800f) (w 0x5ee4538005115d 0x2c9a0c3c1651091 0x1b2c236846b1386 0x252c0ee837f0952)))) (q (q (q (w 0xffc27686b31422 0x221c468885102a2 0x1412e88d30f2a 0x279a0e4c05b05b6) (w 0x2dd45ed80b50c66 0x41c0858f0b22 0x238446b815105b6 0x7c60bd81c911d2)) (q (w 0x61e0bd81c9030d 0x24c0c3829503e1 0x136c46f4187808a 0x136c06d81528393) (w 0x16ec0e4815101b7 0x54e02d85d112d2 0x20940f8c30f0fcd 0x2148c141044f))) (q (q (w 0x17444b4829102a6 0x16ec26d88ac82a7 0x2dd2156c8a70002 0x136c06d891717ae) (w 0xbe42dd81c902a2 0x32aa06dc05b0002 0xbe43f341c98552 0x10fc2e6875308ca)) (q (w 0xbdc4128adb12d2 0x54c01b82ad01b6 0x24c0208045055a 0x2afc3eb40db830e) (w 0x2dc4228843037a 0xb6c4b482910002 0x57a0a9c0970ba2 0x1a0afc2f905ea)))))) (q (q (q (q (q (w 0xda003c841016e 0x104022815302be 0x36e06d81870ace 0x203c2dd84db1019) (w 0x54e40380050002 0x124c01d40db81b6 0x16ec4778c431512 0x17c41a780050002)) (q (w 0x5444848a1082bf 0x235c468825d1882 0x16c16d829702be 0x1417c80ae82bf) (w 0x151426c88d4815f 0x9741ff815103ba 0xdc05788d711a2 0xb6c049817b02be))) (q (q (w 0x137c022804101b6 0x17dc470404181b6 0xd3c00380050002 0x11402084df012e) (w 0xbca003c15301b6 0x1374477404189ea 0x600280010b76 0x44128bcf03e1)) (q (w 0x25e609896d1986 0x317c63486130aed 0x1d9c3b287050d96 0x2be1ff854515c6) (w 0x333c559896d0e51 0x544057809881b7 0x1e5444388d111ae 0xdc2e3800111a6)))) (q (q (q (w 0x114271817b012e 0x1c27080070126 0x582000c007012a 0xc2c42540078036) (w 0x24e2e68996808b 0x2565bc8311135d 0x442022c3130089 0x10204bcc6500de)) (q (w 0x173c00e40418bb2 0x2be13084b08133 0x204c499802302c5 0x333c3ea40238fa6) (w 0x8c609896d17d6 0x54e1a988088047 0x33436b80cf076d 0x204c3d687f30d4e))) (q (q (w 0x175c2ec85db1986 0x58601a895482bf 0x2a40b78c150786 0xbbc1768cc30596) (w 0x57e14b82c902be 0x58e01a81670e0d 0xb2c55989550572 0x5be14b85d70fe6)) (q (w 0x5ee60b8bf90ded 0xc440bd816912a9 0x5ee14b832105da 0x2dd406782c906f1) (w 0x5ec14b8a7f182e 0x2a4068417b8642 0x1f544aa8b75034a 0xbbc188831302f6))))) (q (q (q (q (w 0xaf20bdc2970642 0x5bc0bd4187819e 0x5be19080010626 0x25020bdc44312a1) (w 0x5bc60141dd8eda 0x9609d802482df 0x1cba091c12302e5 0x14b403880fd005e)) (q (w 0x207417787d70142 0xdc14e83131326 0x5bc190877d0bbe 0x154c56182fb080e) (w 0x183c306823708de 0x5ce0b7877d0642 0x20140ce800913c5 0x240a681d68013))) (q (q (w 0x48c07780b5009a 0x3fc5378ac3024a 0x1a407e8a7f0e5e 0x3ec3be89b1011a) (w 0xdc190829d05de 0x1414312404d9326 0x27dc5988b4b01ba 0x16c4229890b195a)) (q (w 0x1a4030800881bb 0x75c4c0883a8013 0x8bc06e80b50012 0x18cc365804d065e) (w 0x438486ff0e06 0x54441b877b107a 0xf2407e8a7f0e5e 0x23c07f8a6f1586)))) (q (q (q (w 0x177c4c989b1011a 0xa7417780fb0efa 0xc4c3eb80370642 0x114c0a8820f02de) (w 0x5bc0b98cf51086 0x1360b7802505f6 0x20142b183db0fbd 0xc34026406180d6)) (q (w 0x1342eb81f8809b 0x2132026c16f0bbe 0x177c0b7804d0aba 0x2182026c001069e) (w 0x85a035c5cb0bae 0x74014406780ce 0x8fc2af4029878e 0x13c401440dd89f6))) (q (q (w 0x17ac53b8cc70bd2 0x13c456140298c1a 0x212a077cce50bd2 0x496190804d03ba) (w 0x1340928a6d00d5 0x43138028824b 0xa540a6c1250642 0x1544077898a82df)) (q (w 0xc8400081250c4e 0x294c031412582de 0x18e0b7814d024a 0x278a092c13b1021) (w 0x7bc1358407005e 0xbb40f9808d180e 0x220a6c2ef01f6 0x19a4004c0610212))))))) (q (q (q (q (q (q (w 0x3ec5cd808d029a 0xbbc60c81f703e6 0xbd433d8c0705da 0xc841a785f50cda) (w 0x18602687a900c6 0xd3c030829d0cd9 0xbd4035406180c6 0x186026806300c2)) (q (w 0x189c0b7c29d0051 0x6ec000832100c2 0xbe436e406180c6 0x58c5ba406385ee) (w 0x250416580df12aa 0x1840008321052a 0x20c405d886282c7 0xc2c18482f50fe6))) (q (q (w 0x23e41908163109a 0x1360308001009a 0x8a030c29519f5 0xd1c0ee40238402) (w 0x33c1bc40bb8bae 0x305c4aa8b7502d2 0x33ec2eb834705da 0x2acc38e4163852a)) (q (w 0x5ce270896d199e 0x1494565851b11d1 0x77622884748377 0x23720f7c18913f5) (w 0xd1c0b741838306 0x7c621485ac82df 0xadc2f481750969 0x29b405d8036841f)))) (q (q (q (w 0x14b401780708177 0x305c561872f080e 0x20743928a6f180e 0x1f5c050829d068e) (w 0x1144c9830d0efa 0x1c605d81f90bae 0x29bc60c814d023d 0x1ea43f8829d068e)) (q (w 0x264c02285d700e2 0x12b2038c0bb03f2 0x75a08fc5e30b2a 0x2b0c3978009038a) (w 0x305c60382ef1086 0xd1c392822514de 0x21243eb80a1053a 0x1c4026830d0efa))) (q (q (w 0x175c16e80451326 0x2e6a0a6c0bb03f2 0x29bc60c82ef0012 0xd1c3928225180e) (w 0x1ea42eb82dd053a 0x264c0fc80450fe2 0x242fc81d68013 0x2603880bb029a)) (q (w 0xca437281750b0d 0xadc15c8ab30006 0x25b40b98353052e 0x30b2001c107199e) (w 0x21240a883ff04ae 0x210c077883b102a 0x1162f58463037a 0x25b40018aa717d5))))) (q (q (q (q (w 0x189c0838045199e 0x1c02001c0090002 0x544506838116fe 0x263c0c789971586) (w 0x8044b1852313da 0x14042238ce50006 0x189c2f584630bd2 0x119a001c0090002)) (q (w 0x138414b81cf12ba 0x2112022c96d09ba 0x25a44b1884906aa 0x20ec3eb830f102a) (w 0x17ac67280451086 0x11600086270bd2 0x13743f2846f1981 0x25ac17c89690a46))) (q (q (w 0x17a46728045006e 0x2400180010c4e 0x4313816e8007 0x1c61a38a76808b) (w 0x11401b40bb88ce 0xe004800305ea 0x20b2022c0450011 0x3be4f689f10a36)) (q (w 0x263c0778aad031d 0x11401b82f7049a 0x17a46728003009a 0x189c2f58463020e) (w 0xa2022c0090002 0x339405d4029868e 0x400486270bd6 0x74c30540bb808a)))) (q (q (q (w 0x2c1412e843b06b6 0x148c3e987ef0fca 0xdc4b582f912d2 0x17ac6728003009a) (w 0x2431385e90a02 0xe05d80450002 0x2608d809b022d 0x11442248419015d)) (q (w 0xc3c18487d6808b 0x2ee0678bea815f 0x57a08dc4631585 0xc72011c3470046) (w 0x8e011803705ee 0xdc092806b0051 0xa5401182f90626 0x400182db004a))) (q (q (w 0x61c55987068007 0x23e418888310142 0x8e0018001052e 0x320c2f5897d0bd1) (w 0xa655688b2804b 0x204c472802511ee 0x13401186270072 0x1c1a011c0010006)) (q (w 0x204a012c0cf019a 0x25a460988f70052 0xc4c4d588f9009a 0x1fcc472830f1062) (w 0x8e00180010046 0xbec47c862700c5 0x4001802310c6 0x123408887068047)))))) (q (q (q (q (q (w 0x24f2014c0a10406 0x23b445989ef088e 0x18e31381450052 0x120c3248b5b0c8d) (w 0x1eac128856d090a 0x23c0a8889f119a 0x1bb438087ad0e4a 0xa44768a8d0a7e)) (q (w 0x247c0d980b7028a 0xed40e188f30dd2 0x1bcc31984b301b2 0x1fcc47280c500c6) (w 0x204c17a88630616 0xc24418896911ee 0x8c426855d0c4e 0xd6c0018001069e))) (q (q (w 0x13403186f30d6e 0x54417a8863018a 0x1fcc47283091062 0x8c426855d0616) (w 0x18e0008003069e 0x140435781e906b1 0x61412e8a2f06b6 0x54401488ed00c6)) (q (w 0x25a447288f7028a 0x189c2dc80c5009a 0xc2c3f9834f0aba 0xbd443183091062) (w 0x40018023109a 0xa60c58c848047 0x94418830f0fe5 0x25545ba896d0336)))) (q (q (q (w 0x8c16d8a1d1026 0xe1a780010006 0x2362011c0db100d 0x2092026c0030622) (w 0x2682026c04d0006 0x1342e5816f0046 0x1aa461640238006 0xc113404d87fe)) (q (w 0x67403340238046 0x21040cd8cdc80c7 0x8c1a787850006 0x19e00188d9100e) (w 0x17a2035c2a11505 0x1d4a047c1451286 0x33942f5852300e2 0xdbc00185cb1a76))) (q (q (w 0x172c001808f0fce 0x5ba011c0670046 0xcc08a40678b96 0x5ac1654071806a) (w 0xc14427411182ce 0x25604a88791032 0x21cc40c81810ff5 0x17442e78104824b)) (q (w 0x17ac2e783f0820b 0xf1429c414d8bde 0x287c2f5415f8772 0x17ac2e788c082d7) (w 0xc3e8416f8bde 0x325a0b9c00111b6 0x8620c7c88503e6 0x6d20cdc1f70f26))))) (q (q (q (q (w 0x1320dac5b10a2a 0x374306404d82a2 0x253a0a8c5d705da 0x178a0e2c25f049e) (w 0x2a417741d38e22 0x138c6a187fa83af 0x137c4398161106a 0x145460e416190ee)) (q (w 0x137c439812510d2 0x7a640c845309c6 0x1ee20b0c16110dd 0x31d414641f998ea) (w 0x21dc3dc886f106a 0x1bc4110814c842f 0x7a425888790e26 0x12240688afb024a))) (q (q (w 0x138c26d8875000e 0x58405a8877042e 0xe042da84a110e2 0x21a443b806510de) (w 0x30e0618a9280cb 0xecc56e80b90089 0x2f0c2da896f1216 0x2e62918128808b)) (q (w 0x21bc3fd81f91069 0x49643b84df10e6 0x2dd2094c2951605 0x138c434812500ca) (w 0x1bc420f406590ee 0x11742f18759017e 0x5360bf81da824b 0x5862a381b90995)))) (q (q (q (w 0x12aa05cc0b91031 0x125a0edc5af0a12 0x63c08c41e9917e 0x85e00187ca83f3) (w 0x2f7a0edc70f03b5 0x21b427242218a12 0x44462187f902b2 0x1e843f68bd7111a)) (q (w 0x89614a82b9056e 0x29c16781e50251 0xd4112810701a2 0x89614a82b70572) (w 0x2354112821710e9 0x81c11981fa842f 0x89622a8a2283f7 0x3072113c26f06bd))) (q (q (w 0x1041cc422f8a02 0x330c4e7833513a6 0x173423d4041852e 0x146c23d42338b9e) (w 0x8fe14b87fe846f 0xc2442e81e31055 0x85c42383b105ea 0xd1c307424f869e)) (q (w 0x7cc085821884a3 0x8da12bc885031e 0x21d211bc5e908c6 0x2a4212fc24f197e) (w 0xcd41b08261825a 0x93c43a87a10e5a 0xa0437c424f84be 0x89a12fc36106ce)))))))) (q (q (q (q (q (w 0x97c0ac88850df2 0x93c180885c844f 0x17aa12fc217108e 0x23c402c8233046e) (w 0xbfc3f6405984be 0x211c127885d00b2 0x4ec4064059842e 0x211c02882d911e6)) (q (w 0x1f2c02c88ef042e 0x93e14f85ac846f 0x217429a82fd1055 0x17ac49e85ef0466) (w 0x1be212fc217108e 0x9ae1b3836104ee 0x2cca084c109031d 0xa6316894f0052))) (q (q (w 0x20aa133c19d04cd 0xc6418b87ed0756 0x85c42387a10762 0x63a12fc25f11e2) (w 0x2174415826b021a 0xc6418083170fda 0x211c3d085df0762 0x1d42137c25f042e)) (q (w 0x1194231847b0466 0x2b4c456423384be 0x9540bf89310ce2 0xbf442e88a5101a) (w 0x235406282331056 0x23bc10b88470f42 0x23c412f844700b2 0x11044ea405984de)))) (q (q (q (w 0x331c291847b0467 0x23c42e8825f1a76 0xbfc415885d04de 0x211c02c87ed062a) (w 0xc46a4059842e 0xa1a02cc05910ea 0x1c4c08f42178de2 0xcc41de411f8eb2)) (q (w 0x8dc02c87ca84bf 0x5ec177405991be 0x5ea11bc01b0546 0x290c17682eb054a) (w 0x175c306860f046e 0x7c0ff4237868e 0xcc4000873883ff 0xa742bf87ad05a6))) (q (q (w 0x3c0238017148a 0x20c03d80490032 0xc043be407b810a 0x20e3d4807b00c2) (w 0x17ac3a88463078d 0x1c8416785a7028a 0x5c17e82ff0dee 0x12400c800f008e)) (q (w 0x1ec030877d0106 0x5e14b87bc801f 0x6619b85d70c19 0x114c15781710839) (w 0x162023c3810b6a 0x12fc025404989b2 0x18624980588097 0x159203dc49900b1))))) (q (q (q (w 0x133c02c4083897e 0x5c62668058810b 0x157a137c4d700b1 0x12fc0e54281897e) (w 0xa3626e80588397 0x1620e1c1c300b1 0x156402c42918936 0xa962ad80588547)) (q (w 0x162156c55500b1 0x276c02c41c7838e 0x4625f80108577 0xd0215ec4bf15e9) (w 0x322c02c42c9897e 0x6fe0df805885a7 0x16211dc4bf0475 0x30402c4127824e))) (q (w 0xb5625f83648183 0x16216bc4bf118d 0x32a402c42dd937a 0xb8626d805885bf) (w 0x28fa171c4bf0ee9 0x2e5897e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,69826572361793),(3,1035927431373037715),(4,990878240020267153),(5,1139548709198889004),(6,12752167008),(7,135),(8,1130495875447152743),(9,99517144997912),(10,128657491853445),(11,1148524020402397338),(12,140203706032315),(14,128657491853459),(15,128657491853475),(16,1080952980809744496),(17,140192094945305),(18,9371761230047985442942),(19,38387674926352966432956457),(20,266401423586578578501592453896130420781047871187320838),(21,98967388717108),(23,340316931007193313763440874919893052563589),(27,1523770),(28,1144013822497103998),(29,9335070417629304078470),(30,131952670466149),(32,619041656651832484551779066028),(33,1612353544697692167),(34,69288058043844768866875206703778045958),(35,309519165960700818814612947017),(36,1876070),(37,1630311),(38,61149660439559236705624630856058798105),(39,32154452271064085514196671098464081357266514739206),(40,6641399885817031630873),(42,138554639351848),(44,1884262),(46,1139548160852729880),(47,1612353545167495235),(48,15369789542),(49,71333117390393272435875973),(50,12885819456),(51,17114833083),(53,1556627),(56,743181909983707269),(60,309514329408669446731498463249),(61,15772442726),(64,13208620927740382339173),(65,1053967672365326439),(66,15235080294),(68,279807698323495990643430916169),(69,15369412777),(70,95668115996806),(71,1139548156289327188),(73,9335183030162460082276),(74,138551351525548),(75,66498963701488990584733843),(76,1139548710139166867),(80,102815948365981),(82,8855180338389543174256),(87,98966516015149),(88,990894183341326377),(91,974901),(92,9335119974268372779052),(93,54710239747192787537592348),(96,6845693992),(97,12544200348022356516869),(101,31058091864822055346328412373163492962974998667270),(105,12080873621),(106,16173563928),(107,314474553079800153035560886345),(109,99517144997972),(110,131957436235947),(113,38387305919409498479984711),(114,779215655408902277),(115,12953542822),(119,1139541012483276844),(121,1139539363417530392),(122,124826276785104381853261853),(123,266421884743334269874449421134515372553545868600614918),(124,815243902067245096),(128,120409074008211),(130,1139548705038491794),(132,58337570657900681810321542),(136,12752036003),(141,76473192162259471286116404),(143,129359674907260686263091236),(145,10330460438842279403540),(146,309521886338974375508789403673),(147,6845923368),(148,1035927431373168790),(153,986392784549421203),(154,75565907348601459046580370),(156,11946737823),(157,17114144825),(160,1139543209426526292),(161,102762974766778877578125332),(162,1139548158436941981),(163,91269935308932),(164,9297974253752610160668),(166,89462576925535985947975718),(168,9408920467959029653682),(169,99516339191848),(174,1017933926403367090),(175,1080994217999425708),(176,108203214796074094030086185),(177,140200283381917),(178,8855464037671833509913),(181,16980344958),(183,139102986281123),(184,16040878182),(185,2080833),(188,127246120488022373658992648),(189,122606016749714),(193,8412471955131216601113),(195,815249400700051589),(198,11342217240),(199,58337570657900681810362502),(200,128657491853384),(205,584378730055887329916898869382),(207,1139548160047816861),(209,76473302901284455144849452),(214,579421832369809290518511001762),(216,279807698323486981245152862244),(218,309521885785499995703800602660),(221,1139541012483276900),(222,1139543208956764212),(223,842268249416818790),(225,11342766182),(226,18777495598732707710884511605890203654),(227,11208515686),(228,84631485531268025478881305),(229,783718705347706983),(231,1067479570826682530),(233,309521886338974384306896207940),(234,89464237186550213382578184),(235,9224227823600259997843),(236,1144045712696983723),(237,15532721522146049540164),(238,12544240887016878350356),(241,139104395681965),(243,12953542825),(244,8449590678241492107427),(245,14020088513049668526157),(246,2576168112096365996058672108175422),(247,107598382897332214319980589),(248,137454121902258),(252,544751954856225219438200324230),(253,1053939631060721826),(254,12581746875160054218820),(255,8634058123377506631851),(257,1139536614504374429),(258,17114833116),(263,881489781753468667274120044617),(267,1932111866281762836),(269,102815679955088),(271,99517144072220),(272,54708505573081681268318293),(274,12986944723789992402969),(275,1085473625619013766),(276,8855252395984117997680),(277,12544200348022960726041),(279,71632581468847567792275476),(280,140204712665222),(281,1126021417575915707),(283,140200283308188),(284,1144046262788374705),(285,94019519832167),(287,1148524020402397354),(291,72845344576067833320013958),(294,76473302842704113206362140),(295,137454121795747),(296,140204511576251),(299,584366036113370907830417334406),(301,628940037776913478527738871934),(303,137451907014826),(304,104466155315359),(305,869299193633939616),(306,2535603290470620616562527376277529),(307,6899870508621260488837),(309,869297544030847110),(310,309521886338974382107000455188),(311,1071980969417031782),(314,479138676411301582944081574749974846185478),(317,125906632220845),(318,10330991924071515758600),(319,1148524019731210374),(320,1080995317913337959),(321,13245248690314841595977),(323,1531291499445788692),(326,1384550),(327,140204713058348),(328,15235047526),(329,139102985338924),(337,140203773485158),(338,140203772993638),(340,1482773),(341,38387564200851425169113133),(342,132507191599206),(343,309521886228262389718572482633),(344,9335178493570368995356),(349,61151140996055200249403642642187190320),(350,8449473576404305895488),(354,16980467941),(356,9408920463013173534823),(361,1148555356886392934),(362,1148555356886335591),(363,107602810147444999152377929),(366,1139539912435318886),(367,10939973734),(368,1974374),(369,1126004372997996647),(370,842265500167880807),(373,104466155389082),(405,94569342304300),(415,1148524019664003206),(418,106115422789795),(425,99517144997984),(426,34155881083312061513179161),(427,415982009080971084425404325913),(441,887298196832829572),(443,950348591616016516),(451,596758434192982190348830113965),(452,99514191454232),(454,128657491853509),(455,314471832996706020120185929764),(457,21878079559),(458,21878325319),(468,103065206019002957306298388),(469,106114483200134),(473,15385039471619370197028),(475,923326993851793540),(505,1720497661725753406),(527,1531274456545656852),(539,138554639351908),(560,2089153),(569,139652943790238),(599,1603340847750348836),(604,125908175724700),(609,12953542695),(636,12482682909),(651,140204578439221),(669,12147982482),(673,128657491853408),(678,12482682925),(680,139104999923869),(686,1144052856703139893),(688,1144046262788374702),(701,855776848537370768),(708,287234733838021518402490253380),(713,8633995063634928296032),(740,14020088513050473832525),(746,17114710235),(752,841868446055898504834054791188),(762,138551351279669),(784,129659803073003585993244677),(787,139105066270805),(789,3481897),(793,3547417),(803,15089787958356128956422),(807,139105000104171),(811,10367579129515149434912),(813,693275741587213894793495289881),(814,3449113),(818,3481929),(822,138551351525429),(825,3449129),(828,3547433),(829,138551351410741),(832,61963942288379895728021637),(839,2150158270771006118228631549427716),(842,3547445),(851,1144042962843959422),(860,56220954281838906400981132),(864,1144052855360962613),(868,3449161),(869,3481969),(870,3514697),(872,1076457628526428294),(874,14610298737421724516418),(876,14499618272979467206722),(882,89070240825416),(886,3449173),(888,3514709),(890,17113292853),(891,774708206148550700),(892,869299743993495686),(893,756693807639068712),(898,3514721),(899,1144003375592931454),(902,13134568225872584286281),(903,3449189),(907,15237542090120171896870),(910,1026909785281298532),(914,9224214305103387164806),(916,89070240825428),(917,75564763609927145485369478),(918,1085473624947933318),(920,107598567364772951415431204),(924,864780198695960640),(925,89070240825368),(929,1134996176338190460),(930,89070240825440),(931,1126002723126517919),(932,13134644787066249257001),(933,1139531664889217068),(936,139105000054957),(937,128657491853396),(942,3383679),(956,8154447271713762754692),(959,106115422822557),(962,138551350689845),(967,97867340628112),(968,138550948036661),(969,58337570675921678262050950),(975,1053962173263855674),(978,94563637616693),(990,1148524020402372762),(993,105015240040582),(1010,1053962173263609884),(1020,106115691053190),(1038,17114292394),(1041,869292046472691846),(1055,139102986281093),(1066,106114483224710),(1075,120409476784285),(1078,132504104468614),(1087,986391134744920196),(1089,1148524019462701190),(1090,869290396399935622),(1094,106114214764678),(1097,869292596295499910),(1102,415961757322706005379592093700),(1115,869299193029828742),(1117,797232802361991302),(1121,869292046204256390),(1125,139092583424024),(1127,17114833005),(1151,13134617764367899893796),(1152,71333670855769177309012108),(1153,99517749108905),(1157,3416405),(1159,3481957),(1163,12148121763),(1164,1026915284316102803),(1165,1360019),(1166,8855234388183685071007),(1167,3383655),(1168,9335106465119564177492),(1169,3416445),(1170,71335257271255916770336908),(1172,487303957775041808860014900882886717734918),(1176,126033911278571412229750804),(1177,1148522371134759059),(1178,16980590701),(1179,131404391661743),(1180,14094316844858177667182),(1181,16845807780),(1182,16980345019),(1184,12752167062),(1186,3137905),(1190,17114833132),(1191,2150158270771006118235229424582662),(1193,1080995317913796785),(1194,1482916),(1195,139105000005813),(1197,314473646569911886701293961296),(1201,139105000005805),(1202,797230050293841964),(1204,139105000104109),(1205,102266125385793),(1206,12148088995),(1207,3416421),(1208,3023205),(1209,140203706007711),(1210,139103590260862),(1213,1630377),(1215,2924885),(1217,140204511707329),(1218,11342733462),(1219,9335119974269178978328),(1220,1053962173263740972),(1221,140204713033918),(1222,126941823295057424194216021),(1224,15302295669),(1225,138550546104385),(1226,16912392245),(1227,1053967671761666148),(1228,38387896287284599861002288),(1229,12953542806),(1230,12987070831176964505632),(1234,128657491853336),(1241,111225344823623436009480237),(1243,7971868421698958719153862389284900),(1244,13577375657532561612880),(1250,3136320309993406652420),(1251,13134604257418516668452),(1252,279804977834492407918379835421),(1254,1004400035360940166),(1255,12550840484),(1257,121506639339669),(1258,137451907014810),(1263,3514649),(1265,8707786537483153735837),(1267,84627500849882925092773908),(1268,13134604257418381959203),(1271,12544240884268099248148),(1273,102762421346442267177754644),(1274,102762421346442267177951261),(1277,13134568224771998818340),(1280,57733070796056225020788876),(1281,250079907973828805620891025416),(1284,13134536697925339783204),(1285,14093884494345342271579),(1286,12987016787981905764384),(1289,8855441564211904577695),(1290,127006345150633),(1292,1053962173263708200),(1293,13208440776058035019846),(1295,16980598910),(1301,12544348973407935283220),(1302,255045572327589054522597621764),(1307,102816485245076),(1308,76776124651994073097543806),(1309,106115624181929),(1313,131403183644834),(1315,13577312604388260913200),(1316,1080989263283986477),(1319,7084364968756828586048),(1320,815244452360765536),(1323,1148524020402356384),(1329,102265051390005),(1332,1085498366912733360),(1333,1026913077574279192),(1335,129205368479917),(1337,1148549861274534057),(1338,995408229403304106),(1339,140202565394622),(1340,17114079391),(1341,12752142495),(1342,1067482317055287474),(1343,1126004372998037667),(1346,12101519022649973981192),(1350,13208400242012121243686),(1355,99136086609449551411879961),(1356,102768066640152603845730333),(1357,13577312601638340780073),(1358,1026915278745280556),(1359,139105066909720),(1361,279803768465896882977187799065),(1369,12147990675),(1371,139105000005797),(1377,1053962173263806516),(1379,1531274456545533971),(1380,13577312605488040771629),(1383,584378428267149782079415623825),(1384,2576128492272046993798200480104454),(1385,89463204128345290686365721),(1387,107606942218116410311876681),(1389,139104395952301),(1395,125906229543085),(1396,107606942727027017099419721),(1398,14093884491596093177915),(1400,10940022933),(1401,12147179541),(1406,279807093454676733519435530269),(1413,1080995318115123374),(1417,9335119980317432512564),(1420,2271892346101135253292025345753104),(1423,732882568219427143149739647001),(1424,1261038683667202055),(1427,2576145827663652890332513010057222),(1429,14093884494344469569567),(1430,13577375657532494487600),(1432,12544308441011691626516),(1433,13134604260167564173348),(1435,14093884496544566927454),(1436,1134975281522778137),(1438,102762421346442267177754649),(1445,15385147566806989971476),(1448,279807697917586540832881877017),(1450,14093884494345543311407),(1456,14094172729670101770343),(1457,1080963427982352496),(1466,1482900),(1470,815240603533221912),(1474,864785694038827049),(1476,1139548708125704244),(1479,1080992568060772464),(1483,1139548708125802560),(1487,139652943790241),(1488,140200686035110),(1491,1139543211641208872),(1493,564532698138107373520033136656),(1495,193520556802127),(1496,125906229297285),(1497,114852565098911132782657613),(1499,12101424440460527869977),(1500,815240602995916828),(1501,140200686010518),(1503,115457101795695841719967806),(1508,13134604257418785103940),(1511,815240603533221972),(1514,8707732492637753811089),(1516,37783433354953238614933524),(1518,13577312605487772540976),(1522,106390084321065884673318929),(1524,6678451024144154902600),(1525,6678496062888065990684),(1526,125906229297196),(1529,99512245125148),(1530,119988322805682997972582406),(1533,132504104575136),(1538,2892057),(1539,986392784549593245),(1540,131956697530471),(1542,12752167078),(1543,90720179495058),(1544,12148121769),(1550,32644723786275776908001300),(1551,26307264583),(1553,864790644794064940),(1554,6899875013320668119180),(1559,693275741144415474181533311001),(1560,89464679944441726964629529),(1561,2892105),(1565,84628386293591865611698196),(1566,1148557008368713906),(1567,3726625146244608368665),(1569,15369412771),(1572,732894658104826097096957657113),(1577,16980476139),(1578,292187098531859823111512309828),(1581,14093884496544902397999),(1583,12987016787982039982112),(1587,27808430157957108569636872),(1588,111225861386506744732852297),(1590,12544348973407935168532),(1594,3726625148993387438105),(1596,129205166956698),(1598,1657386792527208457),(1600,596743320480203008157689331852),(1603,126458737082518),(1607,108203546859990918712016934),(1608,12987016787982040137801),(1609,34155881083312061513310249),(1612,17114710203),(1613,1765467132109578274),(1614,140204712960173),(1615,1144016570403504253),(1617,21103786607843360405955800021114101766),(1619,105564391022645),(1622,12544308438262509412371),(1625,14899789971),(1626,15772393628),(1629,115457101795695840645857311),(1631,12953542832),(1633,12550840468),(1635,16980590797),(1639,99517144998021),(1643,129207448993948),(1644,85770296262701),(1645,9371761233896812986494),(1650,17114833101),(1654,127005539770518),(1655,12986944723789992427549),(1659,279804977834523939713377796104),(1660,864776898751234107),(1664,8412530538214551486492),(1665,30528955996469640005132313),(1668,12483272757),(1669,13134590743870720876589),(1670,38387564200851426981093421),(1672,111530048142223624534130696),(1673,139104060285085),(1674,15237870862240093970535),(1692,9371513498528542793769),(1693,16980476091),(1696,58032165966646245971009561),(1701,1130535463905878190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2461467 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162176ca1500b1 0x12fc0e7405999da 0x1e25f8006839f 0x2c2a178c4bf190d) (w 0x12fc0a842f3897e 0x4a625f812882a3 0x76206ec4bf01b9 0x12fc4a941d9897e)) (q (w 0x165c2cd81d285eb 0x16c41c08509008e 0x9542b8404788a6 0xbe605e8c3a83a7) (w 0xba4173802f0119 0x1a0410e890103e6 0x1b407d810d1046 0xbe00783d907c2))) (q (q (w 0x1be2046c00f0119 0x3c392410d801e 0xba6007872a85cf 0x1cb2187c00f1399) (w 0x3c368431d801e 0xc8e00787c2863f 0xeda192c00f0ff1 0x3c3c94327801e)) (q (w 0xcb600787788653 0xdca197c00f06ed 0x3c4114335801e 0xd0e007887e8683) (w 0x21b21a8c00f10a9 0x3c4414359801e 0xd96007888486b7 0x223213fc00f04fd)))) (q (q (q (w 0x3c4494369801e 0xdbe00788b686db 0xcfa1b9c00f1175 0x3c461433f801e) (w 0x91e007824686eb 0xea118c00f0461 0x3c0c7403b801e 0x66e007819a831f)) (q (w 0x95a0fcc00f03f1 0x3c1134257801e 0xdde00783aa844f 0x422135c00f04d5) (w 0x11045c7400f801e 0x13d412f410987c2 0xdfe1b2811886f3 0x6c0fa80a10269))) (q (q (w 0x4b404f808c8037 0x32fc09ac361046a 0x30cc54b41f58662 0xa34404438b941a) (w 0xa645dc439780b6 0xe821ccc2bf056e 0x1bbc3328397072a 0x166c36c80f70d7e)) (q (w 0x22e438684ab1792 0x7ac1c087991116 0x16bc28485e3089e 0x209c29e81d283d7) (w 0xa440b3819504de 0x2dd438787371772 0xe643f4815303a7 0xe5c0138bf2872f))))) (q (q (q (q (w 0x54c02d8a850722 0x54e38986cd0fd2 0x60c180877f006d 0x4943f481531086) (w 0x4962df85090702 0xabc376844f01ed 0x12ac0f5859b0eaa 0x222c45c85bf024a)) (q (w 0x3de1c085090f32 0x17ac3a285350131 0x4960b7883f0bde 0x344c41383150fd1) (w 0x17342a181250a5e 0x150a0a9c5eb0b9e 0x258c68982030b9a 0xbfc41387e90a62))) (q (q (w 0x8cc2a1416f85fa 0x174469d8cc70a3e 0x21c40a9816f006e 0x49417e882682a7) (w 0x24f401b85eb0b9a 0xf8c11e81fe82df 0x87410a85cf0b9a 0x209c1388a3b0bd2)) (q (w 0x14040ba81891a76 0x1bbc48782d70962 0x12240b78447083e 0x16e41c08183051a) (w 0x22a406288dd10e2 0x238c46881530f8e 0x5be00187c682a7 0x5320a9c8d102a6)))) (q (q (q (w 0x434177414d84aa 0x7fe148824e83d7 0x29a449281d90559 0x173c23383e314ea) (w 0x9e44a685e91a76 0xb7a0ecccb50a56 0x16b45dc842b0252 0xe641a98b75052a)) (q (w 0x17342f484f3020e 0x118c2a181531086 0xdfa101c8e308ca 0x3409c8339020a) (w 0x150c5dc83e502ce 0x169c2e785cd0572 0xe6410185eb0bde 0x210c47181071566))) (q (q (w 0x246429d420382a6 0x246c5284233856e 0x494101823303ca 0x169c15b84bb0b9a) (w 0x54c42185ef0bd6 0x2dd4421412591c6 0x4f41b0424f82a6 0x253421d8b9f08e6)) (q (w 0x4f602484bb05e2 0x165431389390865 0x27ec10785690722 0xe941d088ff0962) (w 0x1bbc3ae8665121e 0x76420f88e10dd2 0x237448c85b50702 0x34405380ad027a)))))) (q (q (q (q (q (w 0x111c0ba8035056a 0x1fa446880bf024a 0x2024127805b0406 0x22a447181531086) (w 0x54c42189550f8e 0x5d449d85e8827b 0x1c3425881d98a02 0xe0420f86ef121e)) (q (w 0xa3446e84890b6a 0x238c454813d09c2 0x49422381531086 0x1fa43e388d1017e) (w 0x60439841258406 0x21c40b788d0827b 0x8a092c12502a7 0xa6c3a24023839a))) (q (q (w 0x8c472416f8532 0x10b453942038002 0x138c14a833d059a 0x2024468800310e2) (w 0x138c07b88e0841f 0x21c409285b11152 0x239425088d10006 0x237207bc809041e)) (q (w 0x3de40480f70116 0x1bb43878ad71151 0x11742d885e30eaa 0x2382107c8d1024a) (w 0xe440e9424f85c2 0x27ec38986cd0742 0x3dc454838100b6 0x1424107839902ea)))) (q (q (q (w 0x74e4688125049e 0x1ef41af837306c1 0xdc1698297066e 0x16f42df85c111ca) (w 0xc438812503a6 0x81c52141d391a2 0x8fc1af860d02d2 0x170401b89cf066e)) (q (w 0xcf400641698b7a 0x2344001887111ca 0x1d5428a85e2801b 0x83e09287490e1e) (w 0x9c01b822711c1 0x11743f48125060a 0x342df85b1041e 0x21c407b81d3024a))) (q (q (w 0x1a006c8d10006 0xae448b8745039a 0x3441381a502de 0x1e4aa80f703a6) (w 0x4a401a80a70e89 0x3dc0e68b7512aa 0x12400388dd1886 0x1e3e3800711ba)) (q (w 0xd0410480fb03f1 0x1842d6400d8652 0x49418b882680c3 0x4a6003884281ef) (w 0x80c3e340f781ee 0xa741a3815082df 0x24174811682a3 0x4a418081248013))))) (q (q (q (q (w 0x42c1338744822f 0x2841b2818f01fa 0xcc41ae41d381ee 0x9c408b885903a6) (w 0x5be07b816f10e2 0x4940b783190fd1 0xc64421416f8252 0x210c18c812483a7)) (q (w 0x137c0c14203800e 0x4a446887c702de 0x4540cd85928253 0xccc1af416f81ee) (w 0x9ac0ab83650682 0x66e11d80e68307 0x80c07b81830fd1 0x4a4470800510e2))) (q (q (w 0x1608b885911a2 0xd72094c2070651 0x5ba0c1c12904ae 0x95c08e8071005e) (w 0x3dc01a812900da 0x1c4106881c80e3 0xcdc53f89330e8a 0x1447285d701ee)) (q (w 0x3092038c11710b2 0x4760ab83650682 0x295a094c3290425 0x1c4094811d0416) (w 0x29fc499874500da 0x1447285d7066e 0x4a608b885901ee 0x1c40948bd505cd)))) (q (q (q (w 0x1447285d701ee 0x1fa2002c11710b2 0x1c092800503a6 0x176412f400582a6) (w 0x48c65d400783ee 0x23404f811880e3 0xfbc26240f7820a 0xc3e0410587d6)) (q (w 0xd44410411790d6 0x167409f82b302fe 0x1a54319810513ce 0xe8c36286cf123e) (w 0x45c3e080c500b6 0xfac1f480b71146 0xe0462a41178b72 0xfbc1f583e90912))) (q (q (w 0x48c27088bc8247 0x200c05b88a3024b 0x1208bc8b5022e 0x4ec46288cd00a2) (w 0x1f0416c880309c6 0xa3408bc117054e 0x228c63a88b48253 0x45c02488bd0f82)) (q (w 0x982094c1291006 0x14340f7413b825e 0x5be16c8c2e82a7 0x2eaa08fc509023d) (w 0xe9c1d680750092 0x1ce1d7807300ee 0x17bc36384470765 0xe040d8839d0a02))))))) (q (q (q (q (q (q (w 0x1d61f783eb07d2 0x22d203bc13f06cd 0xb84462800500ea 0x1ce03988a302ea) (w 0x1cc09489551079 0x1d65db87c080e7 0x1b341f583e91146 0x16542c681050e3e)) (q (w 0x287c2f4410580e6 0x16242dd850103a7 0x12241c085b50246 0xfa426f88bd116a) (w 0x48e03988a307d6 0x2cdc2b788cf1199 0x1cc1f683ef07d2 0x1b14364875d0e6e))) (q (q (w 0x23143e088a3152e 0x200c08283eb0246 0x340c286821e820b 0x228c45e88b50112) (w 0xfa427184e1118a 0x45c41e810507de 0x1ce00287c100e6 0x41645a81250519)) (q (w 0x1bfc48582a91455 0x232445a8453175e 0x1644094883d00e6 0x1b2403a4117800a) (w 0x142298baf0e02 0xfac1f481051006 0x228c45a80731192 0xc40c4073822e)))) (q (q (q (w 0x245c39d40758f66 0x1d406780cd0006 0x45e2d8826c820b 0x33406789170e71) (w 0xe92091c075020a 0x16c1ff80450d8e 0x20a43bb8a9d103e 0x4429d412580e6)) (q (w 0x7c0d6412996ea 0x7be17f87e6835b 0x1d4c42b852f1a26 0x80e2e785cd0ba2) (w 0x2622103c0871239 0xcd417e84bd0a62 0x7400f80150f3e 0x173c2e685d10b46))) (q (q (w 0x12f41ee85ee802b 0x17342d18b131586 0xe3200fc9550b9e 0x168c25e85ef07ba) (w 0x52105c5cf0b9a 0x5600f820b0a5e 0x59c0e5401f8976 0x83e0398a2c8417)) (q (w 0x191a10fc0730da9 0x1cc36c423b80e6 0x93e03989b6847f 0x24a2130c073129d) (w 0x1cc065426780e6 0x9b6039868e8197 0x2c62022c0730089 0x1cc0e242a980e6))))) (q (q (q (q (w 0xa60398028838b 0x1f52039c5d10a99 0x7c0398d1305fe 0xdc2e685cf035a) (w 0x210a039c0150ba2 0x9543da854516a2 0x20ec26f80491092 0x20543fb8d130fae)) (q (w 0x173c2e681ad00e6 0x1ce50f801f002a 0x1f5c3da80511545 0x212468980051076) (w 0x7c50f8b890fee 0x6dc4e241ad89be 0x77c21080c30242 0x48602d89e701da))) (q (q (w 0x32cc059813708e5 0x1b9400880b381be 0x277c378862b0242 0xb6415986930d22) (w 0x173c2d285a7018a 0xdc14584470b96 0x4602585b90ba2 0x1cec07980d30165)) (q (w 0x169c024804b0022 0x172c2e785cd0b4a 0x540d4819702ea 0x6b4039801f0bde) (w 0x344c17f87d28023 0x17340d680111432 0x174401b801f0b9e 0x4410188408023)))) (q (q (q (w 0x10cc50984728023 0x1cca039c327014e 0x44c5ee83611a2a 0x9540688545000a) (w 0x745c789890dca 0x137c2f7804b00e6 0x16942d382b90092 0x172c2e785cd0b7a)) (q (w 0x69c0d5801f143e 0xaf400a80110332 0x287c00080150022 0x12c039401f8092) (w 0x286415c804909be 0x6640d3801f0ff6 0x16942d380110356 0x542e585cf0b9a))) (q (q (w 0x462708a1f0002 0x2200ac2950b59 0x1ca2004c5db01fe 0x2f3c0048097030e) (w 0x266a004c0a1052e 0x21bc00fc0e703ea 0x209404787e680e7 0xc241858517012f)) (q (w 0x21bc00088db0f0a 0x34e11e808c8167 0x2502090c42d1775 0xd64096c323025a) (w 0x51a0d6c841063a 0x2dd41b280350416 0xd9c0a3c33912aa 0x210417081ad06be)))))) (q (q (q (q (q (w 0xddc3d241ad89c6 0xd3c039885703de 0x2a415c4073835a 0x5ee307817b03bf) (w 0x5ec0c389330e51 0xd1c2eb829705de 0x175c22182970036 0x18242eb829705de)) (q (w 0x6540ef87288037 0x40a0bdc297034a 0x264e980a90012 0x4dc004817b146d) (w 0x446d40098886 0x11cc098826a8153 0x5c19882ef0bb6 0x21ba004c009052e))) (q (q (w 0x6c64c40178152 0x175c1288009002e 0x4ec1a040098152 0x5e198826b06be) (w 0x1f9a004c00910de 0x2442b8ab3060e 0x2a60d289548037 0x6e48b801b0e52)) (q (w 0x182c61e808302e1 0x82c042410391b6 0x56c03f82cf0b5a 0x21bc1b3835f025e) (w 0x84405381030002 0xa6c15b89030572 0x14c448b80a90e52 0x17ac21e843b011e)))) (q (q (q (w 0x14d429187530b9e 0x34a00dc01b11b2 0x2b3c192408f825e 0x2a61dd835f0672) (w 0x87410a809b011d 0x253417d88d8811f 0x34e00488570036 0xcf453c834106bd)) (q (w 0x34e069886f06b6 0x10fc2e680a90ea5 0xc1c46c85ef0bd2 0x6943948ab30fce) (w 0x215c1af8367011e 0x21bc48b801b0012 0x2606988db0002 0x241a0812d06a1))) (q (q (w 0x34c46d800110de 0x6e04783668013 0x56a069ccd70a71 0x25b40fd4103813e) (w 0x4ac2ec82eb139e 0xd7c1b083750e8e 0x1042f5412d852e 0x2446c85d11a76)) (q (w 0x4de08382368083 0x2409b81630fcd 0x215a09bc00111b6 0x24412813705ee) (w 0xd41a281ae826f 0x21bc4e782970572 0x33620b1c009026e 0x58c004882501b6))))) (q (q (q (q (w 0x58c182885682c7 0x1f9a0b1c009104a 0x2441280db0606 0x26e44a28aec81b7) (w 0x215c020812c82e3 0x4dc437816301b6 0xa1411a8c0c8083 0x240208361013e)) (q (w 0x27e09b886f06be 0xd9a06dc0411811 0x56413782dd0472 0xb7c192842f0856) (w 0x5b406880db0462 0x246401a81af02ce 0x27c14a82b70572 0x21bc0b188d90082))) (q (q (w 0x12020c009026e 0x277c40387c50392 0x229c02d81d50cee 0x201c46987c505b6) (w 0x104039886f09c6 0xc72004c009104a 0x1061ac8cbf0276 0x27e5ba8c43179d)) (q (w 0x12e40d5841101a1 0x2404f895516ea 0x20c65a85ec8013 0x29c02c85ad039e) (w 0x14ec5ba8627015a 0x22c4aa896d11b6 0x29c66d4083852a 0x327c4e78b751336)))) (q (q (q (w 0xe443d808311f2 0xe400188da8073 0x118c51c40398fa2 0x47c10b82648107) (w 0x3142d981850a12 0xa1a04fc2d908a6 0x16cc13285990752 0x1a9a06dc453018a)) (q (w 0x1b40fb87070266 0x2844f1821d042a 0x23b40cd8048823f 0x23dc04188f90a12) (w 0x34194827903ee 0xbc383412d84e2 0x3fc35380a101fa 0x4ce1988182805f))) (q (q (w 0x2d2c4598735148d 0x9242238005025a 0x43408f827911ee 0x82408a80b517aa) (w 0x2f54086811f05d6 0x236c04188f90266 0x1a9a017c02f031e 0xbe01783e110ce)) (q (w 0x204c47c809f11b5 0x14d447b884d11da 0x91c0d281a9033a 0x7cc08e87070d4e) (w 0x42c3e880fd01fe 0x14095825706ca 0x34050825b031e 0x28c0464083805e)))))))) (q (q (q (q (q (q (q (w 0xb410e81f307b6 0x3ec38380350d02 0x284037811901fa 0x1b41a181ea805b) (w 0x176c07f81f900d2 0x20c007802d0d4e 0x1e003802f001a 0x2acc0128bb10e0d)) (q (w 0x1c3f9400d9886 0xc0418c86c110c6 0x70c07340078bbe 0x84c11e835e801f) (w 0x75a016c2791902 0x914179402f8156 0x1b62448a0880d3 0x1be4d989711a15))) (q (q (w 0x7202cc29500b1 0xda00ec52f0a3e 0x20e180835d0662 0x28600080231061) (w 0x169c2e989370501 0x28e19e860f0c22 0x24f469d83e101a5 0x3394069894c8157)) (q (w 0x1d441240d3840a 0x1f5405d8b7481f7 0x147c0d140fd902a 0x45614a823281ff) (w 0x3fa08cc01112ad 0x442f485eb08c6 0xb64551882481ff 0x20b440f8119102a)))) (q (q (q (w 0x1f5400287b309be 0x3fe27087f501fe 0x79c3ea82ff102d 0x31d4412411d86d2) (w 0x1fd407f88290f66 0x2faa08ec81f023a 0x47e083896d199e 0x1544412812501dd)) (q (w 0xafc2d381750bd2 0x47c3fa80ff0572 0x1ecc002811d102a 0x111c00585ea81df) (w 0x1b438986f113de 0x5d4092882d05c2 0x209437b8299056e 0x207c07780b5019e))) (q (q (w 0x1ecc559811f0fea 0x205407f8829000a 0x3fc08a400b823a 0x734005811d102a) (w 0x115405f8cf681df 0x1b40ec870c823f 0x49659e86ef121e 0x1fd41468825103e)) (q (w 0x205400587d501de 0x1ecc07f8829023a 0x1cda005c0fb000a 0x2843fa82db02f2) (w 0x175c04a40ef8f66 0x97416d834f009a 0x1340778992809b 0x1fd412e881f00b6))))) (q (q (q (q (w 0x1ecc00080a11062 0x205a026c00b000a 0x7840d980e70602 0x2c417873f0cf2) (w 0xb6402d804d1032 0x130c0f040958f66 0xdc16c805b0cf2 0x1ecc005882f0602)) (q (w 0x9d400c88308143 0x114c01b80a10e12 0x206440d87770602 0x291c28787b3009a) (w 0x20bc04a85770a7a 0x209400283ff0016 0x195403b89e68033 0x141406540778f66))) (q (q (w 0x1dc48589311696 0x92440d877706fa 0x644128453018a 0x205416c804d1032) (w 0x1ecc005882f000a 0x2094062845318ce 0xffc005882f102a 0x663d9805b000a)) (q (w 0x31b441480b517d9 0x1b1c4858825008e 0xffc005882f074a 0x643d9805b000a) (w 0x2d45f68a9c80ef 0x25603b8019104a 0x131c2a284611061 0x83c2c8826d036e)))) (q (q (q (w 0x32b459884210a0a 0x1bfc48f890b1696 0x1ecc40d87770dfa 0x114c2d8804d1032) (w 0x136002800b105e 0x13411280bb0fa9 0x141ff8bed1886 0xdf41c180950f66)) (q (w 0x1dc4128a9d0092 0x13843fa40198032 0x11c41240198032 0x20bc00280191052) (w 0xcac00cc81f0016 0x1de0a38110809b 0xa9c07e82b706b2 0x1d4170804d052a))) (q (q (w 0xc1c4128019105a 0x2c4178041102e 0x64416882500ea 0x20a454e8c3e8017) (w 0x209400c882d09be 0x2e00588150f66 0x20b400584e30fe9 0x266c01b400b8032)) (q (w 0x6cc54681c28033 0xbb404082ca809b 0x20609a835e80eb 0x17aa030c01100c1) (w 0x5d42f040958022 0x17a466385388143 0x21ba03dc5a300f6 0xb643e240bb86d2)))))) (q (q (q (q (q (w 0x2ec40380091082 0x3be56987c48197 0x143412a8a470009 0x2c03988d711a6) (w 0x1cfc33c80ee81f7 0x24420817f01f6 0x2c03988d704aa 0x67c162892081df)) (q (w 0x21bc0778011012a 0x229c05d88070196 0x32e2358a0a8177 0x2a642f4838103f9) (w 0x16dc4598a1f11b6 0x1fcc00288ed0912 0x8c401c884d06d2 0xc043eb40ef89c2))) (q (q (w 0x5d4498876081f7 0x17bc04785ff088e 0x28ec28083670642 0x144062808904e2) (w 0x34343d787e70016 0x15143eb80b707fe 0x1f842e38005051a 0x1f9207ec0fb0fe2)) (q (w 0x331c06985230592 0x1fcc50f894d0bd6 0x3ec3f8828d01fa 0x57a069c7eb0ace) (w 0x3ee1f084671822 0xadc0ba81b10fc1 0x17ac3f985a70a8a 0x1fac2b380fb040a)))) (q (q (q (w 0x3ee0028501051a 0x5d43f0850d0361 0x240c15b80050016 0x17a43f985a70a8a) (w 0xa3400480fb129a 0x11c3f040fb8fd6 0x3ec3f887eb0fce 0x2a069c00501a6)) (q (w 0xda406940fb9822 0x3fe13f833e81fb 0x16fc22981810369 0x17ac1648ac2823b) (w 0x1f5a095c75119ca 0x1c4c3788b3d037a 0x9e4005412d80da 0x210400187b48267))) (q (q (w 0x20d209bc835026b 0x25ca09dc135067a 0x20d41af831d0afa 0x48209ac13b026a) (w 0x28e4c180a30b4e 0x4860248137026a 0x2124090853d17b9 0x73416a413b826a)) (q (w 0xbd41b141638b96 0x11a419e860f0ba6 0x114c4ce847d027e 0x210409081631096) (w 0x1cf4382813707fe 0x12409a88490276 0x21241ff8d108243 0x484422805b026a))))) (q (q (q (q (w 0x58e2848a468277 0x17ac485896f15d1 0x21041c083a50d8e 0x58c42585cb126a) (w 0x16c09a884907fe 0x48609d8121108a 0x11c38688cf1095 0x1cd44b788410277)) (q (w 0x211414681351092 0x14f4051417989c2 0x212c2e589350ae6 0xa34422817902c6) (w 0xffc09087f709c2 0x28e09b81351092 0x9543eb80ff0fed 0x4ac378800b167a))) (q (q (w 0x4ec42587130b96 0x4dc09a8849008e 0x2b0a07fc0a31082 0x1f5c2e58751028a) (w 0x2104023811f1096 0x954005805b0baa 0x28c07f828d0fee 0x17aa090c1351092)) (q (w 0x1f5c2e581450236 0x2c023811f1096 0x95409082a31082 0x3fc14687f700b6) (w 0x3fe05181351092 0x1241838151006d 0x9540058c9d1096 0x211405184e10fee)))) (q (q (q (w 0x47e09a884901fe 0x2c08f83770fad 0x211427087f704aa 0x4d442480a301fe) (w 0x1ed4002883b026e 0x166c0ed87548147 0x16fc28482af0bc6 0x16c42f140ff8702)) (q (w 0x3014075411f88a6 0x2fe0a580bf044a 0x2a8c681802b0fed 0x2134028883b07fe) (w 0x2f72075c8410146 0x1cdc2e485e304ea 0x19dc33989230e0a 0x16fc02d81e10ce2))) (q (q (w 0x20d2090c5b108a6 0x28c4268001003e 0x4d62828ad08257 0x2a095c12b006d) (w 0x20d4649813786ee 0x3ac3eb88410002 0x4ee41d80a3109a 0x4404a8cc70235)) (q (w 0x212c09d8845058a 0x4d208dc0eb0fae 0x2d542e485e317ca 0x1b243ae89230e02) (w 0x114c2e386c50d8e 0x6dc090413b8b62 0x178c28281c504da 0x16c44858923195a))))))) (q (q (q (q (q (q (w 0x15144ad846b08da 0x48622983ff0b76 0x2f946348a9b0269 0xe0c09086ff0e6a) (w 0x256c09d83a506fa 0x211402485bb0a8a 0x16c08d8453008e 0x20ec1ff88370ef6)) (q (w 0x4ac2e3884100a2 0xaa08dc0a3109a 0x20ec08d87f7008e 0x344c5c4402b9082) (w 0xc840b885010bd2 0xac425828d06de 0x1f5c095811b0fee 0xffc000883501d6))) (q (q (w 0x1ed4051884d1076 0x3ae1a8800a8057 0x2122015c02b0009 0xd7a08dc02b09be) (w 0x140400582790036 0x11438681750302 0x16fc4c6404592de 0x14ac386884b0e1e)) (q (w 0x264413c85810a02 0x11436383a507f2 0x28c4268001106a 0x1fdc3da805b0ef6) (w 0x2124420838109c6 0x20ec08d88450056 0x604096884a8243 0x20ec051884d023a)))) (q (q (q (w 0x138c3fb811b108a 0x4ae3da802b1092 0x744377890f00d9 0xddc3eb865b167a) (w 0x2c090853d098e 0x11438c86550256 0x441a877b1082 0x20ec051884d0b76)) (q (w 0x1fdc08d88450912 0x1ed4015884909c6 0xac42482e11086 0x12440db8c8e8057) (w 0x46e22b8bb2808b 0x632090c0470f7d 0x1f32095c7bf008e 0x258a095c12b09c6))) (q (q (w 0xc3e4412d8022 0x4ee0cb800a826b 0x54647b800100c9 0x5820b1c07311ad) (w 0x99c2478ad101c6 0xffc20183fd08da 0x8fc60f40e38a8a 0x17f42ca85c3098a)) (q (w 0x247c3ae80cb01c6 0x38e2a283ff07fa 0x2a0b0c5270015 0x245c005417195b6) (w 0x81432780f282f3 0x60e0d3800a82f7 0x137c3e4806d0f7d 0x29ac4aa87b4830f))))) (q (q (q (q (w 0x954564418d82ea 0x2a7c13880a8831f 0x140428689350016 0x1efc1ff87c50112) (w 0x79c14687c90a8a 0x1400087b909c2 0x17a20cac4e30f9a 0x1f442e5819785e6)) (q (w 0x21c216857a8337 0x262c539819b00fe 0x138c0ca87d1051a 0x5144c385e8810f) (w 0x1bc4e4800b0f5e 0x4c4b5406f800a 0x1f1403787b51822 0x1ee43df85cb08de))) (q (q (w 0x1f243e8828d0462 0x138c03387cd09c2 0x1ed2033c1950fa2 0x1f14233806f0026) (w 0xa042f383bb078a 0xd24033860b05e6 0x1efc11887b9010e 0x172c270828d0f92)) (q (w 0x138c3e681950fa2 0xd8201ec03d0027 0x384161835f0206 0x2bf421985ad0f72) (w 0x1ebc21e843b04aa 0x26940058501096e 0x331c2f487c501e6 0x1404a82c5025a)))) (q (q (q (w 0x1efc00880130f62 0x1be12181ca80cf 0x12c01e80670f91 0x27d43da403d8f9a) (w 0x1bc402e87af022a 0x25a43e281870e26 0x137c0c687c9000a 0x12e01e87bf0026)) (q (w 0x2a7c2948d130251 0x17417f87b480bb 0x1edc2948d130f5e 0xf402585d1153e) (w 0x233c57e403d8026 0x1f4400287c504ba 0x1efc00987b10002 0xae464981048097))) (q (q (w 0x1efc02587af0f8a 0x1ed414a80490f92 0x4c3d880051196 0x1f32025c7b9007a) (w 0x12e01e804b05c2 0xd443d7813f19dd 0x1c4c005870506ee 0x141ff89fb1926)) (q (w 0x1ec449a87c500bb 0x4c024818d0f92 0x12c17087cd0f7e 0x9dc1b64067807a) (w 0x2c28080a904d2 0x2a7c3e28c9300ba 0x1efc03385a70ba2 0x1243e687c9031a)))))) (q (q (q (q (q (w 0x1ec401e804b05c2 0x2b6a009c0050026 0xf629a8279070e 0x14d4106832d08cd) (w 0x2ac69d893d034a 0x331c233404b939e 0x7a4005405d8bd6 0x21e004884080cf)) (q (w 0x2a62908533171d 0x1e2ef80070ab9 0x2a055c5c3177d 0x173c5c740e183e6) (w 0x3ce68985e90b9a 0x40e09683150015 0x34ec3a8810913a9 0xa4c00580370ba2))) (q (q (w 0xc43b831505fe 0xc6408188f4820b 0x426096800a8207 0x2acc4b68ccf0041) (w 0x4a62e785508043 0x23d2096c3690fdd 0x58c09681050632 0x1409288ae820b)) (q (w 0x58c01087ef051a 0x28ea092c1051092 0x292400589650036 0x1b438681750a02) (w 0x22bc59e86ef121e 0x843f7828d069e 0x1284082884902c6 0x6e002812511ea)))) (q (q (q (w 0x1f3400d84e111d1 0x21dc01187cc8037 0xa0200dc01b02a2 0xc1c44021848a) (w 0x41647a88d710ee 0xcf45d080811775 0x1fba082c105052a 0x474183800b16c6)) (q (w 0x476457801b101e 0x330c08880a70149 0x296198899b139e 0x23a4052811d006d) (w 0x2b9c182800a823b 0x4740528037052a 0x1408288f702a2 0x2a052c8d711ea))) (q (q (w 0x694005410584e6 0x496295800a823b 0x2a096c5350015 0x86400541458a66) (w 0x636492800a830f 0x14e20cac201035d 0x148c005419b8402 0x67e0fb800a833b)) (q (w 0x2a0d1ca6f0015 0x20fc00541a58682 0x6a61008b84834f 0x2a0d7c2630015) (w 0x2fec00541b395ce 0x6de481800a836b 0x4020deca3b0015 0x39400541018402))))) (q (q (q (q (w 0x716100867a81cb 0x2a0e4c9690015 0x18c00541cf84f6 0x746100891880c7) (w 0x2a0eac7510015 0x80408a41bf837e 0x75e1008206822b 0x2a047c08f0015)) (q (w 0x5c005402d805a 0x7660f1800a802f 0x2ea0edc9750015 0x80403d40bb8402) (w 0x57e100815e80f7 0x2a01ec03d0015 0x10f425c400b8152 0x41c04a801100ba))) (q (q (w 0x22bc117818c80bb 0x90404d81cb05ba 0xb3c16683230f1e 0x45405380ad01d6) (w 0x5d405a853b15e2 0x12c14a895516ea 0x41c22a805d11d2 0x1762f881510036)) (q (w 0x16b404e85e501ed 0xb3c0ac842b06ce 0x5b419283390676 0x2554114811102ce) (w 0x2acc079829516ea 0x17c40a8805d0fde 0x182a04ec8f500bb 0x10ec53b804900d2)))) (q (q (q (w 0x33942f4846702be 0x8c443b4069840a 0x27447b87cd0006 0xc1c01b409d91ea) (w 0x4b40ce80988153 0x69c2f785eb01a2 0x3de2e681d48133 0x5463e78b390291)) (q (w 0x29209ac13510e5 0x30144f341a78a12 0x4d446941cb941a 0x7560018cf8826b) (w 0x175c1a3802f01a1 0x7544aa8037023a 0x1ee443788791846 0xd54434402f96ea))) (q (q (w 0x2400187ae83bf 0x245ba81230626 0x78e00987ce83c3 0x7860f080090006) (w 0x2dd409181df0fb5 0x1943dc810910e6 0x77e00481e1000a 0x7a603282210011)) (q (w 0x16fc0f481cf10e5 0x2dd409181d5006e 0x77c43c87b90012 0x21ea091c1e1000a) (w 0x7840ef8123005e 0xd7a091c017005f 0xd641708133028e 0x118401788f703ab))))))))) (q (q (q (q (q (q (q (q (w 0x14017805b19ee 0x77e5ba80b50012 0xc1c407828f02a1 0x3e43e9881306aa) (w 0x240bc8b7503be 0x3e60918037000a 0x22ca091cab317d1 0x3e601780f908c2)) (q (w 0x111c229816b02a1 0x786230802e83bf 0x5e40ef80fb01f1 0x3e60028b750012) (w 0x76c0e780a902a1 0x78401288ed0fe6 0x5e40048b7501f2 0x2a60c18954804b))) (q (q (w 0x302457683210379 0xc842a083f281f3 0x14ec166823f1966 0xe5406c86bf052a) (w 0x16c1c580e90722 0x223c07a80f9024e 0x18cc37e875d020e 0x242c20f837d0e12)) (q (w 0x52c0128a0d0dfe 0x340422a80b511d2 0x145ba802f02f2 0x2a600480a91156) (w 0xbc0548017006d 0x2a627181d4802f 0x54200bc02f002e 0x27bc636844702e2)))) (q (q (q (w 0xb8403687130de2 0x140bc8b75016a 0x3a600b80090702 0x114c0a881370131) (w 0x5e40048b75088e 0x2b4207ac005005e 0x2d54285803f00ae 0x17401b8cf71922)) (q (w 0x69c0a8403b8076 0x163c1b8848b0076 0x243c25884af090e 0xecc37786ff0ec2) (w 0x5d407480f513de 0x5e45ba80b5000a 0x241c085b5004a 0x3fc052403b802e))) (q (q (w 0x93201fc5b502a2 0x33dc1aa805b01fa 0xfc02e85e90bd6 0x240bc8b75016a) (w 0x5c2508025000a 0x273c01b82b70b4e 0x54201fc02f0076 0x15e22384530bd6)) (q (w 0x1c341af8501011d 0xb8409981b5121e 0x15c4f7803f0dde 0x1401d82b70b4e) (w 0x5e40048b75016a 0xba01dc02f002e 0x16fc110403f8152 0x240bc8b7502a2))))) (q (q (q (q (w 0xec01f88af002e 0x52012c025000a 0x63448d85e5010a 0x6940ad807f0136) (w 0x48c025809901ee 0x2dd405681790076 0x9414d81b71812 0x5c250803f005e)) (q (w 0x5c03e878e802f 0x14ec5ba829b014e 0x2dd40bc803b0246 0xd7a00bc02f01d6) (w 0x1c2c124875d16c2 0x1f22012c9c7071e 0xee14a80170366 0x1f3400981210f9d))) (q (q (w 0x47401889cf005a 0x5c01d8009000a 0xb65ba802f02f2 0x4c3e680470f9d) (w 0x1bbc487806d05c2 0xadc0ba87bf13e6 0x1ebc016873b0536 0x2df400480b5000a)) (q (w 0xec5ba8179002e 0x6e00d880e802f 0xb63e7800311b1 0x21c17e830b012d) (w 0x118403280130006 0x303a017c5cb0ace 0x2bc4e78cc303a2 0xbc01b81d909c6)))) (q (q (q (w 0x118426f856700ca 0x504001817a8063 0xbc01b80310b96 0xbe2b3846100ca) (w 0xc3418880170145 0x1184032802f005a 0x5c015402f8ace 0x5ca018c301060a)) (q (w 0x31d4039402f805e 0xee2b3802f00ca 0x51c13e80811281 0x1941708359027e) (w 0x1c543198567005e 0x16c0e681ad00da 0x159c017806505c2 0xec01580170302))) (q (q (w 0xfe08a80168077 0xf40c8404b820e 0x7640e480f70b9e 0xaa02ec31500af) (w 0x1284083805d007e 0x159c0178065039a 0xd6403b8122807f 0x734015895516ea)) (q (w 0xbc03287e105c2 0xbf402b405d8ace 0x1f84113803700ba 0x19401d88b1007e) (w 0xee0f18567005e 0x2cf43e9403f81aa 0x1c4c01b86f1044e 0x138c400806d05fa)))))) (q (q (q (q (q (w 0x159c01780650312 0xf450c405785c2 0x72407b84e30b9e 0xbc032805703b2) (w 0x344c06840578ace 0xadc50c81d1006a 0x17342e785e50572 0xac202ec0170b4e)) (q (w 0x12845d3805d0096 0xec01f80570056 0xec02a84e30ace 0x159c017806500e6) (w 0x24a01fc4370077 0x4a40dd85e91a26 0x265c181803c80ab 0x17a401b85cd0b9e))) (q (q (w 0x159c02a87eb1a76 0xc54025802a807b 0x1fac0e6803d024a 0x159c017806500aa) (w 0xf601d803f09be 0x137c01e84e31015 0xda01dc0050076 0x194020803d8062)) (q (w 0xbe01d8567005e 0x3c201dc13b00cd 0x40400e403f8cae 0x8c3d7401d9a76) (w 0x8e3ed80010fe6 0x1fbc06981e70fb1 0x8e01184e1005e 0x298c2ef801f0be9)))) (q (q (q (w 0x25bc09e87e68083 0x10401580170ce2 0x8c3e9802f0fde 0x15618280368097) (w 0x12c61887db003e 0xbc3f787e10f5e 0x10401580170302 0x9a025c0230fa6)) (q (w 0x35c3f340278b5e 0xac00b85110fc2 0x15e01787ef0082 0x1f6c0b4811f0fcd) (w 0x1cd449187f30622 0x1402b87e1148e 0xac00b82550a22 0x1fbc01187d30082))) (q (q (w 0x12c3f58049005e 0x1f4c63a87ae8083 0x1243f587e70046 0x324c002404b8fc2) (w 0x1fbc025802b002e 0x1f8401187d3005e 0x12e02487eb0fce 0x30242e580690211)) (q (w 0x1043f880230096 0x14458f4057805e 0x1ebc33c81190056 0x1f8412a8bdd0e7e) (w 0x151401187d30212 0x15c3f980050096 0x1043f8802f0fde 0xbc011804b1812))))) (q (q (q (q (w 0x10618d80168047 0x1ae450081d706b9 0x111c60e88b28097 0x22ca02bc0b502d6) (w 0x23dc02b88f9008e 0x14345ba88db005e 0x8c00688ed0302 0xe4409802f11ee)) (q (w 0xc6c47c400d802e 0x23e402b800880bb 0x204c0c0850d0636 0xbc47b80170072) (w 0x46402e4057801a 0x3402b88ed002e 0x287c55b82be80af 0x15c08a804111f2))) (q (q (w 0x5c01c800d020e 0x34e4426400d800a 0xe647688db001a 0x21ec020c9d509f1) (w 0xb1435384410612 0x213466385eb0212 0x15e01c8011001a 0x213402b831911f1)) (q (w 0x147c01c4057801a 0x17a466381290d4e 0x14445234039943e 0x1c47c405d84aa) (w 0x8c006884d0072 0x1c426403980ae 0x21ea003c8f9001a 0x204c146817301de)))) (q (q (q (w 0x1dfc011400d8072 0x1e00680068073 0xc2418a80bb0045 0x53c63e80f0801b) (w 0x20c18b81a480af 0x3cc09481ba80cf 0x15140444069805e 0x1ce18b802a80db)) (q (w 0x15c203bc1370045 0x2e42f4407d8446 0x17a2041cb9700ff 0x1434408880b0022) (w 0xbc00d85010a22 0x22618d8810810b 0x8a047c345139d 0x654559801d0112))) (q (q (w 0x273c01a808f0df6 0x15400ec0171986 0x4455b4055802e 0x1c1409f8a0c8113) (w 0x111c01187130096 0x3042f583550e62 0xd401982b90b4e 0x7440ca85b5004a)) (q (w 0x201c00b80851016 0x5d400e80370b8e 0x1544088955000a 0x224017801b0f62) (w 0xce02a881112aa 0xaec595825904c1 0xffc2c885490a82 0x7742118b310362))))))) (q (q (q (q (q (q (w 0x1b343788737000a 0x1c2c389870f0eba 0x9406087310702 0xbc00d87730ffa) (w 0xdc2e38017010a 0x59c0b68175003a 0xa6415c80b5056e 0xcc621880b0b6a)) (q (w 0x8c4408401d900e 0x7600e800700aa 0x743fd80030f61 0xbc00d401d900e) (w 0x94c0d48876804b 0x12e01787cc8067 0x572016c02d10f1 0x118c0114055853a))) (q (q (w 0x1a40818022810b 0x8a034c02f0942 0x103c02a4089980e 0x23e059808680ab) (w 0xa5460680810599 0x24e37a81728103 0x1e8a04bc02f112d 0x58c0474099805e)) (q (w 0x2e0b0800a8137 0x6a031c10500c5 0x16d40a1401b82ca 0x1162dd80448147) (w 0xa2054c5bb01c5 0x175c00340298b6e 0x2ce1a38006815f 0x1a05cc607000d)))) (q (q (q (w 0xcdc00340bb867a 0x34e15280068183 0x1a06ac471000d 0xd2c00340e388de) (w 0x3be1a4800681d3 0x1a078c60d000d 0x182c00340f38c1e 0x3d62f88560800f)) (q (w 0xd3207cc5f108e5 0x42c01140fb8be2 0x3fe232802281fb 0x8a066c0cd0045) (w 0x44c011410182b2 0x33e06780228207 0x8a082c10f0045 0x41c068402382ae))) (q (q (w 0x41e083846681a3 0x1d2c04280ff0105 0x42e15e89548107 0x1944348c9310e6) (w 0x43e3fd8005002e 0x1c3c39b8c6910e1 0x44e032850d0e1a 0x5c089808b10e5)) (q (w 0x293a045c10f10d2 0x1fec15f82b90536 0x734604410f816a 0x5ac43c4115805e) (w 0x1420f8047088e 0x1c4c3788115021e 0x21cc28683810e1a 0x22c434801700ca))))) (q (q (q (q (w 0x1c01080f28117 0x22e085808a8043 0x33e06780cd0e71 0x2b418d806110f1) (w 0x5c0cc80cf0e72 0x255401a82950116 0x29c02c406196ea 0x16601a81950e72)) (q (w 0x91405c8d4b01f5 0xe44204826f002a 0x1b3437883a10146 0x16c09e83810e26) (w 0x59c3fd813910d2 0x1644b682910222 0xa544aa806110e6 0x1940178b75016a))) (q (q (w 0x5604587b9002e 0x166166842d01e5 0x16b4010849d0e71 0xb1c215842d01ca) (w 0x3a4077808d01be 0x18c197406180b2 0x10cc65980dd05e6 0x38c03f408b800e)) (q (w 0x23403089850116 0xbf402c80e901de 0xbc50f828d12f6 0x65a030c015106a) (w 0xbc079800701de 0x39439c407f943e 0xbf416082a10117 0x3bc427808d00c2)))) (q (q (q (w 0x10b44c280d50166 0x11c43c828d00fe 0x13844398065000a 0x18600a883510d2) (w 0xbcc42782fd00c5 0xa740e0873901ba 0xb4403580f10af6 0x10b44c28061059a)) (q (w 0x287c146807f01aa 0xbc002804710f2 0x21cc00a883500ca 0x20a023c86909c2) (w 0x1408983ff1a06 0x21cc0328061851a 0x18e023886909c2 0xa74176828300e9))) (q (q (w 0x18c43c85090cda 0x21a4270887300ca 0x18e00a8835008e 0x86c48d81bf0115) (w 0x16fc0f681c30cda 0x16e443c83170a12 0x18c19080610702 0x13844398065008e)) (q (w 0x1ee400a883510d2 0x546a08834808f 0x1863dc80470ff6 0x18e030804910e5) (w 0x242c5a580a11261 0xdec01d82e480d7 0x1b1c07683a501b2 0x213c02a806b0caa)))))) (q (q (q (q (q (w 0x329c062805b0602 0x114c1ff83170f72 0x1844398015106a 0x21a403280470ff6) (w 0xee002887900c6 0x156030810910e5 0x111c04a406b8076 0x16b420487b90456)) (q (w 0x242c17e884f053a 0x18443980110ce2 0x5441a806b0076 0xec56987b88077) (w 0xbc035803302fe 0x5402387fb106a 0x20d40238ca710d2 0x1c5c3994033802a))) (q (q (w 0x328c5688bdd0372 0x16fc4ad850f0a0a 0xffc22980d70a8a 0x5dc282826c8077) (w 0x30c1438ac70236 0x248c4988b4b1662 0x11a423e86ff1216 0xfc0a7803b0042)) (q (w 0x1e04002845307fe 0x2dc032802f10ca 0x168c24380630b72 0x1844398033092a) (w 0x20d4062805510f2 0x11c3fd805b002a 0x12dc2f4403b8f72 0x5441a803b038a)))) (q (q (q (w 0xcc2d1806110e6 0x11c00a8835194e 0x328c62f401590d2 0x11644b787011666) (w 0x280c0e586550cba 0x16dc05e814b02de 0x23a019c05b030a 0x3fc2f74015802a)) (q (w 0x74401a80d08077 0xaa01fc2b70572 0x3c2023c03705fa 0x2ec07940558176) (w 0x186049802a80b7 0x331c0ce8085132d 0x4d2031c5e90bd6 0x64c38e4065869e))) (q (q (w 0xce4040406b8342 0x2c40118101011a 0x1ac40585df127a 0x21cc15b82b9019a) (w 0x10ac0ff407580ca 0xc842e38999059e 0x1fc0f8800680ff 0x17a442d850109e2)) (q (w 0x265c1b085cd18f2 0x21407f81050206 0x5b4405825500ea 0x334680806b02ce) (w 0x23a400b82b9056e 0xa540328873005e 0x17ac6638106800f 0x17a42d3803e80eb))))) (q (q (q (q (w 0x169c03a407f802e 0xbc03f815f007e 0x41a01fc007002e 0x17ac2f48cc702be) (w 0x22aa03ac017005e 0x1d450f854516a2 0x1401788e90012 0xfc14687c9000e)) (q (w 0x3e44bd8432807f 0x2b40538a1f0b9e 0x1ac14d82b900ea 0xd9c405812f12aa) (w 0xfc124825506be 0x1944398017000e 0x332003c02f11d2 0x23ac14d82b90636))) (q (q (w 0x255201fc017000e 0x2bca01fc03f00d6 0x17439a8b4b0062 0x234c4558453002e) (w 0x5c01f880b1492 0x1c475802f11d2 0x2ec0404007800a 0xfe2e785e88063)) (q (w 0xec69d82ff10b5 0x1c422803f132e 0x1104020403f98a6 0x265c2e785eb00c6) (w 0x1c42280f7025a 0xde44cb4041807e 0xc5449e85d101fe 0x2114020804702be)))) (q (q (q (w 0xfe017803f000e 0xd7a020c0c101e1 0xfc09a405d861e 0x18e0758872807f) (w 0x8c08681a506bd 0x18e43980630202 0x2114031830110b5 0x18e01f88eb000e)) (q (w 0x1ae198829d035d 0x1d62ec819f04bd 0x23aa031c06500c5 0x1c422803f062e) (w 0xc64422406380c6 0x18c01f88eb000e 0xfe0ce8a18800f 0x18e69d8cc70335))) (q (q (w 0x17a466384f10335 0x1fe06980f080cb 0x52041c311002d 0xb400a808300c2) (w 0x18601788f4805b 0x23a016c0130059 0xe01680150006 0xb62f4824d0bd5)) (q (w 0x153201fc12d007d 0x4c418f408383ce 0x104079836106be 0xac2a680af0182) (w 0xc01880030083 0xc403b80028063 0x41c21d80208117 0x16c03f805c8043)))))))) (q (q (q (q (q (q (w 0x17aa02ec0bb01d6 0x74c096819d0042 0x1740188a1f005e 0x22c0188003143e) (w 0x236459c87ce8043 0x86045802100bb 0x1da03fc1210095 0xc4001802b0632)) (q (w 0x3f417540218042 0xc400b80208117 0xbc00d804a8043 0x404192401b8056) (w 0x21a018c35f06ce 0x292025c2a7013a 0x6c017804b0bbe 0xbe48d86e48037))) (q (q (w 0x2cda00dc01b0009 0x8fc11d85c308da 0x32c1c986bf0d86 0x1d7450d804300be) (w 0xff4385824b123e 0x12244e382ab0806 0x6c2868d0d0a8a 0x62405b89910042)) (q (w 0x326a021c0070056 0x27a40c7824f045a 0x243c3658b31029a 0x1a4c34886f10c56) (w 0x3d2025c1890a1a 0x8403282450b9a 0x264202fc01b0ace 0x19600385b50012)))) (q (q (q (w 0x10e40080430519 0x1cdc2bc82490061 0xa3440381530e1e 0x143402183ff1a1a) (w 0x5400d802b000e 0x2002018c0210002 0x25fc4fa40438106 0x3434146880702a6)) (q (w 0x1c018804307fe 0x8400080150036 0x82018c0050056 0x1c00d850d00da) (w 0xc400e83ff051a 0x79401740438036 0x10c4b689550342 0x14018801d0012))) (q (q (w 0xcc453e8062805f 0x11c14485d11a76 0x144062804b0566 0x22c443e88a70f7e) (w 0x60400080150ace 0x8401582ab0b6e 0x6c0178255000e 0x324c00688d88063)) (q (w 0xbc003802b0062 0x10bc137400d8036 0x17c0ca81c705be 0x2dd403d8081006a) (w 0xe3c64988b112aa 0x14342b380650012 0x9540038181039a 0x400a801b005e))))) (q (q (q (q (w 0x36002800d0042 0x71c0ca403180e6 0x273c0738cc3006a 0x9c0e68305006e) (w 0xbc00d8007001a 0xc40108001002a 0x13e200dc077001b 0x5c00d802b03ce)) (q (w 0x840008015001a 0xfc01d8a188037 0xd5c07b802d0b9e 0x9440888070f62) (w 0x6e00680070036 0x1bfc3b08071009d 0x16fc03c89310caa 0x1f42ff402788a6))) (q (q (w 0x1c402b8b270052 0xe14205840d1642 0x18cc38786cb06d6 0x1d5c5ec81170eba) (w 0x3143a7875b0eaa 0x16fc095811f00a2 0x142400680170042 0x229c014c0b7000e)) (q (w 0x247c02680e6805b 0x151463487330f22 0x2dc28480210bbe 0x3c3c8402f800e) (w 0xac014802d005e 0x540068017004a 0x6c2ef80210002 0x2ac1118b2c801f)))) (q (q (q (w 0x1c402b826d113a 0x5f41c2840b081a 0x1d7431986cb0316 0x1d5c06d8bd9022e) (w 0x31405b874f0eb6 0x1424015811f00a2 0x1ff43b988070f62 0x16fc0078025003a)) (q (w 0x3e01080070036 0xe145ec401d800a 0x842df80070a26 0x1fc0024025800a) (w 0x4fc0354029800e 0x11ac1548485005b 0x1bfc3b0802718b6 0x25c04c80250a0e))) (q (q (w 0x1e406d80371262 0x27c06282d918ea 0x2dc0c280290602 0x7400a80170056) (w 0x3400385bf08a6 0x760108001000a 0x3400080770029 0x743e740258042)) (q (w 0xbfc00c40138026 0x195417c801981b2 0x31c00982d91262 0x400a802508aa) (w 0x5c01581850042 0x1400e801b001a 0x22c0c34001800e 0x694086808d01c2)))))) (q (q (q (w 0x6bc009c0230202 0x229c16c8032802b 0x1e5401280070f8a 0xac002800f0136) (w 0x4010800d002e 0x1384000c001110e 0x360a28000800f 0x2007c1ab0001)) (q (w 0x12400040179886 0x4600880008037 0x200ec2c50001 0x2c00040218232) (w 0x8e08480008017 0x3122000c0690001 0x3c15f402582fe 0xa741988088801f))) (q (q (w 0xa6c06682b8804f 0x2a412a85768053 0x642017c01b0a8a 0xb8a018c85300ea) (w 0xce00d80bb015e 0xd6168829f00dd 0x204442580251161 0x114065826c8077)) (q (w 0x6c2a2891f0eba 0x1d5c3658c68807f 0x6c2df811b0a1e 0x9c00580148087) (w 0xc5c01b829d0662 0x403083190602 0x18056 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953485424),(1,192),(2,96),(3,169),(4,1482836),(6,15906480172),(7,12147916933),(8,2072827),(9,8707732500334132953116),(11,1482915),(12,106106429087767),(13,102),(14,2072811),(15,1581243),(16,2072757),(17,2072620),(18,732894658104826101495272644633),(19,120409476784156),(20,12147908636),(21,1474612),(22,106115421798433),(23,8377546328564618098783125951029254),(24,8043699256569052479532),(25,106115422814334),(26,8818399449579932270695),(27,1523770),(28,106115422822428),(29,6004217218868554824322494769766425),(30,1523837),(31,4605276766547374628051894565520154524322414596),(32,106114952708141),(33,38388006981262589376962633),(35,12483723309),(40,6641399885817031630873),(42,137454926962814),(44,137451705614462),(45,137453853220990),(46,16912449565),(51,869282699616952373),(59,12952371228),(66,139103053766684),(91,974901),(93,12953575550),(95,29319587432466046571978774),(107,314474553079800153035560886345),(149,761177063012605976),(164,9297974253752610160668),(200,128657491853384),(209,129205368479788),(215,869299193633833004),(229,2292152473388247449674723707002900),(241,1015832),(271,1783483732595408962),(287,1769972933713297474),(784,129659803073003585993244677),(825,3449129),(828,3547433),(898,3514721),(929,1134996176338190460),(937,128657491853396),(968,138550948036661),(1157,3416405),(1197,314473646569911886701293961296),(1226,16912392245),(1230,12987070831176964505632),(1292,1053962173263708200),(1341,12752142495),(1379,1531274456545533971),(1436,1134975281522778137),(1518,13577312605487772540976),(1530,119988322805682997972582406),(1588,111225861386506744732852297),(1617,21103786607843360405955800021114101766),(1635,16980590797),(1668,12483272757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2461467 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x7466380850321 0x34009400b8bd6 0x9c0d78031001b 0xc0401b829d0662) (w 0xac01188b10632 0xc54008800a802b 0xac00a83171162 0xcc453d80668017)) (q (w 0x140401b8013053a 0xc6440380d70602 0x1d4a009c01b0056 0x9c0d181af001a) (w 0x8c3c8829d0662 0xda006c02b0632 0x114c18081cb005a 0x1c009800d018a))) (q (q (w 0x400580510056 0x1dc00c80be801b 0xac028800d11b2 0x8c000800b07fe) (w 0x3240488620801b 0x2fd40aa80530706 0x2b1c18c899d007e 0x1cd439e890b0e0a)) (q (w 0x87c5ee86630e66 0x11b42358ca3047e 0x4ac4ad85050f62 0x16fc021845301ae) (w 0x1eec3b587cf0f8a 0xd3c0118995001a 0xffc2a2802b016e 0x3600d80010016)))) (q (q (q (w 0x19e400380251431 0x14040428c690e7e 0x17a42f5801d198e 0x6c028802b0022) (w 0x19cc39b802e8027 0xe401d88110cde 0x4c3d3889b008e 0xc54028802b062e)) (q (w 0x34000800b0056 0xac006831703c6 0xcc6844001800a 0x1600080070056) (w 0x2e03b80010081 0x15402c842d0069 0x405d800700b6 0x4402e40018036))) (q (q (w 0x6002800b0002 0xa43a18149001d 0x7c01e4005802e 0x160028000800f) (w 0x1f3c0028b390011 0xc00080070042 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h64 h91 h92 h100 h107 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2461467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3987 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z2029,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z322 71),Z4082,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1228,(R (R Z2458 u44 44) u64 64),Z3524⟩,⟨Z644,(R u30 Z1507 30),Z2753,Z3760⟩,⟨Z877,Z1726,(R Z2909 u128 128),Z3909⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),(R Z2140 u44 44),Z3325⟩,⟨⟨(R u71 Z370 71),Z4102,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u91 Z1277 91) 121),Z2541,Z3602⟩,⟨(R u7 Z710 7),Z1553,Z2786,Z3801⟩,⟨Z904,(R (R Z1842 u44 44) u52 52),(R u57 Z2929 57),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4025 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3385⟩,⟨⟨Z454,Z4122,Z454,Z454⟩,(R u91 Z1378 91),Z2613,Z3645⟩,⟨Z764,Z1589,Z2808,Z3833⟩,⟨(R u91 Z948 91),(R u101 Z1898 101),(R u57 Z3112 57),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z179,Z4063,Z179,Z179⟩,Z1202,Z2354,Z3446⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4149 u112 112),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u30 Z1450 30),(R u124 (R u116 Z2688 116) 124),Z3690⟩,⟨(R u1 Z814 1),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2856,Z3882⟩,⟨(R Z995 u52 52),(R u101 Z1939 101),(R u30 Z3178 30),(R Z3968 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3992 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,Z2064,Z3257⟩,⟨⟨(R u71 Z331 71),(R Z4086 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1235,(R u57 Z2490 57),Z3550⟩,⟨Z679,(R u30 Z1511 30),Z2764,Z3764⟩,⟨Z882,Z1734,(R u57 Z2917 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1145 7),(R u108 (R u107 Z2197 107) 108),Z3333⟩,⟨⟨(R u65 Z418 65),(R (R Z4107 u100 100) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1293 30),Z2560,Z3610⟩,⟨(R u7 Z725 7),Z1568,Z2793,Z3818⟩,⟨Z909,(R u37 Z1874 37),(R u121 Z2943 121),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2330,Z3417⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,(R (R u91 Z1388 91) u92 92),(R Z2618 u52 52),Z3654⟩,⟨Z770,(R u91 Z1597 91),Z2815,Z3861⟩,⟨(R u91 Z961 91),Z1905,(R u57 Z3124 57),(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4067 u100 100),Z287,Z287⟩,Z1210,Z2382,Z3495⟩,⟨⟨(R Z568 u44 44),Z4154,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1493,(R u37 Z2703 37),Z3707⟩,⟨(R u65 Z843 65),Z1659,Z2862,Z3886⟩,⟨(R Z1017 u92 92),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z3973 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1115,(R u121 (R u107 Z2106 107) 121),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1253 57),(R u57 Z2503 57),Z3568⟩,⟨Z689,(R u30 Z1515 30),Z2768,Z3780⟩,⟨Z891,Z1765,(R u57 Z2921 57),Z3919⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1151,(R u107 Z2211 107),Z3338⟩,⟨⟨(R u65 Z430 65),(R Z4112 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u30 Z1305 30),(R Z2565 u52 52),Z3616⟩,⟨(R u71 Z740 71),(R u91 Z1580 91),Z2797,Z3824⟩,⟨Z914,(R u37 Z1885 37),(R u57 Z2952 57),(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,Z1191,Z2340,Z3430⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4133 u106 106) u112 112),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u116 Z2627 116),Z3661⟩,⟨Z777,(R u30 Z1608 30),Z2829,Z3874⟩,⟨Z972,(R u37 Z1910 37),(R u121 Z3138 121),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4072 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1219,(R u107 Z2427 107),Z3509⟩,⟨⟨(R Z572 u44 44),Z4160,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1497 u94 94),(R u101 Z2729 101),Z3713⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1678 1) 37),(R (R Z2881 u52 52) u64 64),Z3898⟩,⟨(R Z1047 u5 5),(R u101 (R u71 Z1988 71) 101),Z3211,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),Z2135,Z3319⟩,⟨⟨(R u7 Z344 7),Z4096,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1270 121),(R u121 Z2525 121),Z3591⟩,⟨(R Z702 u94 94),(R u30 Z1519 30),Z2778,Z3786⟩,⟨Z899,Z1822,(R u57 Z2925 57),(R Z3925 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2299,Z3359⟩,⟨⟨Z444,(R Z4118 u112 112),Z444,Z444⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u116 Z2571 116),Z3620⟩,⟨(R u71 Z748 71),(R u91 Z1584 91),Z2802,Z3829⟩,⟨Z924,(R u101 Z1891 101),(R u57 Z2956 57),(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4058 u112 112),Z160,Z160⟩,Z1198,Z2344,Z3436⟩,⟨⟨Z493,(R Z4138 u106 106),Z493,Z493⟩,Z1408,(R u124 (R u116 Z2675 116) 124),Z3668⟩,⟨Z798,Z1623,Z2843,Z3878⟩,⟨Z991,(R u101 Z1933 101),(R u121 Z3149 121),Z3964⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4077,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1223,Z2444,Z3515⟩,⟨⟨(R Z621 u5 5),Z4167,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1503 30),(R u101 Z2740 101),Z3746⟩,⟨Z868,(R u101 (R u65 Z1704 65) 101),(R (R Z2885 u52 52) u64 64),Z3902⟩,⟨Z1067,Z2011,Z3230,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u30 Z1087 30),Z2031,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1229,(R (R Z2460 u44 44) u64 64),Z3528⟩,⟨(R Z647 u69 69),(R u30 Z1508 30),Z2754,Z3761⟩,⟨Z878,Z1727,(R u57 Z2914 57),Z3910⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u7 Z1137 7),(R Z2141 u44 44),Z3327⟩,⟨⟨Z386,(R Z4103 u100 100),Z386,Z386⟩,(R u121 Z1279 121),Z2548,Z3603⟩,⟨(R u7 Z713 7),Z1557,Z2788,Z3803⟩,⟨Z905,(R (R Z1843 u44 44) u52 52),(R u121 Z2939 121),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4027 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),(R u101 Z2317 101),Z3386⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u91 Z1379 91),Z2614,Z3651⟩,⟨Z765,(R u91 Z1590 91),Z2810,Z3835⟩,⟨(R u91 Z952 91),(R u101 Z1899 101),(R u57 Z3116 57),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,Z1203,Z2365,Z3470⟩,⟨⟨Z558,(R Z4151 u112 112),Z558,Z558⟩,Z1473,(R u124 (R u116 Z2691 116) 124),Z3691⟩,⟨(R u1 Z817 1),(R (R Z1656 u94 94) u128 128),Z2857,Z3883⟩,⟨(R Z996 u52 52),(R u101 Z1940 101),(R Z3179 u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3993,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1106,(R u57 Z2070 57),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4089 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1242 57),(R u57 Z2493 57),Z3563⟩,⟨Z680,(R u30 Z1512 30),Z2765,Z3775⟩,⟨Z884,Z1735,(R u57 Z2918 57),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z61,Z4012,Z61,Z61⟩,(R u7 Z1146 7),(R u108 (R u107 Z2200 107) 108),Z3335⟩,⟨⟨(R u65 Z421 65),(R Z4108 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u30 Z1299 30),(R Z2562 u52 52),Z3613⟩,⟨(R u71 Z733 71),Z1569,Z2794,Z3820⟩,⟨Z910,(R u37 Z1876 37),(R u121 Z2944 121),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,Z2332,Z3424⟩,⟨⟨Z461,Z4129,Z461,Z461⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2619 u52 52),Z3656⟩,⟨Z771,(R u91 Z1598 91),Z2817,Z3866⟩,⟨Z966,(R u37 Z1906 37),(R u121 Z3132 121),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z289,Z4068,Z289,Z289⟩,Z1212,Z2385,Z3500⟩,⟨⟨(R Z569 u44 44),Z4156,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1494 u94 94),(R u37 Z2710 37),Z3708⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),Z2863,(R Z3895 u76 76)⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u94 94),Z2122,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z339 7),Z4093,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1254 57),(R u121 Z2516 121),Z3569⟩,⟨Z691,(R u30 Z1516 30),Z2770,Z3782⟩,⟨Z892,(R Z1787 u43 43),(R u57 Z2922 57),Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),(R (R u107 Z2222 107) u123 123),Z3339⟩,⟨⟨Z436,(R Z4113 u100 100),Z436,Z436⟩,Z1312,Z2566,Z3617⟩,⟨(R u71 Z742 71),Z1581,Z2798,Z3826⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),(R u57 Z2953 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z157,(R Z4053 u100 100),Z157,Z157⟩,Z1193,Z2341,Z3432⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4134 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,(R (R u91 Z1393 91) u123 123),(R u116 Z2630 116),Z3663⟩,⟨Z778,(R u30 Z1609 30),Z2834,Z3875⟩,⟨Z973,(R u37 Z1911 37),(R u121 Z3142 121),Z3960⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4073,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,(R Z2432 u112 112),Z3510⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R Z1498 u94 94),(R u101 Z2732 101),Z3715⟩,⟨Z859,(R u101 (R u65 Z1692 65) 101),(R Z2882 u52 52),Z3899⟩,⟨Z1051,(R u101 (R u71 Z1997 71) 101),Z3225,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1127 u94 94),Z2136,Z3321⟩,⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1271 121),(R u121 Z2529 121),Z3595⟩,⟨(R Z703 u94 94),(R u30 Z1520 30),Z2781,Z3787⟩,⟨Z901,Z1831,(R u57 Z2926 57),(R Z3926 u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4022 u100 100),Z87,Z87⟩,(R u71 Z1167 71),(R u101 Z2304 101),Z3376⟩,⟨⟨Z450,(R Z4119 u112 112),Z450,Z450⟩,(R (R Z1338 u92 92) u122 122),(R u116 Z2580 116),Z3632⟩,⟨(R u71 Z749 71),(R u91 Z1585 91),Z2804,Z3830⟩,⟨(R Z943 u27 27),(R u101 Z1892 101),(R u57 Z3010 57),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,Z1199,Z2346,Z3437⟩,⟨⟨Z494,(R Z4139 u106 106),Z494,Z494⟩,Z1411,(R u124 (R u116 Z2678 116) 124),Z3670⟩,⟨(R (R Z806 u76 76) u112 112),(R Z1631 u64 64),Z2850,Z3879⟩,⟨(R Z992 u52 52),(R u101 Z1934 101),(R u121 Z3150 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4078,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1224,Z2450,Z3519⟩,⟨Z628,(R u30 Z1504 30),(R u101 Z2742 101),Z3756⟩,⟨Z871,Z1712,(R u116 Z2886 116),Z3903⟩,⟨(R Z1072 u69 69),Z2022,Z3231,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1099,Z2034,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1231,(R (R Z2461 u44 44) u64 64),Z3540⟩,⟨(R Z651 u69 69),(R u30 Z1509 30),Z2755,Z3762⟩,⟨Z879,Z1729,(R u57 Z2915 57),Z3912⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4008 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1139 7),Z2142,Z3328⟩,⟨⟨Z387,(R Z4104 u100 100),Z387,Z387⟩,(R u121 Z1280 121),Z2551,Z3604⟩,⟨(R u7 Z722 7),Z1562,Z2790,Z3810⟩,⟨Z907,(R (R Z1844 u44 44) u52 52),(R u121 Z2940 121),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2325,Z3388⟩,⟨⟨Z456,Z4124,Z456,Z456⟩,(R u91 Z1381 91),(R Z2615 u52 52),Z3652⟩,⟨Z768,(R u91 Z1591 91),Z2811,Z3840⟩,⟨Z956,(R u101 Z1901 101),(R u57 Z3117 57),(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4065,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1205,Z2375,Z3486⟩,⟨⟨Z560,(R Z4152 u112 112),Z560,Z560⟩,Z1487,(R u116 (R Z2696 u100 100) 116),Z3692⟩,⟨Z833,(R (R Z1657 u92 92) u128 128),Z2858,Z3884⟩,⟨(R u116 Z1000 116),(R u101 Z1941 101),Z3192,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1109,(R u57 Z2074 57),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4090 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1244 57),(R u57 Z2497 57),Z3564⟩,⟨Z682,(R u30 Z1513 30),Z2766,Z3776⟩,⟨Z885,(R (R Z1760 u100 100) u106 106),(R u57 Z2919 57),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1148 7),(R u108 (R u107 Z2203 107) 108),Z3336⟩,⟨⟨(R u65 Z422 65),(R Z4109 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u30 Z1300 30),(R Z2563 u52 52),Z3614⟩,⟨(R u71 Z736 71),(R Z1574 u27 27),Z2795,Z3821⟩,⟨Z911,(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3938⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,Z1187,Z2333,Z3425⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u116 Z2621 116),Z3658⟩,⟨Z774,Z1603,Z2821,Z3868⟩,⟨Z970,(R u37 Z1907 37),(R u121 Z3136 121),(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z290,Z4069,Z290,Z290⟩,Z1213,Z2392,Z3501⟩,⟨⟨(R Z570 u44 44),Z4157,(R Z570 u44 44),(R Z570 u44 44)⟩,(R Z1495 u94 94),(R u37 Z2716 37),Z3710⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),Z2869,(R Z3896 u76 76)⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u94 94) u122 122),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1124 u94 94),Z2124,Z3317⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2519 121),Z3570⟩,⟨(R Z699 u94 94),(R u30 Z1517 30),Z2771,Z3783⟩,⟨Z895,(R Z1791 u43 43),(R u57 Z2923 57),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),Z2276,Z3351⟩,⟨⟨Z440,(R Z4114 u106 106),Z440,Z440⟩,Z1322,(R Z2567 u52 52),Z3618⟩,⟨(R u71 Z745 71),Z1582,Z2799,Z3827⟩,⟨Z918,(R u101 Z1889 101),(R u57 Z2954 57),(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z1195,Z2342,Z3433⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4135 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1405,Z2636,Z3665⟩,⟨Z779,(R u30 Z1617 30),Z2839,Z3876⟩,⟨Z976,(R u37 Z1915 37),(R u121 Z3143 121),Z3961⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4074,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1221,Z2437,Z3512⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,(R u30 Z1501 30),(R u101 Z2736 101),Z3733⟩,⟨Z864,(R u101 (R u65 Z1698 65) 101),(R Z2883 u64 64),Z3900⟩,⟨Z1054,(R u101 (R u71 Z1999 71) 101),Z3228,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1128 u94 94),(R Z2138 u44 44),Z3322⟩,⟨⟨(R u71 Z363 71),Z4100,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2532 121),Z3599⟩,⟨(R Z704 u94 94),(R u30 Z1524 30),Z2783,Z3789⟩,⟨Z902,(R (R Z1839 u44 44) u52 52),(R u57 Z2927 57),Z3927⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u71 Z1169 71),(R u101 Z2307 101),Z3382⟩,⟨⟨Z452,Z4120,Z452,Z452⟩,(R (R Z1339 u94 94) u122 122),(R Z2592 u122 122),Z3635⟩,⟨(R u71 Z751 71),(R u91 Z1586 91),Z2806,Z3831⟩,⟨(R u91 Z945 91),(R u101 Z1895 101),Z3105,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,Z1200,Z2348,Z3439⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4147 u112 112),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1447,(R u124 (R u116 Z2682 116) 124),Z3675⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z1653 u92 92) u94 94),Z2853,Z3880⟩,⟨(R Z993 u52 52),(R u101 Z1936 101),Z3155,Z3966⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4079 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R (R Z2456 u44 44) u64 64),Z3521⟩,⟨Z631,(R u30 Z1505 30),(R u101 Z2745 101),Z3758⟩,⟨Z873,Z1723,(R u116 Z2892 116),Z3904⟩,⟨(R Z1073 u69 69),Z2025,(R Z3232 u64 64),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1103,Z2053,Z3252⟩,⟨⟨(R u71 Z330 71),(R Z4085 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1233,Z2488,Z3545⟩,⟨Z652,(R u30 Z1510 30),Z2758,Z3763⟩,⟨Z880,Z1732,(R u57 Z2916 57),Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1143 7),(R Z2143 u44 44),Z3331⟩,⟨⟨(R u65 Z415 65),(R (R Z4105 u100 100) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1288,Z2559,Z3608⟩,⟨(R u7 Z723 7),Z1563,Z2792,Z3816⟩,⟨Z908,(R u37 Z1873 37),(R u121 Z2941 121),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2329,Z3390⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u91 Z1384 91),(R Z2616 u52 52),Z3653⟩,⟨Z769,(R u91 Z1592 91),Z2813,Z3854⟩,⟨(R u91 Z958 91),(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),(R (R Z3953 u76 76) u112 112)⟩⟩,⟨⟨⟨Z285,Z4066,Z285,Z285⟩,Z1209,(R (R Z2377 u106 106) u112 112),Z3491⟩,⟨⟨Z563,Z4153,Z563,Z563⟩,Z1490,Z2700,Z3696⟩,⟨(R u65 Z840 65),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2859,Z3885⟩,⟨(R u116 Z1003 116),Z1957,(R (R Z3205 u122 122) u128 128),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1112,(R u121 (R u107 Z2102 107) 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,(R u57 Z1245 57),(R u57 Z2499 57),Z3566⟩,⟨Z685,(R u30 Z1514 30),Z2767,Z3778⟩,⟨Z890,(R (R Z1762 u100 100) u106 106),(R u57 Z2920 57),Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),(R u108 (R u107 Z2205 107) 108),Z3337⟩,⟨⟨(R u65 Z424 65),(R Z4110 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1302,(R Z2564 u52 52),Z3615⟩,⟨(R u71 Z739 71),(R Z1579 u27 27),Z2796,Z3823⟩,⟨Z913,(R u37 Z1880 37),(R u57 Z2951 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,Z1189,Z2335,Z3427⟩,⟨⟨Z483,Z4131,Z483,Z483⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u116 Z2624 116),Z3660⟩,⟨Z776,Z1606,Z2824,Z3873⟩,⟨Z971,(R u37 Z1908 37),(R u121 Z3137 121),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4070 u106 106),Z293,Z293⟩,Z1217,(R u107 Z2420 107),Z3508⟩,⟨⟨(R Z571 u44 44),Z4158,(R Z571 u44 44),(R Z571 u44 44)⟩,(R Z1496 u94 94),Z2722,Z3712⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R (R Z2880 u52 52) u64 64),Z3897⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,Z2126,Z3318⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1268 121),(R u121 Z2523 121),Z3589⟩,⟨(R Z701 u94 94),(R u30 Z1518 30),Z2776,Z3784⟩,⟨Z897,(R Z1814 u100 100),(R u57 Z2924 57),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),(R u37 Z2278 37),Z3352⟩,⟨⟨Z443,(R Z4115 u106 106),Z443,Z443⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u116 Z2568 116),Z3619⟩,⟨(R u71 Z746 71),Z1583,Z2800,Z3828⟩,⟨Z921,(R u101 Z1890 101),(R u57 Z2955 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4056 u106 106),Z159,Z159⟩,Z1197,Z2343,Z3434⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4136 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,Z1406,(R Z2646 u123 123),Z3666⟩,⟨Z787,(R u30 Z1620 30),Z2841,Z3877⟩,⟨Z982,Z1931,(R u121 Z3144 121),Z3962⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4075,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1222,Z2439,Z3514⟩,⟨⟨(R Z620 u5 5),Z4164,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1502 30),(R u101 Z2738 101),Z3739⟩,⟨Z866,(R u101 (R u65 Z1703 65) 101),(R (R Z2884 u52 52) u64 64),Z3901⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),Z3229,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4005 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,(R Z2139 u44 44),Z3324⟩,⟨⟨(R u71 Z368 71),Z4101,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u91 Z1276 91) 121),Z2537,Z3601⟩,⟨Z705,(R u30 Z1525 30),Z2784,Z3791⟩,⟨Z903,(R Z1840 u44 44),(R u57 Z2928 57),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),(R u101 Z2310 101),Z3384⟩,⟨⟨Z453,Z4121,Z453,Z453⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2594,Z3644⟩,⟨Z758,Z1588,Z2807,Z3832⟩,⟨Z947,(R u101 Z1896 101),(R u57 Z3106 57),(R (R Z3948 u76 76) u100 100)⟩⟩,⟨⟨⟨Z164,Z4061,Z164,Z164⟩,Z1201,Z2353,Z3443⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4148 u112 112),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u30 Z1449 30),(R u124 (R u116 Z2684 116) 124),Z3689⟩,⟨Z811,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2855,Z3881⟩,⟨(R Z994 u52 52),(R u101 Z1937 101),Z3158,Z3967⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4080 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,(R Z2457 u44 44),Z3522⟩,⟨Z635,(R u30 Z1506 30),Z2748,Z3759⟩,⟨Z875,Z1724,(R u116 Z2898 116),Z3908⟩,⟨(R Z1075 u69 69),Z2028,(R Z3233 u64 64),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
