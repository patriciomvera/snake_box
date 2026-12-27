import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2483340 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11879653521) (lf 69825364451415) (lf 9445881521099734106334)) (node (lf 117108525703317) (lf 125908377247941) (lf 1892455) (lf 3375433)) (node (lf 10805829783) (lf 14027399313) (lf 16980484301) (lf 3539321)) (node (lf 15503515811) (lf 123709622509781) (lf 2023543) (lf 15503515811))) (node (node (lf 109962438246537) (lf 135252682260630) (lf 106389051217826615441096736) (lf 3162371)) (node (lf 963857191877664914) (lf 57729796874309) (lf 1908841) (lf 3375445)) (node (lf 123705863954589) (lf 981902380739747986) (lf 17114718439) (lf 109961363914776)) (node (lf 1044931881915957412) (lf 14967087323) (lf 2056315) (lf 1044931881915957412))) (node (node (lf 5436088337) (lf 68723570860061) (lf 8302034753247350751392) (lf 3211535)) (node (lf 32437673631771) (lf 7969930299079227113608) (lf 15638241481) (lf 3408225)) (node (lf 15235063971) (lf 1761367) (lf 1071986469257216176) (lf 1867876)) (node (lf 59927477723173) (lf 53332555767885) (lf 17114816699) (lf 59927477723173))) (node (node (lf 10403111059) (lf 12819325087) (lf 1053968771944571042) (lf 3178785)) (node (lf 85837127663780156267462668) (lf 15906513101) (lf 9224444023324234498218) (lf 3359083)) (node (lf 15369281699) (lf 5973401685) (lf 811059) (lf 15369281699)) (node (lf 11879702695) (lf 139103322218709) (lf 1153060609606910140) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 12684927125) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 1237015) (lf 125358554316997) (lf 108203214782563847118798886) (lf 3162443)) (node (lf 12819095707) (lf 5839167571) (lf 139104127590573) (lf 3391869)) (node (lf 2751782949) (lf 123709622509721) (lf 8523800679) (lf 2751782949))) (node (node (lf 95118293082253) (lf 94902964506261946789871642) (lf 123710025212121) (lf 3252619)) (node (lf 2214797333) (lf 99135754527527676485861384) (lf 7047274569) (lf 3490133)) (node (lf 123705863938193) (lf 102762089264516544363790356) (lf 140203773485231) (lf 1277980)) (node (lf 1044931881915941000) (lf 14967070931) (lf 8389615675) (lf 1044931881915941000))) (node (node (lf 14026940553) (lf 12685107357) (lf 9445746396616225063072) (lf 3326223)) (node (lf 87421711769747) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 3375461)) (node (lf 1351717) (lf 103367511432038939215052822) (lf 974965) (lf 116561655005256)) (node (lf 90673421238059478307602444) (lf 53332555702301) (lf 70926889492573) (lf 90673421238059478307602444))) (node (node (lf 15944596496403) (lf 1144019321196232862) (lf 107598382910851810972958756) (lf 3326247)) (node (lf 121508719763613) (lf 15906611405) (lf 68726792478765) (lf 3309935)) (node (lf 15369347237) (lf 53332287348761) (lf 2023651) (lf 15369347237)) (node (lf 12819226795) (lf 139103322218653) (lf 2089087) (lf 12819226795)))) (node (node (node (lf 40134925950981) (lf 1343636) (lf 140202833862815) (lf 70927023841377)) (node (lf 10268893331) (lf 179227241021511) (lf 127008828350631) (lf 3342667)) (node (lf 14966841503) (lf 5839151123) (lf 1957999) (lf 3506557)) (node (lf 92919941079177) (lf 119311307448473) (lf 17114783959) (lf 92919941079177))) (node (node (lf 148437157003280) (lf 105016045559979) (lf 123710025179345) (lf 3318163)) (node (lf 119307280507017) (lf 128107668906183) (lf 57731139051561) (lf 3424599)) (node (lf 1008894837821505680) (lf 102762974726248130400518164) (lf 16040960209) (lf 102266124582956)) (node (lf 96218878664867) (lf 16846119067) (lf 8255266875) (lf 96218878664867))) (node (node (lf 7674638256168252833928) (lf 16980091053) (lf 6778806307) (lf 3227927)) (node (lf 981886983952621714) (lf 1925339) (lf 109412288176133265261609002) (lf 3506533)) (node (lf 55528357437477) (lf 8191327264458147414166) (lf 1007735) (lf 126457259802696)) (node (lf 8707655931444491223180) (lf 68725718556701) (lf 114852675792889672121417788) (lf 8707655931444491223180))) (node (node (lf 46731190509573) (lf 55530236715013) (lf 125909316706469) (lf 3522875)) (node (lf 1302559) (lf 53331750395977) (lf 68726792233005) (lf 3473779)) (node (lf 1324083581899038754) (lf 6510288981) (lf 1859795) (lf 1324083581899038754)) (node (lf 16040583343) (lf 139103053652125) (lf 115457138711704186634747998) (lf 16040583343)))) (node (node (node (lf 110511187435657) (lf 12752044182) (lf 1144036915530088606) (lf 141304359002337)) (node (lf 14429659287) (lf 15436792007) (lf 8781695141208057757862) (lf 3244369)) (node (lf 53328528777241) (lf 14295916691) (lf 1648386740300103726) (lf 3408255)) (node (lf 128104447402121) (lf 977398781112287384) (lf 2023639) (lf 128104447402121))) (node (node (lf 11678236816) (lf 1126004372998013082) (lf 141302345474265) (lf 3514795)) (node (lf 972861642219094152) (lf 114912455598217) (lf 128108608659625) (lf 3391835)) (node (lf 2617548835) (lf 990910679573217428) (lf 15906513073) (lf 1638472)) (node (lf 1053944579064430763) (lf 68725987057755) (lf 16980599003) (lf 1053944579064430763))) (node (node (lf 1812127763) (lf 69823216705583) (lf 15369789603) (lf 3522841)) (node (lf 51131384602653) (lf 5436448781) (lf 15906726059) (lf 3424615)) (node (lf 11342749859) (lf 9076798001593970114710) (lf 1007715) (lf 138553766936676)) (node (lf 4228243495) (lf 139103053766869) (lf 141304224653501) (lf 4228243495))) (node (node (lf 117108257235091) (lf 11953940561512800755716) (lf 1062977070778040484) (lf 3547567)) (node (lf 6375596059) (lf 15101206733) (lf 139104127639725) (lf 3424633)) (node (lf 127005338443943) (lf 6510288969) (lf 958549) (lf 127005338443943)) (node (lf 11879702697) (lf 69825498701915) (lf 115457138711701987074490430) (lf 11879702697))))) (node (node (node (node (lf 1335443) (lf 797232803100295312) (lf 69825364418591) (lf 9445881521099734106302)) (node (lf 14295441557) (lf 116561924391109) (lf 61029942616135) (lf 3408201)) (node (lf 12819112095) (lf 15101206673) (lf 16980484269) (lf 3187075)) (node (lf 15503581351) (lf 119311441764553) (lf 1040503) (lf 15503581351))) (node (node (lf 24740957921293) (lf 335897) (lf 106390194929471084095537184) (lf 3187075)) (node (lf 1253401) (lf 99135754527527676485877828) (lf 7047274597) (lf 3391829)) (node (lf 123705863954585) (lf 1744981) (lf 16040911023) (lf 116558433779736)) (node (lf 8560081976655523119240) (lf 14832853203) (lf 8523849851) (lf 8560081976655523119240))) (node (node (lf 11879456909) (lf 68723570745373) (lf 9445746397716005191840) (lf 3244303)) (node (lf 32437539397651) (lf 8560226109437932765320) (lf 15638241449) (lf 3440993)) (node (lf 11476983971) (lf 103367511432038939215151174) (lf 1153052362329948336) (lf 1884262)) (node (lf 59926403915789) (lf 68725987057749) (lf 16846250171) (lf 59926403915789))) (node (node (lf 14161240211) (lf 17114325179) (lf 1876069) (lf 3359011)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 1941613) (lf 3441003)) (node (lf 11611218085) (lf 48934106603545) (lf 679987) (lf 11611218085)) (node (lf 12819243183) (lf 123709890928797) (lf 1153060609606779068) (lf 12819243183)))) (node (node (node (lf 78582687194285503361908741) (lf 12617810068) (lf 123710025195679) (lf 9408965512754617893054)) (node (lf 47830433718291) (lf 1630279) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 14966579355) (lf 6107603027) (lf 130307497500845) (lf 3416479)) (node (lf 22542605918217) (lf 119311441666201) (lf 8523800663) (lf 22542605918217))) (node (node (lf 112710479126669) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3260675)) (node (lf 84628054144109948558278664) (lf 114912455614661) (lf 7047274537) (lf 3539285)) (node (lf 123705863905425) (lf 102762974726248130400632852) (lf 1144045712696983726) (lf 1376296)) (node (lf 32438747504683) (lf 16846151899) (lf 8523833451) (lf 32438747504683))) (node (node (lf 11879587985) (lf 16980091067) (lf 1859683) (lf 3391763)) (node (lf 837756402579759250) (lf 181426532859980) (lf 1925227) (lf 3391845)) (node (lf 24741763391523) (lf 122610110881943) (lf 1007733) (lf 117661166649416)) (node (lf 103915728511147) (lf 68725987057693) (lf 114852675792889672658419804) (lf 103915728511147))) (node (node (lf 46731190509587) (lf 1613893) (lf 107598678058756990325784612) (lf 3522861)) (node (lf 121506572181645) (lf 14832738445) (lf 68726792429645) (lf 3482023)) (node (lf 1026915284316102818) (lf 5973401673) (lf 2023635) (lf 1026915284316102818)) (node (lf 16040452267) (lf 139103053717709) (lf 70927023726687) (lf 16040452267)))) (node (node (node (lf 40133852274697) (lf 12617810068) (lf 140202699612375) (lf 8658083937)) (node (lf 118207768879251) (lf 127008023060679) (lf 131407143297191) (lf 3457357)) (node (lf 8191210140627843104918) (lf 12470404365078758055954) (lf 69826438324327) (lf 3539325)) (node (lf 128104447402149) (lf 123709622395033) (lf 2089207) (lf 128104447402149))) (node (node (lf 1302673) (lf 138001528627387) (lf 123710025179297) (lf 3326211)) (node (lf 720660063086346376) (lf 119310502125705) (lf 7047028777) (lf 3473751)) (node (lf 1008894837821472912) (lf 121510599237843) (lf 16040960177) (lf 1409068)) (node (lf 102815948431523) (lf 9224371956933029675162) (lf 8255135803) (lf 102815948431523))) (node (node (lf 1204243) (lf 16980091037) (lf 6913024035) (lf 3277079)) (node (lf 1286173) (lf 15705260236) (lf 16040960235) (lf 3539301)) (node (lf 55528088969221) (lf 9076798002144061571222) (lf 974947) (lf 123159664394326)) (node (lf 8707709976289488486540) (lf 123709890978005) (lf 114852565098911132447113276) (lf 8707709976289488486540))) (node (node (lf 10182728842672787832836) (lf 55531042086981) (lf 128108474179749) (lf 3326269)) (node (lf 2214846487) (lf 53331750363153) (lf 15906726117) (lf 3252619)) (node (lf 11342766243) (lf 53332287332377) (lf 137455464104146) (lf 11342766243)) (node (lf 8781505959783715651750) (lf 8265136760400524181660) (lf 115457138711704186634747966) (lf 8781505959783715651750)))) (node (node (node (lf 110512261177481) (lf 16510337190) (lf 1843297) (lf 17249067233)) (node (lf 10671546515) (lf 1646665) (lf 9076843046387410583718) (lf 3342673)) (node (lf 53328528777233) (lf 14698602707) (lf 16040943847) (lf 3441023)) (node (lf 128104984289445) (lf 1008925627905540248) (lf 974953) (lf 128104984289445))) (node (node (lf 1187857) (lf 1548349) (lf 123709890961569) (lf 3522821)) (node (lf 972865490711134344) (lf 128107668906181) (lf 15638257865) (lf 3211615)) (node (lf 87650737709102135901454371) (lf 972894631594852500) (lf 17248886961) (lf 1736788)) (node (lf 1053944579064422562) (lf 53332555816989) (lf 16980598971) (lf 1053944579064422562))) (node (node (lf 82814444134824463330082835) (lf 69823216705567) (lf 15772475619) (lf 3326235)) (node (lf 51129237020685) (lf 100344827939109294114897932) (lf 16040943787) (lf 3457383)) (node (lf 125905424130211) (lf 1777753) (lf 1007699) (lf 125905424130211)) (node (lf 7449468967) (lf 121510733455517) (lf 141304224522429) (lf 7449468967))) (node (node (lf 10537312403) (lf 117111747322053) (lf 1044961022799544484) (lf 3178821)) (node (lf 4228112407) (lf 123709085556881) (lf 16980484325) (lf 3449251)) (node (lf 15503532199) (lf 53332287234073) (lf 8389566565) (lf 15503532199)) (node (lf 97318390276241) (lf 53332690034719) (lf 115457101795695841518534718) (lf 97318390276241))))) (node (node (node (node (lf 1327250) (lf 3959840803) (lf 12913288357382577635358) (lf 9445881521099733975230)) (node (lf 14295474325) (lf 125358017413317) (lf 61029808365639) (lf 3457353)) (node (lf 14966595743) (lf 1008921229187940496) (lf 15906480301) (lf 3219847)) (node (lf 1035923583082487970) (lf 119311441764505) (lf 974951) (lf 1035923583082487970))) (node (node (lf 24740957888517) (lf 20938293272) (lf 106390194929471083827036192) (lf 3195139)) (node (lf 1677910037) (lf 99135754527523827993837576) (lf 57731273498697) (lf 3424597)) (node (lf 88521223381137) (lf 46734814781461) (lf 17114718383) (lf 117657945423896)) (node (lf 1044928033423917192) (lf 16846135515) (lf 8389615723) (lf 1044928033423917192))) (node (node (lf 10805715081) (lf 1423171021246398492) (lf 9445746397716005126304) (lf 3260687)) (node (lf 50031738724379) (lf 8560262138234951729288) (lf 128108474212521) (lf 3490145)) (node (lf 15235080355) (lf 103367511432038939215151126) (lf 1153052362061512880) (lf 2064508)) (node (lf 90673421238059478307651620) (lf 53332555767837) (lf 16846119099) (lf 90673421238059478307651620))) (node (node (lf 945840594210685075) (lf 17114325167) (lf 107598678076773038304280644) (lf 3457315)) (node (lf 103914654638235) (lf 15906480325) (lf 68726792478821) (lf 3211631)) (node (lf 125905692598437) (lf 53332287348809) (lf 111830139851395718072385586) (lf 125905692598437)) (node (lf 16040468655) (lf 139103322218701) (lf 1139548160517701820) (lf 16040468655)))) (node (node (node (lf 1122313) (lf 1540260) (lf 140202833862871) (lf 2105473)) (node (lf 47830836387863) (lf 56630687899719) (lf 131407277777063) (lf 3244363)) (node (lf 12819095703) (lf 5704933395) (lf 139104127393965) (lf 3441021)) (node (lf 3288670217) (lf 123709622493385) (lf 7986798679) (lf 3288670217))) (node (node (lf 94568470151309) (lf 94905178124558541550665754) (lf 141302345490653) (lf 3285391)) (node (lf 119307280507029) (lf 119310502125765) (lf 7047258185) (lf 3359063)) (node (lf 725166411895472272) (lf 102762974708232082422267924) (lf 16040960233) (lf 109962437656616)) (node (lf 32438613270563) (lf 14967070875) (lf 8523833435) (lf 32438613270563))) (node (node (lf 14027071633) (lf 139100906021037) (lf 6913040483) (lf 3277077)) (node (lf 981871590655615122) (lf 1794253) (lf 7449976939) (lf 3424613)) (node (lf 55528088969251) (lf 119311441649815) (lf 958563) (lf 123158724870216)) (node (lf 130303739076749) (lf 68725718556749) (lf 114852675792889672658419772) (lf 130303739076749))) (node (node (lf 15944596496389) (lf 55530505183301) (lf 107598678076773038304034852) (lf 3309881)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 68726792429613) (lf 3359091)) (node (lf 1368103) (lf 5973401625) (lf 2056419) (lf 1368103)) (node (lf 12819226791) (lf 121510330736797) (lf 70927023726655) (lf 12819226791)))) (node (node (node (lf 40134926016521) (lf 12819161239) (lf 1008928926708973726) (lf 8658067553)) (node (lf 10671562903) (lf 14362935495) (lf 9076870068535266394310) (lf 3178833)) (node (lf 1318945) (lf 14430150867) (lf 69826438291503) (lf 3359103)) (node (lf 97318121824393) (lf 1008925627905638600) (lf 16577781975) (lf 97318121824393))) (node (node (lf 1433745) (lf 1126004373065261226) (lf 141302345490593) (lf 3350935)) (node (lf 7969714099905612644488) (lf 128106595147913) (lf 15638257893) (lf 3490135)) (node (lf 1008894837687255184) (lf 119311307530437) (lf 17248919785) (lf 1523770)) (node (lf 837765199746654370) (lf 1810525) (lf 17114833147) (lf 837765199746654370))) (node (node (lf 1543675923) (lf 1135011022429847708) (lf 15504023779) (lf 3293463)) (node (lf 18143888236565) (lf 5436448837) (lf 15906726115) (lf 3359079)) (node (lf 55528357404677) (lf 9076770979996205891734) (lf 974931) (lf 126458199326806)) (node (lf 8707709976289488437388) (lf 139103322218715) (lf 114852675792886373586534460) (lf 8707709976289488437388))) (node (node (lf 86321931657363) (lf 55531042021381) (lf 130307497435301) (lf 3277119)) (node (lf 4228128799) (lf 1513254010118275088) (lf 16980484331) (lf 3375481)) (node (lf 127004935774371) (lf 5973385289) (lf 1024117) (lf 127004935774371)) (node (lf 97318524526761) (lf 9298154428528259072156) (lf 115457138711704186634616894) (lf 97318524526761)))) (node (node (node (lf 110512261243017) (lf 16510337174) (lf 70925010329633) (lf 17249050849)) (node (lf 14429642899) (lf 44535120453701) (lf 9076870068535266164902) (lf 3227987)) (node (lf 10625473221738958618640) (lf 14430134419) (lf 17114718443) (lf 3506559)) (node (lf 128104447385737) (lf 1794139) (lf 1056857) (lf 128104447385737))) (node (node (lf 5435957261) (lf 33539064438813) (lf 123709890896033) (lf 3547567)) (node (lf 972865490711117960) (lf 119310502109321) (lf 15638257833) (lf 3318163)) (node (lf 11208532131) (lf 990909030104334484) (lf 1153052362330144976) (lf 1753174)) (node (lf 1417261) (lf 68725718605909) (lf 17114816747) (lf 1417261))) (node (node (lf 10134659219) (lf 1432179320012783646) (lf 15504007331) (lf 3440925)) (node (lf 85835946946058649289785356) (lf 14027432133) (lf 15772442795) (lf 3506535)) (node (lf 11611185315) (lf 53332287348821) (lf 1007667) (lf 11611185315)) (node (lf 7449600047) (lf 139103053766813) (lf 139104127525053) (lf 7449600047))) (node (node (lf 14295408787) (lf 125907840344261) (lf 1062975421309026468) (lf 3227973)) (node (lf 6375596055) (lf 14027432081) (lf 15906676941) (lf 3473785)) (node (lf 11745419427) (lf 6510288921) (lf 8389566549) (lf 11745419427)) (node (lf 11879686313) (lf 69825498701911) (lf 141304358985919) (lf 11879686313))))) (node (node (node (node (lf 4630618117) (lf 3959840787) (lf 123710025195735) (lf 9445881521099197104318)) (node (lf 954848893111279762) (lf 125358554284229) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 10671579287) (lf 1728595) (lf 139104127590605) (lf 3375485)) (node (lf 1384489) (lf 123709622509769) (lf 974935) (lf 1384489))) (node (node (lf 42334217805837) (lf 1531963) (lf 106390194929469984315408416) (lf 3227907)) (node (lf 2214797335) (lf 99135754527527676485877768) (lf 57731273498665) (lf 3473749)) (node (lf 123705863938201) (lf 102762974726248130400632900) (lf 140203773485287) (lf 123155503644696)) (node (lf 1044931881915957384) (lf 14832853147) (lf 8389615707) (lf 1044931881915957384))) (node (node (lf 11879456905) (lf 12685107373) (lf 9445746397715736690848) (lf 3293455)) (node (lf 10404369013426501148690) (lf 8560262142083443769480) (lf 15638012073) (lf 3514795)) (node (lf 1017906985415508131) (lf 103367511405016791359471638) (lf 1153051262549885104) (lf 2080894)) (node (lf 90673421238057828838834188) (lf 68725987057741) (lf 2072701) (lf 90673421238057828838834188))) (node (node (lf 1220629) (lf 17114325151) (lf 107598678076773038304280612) (lf 3211559)) (node (lf 103914386186381) (lf 13758931085) (lf 59930565189677) (lf 3285391)) (node (lf 15369314469) (lf 6510288983) (lf 2056439) (lf 15369314469)) (node (lf 11745452199) (lf 123709890863261) (lf 1153060608667254972) (lf 11745452199)))) (node (node (node (lf 40133852209157) (lf 1540244) (lf 123710025162911) (lf 8658083965)) (node (lf 1252017190694215698) (lf 179226167279687) (lf 128108608413863) (lf 3260747)) (node (lf 14966579351) (lf 6107619411) (lf 9298226494919463764140) (lf 3473789)) (node (lf 97318121824421) (lf 123709622493337) (lf 17114783975) (lf 97318121824421))) (node (node (lf 112161730035853) (lf 94905178124558541550600218) (lf 123710025212065) (lf 3293443)) (node (lf 119307817394327) (lf 110514274869385) (lf 7047258153) (lf 3408215)) (node (lf 1008894837821505688) (lf 102762974726246480931749908) (lf 17248936173) (lf 126455112319016)) (node (lf 58827831877675) (lf 14698569883) (lf 8523833403) (lf 58827831877675))) (node (node (lf 14027202705) (lf 12684992669) (lf 7181475939) (lf 3211543)) (node (lf 981886983952629915) (lf 1925325) (lf 7449960547) (lf 3457381)) (node (lf 55528357404707) (lf 9076798002144061571270) (lf 958547) (lf 125357748158536)) (node (lf 8707709976289488486564) (lf 51132995575837) (lf 114852675792889672658288700) (lf 8707709976289488486564))) (node (node (lf 46731190542357) (lf 55531042054213) (lf 130307497681093) (lf 3359035)) (node (lf 8117414157133615890572) (lf 1712209) (lf 59930162339885) (lf 3391859)) (node (lf 56627600613411) (lf 53332287332425) (lf 2056403) (lf 56627600613411)) (node (lf 16040452263) (lf 139103053717661) (lf 69826438225983) (lf 16040452263)))) (node (node (node (lf 92919001391241) (lf 16577454247) (lf 1144037465621479582) (lf 17249067261)) (node (lf 118208171548823) (lf 15436677319) (lf 9076870068535266394278) (lf 3211601)) (node (lf 53328528793629) (lf 14698586323) (lf 1648378493627318318) (lf 3383707)) (node (lf 128104984289447) (lf 1008925627905638552) (lf 2023655) (lf 128104984289447))) (node (node (lf 1433759) (lf 1126004373065261210) (lf 123709890961617) (lf 3416479)) (node (lf 972865490711134356) (lf 119311039013061) (lf 128108608659657) (lf 3359067)) (node (lf 1335331) (lf 990910679573217476) (lf 15906709681) (lf 125356808634426)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 16980599019) (lf 1053937981860438178))) (node (node (lf 5570207763) (lf 1564735) (lf 15772459235) (lf 3408153)) (node (lf 33537319477269) (lf 6241787981) (lf 16846266603) (lf 3408231)) (node (lf 95119098552483) (lf 9076798002144061472918) (lf 974899) (lf 139653010145376)) (node (lf 7449468971) (lf 123709890977949) (lf 141304224768189) (lf 7449468971))) (node (node (lf 10268876947) (lf 11953868503918762827780) (lf 1062977070778040516) (lf 3350935)) (node (lf 6375612447) (lf 14027432137) (lf 15906726061) (lf 3408249)) (node (lf 11745435815) (lf 5973385241) (lf 958565) (lf 11745435815)) (node (lf 11879702701) (lf 1826911) (lf 115457138711704186097745982) (lf 11879702701)))) (node (node (node (lf 109961364504713) (lf 16510140566) (lf 106390194929471084095537232) (lf 141304291885280)) (node (lf 14429708439) (lf 44535120453641) (lf 9076870067985174806694) (lf 3277139)) (node (lf 88521357631641) (lf 14698569875) (lf 16040943791) (lf 1245208)) (node (lf 792726454291169416) (lf 104576584825608357357961242) (lf 13872528069060857757784) (lf 792726454291169416))) (node (node (lf 5435957257) (lf 68723570860077) (lf 9445746397716005191888) (lf 3162383)) (node (lf 1269787) (lf 8560262142083443769540) (lf 128108608430249) (lf 3375457)) (node (lf 11476967587) (lf 990910679573102740) (lf 1153052362330144944) (lf 1835104)) (node (lf 59926403964941) (lf 51133398294557) (lf 17114816731) (lf 59926403964941))) (node (node (lf 10403094675) (lf 12819325103) (lf 15772442787) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 16846250155) (lf 3539303)) (node (lf 125905692565667) (lf 48934106603593) (lf 811091) (lf 125905692565667)) (node (lf 11879702699) (lf 123709890928845) (lf 1153060609606910172) (lf 11879702699))) (node (node (lf 10537345173) (lf 125908377215173) (lf 1062977070777794724) (lf 3227975)) (node (lf 10805829787) (lf 15101206729) (lf 15906676909) (lf 3506553)) (node (lf 127005338427555) (lf 5973286937) (lf 7852564565) (lf 127005338427555)) (node (lf 11879686289) (lf 69825498701855) (lf 140203773386943) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c923adc27f066d 0x1d323aec36706fa 0x1d2a3a6c75306d6 0x1d363a6836706f2) (w 0xca6194854f0661 0x1d4e25e817b034d 0x1d7e09481210071 0x1c243b0c70b0ded)) (q (w 0x1d962c986008ec7 0x1a323b3c5a90b99 0x416586270de6 0x1dae38586a28ed3) (w 0x1db61ec83eb05a5 0x189a3b7c6eb0d9d 0x1902313c0010c52 0x401886250e0a))) (q (q (w 0x1dc60a084608c53 0x151a3b9c00302d5 0x130c10081a90092 0x1b5638b86d48eeb) (w 0x59c3ba47778d92 0x1de638587088eeb 0x7540e9813f0375 0x75631c86a88377)) (q (w 0x18e627f816908f1 0x108a014c02900a1 0x18d432446a98796 0x1bb42b246358062) (w 0x1bb61e885ce8c93 0x1dee03c83190671 0x1d2a3bec315069d 0xc5c2b9474b86da)))) (q (q (q (w 0x1c6c37d86b08eff 0x1e0618a83528d63 0x108a3c1c1610009 0x12e424b478587fa) (w 0xc642b9478788aa 0x1e2e37d86f88f13 0x8b238ac7170e29 0x1bec36c40bf817e)) (q (w 0x1c2438586c08db3 0x1b1c362478d8846 0x87c08680a08d8b 0x1c14345478f8436) (w 0x190601882cb0c82 0x2e23c8c083041d 0x1b323c9c0830722 0xc6403246cd8df6))) (q (q (w 0x1e5e3b586f68f2b 0x1cca3c9c7930e75 0x1dc107479983fa 0x1e7603e87948f37) (w 0xcc61e283710661 0xd843cfc3090659 0xb1416e82888f43 0x18c432a42c5858e)) (q (w 0x195618b83388c63 0x1b2a3d1c1590419 0x1d8436547a58e16 0x197e31e865e8d97) (w 0x78c3b0c1030071 0x1ea60b982188f4f 0x1eae36786eb0d4d 0x1eb622684a308d5))))) (q (q (q (q (w 0x11ea3d7c173043d 0x1bac38747b184fe 0x1a9437d865c8f67 0x1ed63bb848a8cbb) (w 0x17323dbc3190675 0xd523dcc5a309da 0x167a3ddc2930b2a 0x18de31b87bd8dee)) (q (w 0x8323dfc5b50bbd 0x5ec0d247c184a2 0xb9417185de8f87 0x58c0fe81a88f8b) (w 0x7f428185468f8f 0x1f2e27d84788f93 0x11e23e6c15d0f81 0x11da284c1690a12))) (q (q (w 0x56c0d247cf88aa 0x1f4e0fc81a68fa3 0x6a23eac1770071 0x1c1a3ebc1a7027a) (w 0x16e416947d98e2a 0x98c10e47db8b6e 0x1f7e1fe85f48fbb 0x167a3f0c4fb0e81)) (q (w 0x59c10847e38942 0x1f9e34582ca8fcb 0x8723f4c45908f1 0x1bec35247eb8b32) (w 0x1cfa3f6c70d0d4b 0x16bc1154127824e 0x17e42a885f68fdf 0xa9401f82a28bef)))) (q (q (q (w 0x17e61848344807f 0x1fc608583ad082d 0x133626684cf08c9 0x4be09780330269) (w 0x173209ac6fb0e19 0x113423344cf8b46 0xa4c1aa47f38aee 0x1a2416547f58132)) (q (w 0x115c23b46238c46 0x7e401c468989e6 0x146c22d84948fef 0x1fee27a853c8ff3) (w 0x12dc23d47fd8a3a 0xcda3ffc45504fe 0x12c01c48018502 0x1b9c33a4803820a))) (q (q (w 0x1c5c35646758c8a 0x1ee62bd87b88d5b 0x201623385590b99 0x165414984b70935) (w 0x26410f480788aa 0x174c2ac84669013 0x34608380d09017 0x1a3a406c16d0915)) (q (w 0x11f2316c2cb0c5a 0x5cc10d468f8502 0x20462638546901f 0xca2409c0990439) (w 0x9bc3cf481584de 0x20561b788148f3f 0x205e235855f0659 0x34240cc3c51029)))))) (q (q (q (q (q (w 0x2641aa40d180c2 0x207622684649037 0xb2a40fc5b50e8d 0x27410f468d8d1a) (w 0x22412b821c9043 0x209625a84789047 0xcaa413c1690425 0x1b2c3f947978f2e)) (q (w 0x5ec10d48298b3e 0x20b60ef81b89057 0x121a417c085041d 0x18f432c4831889a) (w 0xcf403e87828c7b 0x1b3e3d986ce8cb3 0x11923d9c119084d 0xa3424548338d9e))) (q (q (w 0x20de0b9878e906b 0x174c41cc7ed0655 0x9bc40e483b8afa 0x20f60b6821e903b) (w 0xcaa41fc55b0655 0x1192420c57d0786 0xd7c137832d0f56 0x1b3c23348438612)) (q (w 0x211e2b3821a908b 0x87c10e81ed0ec1 0xa9e17982a68ec3 0x212618a83830671) (w 0x212e19c82bd0679 0xb2a426c3150675 0xf2c2e746918d22 0x1c1a428c5a9109f)))) (q (q (q (w 0x105a429c48b0daa 0x21561aa83570636 0x215e2b385010bbd 0xa8c1a186ad0d01) (w 0x163c290849490b3 0x2176044834690b7 0x233ec6f30cf9 0x167a310c7030c42)) (q (w 0x69a42fc5870c2a 0x6da430c2010036 0x16642b9486389b6 0x4d609a85ce90cb) (w 0xd1a42dc45510b5 0x156c19348678612 0x1c2c38686a30b9e 0x1a8e37c86f70df6))) (q (q (w 0x181e30485670c0d 0x1bd2304c01700a1 0x1bee2cf83470d5a 0xe2434c0990175) (w 0x1d42435c26504ce 0x1cba396c72d0956 0x1cb639684b30952 0x1cbe12b85110be5)) (q (w 0x1f523a8c0910165 0x21b610e821b012a 0x17e231bc6370e11 0xc2419547098112) (w 0x21c604c835290df 0xc962af832508d5 0x17d21fac0d307e9 0xc0401448738b46))))) (q (q (q (q (w 0xdc41bb87268053 0x191637386448e4f 0x173a33ac6750061 0x157c19548758b46) (w 0xd442b5835690ef 0x13fc0b2847e86a3 0x18fc381866086af 0xd0a08ec031023a)) (q (w 0xc9a14ec41f053a 0x13fc23f4661864a 0xb7c174854290f3 0x21ee3b185ca85bf) (w 0xd4243ec01d0179 0x1bdc3f1487f8132 0x20e641c85ce8fc7 0x74e17482eb03a5))) (q (q (w 0x22062cc809f0439 0x220e1b083770e49 0x221630482eb005d 0x4d637c85a30269) (w 0x1b9237cc7150de9 0xb2c28b868b0e0a 0xa600c80288597 0x8d2345c5c30469)) (q (w 0x7dc01c42358366 0x1c5c32441f783fe 0x221e04e821c8c93 0x1e9a444c459028d) (w 0x1c5c33747a78096 0x19c633c86708cdf 0x44a312c6250001 0x19d412e488b80ba)))) (q (q (q (w 0x1916322803084bb 0x19d62ca82930929 0x1222446c83f0b9d 0x7ac431488f889a) (w 0x1eb62bb87ac90c7 0x1fca3d0c5790f41 0x185c3fe47f38946 0x218626388608ffb)) (q (w 0x217a198c5790661 0x153c192485f86ce 0x210e2bf8842864b 0x205a351c57d0d45) (w 0xd9414e48178afe 0x18ce3198000853b 0x2315c62b0001 0x18ec00540018c5e))) (q (q (w 0x18be32180308017 0xc231dc63f0061 0x192c02d40318c8e 0x18fe332813a80b7) (w 0xb6a09dc6630275 0x1a7c18942db8d26 0xc4e34e83128c87 0xe7a323c6b9073d)) (q (w 0x1b84268439f8d6e 0x134637184d08c97 0x1592331c6ef0ac9 0x1c5c09d45658de2) (w 0xe7e38b839e8277 0x1a12325c7170c95 0x1bac36d46658dd6 0x18fe375863e8d0b))))))) (q (q (q (q (q (q (w 0x1a1a16dc6eb05b5 0x1b1c35a46878d8e 0x16e385805a8d27 0x198a323c70b0c8d) (w 0x19e433546638e16 0x2e33c800a8cd7 0x189231dc7030c75 0x1c143f346258e0a)) (q (w 0x19fe379867e8cf3 0xc4a328c6f30ca1 0x1b9c31543138de6 0x635e80008c57) (w 0x196a018c6bd0061 0x19dc334465b8cee 0x19ce33b86728cd3 0x217a319c6770c65))) (q (q (w 0x15a424e46778aea 0x15bc19d44998932 0x1a762288648893b 0xa5a34fc4570ae5) (w 0x1ad61a883530b2a 0x1ade1b5837f0e49 0x1ade35b874b0e41 0x1ae6293845b09c1)) (q (w 0x18a235ec56f0671 0x15c41a741ab8356 0x83a314c293092a 0x1ba428b46c780f6) (w 0x13e416945178062 0x16e42f384f98a1a 0x114c09d450d8bc6 0xffc320413b835a)))) (q (q (q (w 0x5042b9445387f2 0x1b86226848a8db7 0xa46317867f0521 0x11aa317c58b0fbd) (w 0x1ac41a146e384de 0x16bc31746b18be2 0x87c0f681848dcf 0xf1419546eb843a)) (q (w 0x1baa377c37300de 0x1bc60b08005013a 0x434379c05d0141 0x119a381c21b043e) (w 0x1b4c235470582a2 0x1c5e3d286828e17 0x1c8617a86230d29 0x11da392c2530bc5))) (q (q (w 0x17d23a5c27d096e 0xedc19547df84b6 0xc9432447e78616 0x1f7a42fc14d08a2) (w 0x17d23efc5af07fe 0xe7a07ac0f501ee 0x3de18583b707f2 0xcaa448c6170e8d)) (q (w 0x1a7413c40d981b2 0x188c319867b040a 0xb5419446238d22 0x18743ab469d85ae) (w 0x94c39447578c2e 0xd14044821c9127 0x225e2868732912b 0xb4a44cc5870bf1))))) (q (q (q (q (w 0x13ec2ef489b8a02 0x227e1fb85f4913b 0x11f2450c4c10505 0xc2c19348a388b2) (w 0x9d40a98816914b 0x125a40bc7a50ed6 0x229e2cb845d0302 0x114431348a98976)) (q (w 0x16f430048ab8d1a 0x113c23248ad8a3a 0x16a412086ec915f 0x81c18686628ddb) (w 0x3cc07e84228cc7 0x22c6227870481e7 0x1c7a459c4550c71 0x1a9419348b58446))) (q (q (w 0x19c10748b78e1a 0x1c3435283289173 0x22f606280f69177 0x21ba45fc31f0ae5) (w 0xc743dd486f86c6 0x22dc2e747bb813a 0x23062be830b077a 0xc9a461c4590c71)) (q (w 0x12c4462c4650abe 0x13b438248c784de 0xf4445d86ec8e0b 0x18ca45dc57d00de) (w 0xc94348885f02a6 0x13942b18555061a 0x231c460832709d6 0x1c1c13784b1102a)))) (q (q (q (w 0x173c38686cd0d4a 0x217e1b783c30afa 0x23062c583fd0be1 0x13b43b7870f0b99) (w 0x14a4301470f8e0a 0x11ec2b8833a8a53 0x139c45848c984fe 0x127417186bc9163)) (q (w 0x232e1428336893b 0xa3e147867f0d19 0x19fe0b182470419 0x6da3fbc2010fed) (w 0x1f2a0dbc1e70286 0x115424d47cb8986 0x233e171847e919b 0x1062468c3150ae5))) (q (q (w 0x1eac19348d3820a 0x1aba46bc46511ab 0xcac1a188d98ed6 0x23761e288db8612) (w 0x1c6c1a1855b1181 0x121c36e86d90d26 0xa940c5848a8db3 0x1e94332868508d6)) (q (w 0x107a0c5c6af0d66 0xf642f1466587fa 0x11340c546dd8b72 0x794295418b894a) (w 0x121a0f2c5470a7a 0xf6419c48df8daa 0x238e22d857291c3 0x1a02472c315066d)))))) (q (q (q (q (q (w 0x1a0615184870daa 0xce2473c3090685 0xa0c23b48e98106 0x23b60b187c091d7) (w 0xd4442a81111101 0x23be171828890ab 0x84205ac2af0169 0x21ec2cf42af8106)) (q (w 0x23c62a9855910f7 0x23a328c651011d 0x464354405580aa 0x1e363c685ce91e7) (w 0x87a47ac5590b95 0x1dac19348f78112 0xa8a47dc6d711f3 0x1da238bc4650e2e))) (q (q (w 0x7a47ec4e5029a 0x13b439b48ff806a 0x13a42e647318e62 0x7f429f44e98b4a) (w 0x1cde25a885a8b9b 0x216e28d845b092d 0x19d628d845b0ce9 0x1f3a459c4b51165)) (q (w 0x40405c4901896a 0x25405d4903817a 0x188433d8276920b 0x188642287b884ef) (w 0x108a33dc44f1155 0x11921ddc3bb07f2 0x172a422c32d0abe 0x8f411648ab907e)))) (q (q (q (w 0x24260b0820c920f 0x242e0f481ed028d 0x1ac2486c5970309 0xff436c85590abe) (w 0xd96146858b06ca 0x213a358c15b0009 0xf2c3c646d98b46 0x68402381a48f1b)) (q (w 0x243e1e8886e909f 0x87a247c48f052d 0x146c24f49118302 0xe4419f491388b6) (w 0x41c05049158102 0x246600d81a8922f 0x14aa48dc01d0351 0x93c105491d89a6))) (q (q (w 0x1bb62be86ec923f 0x83c03dc07b0e51 0x1f400249218486 0x17e2492c3391247) (w 0xb94144492791b2 0x17e4052886e9253 0x1afc36086ad0ed6 0x15f441c40a58846)) (q (w 0x15f41e180a49073 0x249c42040a586d2 0xc2405280a9014e 0x1bc1e88838814b) (w 0x2a6124820e814f 0x1ca2052c3fd0149 0x162c05249278486 0xb961728546814b))))) (q (q (q (q (w 0x87a030c061122d 0x1844052491782f6 0x152c2e840a586d2 0x17419e45d18baa) (w 0x52410845d58632 0x86a496c0671257 0x2482497c17704ca 0xb8c14249218476)) (q (w 0x1742498c33b0672 0x9ac1da84650d9e 0x12499c33b0672 0x24de108893582b2) (w 0x15fc40e49398632 0x1a9436688c4903b 0x20ea49dc5d30e1a 0x20ee18483d100de))) (q (q (w 0x24f62e082630c05 0x24fe10f810d0435 0x20d6252844d1069 0xd62179c2f30849) (w 0x192a4a0c31d013a 0xc41b464b835e 0x1b8625286e0906f 0x250e22e8175092d)) (q (w 0x86a40cc06f1031 0x69212fc17704be 0x1b9a427c84f003e 0x12e4466494584ae) (w 0x251e3bc85ca919b 0xa3e1fe83f9051d 0xac61ac82b106a5 0x23321fcc26f0659)))) (q (q (q (w 0x119a4a4c17b0b2e 0x174a4a5c44d094a 0x114010494d8d9e 0x254647c8682929f) (w 0x22400680670171 0x7541a382a5065a 0x1b2436886ad0d0e 0x1134252826f08d6)) (q (w 0xd7c14683090afe 0xcb60a18184854b 0x240235cc5bd0d71 0x12ec33a490189f6) (w 0x25062cc89408ceb 0x2262410c5991041 0x11543a5489986c2 0x3de2d680f68e97))) (q (q (w 0x206a2d6c4551049 0x164c497481b8b32 0x2076252881c904b 0x22f209dc2050275) (w 0x15ec38245b38b66 0x214612088508e0b 0x23c23fac38b0fe9 0x15ec38748bd8a9a)) (q (w 0x231e2bf88c68e1f 0x2112455c57d1155 0x163415248458afe 0x1bc62cc86f0854b) (w 0x24ca478c57d1275 0x1a5417a492f8af6 0x107c02082d50c76 0x7742fc80fb0846)))))))) (q (q (q (q (q (q (q (w 0x1c44362829d0c5e 0xff438686a5064e 0xd7435683090b16 0x173c38387151182) (w 0xf0c2be86110b46 0x18ee2cc87f4853b 0x83a34ac1670de1 0x1fc05446f180fe)) (q (w 0x51c0f482688153 0x1a2a3fac93f0436 0x13cc23c468b89b2 0x11e417188a09267) (w 0x1de445548a188fa 0x9bc47848ab8ed6 0xc4374493b89da 0x17d40ee85f08063))) (q (q (w 0x1ba61e1832883bb 0x211613783751089 0x254e1e1837110f5 0x14fa4aac7630f71) (w 0xcaa170c54505c2 0x541534957860e 0x25662d1862e802b 0x142e0af850b0d1d)) (q (w 0x22aa347c14908cd 0x97c01c48ab80ce 0x92c106425f927e 0xa343da881c92b7) (w 0x8ec10647b5889a 0xaec142495d8292 0x257e19e833908e6 0x204a4b0c24b041d)))) (q (q (q (w 0x24410f48138b32 0x25960b387ca92c7 0xd0a4b3c0890691 0x172a0c5c28d0316) (w 0xc6400247ed8fda 0x3624b5c16112d3 0xa341a140d781ae 0x25b612986f081b3)) (q (w 0xb5e21182d70849 0xa124b7c6b1109d 0x25ba4b8c3370f8a 0x137c0a3496f8972) (w 0x25ce290849689bf 0x86211bc061046d 0x25de0b6897584ae 0x1e3a4bcc4f51135))) (q (q (w 0x11642b9497b8302 0x25fe14082d292fb 0x1d3a4c0c2f5083d 0x15ca4c1c4b3095e) (w 0x25fc23d4985863a 0x16f428e860a930f 0xce4156833c8c17 0x262e2de869e9313)) (q (w 0x1d562c285870ea9 0x149e293845b093d 0x154c2a484b10dc5 0x9bc1b783268aa7) (w 0x2f21b7c5550a92 0x6401c4549824a 0x152600c85488dc7 0x60c4c6c0950071))))) (q (q (q (q (w 0x263e435821b043a 0x25fa3e8c1730fa1 0x13c29f49918b7e 0xa24c9c53d009f) (w 0x1d4a014c1ff024a 0x9342f041ff8fee 0x26560928038849b 0x25c4cbc0170071)) (q (w 0x173204bc0b7017a 0x10c07645cd897a 0x26660bd82188087 0x201c4cdc1810009) (w 0x16fc16947bb8f76 0xe2c3dd499d8b7a 0x25ee001897a8f77 0x1fd24cfc5b711c5))) (q (q (w 0x26860bd845d02b2 0x27403287f11281 0x4943b047f1863a 0x17c24d2c0af1347) (w 0x7fa165c1dd0596 0x269e10f893f0162 0x824d4c17b0b2e 0x26ae05482690066)) (q (w 0xcc08180210165 0x26b614189008043 0x1e943b586611029 0x165c48849af84de) (w 0x26c620b83589223 0xb2e1dc83c70595 0x239a1dcc2e31359 0xedc33c43c787fa)))) (q (q (q (w 0xbca1dbc42305ae 0x95c10d42f38236 0x26b60bd85970c5e 0xa5425688cd0e81) (w 0x23dc1a248cd8e72 0x1ab438a89ad0ab6 0x1cf41fe817b0b2e 0x8443c18758935b)) (q (w 0x2ca4d9c5750aee 0x26d603f821d1356 0x87405981831355 0x1fc04c838b043e) (w 0x1ce24d5c597134a 0x19dc39d84b30722 0x1c6c349878b1132 0x22412b89590e3a))) (q (q (w 0xff4309821f0436 0x26e611d86f0936f 0x25b43a2873b053a 0x124ddc73f0e7a) (w 0x26ec1c889b50122 0x1cf44db81830302 0x1cac39f87451356 0x165c4b689a50e8e)) (q (w 0x26d603b80049357 0x26ee12589b7841e 0x9a24dec23b0415 0x26d410e89bb0042) (w 0xe2c10f89110306 0x1cd24dfc5970132 0x244412b89bb0dce 0x86a4e0c597043a)))))) (q (q (q (q (q (w 0x156c31782571336 0x27040448091068a 0xd6c4df873d07fa 0x1cfc3a386130b2e) (w 0x26da4cdc7150d5a 0x9724dfc0991222 0x1aa40ee81170236 0x26fc39e83fd12b2)) (q (w 0xf2c42888750476 0x266c3a285a30aea 0x1bfc38a87790d8a 0x1ca41ad86f50dee) (w 0x1cfc3a386131356 0xaf4480816a822f 0x84401080b304a2 0x8740818911041e))) (q (q (w 0x26ec13489b50b2e 0x87c10e89110306 0x12bc2cf41038b2e 0x1e0c108425d8aee) (w 0x40c04880ad10a3 0x1ccc121829c8207 0xe4431c873d0e76 0x128425987390716)) (q (w 0x40c3a285750b3e 0x45c12e874108aa 0x1cac39f87290c26 0x40e1ad89ab0e8e) (w 0x165c081817b134d 0x1914329808e8207 0x3d4020811c822f 0x4760ee8423083e)))) (q (q (q (w 0x932196c1e70659 0x4f44dd424d8b76 0x83c10680ad043e 0x4f410649598496) (w 0x87c10e81ed030a 0x4d42cf499b8132 0xe2c4cd872d0476 0x266e081835b0b32)) (q (w 0x1e2c1a1854f0b3d 0x1a4e38e871b0d26 0x113413788d508d5 0x19c4ab83588e37) (w 0x7b413480210222 0x256410f821d052e 0xd6c2cc80990716 0x19142d581dc8e3b))) (q (q (w 0x193c32980f70cf2 0x15408d80d505aa 0x107c195832701e6 0xff418488990846) (w 0x1ca41e2871d0e7a 0x1c5435680a312da 0x1b1437b876b0dea 0x12ac2bc859f0dfe)) (q (w 0xd6c30987430e56 0x108c06b811c81ab 0x1cf41fe830901af 0x168c1e1899b0b9e) (w 0x1de436280d50e8a 0x1bdc37f87150ed6 0x28c2bc859f0dea 0x12ac39f861306b6))))) (q (q (q (q (w 0x35608187430e56 0xd2400a8311022d 0x1bfc35686870686 0x203410c40158dea) (w 0x1435980910d0a 0x15342a781610686 0x5412e859f0e82 0x28c37387df04ae)) (q (w 0x14541fe828d0d26 0x56255861306ca 0xf2c2ba81350ced 0x92c394874501e7) (w 0x8ec00a87350492 0x1cf439c820f0422 0x1cec1c283910106 0xd6c30984ab01aa))) (q (q (w 0x40c3a1873f0e56 0x5cc00240d58e8e 0x2642cc821f0fe2 0x156c44f835881ef) (w 0x120c2cf4117860e 0x1c543c583430bee 0x46e35f86c30d5a 0x4d613481e3034d)) (q (w 0x2652241c7d50431 0x49405945ab823e 0xa3434945f7802e 0x25dc24546458952) (w 0xd0c2ad855f0bea 0x3da329c6ad0daa 0x15dc3ac40f780fe 0x85c09a46858aea)))) (q (q (q (w 0x2cc08f89a30906 0x18da08fc07f0bee 0x1f943a041358946 0xcac193806704de) (w 0x1bdc38a876b022e 0x1ca42cf83c50dea 0x1ce412b80f70952 0xe2c10e873b052e)) (q (w 0x3541ad8599070a 0x3de30981030e86 0x156c0b689750be9 0x1b543a083430dc2) (w 0x84437a81670d5a 0xa3432280830b3e 0xd6c39c83950952 0x131c08f41178e7a))) (q (q (w 0x19b208fc01d0152 0x1ac112808f0c62 0x1dac44c832b01f6 0x1afc360811b0d5a) (w 0x47c39483c50846 0xd6c05180b3022a 0x741fe8613030e 0x3ee1c8873b0612)) (q (w 0xcac0d2876b0fc5 0x141e2817302b2 0x19c03b807f0e52 0x7439d830901f6) (w 0x1cf41fe81170722 0x1d0c06a835b01ee 0x1f9207bc6130206 0x15dc39d87410106))))))) (q (q (q (q (q (q (w 0x2b449b40fb8af2 0x35407d80f70122 0x3de38a865281ab 0x40e312866702e1) (w 0xe206ac0d50e7d 0x67c08bc1f503f6 0x18dc2e7411b82ae 0x35606a8746823f)) (q (w 0x2e405b80450ec1 0x7d62cc809902af 0x7ee22684a70e09 0x1d1411d80f30e51) (w 0x1cf44b0820f0152 0x1cac25580d503ea 0xedc32740f38c26 0x198c05b808f022a))) (q (q (w 0x230424280890a26 0x1b143ef83c71132 0x1bdc37f86ad0e2a 0xdc42bc859f0dea) (w 0xff42d786130146 0x9fc3db8004811f 0x15ac44a421782c2 0x95c135833b060e)) (q (w 0x1c543d286e70f5a 0x97437a86f70d5a 0x52439c82170e82 0xd9c39d8211002a) (w 0x7d439e83fd011e 0x12ac06a80f30e6a 0x122a00ac6130e56 0x1bdc36a876b10ee)))) (q (q (q (w 0x15e41e2859f0dea 0x494394879306e2 0x98401c86e30176 0x1bac10e816d02fa) (w 0x1cac2558481043e 0x23e04c859900ce 0x1bdc1a9876b12ad 0xf14134859f0222)) (q (w 0x1cec0f683710af2 0x20c10f821d0e52 0xa2c14b808f00fe 0x3542cc809910aa) (w 0x184c39584ab0902 0x167a047c01500ce 0xf142bc83090f2e 0x1fc04187290e76))) (q (q (w 0x1cf4079c36700ce 0x12ac3098015011e 0xc8200ac73f0e56 0x24444da408f875e) (w 0x27021a1c09903ea 0x1ab438a83450112 0x1f843e743b787fa 0x97413584a10e82)) (q (w 0x1a8437a83270b3e 0x25b439483c5076e 0xc242bc83710c26 0x1dac36280d6878f) (w 0x1bd437b86ff0e2a 0x1bc4493873281af 0x35c12e87411166 0x168c1e1829d0476))))) (q (q (q (q (w 0x15e418483c70e8a 0xff430980a306e2 0x267c3b6833881af 0x9743c18740878f) (w 0xc1c18c83b70dea 0xd9c3098597078e 0x35c39d80830422 0x47427482ca876f)) (q (w 0x1bfc38a87790d8a 0x4762d186f50dee 0x12cc3a082170e71 0x85e1b3867704ba) (w 0x474165c24f0e65 0x1bdc3bc86d90e52 0xedc3a28575042e 0x20c108820f0476))) (q (q (w 0xff406b83670e76 0x1d0c30983430e7a 0x5406a80a30e56 0x26442a40158e7e) (w 0x47618082c681af 0x3de356896701ed 0x1bd210bc63f0ac9 0x1343b040f781ee)) (q (w 0xb1c00280910176 0xede00e84c50fa2 0xff407bc0f70b3d 0x131c08e43c7851a) (w 0xd241468748823b 0xf1e25483c6890b 0x129e25c86b10f85 0x3de254828d01ed)))) (q (q (q (w 0x2e2242c5f90909 0x51a25cc0770122 0x203c22c87f50462 0x15fc3cf456582e6) (w 0x2643d780048c63 0xedc26382c48c7f 0xede0418936858b 0x5640b389691261)) (q (w 0x199e04186538422 0xb1439c4693803a 0xa6439e83fd01ee 0xdc430980fb0c7e) (w 0x12e43a1873f0e76 0x3ca162c0d5002a 0x5640d282110942 0x166439e800502e6))) (q (q (w 0x5406a84b9058a 0xf1a079c73f0c26 0x166406b42c58c26 0x1ce414b82c50e7a) (w 0x3543a180f3003a 0x1cec1b8801501f6 0x740ff40d78e7e 0x24fc37a859f119a)) (q (w 0x165c1a1817b135a 0x35439d837101ae 0x1cfc309801501f6 0x1a4c25c83b681af) (w 0x35400a80d701e7 0x3560338956802b 0x1d1a06bc2b5052d 0x9bc3d64015802a)))))) (q (q (q (q (q (w 0xad613a846a81f7 0xc34315864d00e5 0x2054193814d02a6 0x1ce137876b135e) (w 0x53625b84550a11 0x1ca15ac1530569 0x254415140738962 0xd0e1ec897e858b)) (q (w 0x11b21dbc7ad0e85 0x1ad21e3c4690a9a 0xc7404980b9003a 0x1e8c4db446980ee) (w 0x12c6251883088db 0x24c225bc0670415 0x2382284c21102ce 0x1dc108454d862e))) (q (q (w 0x1ffc4b5833a8c57 0x1fc48f463f84fe 0xdf439387228c9b 0x37601180dc8d27) (w 0xee644e83b91201 0x1ac61f883dd05a5 0x18d4229869b1301 0x19ce33986908c6b)) (q (w 0x6ea2a5c54b107d 0x74c17582df03d6 0xc7404e83528377 0x7ae27f854683a7) (w 0xb7e12381690419 0x1dac11d84b70651 0x1a6e0b087e8896f 0xcaa359c5971055)))) (q (q (q (w 0x1fca35fc30906c2 0x1b3e3dc84ed0d9e 0x362378c3bd0b9d 0x167a38ec30906be) (w 0x15a4270472386ea 0xf3c13983268e4f 0x1d6622e80048e93 0x125c14584a10df5)) (q (w 0x20f437046fb893e 0x165431447938daa 0x134628984d08c53 0x6823cbc0cf00c9) (w 0x246401c479f82e6 0x1923dbc4c70fee 0x6823e1c09b0192 0x131c3fb87b702ee))) (q (q (w 0x3c005870a8fa3 0x14aa005c02502aa 0x3e2a2854709ea 0x18c2144c7c50511) (w 0x21743c9435f86be 0x1a84385c28d0d5a 0x1182318c3090c62 0x140c126479389aa)) (q (w 0x1f562cc8808849b 0xa12197c55f065d 0x163c29342e785ce 0x1f762c987dc8a4f) (w 0x74a349c41b0d25 0x116428541d38b32 0x1f862c688348a17 0x1c7208ec01b0239))))) (q (q (q (q (w 0x15e435f471d8b1a 0x1f8e2cb898e8d7f 0xad236cc6110db1 0x15e439142b58afe) (w 0x1ed625287b48e47 0x823f4c5971341 0x16343224021821a 0x12162c684848c8b)) (q (w 0x254a3f8c57b1009 0x15fc38d47ff8c2a 0x2e138800a8e37 0x25ea138c5870df5) (w 0x16343da46fb8b2e 0x20162cb89168f6b 0x1ffa322c36b0c89 0x129438d47ff8afa))) (q (q (w 0x15960ad85648e37 0x1ca005c06d0015 0x18c047406d8afe 0x1ce275846480c7) (w 0x23e25484a30e9d 0x1d3e26387f70fad 0x18823ebc4571265 0x154a310c57b09da)) (q (w 0x1f822a9c1490ede 0x15ca404c6d502da 0x13f423b45c58b8a 0x1bce37987a8902b) (w 0x17ca286c2510a19 0x9ec169482b8a26 0x248a41ac3371063 0x59c23d88c908b2)))) (q (q (q (w 0x179223dc27f098a 0x1e1241ec5bb0496 0x743e3478586d2 0x20fe26385448f8f) (w 0x167a1dec3bd1149 0x21562bb84ad06d6 0x11923e3c4c70f8d 0xef433d846b11fa)) (q (w 0x8140d687ee877b 0x21de33d846a90bb 0x1bc62be85a70de1 0x6da278c4f10ba1) (w 0xf3427841b789b6 0x13c604e87ea879b 0x22561af88d90e39 0x37a01dc03b0521))) (q (q (w 0x5bc09d4291878a 0xc2c195413b8296 0x15cc1d483208297 0x22962308572913f) (w 0x23263e285070f9d 0x14f2466c1630419 0xb0a46ac4fd0982 0x13d435c48d98036)) (q (w 0xd6415882968d73 0x23864a080ca8563 0x204247ec6cb1039 0x15f448748118602) (w 0xea420c490f80de 0x24661d58418922f 0x68214fc29f05e9 0x64c410491f82b6))))))))) (q (q (q (q (q (q (q (q (w 0x20564bf8814924f 0x131c0b2827f10f1 0xc6018851882cb 0x86a43cc12b0029) (w 0x130c0d44933827a 0x644028493782ce 0x21ac09e816b031e 0x344127821d043e)) (q (w 0x3be2c980ed01de 0x10541d582d11149 0x22962df83b28323 0x2294305c60b05a5) (w 0x69c10a817b0322 0x12c02282bb04f6 0x1f0c04e81330736 0xce419e80050f2a))) (q (q (w 0x16ac3af893902b2 0x209410880e501d2 0x1160428593041e 0x1d02072c5bd11c5) (w 0x22d43954133876e 0xede08080a08577 0x24ba36dc99d0db5 0x128c276811f06b6)) (q (w 0x1d0c3a0844b0b0a 0x16f4072869f0ae6 0xb4c2ba85a90c2a 0x1d1439f87330e6a) (w 0x17442d4873081cb 0x214072469f8b9e 0xf8c1f783b50b26 0x92411d83ed07b6)))) (q (q (q (w 0x1a7a072c82f049e 0x1cfa34fc59f0ec6 0x1d543a2869f0c2a 0xa543a685270e5a) (w 0x4f4435878f0a92 0x144d985931266 0x21410889390f06 0x8ec1f183ef076a)) (q (w 0xc54417824f0492 0x39416983330632 0x1cd2072c3ed07b6 0xcce3a28733047e) (w 0x15ca068c0d101d9 0xfb619e898b1322 0x24cc13285ab0575 0xb74077804502d6))) (q (q (w 0x3941738285059a 0x83c12782490b26 0x282077c0850422 0x87c18a83350a92) (w 0x4f436d826710d6 0x21410880031266 0x10a050c27b0b26 0x10e10f81a700c2)) (q (w 0x1e5445282150c15 0x63c0c8805101ce 0xe3415b804302f6 0xe41c18391057a) (w 0x24e43e1833912be 0x5ac0028825008a 0x394077827b0142 0x844107824f0b26))))) (q (q (q (q (w 0xc641f64043810a 0x10c0b08471000a 0x164c042821101ca 0x269406880b28087) (w 0x83c127816a808b 0xcf418c87831272 0x21410880e50086 0x113430a870e8143)) (q (w 0x1cac3a1873f0b52 0x1d1439987350e82 0xac16985270e5a 0xe3c48a8045052a) (w 0x21ac10f878f0162 0x1e0c0508933027a 0xc5418c83171272 0x93c021833d067e))) (q (q (w 0x84411d824904a6 0x2142c980e5041e 0x1ccc0a8872a8057 0x13b43f840438e82) (w 0x1cd42768766808b 0x2863a087450e66 0x46a068c4c303d5 0x185408f40e582e6)) (q (w 0x1f449a40e78796 0xb34168850e81df 0x7ae4a2873c8323 0x178a13dc0830575) (w 0x3bc13d42b78b76 0x9ee307874481df 0x17ca15ec58f12e5 0x75e12c822b03ae)))) (q (q (q (w 0x7a611881e90369 0xd22115c6cb078d 0x41448b423187fa 0xfb62ca88d0866b) (w 0x15f43b587791119 0xb241a682c288e3 0xd3604480ab001a 0xbd413c867d0d31)) (q (w 0xd3440287430946 0xaec25082a10e72 0x1bdc32b80a30b3e 0x243c39e869d05de) (w 0xf413586ef0aaa 0x1c23886c1084e 0x173c389865f01c6 0xca408c857d0a96))) (q (q (w 0x1e037837307a2 0x164055829f068d 0x1a5c35d80c7080a 0x169434886790cb6) (w 0xf416c85510ab6 0x1b6437885cf01f2 0x1c3414880e30dda 0x1c35586a50cbe)) (q (w 0x195c36084270d52 0x1bc2be84710d5e 0x1e08c837307a2 0x150201ec1690c99) (w 0x2424002405983c2 0x92439440c78d8e 0x9e6361878481f3 0xa7e39484f50d61)))))) (q (q (q (q (q (w 0xca2150c249018d 0x172c388806f03aa 0x93c06342d987a2 0xbd627c8732818f) (w 0x237a1a3c5bd0a51 0x1f4284434d8a22 0x13e60b088a0880b 0x149e3f087771295)) (q (w 0x6aa294c4ed1299 0x8b43f780c10186 0x14a40fd40c18b5e 0x24c1aa41ab8af6) (w 0x1bc43464093863a 0x6920fdc4e9079a 0x119a116c01d097e 0x7d21aac575117a))) (q (q (w 0x13a604283cd870a 0x1cf42c3802b0029 0x61c15d841b09d2 0x160c00a82ba8057) (w 0x13a620d81870e8e 0x1e6c32689330009 0xa4127859310d6 0xa639c84e9116a)) (q (w 0xdbc35385530c99 0x28c03686f704ba 0xf0c1b8861501a6 0xa406387410576) (w 0x1d14015873b030e 0x19412b80be8053 0xc74443866f00db 0x14383873d0122)))) (q (q (q (w 0x173c2c085570b0e 0x8442d4811f02c2 0x1fc05487350666 0x18542ba84b3116a) (w 0xac39d83c306e2 0xa439984ed0e82 0x1eec3a140bf8e8a 0x47c33b85850e7a)) (q (w 0x15d42e7870d0f16 0xab42a440c78c2a 0x1d0c39b87e30f9e 0x31c2cd84ab002a) (w 0x1cec1e183710836 0x1ce426084e30056 0x1ccc2768741017e 0xa603f87450052))) (q (q (w 0xa42d480a90e69 0x61c15d87451372 0x9cc33982448053 0x1de419387050ba2) (w 0x97437b876b0f4a 0x15442ad85a50b4e 0x2a625788bd0aea 0x1c34366868f0415)) (q (w 0x89c12480a90b96 0x22d403f857501a6 0xa430a84af117a 0xac39d83c306e2) (w 0xe2c39c40a98e8a 0x1b3439e88c703ea 0x1ffc38685870d4a 0x2a439a85a90b96))))) (q (q (q (q (w 0xdc430a8575095e 0x1d14015873b0786 0x2a645a807f0052 0x1cf410e831d00d9) (w 0x1ffc33b85810aae 0x1c343c587070cde 0xf0c30a85a90b96 0x64059406d8aea)) (q (w 0x1ce43a187e3024a 0x166c25984ab002a 0x584002809100da 0x1cd401e83330422) (w 0xac39d841b0e8a 0x1d0445a807f0052 0x1d8c2e840158152 0x1d0415080148053))) (q (q (w 0x1de440540158152 0x544022402b8f4a 0x1baa01ec7790f4a 0x20e2022c0030122) (w 0x1d42036c5510aaa 0x20c0fa40a980ee 0xf4435f40bf870a 0x4963528278818f)) (q (w 0x1efa113c3c50f65 0x11c437b42458c2e 0xc541c283388493 0x9e60b9891e849f) (w 0x131c2a2891d1021 0x21a2150c301006a 0x166443842ad8716 0x2ce02380b288e3)))) (q (q (q (w 0x14f20f8c1f10a55 0x12d43a144e989e6 0x14a63a98742896b 0x14aa14bc481052d) (w 0x120414c452b8902 0x115622a87428533 0x118222dc45b0e85 0x12043b844618902)) (q (w 0x124624887428a93 0x1d0a290c5210e85 0x126c3a14495892a 0x125e24b87428937) (w 0x1d0a24cc4990e85 0x12040c2449f893e 0x12ee25d8742830b 0x13222a5c5970e85))) (q (q (w 0x12fc3a144c98902 0x12f625e8742897f 0x1d0a2a8c5950e85 0x5ec3a145538b1e) (w 0x117622e874282f7 0x1d0a28dc51b0e85 0x148c3a1448d891a 0xa4e14987428a47)) (q (w 0x1d0a0c0c1810e85 0x124c3a1417582ea 0x5e60bc87428927 0x1d0a0c1c1830e85) (w 0x201c3a1417f82fe 0x160645387428aaf 0x1d0a2c7c8a90e85 0x120434a45958e96))))))) (q (q (q (q (q (q (w 0x166e48087428b2f 0x1d0a2d2c5ad0e85 0x19d43a145a790b6 0x79624081e48b57) (w 0x1d0a2d6c8b30e85 0x18ec3a145cf9226 0x18ee4b787428c17 0x1d0a196c4810659)) (q (w 0x26643a1464d900a 0x7fe0ff87428caf 0x1d0a2e6c5cd0e85 0x1bec3a1465b8f0e) (w 0x19d63f487428ce7 0x1d0a33ec9110e85 0x129c3a1414d829a 0x35e24080d6894f))) (q (q (w 0x1d0a347c9a90e85 0x18fc3a143b98772 0x1a564a487428c7f 0x1d0a34bc6b30e85) (w 0x12043c946998eb2 0x9c613887428d3b 0x1d0a34fc9430e85 0x120400746298c52)) (q (w 0x1aa63fc8742801f 0x1d0a358c8c90e85 0x120415846b38d72 0xaf615e87428563) (w 0x1d0a099c4810265 0xfb43a1422d845a 0x116240804487db 0x7c2150c4810541)))) (q (q (q (w 0x5ec24d41f18902 0x2362240c4bd0a96 0x26c2180c4c70602 0x166440d80990712) (w 0xade12582b68d73 0x108a35dc383069d 0x126207ac3ff01ea 0x8f406043ff82ea)) (q (w 0x4e00982a68183 0x86a127c083049d 0xa9e0c085810e5e 0x24f2116c17b0459) (w 0x152c2b946c18b26 0x30642e80c08d8f 0x16dc22d851b09c1 0x1bae3b688348db7))) (q (q (w 0x1262378c45912c9 0x148430046fb897a 0x169627d85a48e27 0x19ca049c2930125) (w 0x2b410f43ed87da 0x19ce1e8893a815b 0x15f41e887ed121d 0x1cbe22c80048e5b)) (q (w 0x2152398c60f10e9 0x1bda39bc60f12aa 0x199a01ec25d007a 0xe4431f4385870a) (w 0x1d0e49c83388c7f 0xeca02ec05d0c99 0x131c48d474b8696 0x1d461b580d88e9b))))) (q (q (q (q (w 0x126a3a9c06711b5 0x1baa24dc5510526 0x1d562b785b70b72 0x1fea3acc5070b29) (w 0xba4467475f8a36 0xe361c6873e8ec7 0x1cfa30cc6190e7d 0xf8439f461d8c3a)) (q (w 0xe3e1c7873e87c3 0x1cfa21cc4390e7d 0xfa439f44298852 0x4a6094873e87d3) (w 0x1cfa1f1c3e30e7d 0xf9439f461b8c36 0xf9e1f3873e87cb 0x1cfa1efc3df0e7d))) (q (q (w 0x10b439f42f985f2 0x1036206873e885b 0x1cfa204c4090e7d 0x104439f440b8816) (w 0x10d621a873e8823 0x1cfa207c40f0e7d 0x10bc39f442b8856 0xbfe17f873e885f)) (q (w 0x1cfa181c3030e7d 0x10dc39f42fb85f6 0x10f621e873e886f 0x1cfa218c4310e7d) (w 0xe1c39f43938726 0xe261c4873e870f 0x1cfa1c0c3810e7d 0x10ec39f44338866)))) (q (q (q (w 0xf4e1e9873e8877 0x1cfa1eac3d50e7d 0x101c39f43d787ae 0x48e091873e880f) (w 0x1cfa090c1210e7d 0x112439f412b8256 0x10fe21f873e8893 0x1cfa221c4430e7d)) (q (w 0x110439f4445888a 0x111e223873e8883 0x105a20ac41b0829 0x106c09744178836) (w 0xc1620d8304825f 0xfca1cdc41b0735 0x106c09843f38836 0xe5e20d83968263))) (q (q (w 0x187a1cac41b0729 0x130c1ab441b8836 0x187e1c6875486af 0x24a17bc2f711a9) (w 0x162c11840938716 0x3662c680d88463 0x1baa009c37b0025 0xb3440a458b871a)) (q (w 0xae2bd802a8dd7 0x75a050c3330141 0x162407b41d78b5e 0x18c62c6863081ef) (w 0x3022c6c58d0e15 0x15ec1de40c1847a 0x1c2e17f8546877b 0x162c30f84f50bbd)))))) (q (q (q (q (q (w 0x164420688ac8b17 0x110c026843e8e7f 0x1dc614986ba8eab 0x1dde17c83df087d) (w 0xa4c2d58831057d 0x16ae17f838d080e 0x1e162a281950931 0xeae1d583a90ae5)) (q (w 0x1a7a3c3c9230421 0xc5c00288310a36 0x18aa3c9c56b0632 0xbfc15f47b382ce) (w 0xa4c1c382be8f77 0x1f8e401843e8f9f 0x1fa62e881491379 0x18541e182490b3d))) (q (q (w 0x230a124c3710af2 0xec42b947ed8986 0xfac32c43af875e 0x16e44bf856f0fb6) (w 0x226c23e46598b6e 0x16dc2b6897f0cb2 0xa3446e46598b72 0x246439e844507fa)) (q (w 0x80c01988790d72 0x5f4247852b0a86 0x1dc00287f50302 0x1ce438f857906ea) (w 0x1f042eb88930e76 0x15bc2b68223041a 0x16e42db85bb0ace 0x61c03385830b6a)))) (q (q (q (w 0x9f416e881f0cb2 0x141c23c847d05c6 0x1caa13ec56d0fb6 0x84413e856d0f96) (w 0xb8e0bd865a84fb 0x1a540bd88210529 0x11f617c844888f3 0x612247c40f0889)) (q (w 0xe2420c4659827a 0xcc17d84450892 0xd4295854285f7 0x159c02282ba8cb7) (w 0x1caa35cc005030e 0x1ae613e86b902ce 0x33a3e5c16704f9 0x1dc032821d0042))) (q (q (w 0x1f2c15d809112da 0x15bc00286b90b2a 0xb4c27d85bb0ace 0x9f40b085b70b72) (w 0x154418a877084fb 0x154c389459587ee 0x13a628d84e88d73 0xa4c35d84bb0b55)) (q (w 0x1d6a2d5c3150aa2 0x261a35dc31707a6 0xeb420b47138fae 0x1d6e04c8760882f) (w 0x1dc61ea83e505a5 0x1c2a171c54b05c5 0xbfc163470b898e 0x1fbe2c388548f97))))) (q (q (q (q (w 0x22723f8c54b12c5 0x101c21f47f984fa 0x201637c85f08ff7 0x1812403c1f70a85) (w 0x112c363480b8b26 0x20562bb84670fe6 0x17ca1a7c40d069d 0x7f40d045f38c1e)) (q (w 0x206e0b1817b097a 0x2096291852104d1 0x20d606180c50ed1 0xdac30983fd01ed) (w 0x1d9e11f876690b7 0x78c0ef8727068d 0x1c9e0a487d0868f 0x1ae2150c2010541))) (q (q (w 0x92c2f048698812 0xb7429e487184fa 0xf74392447788ee 0x221e09480388e4b) (w 0x129a3ddc4c70f75 0x177a253c64d0122 0x1f0c01c488d87c2 0x1d604880750bee)) (q (w 0x17de3b587a51189 0xc943e1c14f0ed1 0xca4185830d00e2 0x15fc3b587a5064e) (w 0x12f40bd85a6864b 0xefc1e786908b4f 0x2403583270c66 0xf1c457855f08a2)))) (q (q (q (w 0x9bc2bf8465108a 0x1f0a004c375095a 0x7fa1dfc4ef09ce 0x1f4a0ffc17b127e) (w 0x1fa41aa43cf82f2 0x131c17f82c888a3 0x76c26680308f87 0x1f84243803f01fa)) (q (w 0x1e94343871d10ce 0x1bdc37f86ad0daa 0x1134137857f0dea 0xe34142403f851a) (w 0xc03e8925067a 0x131626287b081fb 0x18541bc84ad023d 0x9d419782b4899b))) (q (q (w 0xbe4141432f80e2 0x1f4e1bc859e8507 0x1792020c041083d 0xe4405e441f89f6) (w 0x92c39a47e9803a 0x1060208422908b 0x1cd244dc1750009 0x5439448a781f2)) (q (w 0x22a617f853c802b 0x106243ec39310f9 0xb3417c84450222 0x22be17f8448915b) (w 0x106422248b3871a 0x110c17f8398917b 0x5d424d48c3888a 0x21ac302417588ba)))))))) (q (q (q (q (q (q (q (w 0x4ac0918038918b 0xc542c8834e918f 0xe8420a434f8702 0x167c37c86e6882b) (w 0x741c980ba8df3 0x9b427787169193 0x22164428448919f 0x6e2468c38f01e5)) (q (w 0x25410c82610fae 0x9e40ef87f703fa 0x7f60b9815b1112 0x69246ac4a90e71) (w 0x1e520d2c17302b2 0x1f7406748d980f2 0x250408483ad082e 0x26418e807500ca))) (q (q (w 0xa5c00281f50712 0x26d40bb81f50716 0x1ebc326821f0fd6 0x1d639e85990132) (w 0x5c18ec12b0175 0x8a42ae822e875b 0x741c987ca8453 0x15763348690845f)) (q (w 0x2f444280eb0891 0x146095801700a2 0x243403281090431 0x19600180370ad6) (w 0x86410e86590a95 0xe4371831c8cd3 0x23da10ac21503da 0xa2c14c88670a96)))) (q (q (q (w 0x1f2e1c481f4863b 0x12ec3eec295093d 0x8ba15ec2bd0a42 0x41c1d9422f898e) (w 0x117c26f8572820f 0xd8c276883a89bf 0x16e418b897086c7 0xe4c10a47eb87b2)) (q (w 0x131622c84c49077 0x126a0bac4bf02e9 0x126e0c0845d0976 0x221600181450f1d) (w 0x248c34e846f0679 0xf8430c888d110a 0x248a237c5930ae6 0x8440418885906e))) (q (q (w 0xc5418c856b126a 0x5b4447817a91bb 0x237e0808038911f 0xef2156c6e30559) (w 0x1ce2af830d00e6 0x105a1dec7830425 0x20c3f4410b8216 0x157e041833e882f)) (q (w 0x1cfa35dc38d0d75 0xe0419c473f8c36 0x131c29f47e9862a 0x94c41748e38f32) (w 0x56c262482f8e76 0x16e4418833c82b7 0x67a262c56f0b6e 0x6960b981a50a76))))) (q (q (q (q (w 0x95c2cc86e70e79 0x2ac04487a90f5e 0x18f415d81a5001a 0x167c37a87010e2a) (w 0x160c2bb860d0946 0x69638f837d0232 0x18740d2845d07d9 0x1f407780051122)) (q (w 0x175c39480670106 0x8420d2c82f108a 0xc542cc85730282 0x152c2c787dc8283) (w 0xaea1f6c45d0302 0x237406c87390722 0x9ac19f833d060e 0x230428883ed0266))) (q (q (w 0x167c37a86ad0e2a 0x16bc2c1857708c6 0x117639e836707fa 0x12bc25186750e55) (w 0x167c365845c8a77 0x50439e83670a76 0x50649585830aee 0x95c25186970e55)) (q (w 0xd9c317859f04ba 0x1b2438a85830aee 0x1f4a22ec7a50dee 0x212439c853b895a) (w 0x1e9437b845d0e7a 0xcf222ec5830aee 0x112c3c4458f92d2 0x4cc23580050a96)))) (q (q (q (w 0x1174231858f04d6 0x7fa22ec5770b5e 0x1cac2a588dd1096 0x12b425784a30e72) (w 0x185c495814108ba 0x69430688910c3a 0x175c2ed88450496 0x250408587948283)) (q (w 0xa5c022839b013a 0x15a422c8455000a 0x86402c86688217 0x1442c809105de) (w 0x95c23981610a9e 0x17d4288821101ee 0xa341fe83650c8a 0x15cc2cc873d0736))) (q (q (w 0x1ce4259810b0d8e 0xcf41ad826b04fe 0x1f9439585830672 0x16418c885080b3) (w 0x224430e86170b5e 0x88c39540598c1a 0x1c7c00286f10217 0x211402c808300fa)) (q (w 0x1d042ec85d70bb6 0x253c05c40598282 0x13c18240b9816e 0x50617f8282809f) (w 0x3820d2c121110d 0x53c27781c3106a 0x1dbc07d881d02aa 0xca435586a70cbe)))))) (q (q (q (q (q (w 0x20d2141c26f06ea 0x8f42d7890710ba 0x12b4137832486cb 0x19e2192c4ef09ce) (w 0x146401886e507f6 0x1b8424381db08a6 0x7640b84031889a 0xc34185876882e3)) (q (w 0xe043be41d9864e 0xfee3ed888c8617 0xd24187808d0c81 0x125a046c28d01b2) (w 0x36643181b503ce 0x79e34881370c65 0x9ac187c4bb0f9d 0xd2617f83c70fe6))) (q (q (w 0xc9a187c2ff061d 0x77431a435d86ba 0x23ec24340418082 0x172a229c28d0612) (w 0x18ea22ec3c30afa 0xee2231c47902f6 0xaac21f43b984fa 0x164420686190efa)) (q (w 0x162a155c3e111ca 0x9da235c2ff0ff6 0xd1644c83450622 0x1ee2239c8c7088d) (w 0x4d63078583026a 0x1cca23cc6390e65 0xda43c6415f82be 0x168c308811907fa)))) (q (q (q (w 0x1fe41a183b886d3 0x20142cf43438b36 0x11ce17f84728773 0x83a258c5850961) (w 0x1cca28cc20d01de 0x1d743dd44ff89fe 0x153e1ad86b70532 0x1cca286c50d0e65)) (q (w 0x187444e458f8f9a 0x5a60b487328baf 0x11da2ecc3a91029 0xe1c14c447789fa) (w 0x101c22144fd8592 0x94612887328bb7 0x1cca2fac2f1119d 0xc542354617904e))) (q (q (w 0x1bc449446b87c2 0x48c20c462f8656 0x20c459843f0a9a 0xbfc1c9861d07c2) (w 0x18d6463847c8c67 0x223231cc0830fd1 0x18ee3a285b512f2 0x71a322c0750e55)) (q (w 0xf8c3a14675835e 0x1a4619084de8cf3 0x12b413786a30e45 0x198437446a386ea) (w 0x19861e1876b0f4a 0x11463d288ab08a1 0x1cca0b1c1630e65 0x91c399415d82ba))))) (q (q (q (q (w 0x140e2818732848f 0x1cca282c5050e65 0x6f412a44f789ee 0x73e0e7873284ab) (w 0x6e20e8c1d10e65 0x6f40da41b9837a 0x80e0de8202836b 0x5aa016c1bd0059)) (q (w 0x6cc399416b837a 0x143e0de850e8367 0xba0e6c1cd0e65 0x72c399402f837a) (w 0x6c60d887328397 0x1cca365c7c90e65 0x6f441646e18f82 0x7de0fb87328dcb))) (q (q (w 0x1cca373c1bd10c5 0x23b4399467f8cfe 0x142e28587328dd3 0x1cca11ac2350e65) (w 0xb7c399411b8236 0x1d0e3e3873285bf 0x1cca0dbc1bd036d 0xd5c399416582ca)) (q (w 0x1d76466873286af 0x282021c1bd0085 0x6f419940a1837a 0x34606887328667) (w 0x1dca072c0e50e65 0x6f40c84773837a 0x7a60de81e88323 0x1cca2e6c5cd0e65)))) (q (q (q (w 0x16b4399414d829a 0x45e08b87328b5b 0x1cca3bec7ed0e65 0x93439947899036) (w 0x1e364038732849b 0x1420ddc1bb0e65 0x6f406c4051837a 0x6f63b9862a81b3)) (q (w 0xce2399c15d0009 0x5744b447bb92d2 0x1f1e123820c8f83 0x1cd2092c12510dd) (w 0x1ac19547c9848e 0x128c3c447cd861a 0x1f761ea82d28f9f 0x141e28383e50f7d))) (q (q (w 0x1ac11280010cd9 0x1f5a000c06f00e2 0x15c32142258986 0x2044494830080af) (w 0xcb432c81d08c87 0x1dcc2a4889e83a3 0xd8e12183628cdb 0x11221b4c24306d1)) (q (w 0xb3417c877711a6 0xaa19bc337050a 0xae0a884ed0486 0x1cac16987990375) (w 0x17842db85b90a1a 0x6ee111850304a2 0x140e128858f136d 0x6ee0dd850d8e3e))))))) (q (q (q (q (q (q (w 0x23d22c7c7990e15 0x1de43d2870509da 0x24e04980048e0b 0x1864446477382ea) (w 0x20c0b182108c33 0x5540a782768fdb 0xa5a13bc46708ca 0xaae1a783810556)) (q (w 0x1d9a1a7c39101e5 0x15d427684a30c6e 0x12bc01e46378b0a 0x6ee12681ba807b) (w 0x1984193815300e5 0x1ce3d2876b0786 0x54e0be81b11111 0x2f405b80171319))) (q (q (w 0xf8c394424d918e 0x19862a8877287c7 0x1ca22edc3d50bb5 0x49c39440818102) (w 0x1f6c17a85e0824f 0xbd644b83e507aa 0x112e225844d0901 0x5aa240c8690e8d)) (q (w 0x152c0418211054e 0x1be61b386f88ecf 0xd843a385930c61 0x1afc1e287288c63) (w 0x223b9c06700fe 0xa2415f4009864a 0x2e604880b88513 0x1caa192c0850e51)))) (q (q (q (w 0xa0c3a047db802a 0x9123fdc23b108a 0x912402c4f50856 0x1b040da480789ea) (w 0x1a4215ec2bd0302 0x17840f48003027e 0xb4430182bd065a 0xd1c3c686190e7e)) (q (w 0x20142a187f70b6a 0x104430e851d09ea 0xb020f4c59309ba 0xa6422b84c911de) (w 0x10a40f486b309c2 0x1fdc01c8047100e 0x20143fe8543068e 0x147439f861d0822))) (q (q (w 0x1d942da84f50c32 0x11e2da861d0a3a 0x18742eb85070fb9 0x11ba0f4c0470b6a) (w 0x16d439d82ab062e 0xe6432182ba8557 0x238445242bd8532 0xaf41c3831b052e)) (q (w 0x1dc401987bf12f2 0x187435c81e9008e 0x7a613183230b6a 0x7a439d82ab0c75) (w 0x111409587a7034a 0x171c43580350ee2 0x16d430e86b9008e 0x7a62da861d1016))))) (q (q (q (q (w 0x1c5a155c5931189 0x1134252857f04de 0x7a418182aa857b 0x9120f4c5b50c3a) (w 0x10244bc81e90852 0x1d5415541e983d2 0x14043b882d30812 0x7a402385b50c3a)) (q (w 0x7a41ea824483d3 0xaac02382d28557 0x11c1f28244808f 0x139c233404783d2) (w 0x12ec3af41e9889e 0x9d4311424585fe 0x912155c26f04e6 0x27c1a842458c3a))) (q (q (w 0x103c2ef84370583 0x1a0401c828d0e7a 0x160c30e85110a3e 0x9bc22685b709ea) (w 0xbbc023874706ea 0xa34162432d8606 0x10ac160873d0612 0xbbc1ba83b5086e)) (q (w 0xcb429f87f70bbe 0x15dc2db84f50c3a 0xe2404b42c184de 0x114c39e4097918e) (w 0x19c037871f012e 0x8ec42288930506 0x14442ef85e1076a 0x1b2c2a3853d03f2)))) (q (q (q (w 0x132c2c1861d0582 0x11342bb85b709ea 0x11c3a3837504de 0xb063e5873c812f) (w 0x1c6c141830900ce 0xed411d88451126 0x6ec2ef85e10086 0xdd43a085b70996)) (q (w 0x25c15d861d09ea 0x1d0404782970e72 0xa0e200839e812f 0xefc35082c5906a) (w 0x235c193814f09de 0x9bc22683090e36 0x1ac38f86450b5e 0x224c3fd806f00e2))) (q (q (w 0x177c2f083b5108a 0x13241ba81870376 0x15dc39d80970e72 0x13d42db83fb0e82) (w 0x23c30e82cf0996 0x4b204bc0470e8e 0x414196c7f70cb6 0x1dc430e847d087e)) (q (w 0xd1e17c8501008e 0x10cc15881010659 0x15bc2f3825303ca 0x187402387710bbe) (w 0x7c40f782208563 0xd2c3fb85430a56 0xd1c1588445081e 0x215c17c873d00ea)))))) (q (q (q (q (q (w 0x11c3b885e704a6 0xd1a158c5010c3a 0x21e417d432d8732 0xcb414382ed005a) (w 0x6ec12982b10682 0x1dc42f385830646 0x140417c81e50992 0x11c3a3809705a6)) (q (w 0x51c49142b18c3a 0x66c0cb86e50422 0xe3c09688bc832f 0xcb6023861d066e) (w 0xcb41278381068d 0x150c2958035006e 0x179c0dd8253032e 0xbe40f284c90ee2))) (q (q (w 0x22342dd856f0ada 0x140430e82b10e76 0x25e023809705a6 0x4cc2328155077d) (w 0x55622684a30aee 0x1fdc0cbc40f08e5 0x93e1c9870b03f2 0x9cc13a82c50555)) (q (w 0x4ca158c3090b5e 0xc241b083270f56 0x192410382b0858b 0x17ea196c3090b5e) (w 0x138402a851104b6 0x1abc38c813f068a 0x1004323864f0422 0x1afc3b4862500ce)))) (q (q (q (w 0x20d419686a10f9a 0x9d4002813708be 0xc240de82c504e6 0xa6c2c1873d06c2) (w 0x16bc265844d0aee 0x5bc10b40558086 0x65a0b7c205035a 0x204c3ea883b03da)) (q (w 0x15438f83930c3a 0x21142ef83b50376 0x1cec2db85e11126 0x11c3a387410c3a) (w 0x93c14c40558e3e 0x187438f8055045e 0x554062828280ab 0x1dbc10382050562))) (q (q (w 0x21bc35086a70c92 0x11342bb85830612 0x1902062c06f0b5e 0x942b1836504b2) (w 0x18bc0a580270046 0x19c432f876b01c6 0x45424386df0dae 0x103c14484470516)) (q (w 0x1fdc29e80f10a22 0x11c3a3870b098e 0x8ec2ef83b505fe 0xe1c037861d0bc2) (w 0xddc062873d0576 0x211444980550146 0x16dc2ef85e1076a 0x15dc0dd85830996))))) (q (q (q (q (w 0x1cec3a0844d0946 0x15602387470c3a 0x48c095875b0831 0x1c7c1c9847d087e) (w 0x215c263872b0446 0x154169877103ca 0x25c17f804712f2 0x11ac19a40558c3a)) (q (w 0x22cc1c6858b087e 0x25c17f805507c2 0x1e5a02ac0470c3a 0x244022856b00ca) (w 0xfa415d89b5000a 0xf8427c896510e2 0x18743fc877108ae 0x23aa02ac05509f6))) (q (q (w 0xf941f08771048a 0x1fe427d8455096a 0xa5204bc0550c3a 0x6d434f83ff0aa2) (w 0x77c0e582030496 0x146c36d853f1326 0x31630e8055048a 0x4fc0a1854b0fe9)) (q (w 0x3c6023805508b6 0xdd43b587a50011 0xaec4da80bc8013 0x2434182a9001a) (w 0x150c177843d086e 0x92c07881b503be 0x12b428d86db0376 0x91439c837504de)))) (q (q (q (w 0xfa439483b500aa 0x12f430e85b70bc2 0x16dc3a085e1018a 0x187404b80550e76) (w 0x31630e85b70bbe 0x3c617c87e308f9 0x1a5a09fc7a70d2d 0x15430e813f115a)) (q (w 0x1934101413f808e 0x12c09680370202 0x28c30e81bb00aa 0x1fdc247813e8287) (w 0xaec25e85470286 0x94c17c80550146 0xa1a09fc61d0bce 0xb407882ed0726))) (q (q (w 0xb617c820103f2 0x3c646382fb0405 0x127c25d88130529 0x148c0f181e10a7a) (w 0xbe402a802d01e2 0x179c12981bb10ae 0x4fc38f85df0ada 0x31416987710c3a)) (q (w 0x87a016c047012e 0x111417d8039021e 0x150c2468523118e 0x4fc38f802d0a8e) (w 0xb4c3b882f910ae 0x11c02a861d018a 0xaec1c78634805b 0x151c2a184bd0a46)))))))))) (q (q (q (q (q (w 0xf841fd82f900aa 0x25e30e8979005a 0x1064456810f0439 0xbe422484450702) (w 0xb41f083fb10ae 0x31602389790c3a 0x237a078c0370259 0x4fe10d821d0306)) (q (w 0x18741fd885700aa 0x1e9c4bc802d07c2 0xb604b80c50096 0x62a02ac0af0431) (w 0xa5439c849904de 0x205204bc73d0612 0xa2c47386af0f4a 0x1cf41b080970512))) (q (q (w 0x1cec2bb84af02a2 0x1952057c5830e82 0xea420380af0106 0x1cac02a843f07ee) (w 0x1fe446381f903c2 0x6ec3d380470e8e 0x14dc29c853309c6 0x16e430e83d50bbe)) (q (w 0x15ac10e4055805a 0x3fc08081050766 0x16e43928055025a 0x1e9c30e802d07aa) (w 0x1fdc085404b8096 0x177c29c84450816 0xb41ea85b90096 0x1c2410e40558c3a)))) (q (q (q (w 0x9a4364854b0d5a 0x5b40f083c70a4e 0x1cf439c809704de 0x1cec4c1857702a2) (w 0x1c7c1c783930e82 0x101c3fb872b00aa 0x11141ad83f70816 0x14cc29c85370892)) (q (w 0x6ec15b85df09c6 0xf543fc85b90096 0x1d1c2c1861d005a 0x1a64363404b808e) (w 0x205436486ad0e3a 0xfdc1d487390e7a 0x112422283930712 0x36c18683f880ab))) (q (q (w 0x6bc01381d90ed2 0x6340e281c9035a 0x1a1c0ea82a90022 0xf1c36986d10cd6) (w 0xbfc39c826f06ea 0x46257857705de 0x1da204bc5990eb5 0x36c0e381ad035e)) (q (w 0x1d24193807100d6 0x1b4433581d50f42 0x9bc1ba83c70da6 0x1da2035c3090aee) (w 0xc9c03880db0cea 0x2be1b083090f42 0x2bc15581af09a1 0x11340b78649040e))))) (q (q (w 0x1d2404487610a96 0x1ab433581d50bf2 0x1b2436986d10d9a 0x10fc1fb83a9102a) (w 0x1ac1b087390726 0x21e404b873d0612 0xe740de801100aa 0x138c39287290b06)) (q (w 0x16bc2bb823b0bbe 0x6ec3fc8043108a 0x16e42f1872b095e 0x1d1c30e802d07aa) (w 0x11808e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,382827960840986645),(3,38690238350582458104389657),(4,126034243351505880654127133),(5,2353017036080757964170407656497157),(7,633902076238757680472550391911),(8,9334809190153849667669),(9,99135754568056224639819793),(10,138544974995484),(16,7379557909382296707220),(20,13909421561056030588988),(21,1032479775533247787902085439517),(22,16980328544),(23,112160656171053),(24,3991994021428548795084740422148138633490120720),(29,5350015188124945465374),(30,316950433342806820876242493481),(31,62642425177159505764209241434991796297),(32,285878490699169172639626215711832827014510703389769758),(33,125355600224293),(34,1107977877578735719),(35,17114832992),(37,16979992672),(39,633897239908289924001361887329),(40,5192831711502435547876374994485293),(43,14757800630218742456341),(44,1157564206750867540),(45,126033542186047456325828627),(46,92918732972134),(48,117658147291287),(49,117661972979867),(50,9113448264571158691987),(53,1204381814968621839119880299126284405814099997),(54,316950433379659776628693106708),(57,69288544868722721246111340996063690793),(58,11342651478),(61,10000424988),(64,117108257234972),(70,3813588059840283505256000939225483782998138896),(71,125357748199527),(73,9076766468696775532646),(80,114857251049325899423842349),(82,4686035998007800537113),(83,2596457951152719667388187985289241),(84,87971199082632),(86,1108004816486080661),(89,6530868062156267618449),(90,534850852836411352306643288212),(92,7969894252137245999251),(95,14430150809),(96,6368991071057130144741433542836228),(99,12544348967910376710164),(104,9445764404414980104236),(106,102766479864342707608158293),(107,128106460422247),(108,609136625364710828609026965549),(110,703168077861741313346922250257),(114,761197957827592236),(115,2535603293493636227464836533420061),(119,14295539861),(120,788218455946100880),(121,118761551372441),(122,63477776523861256272513163484960849951),(123,316951037731938662395660656713),(124,12685107228),(125,13134545706773861965860),(126,68916889244808478203207776),(129,1697280620209132158980),(131,75566055071195379098968215),(133,1376281),(139,97318121750572),(141,6235747184072773926956),(142,972888033719558289),(143,2596457951153826611656295782744124),(144,88521357631584),(145,88521357598816),(146,21270224085809726688531402261012881428),(147,88520954478620),(148,88521223315552),(149,88520954880096),(151,88521156264033),(152,725166411895406689),(153,1603406818582233124),(154,314474553190458098379565531181),(157,15237474508084322050083),(159,1107989972743487590),(160,116562259910752),(166,1139536613295833132),(169,1031420532942463020),(170,881482220543392981820253773842),(171,1108004265857826964),(173,1031441426146468003),(174,11074297900),(175,125905155678252),(177,11342749740),(178,1031441426146467884),(180,15369281580),(181,1026913085091495981),(184,1324092927747874850),(186,968384432145981542),(188,96218610196582),(189,11342766182),(191,96218475946086),(192,11208515686),(193,11745419366),(194,783718705347706983),(200,1135037413527871533),(210,95668317429856),(213,309521885859327508242703425577),(216,96218744381484),(217,102815814148140),(219,131403116503085),(220,1053944579064422445),(221,17181941804),(222,1026913084286066733),(230,130303202009132),(231,8707709976289287110700),(232,584360897698986167643012915244),(233,122060287959187),(234,3514709),(235,7748657933629921552881087796363311),(238,115457138711704186634616879),(243,6014115999072938770436),(244,107598678072269438676475940),(245,115460311839918539968094267),(248,1144045712696664167),(250,118761685459092),(251,11879563308),(253,980563363789814064092149153837),(254,1044961018974068889),(255,135251272728678),(266,65289410710586955327021152),(274,129207985578148),(275,871548476862200095464048795673),(276,11584834534455803985946),(277,13909331477518141128740),(278,905316444841123942),(279,905332388095271008),(280,103367843486943064869093398),(282,9224227824150619906092),(283,75565759788165166951235735),(291,12685107244),(292,37783285762986250428973076),(294,7969777159096690180192),(296,16980090924),(298,1135011022429716525),(302,13872528069059850993705),(303,1107988324013097104),(312,334877398167313654503406095745029109334038),(315,484581366492113012503547196520682861469714),(316,1044961019443880099),(317,16912490623),(318,16980599013),(324,42540427933787177558455062218501857478),(327,38387305919409498479984711),(328,703179261901438377002587602964),(329,118210990497894),(331,13423403111),(332,14362927207),(334,4686035998007800537148),(335,139104127524892),(336,9445876990556903710823),(338,534836342184368728903346888740),(339,7748489605217978261790201287196774),(342,7933005270888458993817),(343,14295531673),(346,107598235323386772274356229),(347,140754468700347),(349,1376408),(350,267426182052135882470611034182),(352,84122572423254),(357,12684861484),(363,106390194929471083827011616),(364,21270183535851542844558601114628628505),(365,128452353245149422426816524),(367,15369461804),(368,1153052362061488304),(369,130857253019750),(370,9445777915215808602288),(371,125357748953229),(377,871548476862227118710610698257),(378,1153060605445013548),(379,1153052361860161737),(380,14027432032),(383,14027399264),(384,905332389907341457),(385,14026940512),(386,941364485729419361),(389,9076798001594171441248),(391,968384433957421152),(393,14647120165776485146642),(398,846815671745101294443485126741),(402,14295408668),(404,12544200349672429617172),(407,59157542118927522824338441170095153157),(408,12544222866020157857812),(409,138550947848237),(411,42540448161723792261379045764273602656),(417,9445872505103245181030),(420,881478295150072605618696093732),(422,124830408950359633001463878),(423,117111478624409),(426,7220854769332968556382571364810788),(427,125907236102188),(430,841834289141910140477302784068),(431,12544240881519320178708),(433,309521885785477477703784570905),(436,314474553190431069082333978649),(439,102763085447249917576388681),(448,119311441764448),(450,968391031296172185),(451,119311441666144),(452,119311441272928),(454,119311307448416),(455,119311307055200),(457,119310501748832),(458,977398781112287329),(459,977398781111894113),(461,977398780306587745),(469,135255098646747),(470,7969754632302258954336),(471,135255098613915),(475,963858841145106578),(476,2596462902913983753180694719479896),(477,871548477969045275582340005917),(478,125906699059346),(483,13134568226422339960868),(486,118211795427476),(487,1044931332159897702),(489,121510733455456),(490,139103053766752),(491,121510732996704),(495,121510330736736),(496,139103053717600),(497,121510329843740),(499,121509793472608),(500,139103053258848),(502,130856246337638),(505,8154442781860312612961),(506,9298154428528259072029),(514,7969952822025300287635),(515,122610245099616),(516,140202699612256),(517,122610244640864),(518,140202699579488),(519,122609976205408),(520,140202699120736),(522,1004424227301081185),(523,959377232891216025),(525,141304291885153),(527,1139548160047939772),(532,122610379333728),(533,122610379268192),(534,141302211256416),(535,122610378874976),(536,122610110832736),(538,141302210764896),(540,141302077005920),(541,121510598811744),(543,9445732885817342951520),(544,8191345279406278180960),(545,9445732885817342558304),(546,9445732885816805687392),(547,9445732883617782431840),(548,9445723876418527690848),(549,108862993375331),(552,69293716912888560483757500322508636245),(554,15369789542),(557,15772442726),(558,114852675792889672121458773),(560,1053967672365301863),(561,1031434277173264486),(564,8191327264455395582099),(566,12617851033),(568,999917878962176153),(569,77379443782593026330927200),(571,9445804950009323208909),(572,127558718603308),(573,1031443076219478185),(574,9445723876418326364256),(576,9445858986051112845408),(577,855776848537370768),(578,846815067318801235305653002262),(584,124807925784678),(585,131404995551334),(586,9076870068534930620518),(587,9076870068534930358374),(588,1071984267951915110),(589,118210990202982),(590,1130522268021661844),(595,1031417233669161062),(600,1612349146651205702),(602,15638241382),(603,126036567641260818130567229),(604,118757524660360),(605,15638012006),(606,15637749862),(607,128106594902118),(610,9335183025764078002324),(614,2535603293493636213954037919850556),(615,114852675801898521180602428),(623,9076856545637393793187),(628,9445791439210440949862),(632,14429962387),(635,15906725932),(638,574467049787523849988632010848),(639,15906676780),(641,16979796012),(642,15906480172),(644,7969952822025300287636),(645,1031441426414854188),(646,16978903064),(647,9298226494919463764013),(651,4095654622002202001424),(652,1745084),(653,16040943718),(656,17114718310),(657,16040452198),(659,287234733911822009344501006372),(660,96768365756518),(661,1144045712696524903),(669,113643749941746546550513737),(676,1053967672365326439),(677,2023526),(678,1139531116745236628),(679,7896089261993586647129),(681,17114783846),(683,1031442525658071142),(686,162185079373900),(687,990910679573102745),(690,9372054000859551703203),(704,130857454297190),(710,1022612825188114597891803856969),(711,9445795925763610640428),(714,968391031362732127),(715,125908511137895),(717,139103590449254),(722,139103590187110),(723,135255702184038),(725,968391031362732128),(726,15368765484),(729,124826276785104381853261853),(738,1108009767845642427),(742,9445804952204318916652),(743,1108014714238320742),(744,14020102025498287898684),(746,990909029164441747),(748,881488874063150874625057792036),(749,77380587494244644293967968),(761,115457101809208839960903742),(762,19275915559573570128121376235560943661),(763,8458052039456695282286245492465732),(764,103367511432038939215175702),(771,1153061708313116862),(772,62870636635070971071570060),(773,968389382095708262),(779,125906699059244),(781,17249067104),(782,17249050720),(783,1139548708729856096),(784,2596462903820161541497008299548708),(785,37726371519693595086924356438105571789191977779204),(787,218255339962372),(788,71939646556238516089069670),(789,11007107219),(790,220459195646028),(792,38084963802051399995957268),(793,76776124561917681362739296),(795,38690238377612853840928813),(796,990910129816936544),(798,3547417),(799,8449568162990792015974),(800,3911115109377417396240),(801,633894216708157554252724904081),(802,10268360744),(804,124826092412252981700476978),(805,1022575348745992497062811754541),(806,11342626918),(808,1787945546351304722),(809,972894630923542676),(810,990912329042010260),(811,104464947265638),(812,783718705347731559),(814,2793757),(815,3547421),(816,968384432145899622),(817,1032478869355459468289701797907),(818,871548477969045276132096270416),(819,972894630923542681),(820,855779597987651734),(822,340323245428457264944382016942497864671277),(823,3383611),(825,20771662145633012813227876524625338397),(827,1693422186348159063),(828,7969952799482426064992),(829,3726688208735562776580),(830,10939973734),(831,12550742060),(834,16913301621),(835,3514697),(836,129208187396292),(837,1067482317055295675),(838,217710416576588),(839,119308354265190),(841,116558433886297),(842,125907370319974),(843,12752068710),(844,15234908262),(845,129757943210147),(846,1067478471247413351),(849,316950433342806823076943700028),(850,3449173),(852,1108014716520284262),(854,3383639),(856,77380587633865029775368294),(858,8191327264458147430550),(859,117661167190105),(861,1031444725486919776),(862,1130524467246309524),(863,1531274456680013844),(866,3514721),(867,137454121795686),(870,3449189),(871,316951038063980059568843890724),(874,3383655),(876,114852638899398225428971549),(877,1139540463868788838),(878,1153060607526346940),(880,16979886124),(881,905319193217540233),(882,1053944579265749037),(883,131403116462125),(884,16979927084),(885,8634121187518869840077),(886,14020102025496744124445),(887,102762974748764479068282905),(888,139103590228131),(889,64684541873328628304117909),(892,2596462901704984092539427211427899),(893,1071965574308085862),(897,1108003167218630805),(898,8458081755156015600148533045731369),(901,9445795925764081000544),(903,2596457951153310035264936822022185),(905,8560320698775345209508),(906,3383679),(909,255046176864330879080394727460),(910,12618036868861838139465),(912,3911115112128210075664),(913,13872528069060052295753),(914,1153060609606770845),(915,110512261283877),(918,316950433490412298115232276505),(919,15369789586),(920,14020097521899197399100),(921,11074158636),(923,314474553264236059777560969261),(929,110512261242924),(932,841834289289466077568756719645),(933,619036518643420245669688066199),(934,905320293467455641),(935,905316444774056072),(936,103367511472574634396368969),(937,3022371219855687414002670165991494),(938,9445732885817342435424),(939,141304223744096),(940,1139536613565079654),(942,12617850924),(944,135250735972496),(945,1044961022464073892),(947,4259758152843170100037195720696874743544725549),(948,3911115109376611991556),(949,3416405),(950,139103926198485),(951,3481957),(953,12544475102785609326677),(954,1153051262348238993),(955,9445732883618118344800),(956,3416445),(957,990910679572750483),(958,125905424113708),(959,1126035161941237973),(960,9076798002144061595798),(961,15369281682),(962,633897239760607878970965303398),(963,14295531682),(964,11342233644),(965,3449209),(966,9445804952206936621100),(967,1108003167218630802),(968,14295728281),(969,70125556800993927917543526),(970,959351393092796563),(972,11879653420),(973,12617719955),(974,117108324352147),(975,1044931881915941027),(977,12617851043),(978,3416421),(980,104464947372182),(982,1603338098971279396),(983,135251272949910),(984,8560320698775009566884),(985,125905424031891),(986,32644797613785568709779494),(987,905319193955827870),(988,114852675801898520173576237),(989,990910679572824212),(990,15348267594957621887064),(992,117112149680172),(993,7969898771131109802080),(994,1153060609606656197),(995,12550701100),(996,12684050476),(997,118207768854624),(998,102762974726248130400198675),(999,92915779805228),(1000,110512261333150),(1001,113643749941746546751840329),(1002,14429765785),(1003,129208187396260),(1004,3137917),(1005,138549740183580),(1007,115457138711701986201788447),(1008,13208332683068834390054),(1010,15369314452),(1011,102762974748767778006278164),(1012,990910129816895584),(1013,77380587534778690275287240),(1014,117109331009580),(1015,1693423835414192201),(1016,91269733965926),(1017,1603340847884836900),(1018,76775866361528999201767587),(1019,11879653534),(1020,140754468774108),(1023,37783433399995283477897301),(1024,8449599696438547857613),(1025,122607426191521),(1028,15237762762653488046153),(1030,108205022599511867673821254),(1031,135252682285219),(1032,9445795925764081000593),(1033,14429962393),(1034,107603622263554153680511012),(1035,1032473428561955796012945801221),(1036,102762421346442267177754649),(1038,13134568225872584286281),(1039,16980598910),(1040,14429765779),(1041,16509296663),(1042,1076465326785544294),(1044,2596440618179518897985284561633316),(1045,945824880326280696911654346814),(1048,1053962173867958469),(1049,115154464449364470646194244),(1050,32039338390617948640468996),(1051,1108003167420047512),(1052,2596457951152867254853227287904276),(1053,7416451396979892887648),(1054,139104060407995),(1055,9445804936813304217769),(1056,102763306790159455309414420),(1057,267426484283635823224025587732),(1058,16980090938),(1059,16845881510),(1062,972895731307806868),(1063,8560190063046580011160),(1064,15369142418),(1065,115154538218325817017548838),(1066,13872528069059850985545),(1069,4685995468910360191049),(1070,94905362591999278646140963),(1071,2596457951153199336778950102188073),(1072,110512261349521),(1074,137454121836754),(1075,103367511405016791560798230),(1078,1107989973280432272),(1081,115457138711705835902058558),(1082,114852675801898521180471356),(1083,59152998829464836807049202854514540548),(1085,2596457951153826611658495611338840),(1086,7416352313939464454240),(1087,999917878962077849),(1088,14429962399),(1089,117657945448533),(1090,9076761971694687682709),(1093,67102393472023290715480211),(1095,108205096607172241304387685),(1096,17249050750),(1097,16980090908),(1098,31133566520765790011596820),(1100,1540282755446382614),(1101,92919940923494),(1104,8707894651365222940836),(1105,1062975419295498403),(1107,12684050460),(1108,9445804952208547586144),(1111,9445723876418057928800),(1112,107598678072269438676475945),(1113,9445723874768790487136),(1114,1245225),(1115,115154464377298079441371204),(1116,1540117),(1117,316950432235930107864447950873),(1119,1126035161941237907),(1120,115457138711704186097770583),(1121,633892403614634591978979000416),(1123,95668317397088),(1124,7416352313939464470624),(1125,68916889258320926755881160),(1128,117109331009632),(1130,13422633063),(1131,19275996696640531701791573239889805380),(1132,959351393294139539),(1133,2393611563733162676467502080901140),(1134,14295916713),(1137,9445804952206466949164),(1138,990910679707459780),(1139,103367511432038939215175750),(1140,990910679573217433),(1144,20771662155537440301522509057554415676),(1145,871548477895258300936769216537),(1148,126034796753829742013726788),(1150,13909331476968385454153),(1151,109962908074121),(1153,972864940955304072),(1154,972865491113812104),(1156,15369470115),(1157,1017918530891579555),(1168,80822493749293),(1169,14295515285),(1171,1049456922020061331),(1173,1212453),(1174,303125),(1175,294039359974751091526189386406822727663676),(1176,8412688192243150422164),(1177,135252682252451),(1178,11342749842),(1179,125905893925000),(1180,117112149713044),(1181,20771662145633012960815346511126167597),(1183,16510140575),(1184,122060220711059),(1187,126035239624324992524451932),(1194,113945981437187548292546605),(1197,16980074660),(1198,499749),(1200,16980074644),(1201,135251071541395),(1204,14295916706),(1212,16980484314),(1214,1126035162142490787),(1218,1126035161941205139),(1220,8117526774615044055188),(1222,95667780509840),(1227,783719254499467401),(1230,17114816716),(1242,10872889493),(1243,12617793689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2483340,get4 s2483340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2483340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742a28493034d 0x15625e82ff045e 0x152035c4ad00d5 0x1ac39c822f0532) (w 0x6ec025839d0e7a 0x177c27187250e52 0x16e42f188450476 0x4430e802d07aa)) (q (w 0x110c07f80ca80ab 0xc6c1c484690766 0x4421406b880e 0x226c0d04001889a) (w 0x1ce42568001097a 0x5240a7862b0e9a 0x61c035873d00aa 0x1fe43a0873b0022))) (q (q (w 0x1ca415b81bb0096 0xf542ef84e30e4a 0x1c7c01685b90c3a 0x18e431983368003) (w 0x1c7c0008317071e 0xb41ea87f9008e 0x152c3c740018c3a 0x23fc0dc401182f6)) (q (w 0x5cc2b48147033e 0x5240218005106e 0xc44081405585a2 0x17ac2f6875110ba) (w 0xa34258800b0a2a 0xaec008844b0a4e 0x1b5437b859f0446 0x1b243d2866f0d5a)))) (q (q (q (w 0x1ce42568055102a 0x160c2dc88450e7a 0x28c35b83170476 0x1d043a38577052a) (w 0xd43db82ba80ab 0x19542058209025a 0xbfc459838d087e 0xb3418b80fd00aa)) (q (w 0x6ec02580470ff2 0x138c3928729056e 0xf542dc85e30bbe 0x4051861d005a) (w 0x2054393873880ab 0x1ae3b587a506be 0xa842a281f10905 0x210c39c82ff098e))) (q (q (w 0xa2c044844b0c9a 0x1ac35788e70bf2 0xddc025858305a2 0x102c392872900de) (w 0x1cec39e83a90216 0x138c00080550e82 0xf543fc87470bbe 0x11c01685b90c3a)) (q (w 0x25e17f854480d7 0x12b434b8739104a 0x12c03584a10946 0x1d04085840b056e) (w 0x18741ea87f90002 0xa84078406b805a 0x3e263864d001e 0xedc030831f0765))))) (q (q (q (q (w 0x1ce417f800e815f 0x2bc3268895001f 0x12c03588c30576 0x1ca403787410146) (w 0x1cf42dc80010e4a 0xf543fc80470e76 0x1ae02a861d005a 0x128c2268843001d)) (q (w 0x177c271804b0c9a 0x1c94394806f0e82 0x1fe4023873b0e7a 0x15430e88c3015e) (w 0x4051806b07ee 0x42c01685b907aa 0x27c065400f8002 0x11e2cc83591282))) (q (q (w 0x274230864d0575 0x28c15b80cb0006 0xe1c14b84908007 0x27c08485db0442) (w 0xebc023800301fe 0x101c18d83b30b32 0x1c9415b8001001e 0xf543fc85b905a2)) (q (w 0x189a000c61d005a 0x158410382050016 0x2e1ef88008007 0x892007c173109d) (w 0x184c37c402d82ce 0x152c24d8092808f 0x1561ed87288097 0x1cf2035c3dd0e51)))) (q (q (q (w 0x1ec2025c29d0096 0x192a049c45902c2 0x7b424c40af89ce 0x2440ab40c58a46) (w 0x6409580bc81b7 0xf4c19c40198726 0x14f2078c317071e 0x10343a3404f809e)) (q (w 0x1bac2b8800a81fb 0x9fc260868905a6 0x1d1a07fc6bb071a 0xb3c37541038c36) (w 0x1bc08c80e2820b 0x4ae17c82e48213 0x37c07180251069 0x27c207835281bf))) (q (q (w 0x10243a3409f8b32 0x50e0d2872881c7 0xa5203cc0790171 0x2e603a86950682) (w 0x157a0a5c56b11d1 0x172447c414f871e 0xaf415188550d06 0xd84137828d007e)) (q (w 0x1d0439c8309011e 0x142201fc7450e7a 0x3cc46e88371246 0xb4c1d288ca82df) (w 0x2fc15d418b8ade 0x159400240bf830e 0x63623d84050a32 0xf7c20685fd0ea9)))))) (q (q (q (q (q (w 0x8cc0c582690072 0x5cc40784df1216 0x142420280ef000a 0x27c28c85670ada) (w 0x46a0c5c381062a 0x8cc0dc80390036 0x203c26f81471216 0x3bc03e800502e6)) (q (w 0x46e28c85670ada 0x58c16985c304a9 0x1274108867907a6 0x146430f811b0d7a) (w 0x2c4ce818c832f 0xe0404f81970316 0x1e22005c567062a 0x9542ba80e70b0a))) (q (q (w 0x16842da85c10e8a 0xdec39484ad0476 0x8cc3fa418b8e3e 0x159c2b68173101e) (w 0x1ce40c58740831b 0x6e408d800b0a16 0x24fc4858233133a 0x203c0c684df028e)) (q (w 0x1f4002883702e6 0x15b40778083010a 0x2e28c85670ade 0x1b6a042c37f0e71) (w 0x152c2d3411b89ea 0x63610088108317 0x1cc2068c79901a1 0x12f41e741978aea)))) (q (q (q (w 0x69e25a84e8834b 0x54a0d6c4c303f9 0xc64202415382be 0x6be1b9822682bf) (w 0x17ca0dac4bf0f25 0xe4c23941c58b46 0x7262bf8748838f 0x4fa0e5c5770a75)) (q (w 0x16c4057413f8a96 0x4261e28108815f 0x1cda0ecc57d03f5 0x12f43c241df8b0e) (w 0x19604d806483c3 0x118a02cc32300b1 0x15d409a409b8172 0x11e2c38046826b))) (q (q (w 0x47a073c57501cd 0x15f416c411f8aea 0x7962bf832e83c7 0x13320f8c2430ce5) (w 0x160c1dc41fb8aee 0x80e2bf88d683fb 0xc7207bc36b01ed 0x80432142058682)) (q (w 0x85e3bc84508403 0x1e02018c4a50061 0x17043a342218706 0x8ce2c98746844f) (w 0x1d1a122c5910e8d 0x16fc3a3424f8b7a 0x9d62a9874684a7 0x1d1a131c2630e8d))))) (q (q (q (q (w 0x14843a342838bfe 0xa8628e8746850f 0x1d1a151c5250e8d 0x99c3a342a98826) (w 0x996132874684cf 0x1d1a155c4110e8d 0x180c3a342b18c0e 0xaf63028746856f)) (q (w 0x1062162c6010e8d 0x17a429542cd8bd2 0x9a62f4826885b3 0x1ca2172c5e90835) (w 0xfc439440c98192 0x1fe03f872885db 0x1ca217dc3ef0e51 0x3ac39440e981d2))) (q (q (w 0xc361eb872881d7 0x1ca218ec3e70e51 0x4a4394431f87d2 0x48609087288253) (w 0x1ca2165c2cb0e51 0x34c06540ed81da 0x33e06980ce8197 0xba066c0d30199)) (q (w 0x34c097402f81a6 0x21e0698086825f 0xfca096c0d30259 0x34c098432d81a6) (w 0x34e06982548263 0x1e3212ac86104bd 0x1fdc41f425f89ee 0x131c0958300865f)))) (q (q (q (w 0x74410d43018fee 0x6c09584fc83a3 0xbfc01c87f70602 0xc34222412b898e) (w 0xc7416941298252 0xb12094c129088a 0x1c7439e43018a22 0xb4a19ac3f701fa)) (q (w 0x90c003406b80d6 0xcde03d8004800f 0x1760b5805d0009 0xd721a2c3f70579) (w 0xbb403543478612 0xbb6426873c80d7 0xf8a1a5c25305a5 0xcfa1a8c3b50056))) (q (q (w 0xada1a9c08107c6 0x15432a435984c6 0xd761e9865480ab 0xe416981ed0b9d) (w 0xbfc18182f9052a 0xbe625d88a883db 0x1ad21afc38b0531 0xe0412280fd0442)) (q (w 0xa1c37d4221862a 0xdce000874486cb 0x7c01982690de5 0x51c0d981b1033e) (w 0x3bc04185690b32 0x9a2019c79902e6 0x86c49f801f006a 0xcc0b9867f033e))))))) (q (q (q (q (q (q (w 0xce07780830f32 0x86c49f890b04d1 0x1ac428d804e8363 0x9f41a184fb096a) (w 0xbcc28b41b38002 0x1c541bc81fd03ba 0x1f4c37f86c50dea 0xb6a0eec5830c26)) (q (w 0x13bc1e4802704da 0xb6e430803884db 0x46a083c10f020d 0x150a06cc45b01b2) (w 0xb4a08dc50105fa 0xfd2179c253049e 0x98c06942fd874e 0x1140024343856e))) (q (q (w 0xe8c0c8848112fa 0xdee1198001074a 0x16a400c893b0e71 0x99419987350072) (w 0xadc162811104c6 0x9721bfc7450466 0x12bc2ba87050dee 0x1834307837e8733)) (q (w 0x161c1b084af0732 0x134c27b873d0e82 0x1cec3e584f309ae 0xc341f1807f05a6) (w 0x43a282e9076a 0x134c1a1851886ff 0xdec16983f509ae 0xba400081030466)))) (q (q (q (w 0xdee1f680048687 0x1d0405f81ab037a 0xb4427984d307ea 0x90c1a185a305d2) (w 0xed415d872b06fe 0x1cf20d5c0010e8a 0xe7e1ad836108e2 0x12ac1d4c4550d8d)) (q (w 0xf4c39d839f0b3e 0x143c1d083a50746 0x1c343c581ab05a6 0xd0c2c1860f032e) (w 0x15d417483b50486 0x1cac1bf80010e8a 0x85c3de41978576 0x2b422341ab8aea))) (q (q (w 0x14c44638211028a 0xb14132854908c2 0x8cc24082bd0ae6 0x43a2860d0c1e) (w 0x16140818480815b 0xe7c05681ab0b06 0xe941d183d30e76 0x1d0416984af0742)) (q (w 0x1cac0cb84ff09ee 0x138c1da80010e8a 0x47a056c2bb05d2 0x65e2c1860f0b46) (w 0xaac2a284d305b1 0x1210bc0370856 0x10b410b405f80be 0x6640ca805f0226))))) (q (q (q (q (w 0x48c01b824d120a 0x2543d486570432 0xbf4089405f815a 0x402f8429071e) (w 0x17e04a812305d2 0x932064c0c90009 0xfdc21488db00ce 0x1cec2bc80c90226)) (q (w 0xa341b5805f07c6 0x195c46487a90e72 0xed401b8123012a 0x17e05680750b0e) (w 0xb4a064c3ad0905 0x144436411389ee 0x10a416682330226 0xba421683a10856))) (q (q (w 0x17c3fb80750682 0x3cc1fa4051815a 0x2b41748001024e 0x7cc26c82d28227) (w 0x66622385310247 0x44c0cc852f0245 0x14402f87f705d2 0xaf2089c0ad02ee)) (q (w 0x167c306827b0466 0x15e443386ad0dea 0x211c08983d30e76 0x23542c3800102ee) (w 0x8bc39c828d06d6 0x1a5c03a83410532 0x17c064808900a2 0x7340d440c9815a)))) (q (q (q (w 0x3ac2238535005e 0x93418180170c12 0xba406488c70072 0x144056805f0fee) (w 0x5b43da8740805f 0x24dc0548935033e 0x1cec34b84e3002e 0x24d40cf405180ea)) (q (w 0x120c0bb80910162 0x10ec1c780510072 0xa641178739005e 0xd0402f87f70d2e) (w 0xb12017c0ad00ea 0x1c6c3a040518466 0x17e39d814902ce 0x6a429682f30589))) (q (q (w 0x99c01c87f7002e 0x251a058c23304ca 0x1d14064c6f70b46 0x2c4075c27b0e46) (w 0x1a3c46a873900be 0xe4c39d85790612 0xd6c2148439071e 0xba427183b50002)) (q (w 0xbc05680750b0e 0x3ae2bc80ea80bf 0x2c412683f70ea5 0xa34075810304ca) (w 0xa6411788d50e72 0x161c1a084e30002 0x2c603a83610af2 0x8b40c580b90a1d)))))) (q (q (q (q (q (w 0x439d80b10f12 0xbc05682e9076a 0x3cc056402f80be 0x49c05b40b180be) (w 0x141fa80770122 0x58c0ac81670322 0x402f80b1005e 0x1c7a017c0ad05d2)) (q (w 0x9ec2cf805f86ee 0x63c2a240778af2 0x121439e40b18326 0xcbc441821f0112) (w 0x10ac07e82ab0162 0x40c11982c507ee 0x1e9435686f700ee 0x128c3f985850d92))) (q (q (w 0x1d040c584d709a6 0x1cec0b181670a1e 0x2b417484e30002 0x5ba058c149005e) (w 0x10ac21480fd065e 0x134c15b82c504ce 0x8cc08180ad09ae 0x90c30786ce81d7)) (q (w 0x3ac089c7450e82 0xb4c279818b09ee 0x405883d307c6 0x2c60a480ad05d2) (w 0x682075c4a9032d 0x1ada091c4bd02f6 0x21cc2cf825709e2 0x1c1c38687150f16)))) (q (q (q (w 0x5be2d1860f0b96 0x1cea014c0290b3d 0x1d0439c815f1276 0x98c19987350b52) (w 0x8cc07e82b70a9e 0x1a141fb828502de 0x131c25085850002 0x8cc41b800482bf)) (q (w 0x3dc131418f8c1e 0xccc39c873d0d16 0xed40c780290476 0x161417482d309c6) (w 0x168c307887a831f 0xed40c780fd0323 0x16141d083f709c6 0x63c042871e831f))) (q (q (w 0x1284263815f031f 0x10b43a284e3076a 0x134c26b818b0852 0xb4c279868509ee) (w 0x4174802f0742 0x5bc0c7415f815a 0xa640ca82c7011e 0xaac087840f0432)) (q (w 0x57c2a287f70222 0x134c27b86850b0a 0x10a416984f30316 0xfdc21683a10856) (w 0x2b417484e3076a 0x23e000802f0e8a 0x183408180c90b3d 0x15d40c840c98aea))))) (q (q (q (q (w 0x326064805102bf 0x2192028c10300a1 0x9ac39d854f11ba 0x1b343c5846500ee) (w 0x1442d185cb0e1a 0x134c26a80c90b3a 0x1d142ba84e309ae 0x113425185850002)) (q (w 0x1cec02f80c882df 0x99c3e8873880bf 0x8cc3d282bd103a 0x5dc44782d90dae) (w 0x1444296852f0342 0xf4c3cc873b00be 0x5bc169850f074a 0x138c1da87410946))) (q (q (w 0xbc3a280b105d2 0x2b42c2808f0002 0x8e416c826280bf 0x9e40d086e702ee) (w 0x13cc27f84c30a66 0x1f441c3809e82df 0x1cf42548739031f 0x1c7c1bb872d0192)) (q (w 0x5bc02885a30c1e 0xc3439d820d01a6 0xe941d383a307a6 0x17c27f84f305a6) (w 0xba427183b50b0a 0xbc3a280b1015a 0x143a017c08f0002 0x48c3cc853305c6)))) (q (q (q (w 0x4058802f0316 0xb4a017c0ad05d2 0x14608182f30902 0x17e0b3850f02c5) (w 0xc2a047c23306b1 0xb12058c0fd048a 0xada064c0fd048a 0x231a0b7c23304ca)) (q (w 0x64600e8417034a 0x150c1d082cd0505 0x1e7a0c9c02f088e 0x564109419582b2) (w 0x125406482948333 0x6a614382b6834b 0x9b20e6c0fd0579 0x1fc10541f385e2))) (q (q (w 0x184c1b38664842f 0x1b1407a80408433 0x10637a87150dfe 0x24ca07ac8910375) (w 0x2f40b586e304ca 0x4fe132813e8377 0x86a0dbc1b70435 0x98c10e422d84ca)) (q (w 0x6401c426d8466 0x140a5893284f3 0xa0e0418211071e 0x118215ec09f0fa1) (w 0xb1e2b982b70542 0x2aa171c325041d 0x64c224400d801a 0x64e15581c68157)))))))) (q (q (q (q (q (q (q (w 0x178a047c227011d 0x141416942e99126 0xa8c12fc25f0f1a 0xbf613282b085e3) (w 0x83a185c5870e79 0xd66165834380fe 0xe4c457436b8576 0xe7e23e828486ff)) (q (w 0x163414383ed02d5 0x9bc1e386c90422 0x13b411984af02a2 0xc241b0874106d6) (w 0xaec03f87cb0e7a 0x2540dd821082d7 0x5ac39c8393016e 0xaec03f8233024e))) (q (q (w 0x22cc1cf416b86d6 0x1cec1f1838f029e 0xaec093810302d6 0x1d5c18f82e882d7) (w 0x1cac0b58745103e 0x60410a829682d7 0x204c43f89b504ce 0x64a0ddc7d503ea)) (q (w 0x90439a4193806e 0x93c15080c8863f 0x110c3aa812c8193 0xb4c12983d3020e) (w 0xc541c087770192 0xbd2083c0fd0442 0x744143412d84a2 0x1e3405582eb0546)))) (q (q (q (w 0x10ac21781f707ea 0x2ae11982ab01c6 0x94c13381ed0f19 0x8cc14382c50562) (w 0x18c449682a483a3 0x71c151878c83db 0x1ce20fbc2ff0326 0x2ac0e881f703da)) (q (w 0x2ae39d873d0b8e 0x744318892d0e35 0x2ac1c984290e72 0xd8418482bb015a) (w 0x2ae39d83d10e7a 0x2241f689b502ad 0x1ab419a85f9050e 0x15dc13783270d42))) (q (q (w 0xd8418485870466 0x231a056c3f70e7a 0x1ce417f837f05e2 0x7de15580e3015a) (w 0xbfc463803f027d 0x10fc221875505de 0x161c3a0857703ee 0xa1c12f413f8e7a)) (q (w 0xaac0718431066a 0x13dc282834a81c7 0x8cc14381d1058a 0x1c6c0c4848a83a3) (w 0x38c0e8844d051a 0xc9c35086ad0daa 0x4fc1c9873904de 0x171c15d85770156))))) (q (q (q (q (w 0x1cf41b083090b0e 0x12bc0b5873b07a2 0x85410f40ab8e82 0x17e439c8089043a) (w 0x8cc1fb82ab015a 0x2b639e83610b0e 0x9bc49d85590405 0xa8c17e40e389da)) (q (w 0xe4c056413f838e 0x1abc0718739027e 0xd8405582430056 0x1d04257873d0612) (w 0x5ac39d83d10576 0x3f41c481ba8057 0x2ac01583728157 0x6dc11c402b8576))) (q (q (w 0x8cc113808f04c6 0x99413c8284811f 0xf840a782830f8a 0x1ccc04780d3103e) (w 0x55c04a8091019a 0x20c3c8835d0422 0x5ac15d802b071e 0xe2015c1030466)) (q (w 0x12ec24b40ab84ce 0xae015872a815b 0x336093807f10f9 0xcda09fc2870b99) (w 0x58c165820b0f46 0xd920c4c02b02d7 0x12dc37b41b782f6 0x12b42bb859f0d46)))) (q (q (q (w 0x19120ddc37504de 0xd342a141c78b0e 0xfc19382ef0d42 0x1d414683410612) (w 0x23c4271813f089a 0x11b439a823b0b52 0x9bc1ba81c70f8e 0x61c3a68739095a)) (q (w 0x58c1e885c70aee 0x1e643a0873b0312 0x21a01fc1030056 0x1cf407e82111282) (w 0x58c14d8631052e 0x1e2439d871f00de 0x8740808444810f 0x1f4401782ab04ce))) (q (q (w 0x21c39c82ff0b1e 0x58c081803f0466 0xfe01587410312 0x1ce2043c1770459) (w 0x128c2568287012e 0x221204bc1030942 0x4fe10881018466 0x1a640ca80d701c9)) (q (w 0x27c4328005022e 0x1f400580b10702 0x234410888dd027e 0xfe015803f02c6) (w 0xfc3a287570259 0x7c42ad80e2807f 0x6da04fc3d10486 0x112c23286c90b1a)))))) (q (q (q (q (q (w 0x1ce414a84ad04de 0xd0411987410aee 0x1f42058c3610612 0x7425c89350326) (w 0xac03a80b10726 0x1d0401f84ed0e76 0x21b206bc3730206 0x20c126803504ca)) (q (w 0xac06b838f0466 0xb4c150853c81af 0x38e186831d005e 0x39609082ab1185) (w 0xa8c143812b00bd 0xcbc3e8870b0542 0xbfc07180e50fee 0xac39e80b1098e))) (q (q (w 0x1d0401f874509da 0x21a02fc0d70e76 0x99c44040878466 0xe418181288163) (w 0x32404381430162 0x17e015805f01fa 0x89c453823704d9 0x40c02f40c984c6)) (q (w 0x202410f405f8002 0xf1c03086c90c9a 0x1ce417384ad01da 0x52439e838d0286) (w 0x1fa419c808704d6 0xc9446e833d0422 0xac3a0874509da 0xf8c11980d7007e)))) (q (q (q (w 0x9b202fc00100be 0x1cd4071c08f00c2 0x1c7c39e83630b52 0x1f440e9893481cb) (w 0x25c04f8739070e 0x39407e80b10fee 0x1cec1b9871f06ee 0x35c01f802b0e82)) (q (w 0x38c069402b80be 0x17c06b803f0a32 0x17c06b81070056 0xae08180010056) (w 0x223a01fc2cb042d 0x22dc2e9405f8a22 0xa1c25e8544812f 0xf8c1928338813f))) (q (q (w 0xf1c135814e81af 0x13b40a887a506a2 0x39606583b281c7 0x26da076c2450399) (w 0x89c1318247046a 0x2641c5815681fb 0x1ce4420873d00ce 0x217c35285550b0e)) (q (w 0x1bb4120870d023e 0xdc430a83d10b52 0xc2c1cc4107895e 0x1cd413180fd1026) (w 0xf4430a8371020e 0x1f6c39587450e3e 0x8cc39d802b0e82 0x2c413282ac81fb))))) (q (q (q (q (w 0x16a43e441079026 0xd9c2c3803d023e 0x14641e6823b0e7a 0xf2c25786150106) (w 0x1f6c39587450e3e 0x42c07e802b0e82 0xba414f85e081fb 0x45e449881f1122)) (q (w 0x3f4094c8930685 0x140c07e412b8e3e 0x200c059412d8e3e 0xcb433e811b136a) (w 0x10541d080390132 0x5bc15b82c504ce 0x2ce119881f050e 0x46e1ad836705d9))) (q (q (w 0xadc16282670829 0x53e2ef876d0542 0x177c4bc86990755 0x207c14380b3058a) (w 0x5be44883230466 0x15241d188650e79 0x83427a89790ee6 0x5de2f085e3041e)) (q (w 0x1da43368301015d 0x1afc0e4821100e2 0x207c39e83090ee6 0xf143e6832301fa) (w 0x113401583710aee 0xaa407241898e82 0xe740c480b10636 0x6f427a85dd12f2)))) (q (q (q (w 0x5dc12588450466 0x3f4015881f1122 0x15cc167854881cb 0x6220c9c321065a) (w 0x8440c982d1073a 0x207c015873d0ee6 0x62619180fd037a 0x51410880d510c9)) (q (w 0x1f5413281850cb2 0x3942ef81891026 0x5bc0bb88450276 0x207c36486d103aa) (w 0x1d0411981bd0aee 0x224401583c506e2 0x17644bc40d581fa 0x2cc16285df09c6))) (q (q (w 0x2244119881f050e 0xe8c2a485728167 0x8a2072c19305a2 0x10740df88991046) (w 0x1bdc14880e10b3e 0x20d433786ad0cbe 0x4dc35086ab0ed6 0x84403389b50ee6)) (q (w 0xc8c2bb873d01ca 0x13bc2c283c506e2 0x197419540e18e82 0x219403380df060e) (w 0x5140ab8115026e 0xe2c0838265030a 0x38440980990faa 0x17842ef823b108a))))))) (q (q (q (q (q (q (w 0xad439c84e309de 0x2cc22680fb0fe6 0xf1444880d51162 0x15dc40f832306e2) (w 0x10c11981bd095e 0x3f438f812b025a 0xdea059c7410056 0x15243bf40d5850e)) (q (w 0x53c06fc4f512f2 0x2fc108805901aa 0x2cc39d80830f22 0x1c7c09681bd0466) (w 0x2ce07e881f0056 0x25e206ac2750351 0x2ca070c5e10dba 0x1ce2059c72b0216))) (q (q (w 0x3960b187430376 0x71c3a286150786 0x1fb439d40fd830e 0x47a07ec71f01fa) (w 0x161411d85a90796 0x1e243ae873502d6 0x1f3c1be86150cfe 0xac3a0874501fa)) (q (w 0xf0c0d540fd8166 0x17da083c73b0d26 0x3d407e411584e6 0xe44074833881eb) (w 0x3e410740e9882e 0x1ce400e81fe81fb 0x6ac25184ad04ea 0x185427683710786)))) (q (q (q (w 0x4ae0c381c70e8a 0x1e2c0e580e90e71 0x3f423680a10e1a 0x1fc095873b1272) (w 0x15dc07a8187038e 0x1d1430a80b30e82 0xcdc10540e98056 0x98c278880f126a)) (q (w 0x8fc19982330192 0x1f42064c7450476 0x1cf40a487390162 0x41c33b835506de) (w 0x1c7c39d83c306fa 0x24fc01c412b8c2a 0x7fc0bd87390036 0x21c09584a3095a))) (q (q (w 0x1a94366878b0466 0xf0c06485d10e1a 0x1d1430a84ed0e76 0x208416d82948193) (w 0x18dc0bd8365127e 0x84404388a7126a 0x3241928233041e 0x1854074871f06fa)) (q (w 0x3d401587410e8a 0x6c05540c98166 0x6e11981ff0d2e 0x2041c880551061) (w 0x5cc49f874e80ab 0x32608b80c88103 0x3a6164835f0585 0xb1a08bc18d0261))))) (q (q (q (q (w 0x20a2095c81f02b2 0x4b62bb84a30b0a 0x24ba00dc0870035 0x99c4cb41319272) (w 0x9d40ff8697010e 0x2443b080a8826f 0xd0414c80050402 0x25e408b40818102)) (q (w 0x105c1c8854d1206 0x1d208bc01d0106 0x224408b82330102 0x2cc00e80c90056) (w 0xf2c1b881aa80eb 0x1d1439d84ed0c2a 0x1d042518075069e 0x71c06480f50056))) (q (q (w 0x2cc09b80b3030e 0x63434e898480eb 0x1f4401c8195126a 0x207c26380b10fee) (w 0x2cc04382331122 0x108413383448103 0x1a9417780390d86 0xa6435f8289023a)) (q (w 0x21c040873d072e 0xc8c1e2806f0466 0xdf440f8119098e 0x32403a871f0056) (w 0x2aa08ec0b31122 0x37c043812b031a 0x8cc04088dd027e 0x207c448811d0e76)))) (q (q (q (w 0xa2040c0750166 0x13b412186150796 0x161404087450053 0x15dc06480f50946) (w 0x1d438f837d0e82 0x6e059801b0056 0x19141a0839503d9 0x1ce401587410646)) (q (w 0x1d605981870036 0x24d2040c92b0fe5 0x5b4119821112c6 0x20436486d50fc2) (w 0x13405440818106 0x66c0ce8543060a 0xa840278211126a 0x138c2ef83eb0eda))) (q (q (w 0x20c1c2873d0102 0x207c44880750e76 0xac00d87390e82 0x15dc014404d8166) (w 0xc1400b85288053 0x4443fb809f05c2 0x9d425e8287058a 0x207c448804d01aa)) (q (w 0x61c0e380290e8a 0x1d0425680c901ea 0xac00d873906f2 0x70408440178166) (w 0x1dbc07d84650386 0x9bc35586a70cbe 0x25e2026c44d1032 0x32c2ef88e50e96)))))) (q (q (q (q (q (w 0x117c03e87af0eda 0x2c443282111246 0x1fcc232814904d6 0x92c22684ad0aee) (w 0x914448881f01c2 0x2240064075862a 0x248c0b987af033e 0x33a006c06701de)) (q (w 0x2744a087950552 0x1fdc0068211126a 0x1d4369863d0162 0x384125871f048a) (w 0x4fa006c891103e 0x23203ac7f30292 0x12c400981db0062 0x1ab436a86870fc2))) (q (q (w 0x132c03a86c90da2 0x17d44bc85df0eda 0x1cf41cd828d0fd6 0x113414b8119001a) (w 0x15dc38f804d0e76 0x1d140598891103e 0x12b41bc85850052 0x6c39c80170056)) (q (w 0x363a080f50192 0x248c10889270009 0x91418a857308be 0xfac3b682a1009e) (w 0x13439d881f0bbe 0x138c2bb80170e3e 0xa43a28891001a 0x1ce425683790b0a)))) (q (q (q (w 0xac07a80c90036 0x194a006c0b30e82 0x1cec006839b0202 0xac2568577009a) (w 0x1ce400b871f0166 0x1d0407a80c90036 0xc1402481fe801b 0x4443fb809f05c2)) (q (w 0x207c44880d5058a 0x4e14384bd04ea 0xd540bd8149109d 0xf2c2e8870d0d9a) (w 0x1d1427682430c2a 0x5c00684bd0026 0x12b406480f50166 0x6c39c83790e82))) (q (q (w 0x9bc039400d8056 0x13bc08a40138af6 0x144c05740178782 0xad43e687688037) (w 0x343a083c50b66 0x190406180dc8053 0x19240eb831300ae 0x1d04346862d0006)) (q (w 0x342d787150cde 0x216c0f9801b047a 0x1d14094871e8007 0xae0a4820c8037) (w 0x83c19b87a30575 0x1d14449801b0146 0x1ec0ba80108037 0x12008c33700fe))))) (q (q (q (q (w 0x193439e82a7013a 0x160c11d829d0a96 0x83c00685a30c26 0x171c3ed87390022) (w 0x128c25687070e2a 0x160c3ff845d0942 0x168c3a084ed0c26 0x4c2008c00d0036)) (q (w 0x1c3c09a872b06b6 0x342d184ed0476 0xc63a084a3089a 0xc94006861305c6) (w 0x1362e387da8093 0x1a5c002809d03d5 0x229c2a582a70c9a 0x1c1c38a804d097a))) (q (q (w 0x160c3a0823b0f72 0x12400685a30c26 0x4400d873b05c6 0x72c00486f68023) (w 0x8643224009878a 0x55413580e905de 0x16cc3d286630d8a 0x167c37a86f70dfe)) (q (w 0xdc42bb844d0946 0x184c0048739078a 0x342d787410b06 0x6c2a581fe8037) (w 0x1ce40c384c7003a 0x1d042c186130012 0x182c39e401b801a 0xa41fe83070276)))) (q (q (q (w 0x21dc33d80410c46 0x5c3e681e51162 0x1bdc2d9876b0f4a 0x10c257825d0dea) (w 0x21142d7801b0e56 0x1ce41e283710aee 0x160c30980110012 0x79a00dc00d0e82)) (q (w 0xa603389b50fce 0x1f340f288b1041e 0x1bdc3b587a5002e 0x11b439584af04ba) (w 0xdc42bb871f0036 0x160c3098011078a 0x2ba00dc00d0e82 0x158c06087210bde))) (q (q (w 0x6bc21180250046 0x5c36281090dde 0x19bc2d9865f0ed6 0x1bd438086f70dfe) (w 0x15dc22684a30b3e 0x184c00483c506e2 0x4643a0800d0b06 0x1260628268804b)) (q (w 0xa4c3268697021a 0x8ec1258845004a 0x15dc03781250e7a 0x131c00d8119078a) (w 0x184c00880090e72 0x9600687410b06 0x24d4147880d1041 0x108c015820d03d2))))))))) (q (q (q (q (q (q (q (q (w 0x1b543d280170d8a 0x167c37a86f70dfe 0x241b8844d0946 0x1bc092873d0b06) (w 0x184c1e287410aee 0x83200bc00d0232 0x5c0ba820f00ba 0x160c0048739004a)) (q (w 0x15dc03781250e7a 0x46430983c50e82 0xaec00680110036 0x1cf200bc01b0146) (w 0x4d4395871f0cc2 0x90c1cc8007053a 0x2439c80170e8a 0xdc430985830e82))) (q (q (w 0x260068011078a 0x342bb885b0c89 0x1a3c07940178e82 0x16408b8739002e) (w 0x443a2871f08da 0x5e0c380090e76 0x1041da84c50bbd 0x1ce428984e309de)) (q (w 0x216c0fe859f025a 0x1cf42d783fd06ce 0x83c1e6884500b2 0x3430985830aee) (w 0x6e3a084af0106 0x8c401c81dd0075 0x22404a81831162 0x87410d86ad0f4a)))) (q (q (q (w 0x96c12c86f50dee 0xd9c023859f04ae 0x211439e85af07fa 0x6c107854b079a) (w 0x10c3958083095e 0x15dc39d87450e3e 0x4430985830e82 0x5e00b8009001a)) (q (w 0x1f44407810d0f5d 0x146403e8209000a 0x52413581328037 0xe0c00d82110676) (w 0x16a00dc8dd0b32 0x81c061808b0622 0x14f4271827700d2 0x109416b851105de))) (q (q (w 0x6c39e83fd1182 0x1cec08c829b098e 0x1bd438a844d0b5e 0x1bfc36286f70f4a) (w 0x184c1be84a30b3e 0x342c187410aee 0x940018738804b 0x197c36287df0776)) (q (w 0x1c0437f86fd0e2a 0x1134251859f0dea 0x184c2c187410aee 0xe08c837d001a) (w 0xd40778989003d 0x209413481230df6 0x7fc49f876d0fee 0x152c34b817b0316))))) (q (q (q (q (w 0x92c42280590006 0x1cec3a288dd0a32 0x28c004800d0022 0x42c00b4003802e) (w 0xd3c39c40038006 0x90c3a085a303f6 0x5e1e5800d0b06 0x4d447985950e79)) (q (w 0x184c1be83690e72 0xf2c2c185a303f6 0x3436c87110d8a 0x7e3a085770486) (w 0xf1c135811b0079 0x5c3958151095e 0x1cec00f871f0106 0x1b3427686130b06))) (q (q (w 0x90c00686d90e1a 0x2400187410aee 0x261b980038022 0x1f0c3dc826b1065) (w 0x3341c9801d0486 0x13b42bd8003001a 0x1c8a008c7410012 0x342c1873911fa)) (q (w 0x24c200bc7410946 0x1cec1c780831272 0x13b40018011002e 0x128c22680090c1e) (w 0x3f2008c00d0e82 0x1884089833300fe 0x113425180110086 0x3430787410b8e)))) (q (q (q (w 0xc2404b40118012 0xf4439e826b06c2 0x90c39d82930f86 0x6441c9822f003a) (w 0x13b42bd8003019a 0x3400485a30e82 0x8ec10b401f8022 0x1de41e384cf0292)) (q (w 0x9bc39186f70f4a 0x1ce4256837503e2 0x168c3a084ed0af6 0x24006860f0b06) (w 0x1cec1c78666804b 0x7e001801f004a 0x14291817f04e1 0x1b8c1b083090d32))) (q (q (w 0x1cf404480950122 0x49c0fa8157017a 0x962a5839300fe 0xd8436683490e79) (w 0x90c3dc803d0e1a 0x10c39584af004a 0x160c3a084ed0af6 0x44004800d0c1e)) (q (w 0x2d2012c003003e 0x15416686a9021e 0xf8c1a9814b0882 0x12ec17f8393024e) (w 0xae04180f10b56 0x1d9a01dc4af0e55 0x90c3dc87070e2a 0x12ec012873b0056)))))) (q (q (q (q (q (w 0x4430785830b46 0x3400487410006 0x8ac3914011803e 0x1fbc160402584de) (w 0x1cec04180e30dee 0x1cac0088739004a 0x183c00f803b0086 0xc006871f0b06)) (q (w 0x463a0800909da 0x13b409a895d0259 0x1d041bb80090c1e 0xcba00fc011001a) (w 0xbfc0a181210a46 0xbe428d82d28057 0xc017831d061a 0x20940f0402f803e))) (q (q (w 0x7fc08882550566 0x11142a5869702f6 0xbfc015802f0892 0x4400182230e56) (w 0x1f64050402b803e 0x5ec12b825510e6 0x11041fb854b0d2e 0x7c17f85830af6)) (q (w 0x4430782230e56 0x242e38741001a 0x1ab4102402f8006 0x24d449087b90e0e) (w 0x18a40d086fb0e7a 0x10d40fc81790a46 0x131c1bb85830286 0x88c395801f0056)))) (q (q (q (w 0x1d0400680110c1e 0xb4a015c0030012 0xee18e830d0316 0x7c01d802b005d) (w 0xc00882230e56 0x95415980488057 0x1a5c0bd81ff127e 0x1cac263802b0a96)) (q (w 0x7c008800d0446 0x1cf4135830e8057 0x7c015872d03c6 0x1d04276800306ee) (w 0x3430780110b46 0x66415d401f8012 0xf8c19287bb0062 0x2430780110146))) (q (q (w 0xc00f873b071a 0x6c39e402b801a 0x1c341b682bb0d9a 0xac12187b9026a) (w 0x183c00880a30e82 0x7c39d8009001a 0xcfc0da82ba8037 0x28c1f1832501ae)) (q (w 0x7c39d838d0022 0x34a015c01b0006 0x5ec381820f04aa 0xaec05185c70a96) (w 0x1cec00d85ab0056 0x440518003003e 0xc94109401b8012 0x1cec11d82430292))))) (q (q (q (q (w 0x13b400b8135025a 0x24006860f0e82 0x24fc3fb8122802f 0x940a4854b02f6) (w 0x88c39c872b095a 0x183c2c1874109da 0x4404280170012 0xb8a00bc00d0036)) (q (w 0x1fa439e81df0476 0x1cec00183e3064a 0xe3a08009001a 0xc2cf824312a9) (w 0x21400b8739095a 0x342c1860f0036 0x443a080090af6 0x1f540c089b48007))) (q (q (w 0x7d439e40098f96 0xc37487448023 0x3943a040178e56 0x3430985830006) (w 0x136c16c401b8786 0x138c11d88e3039e 0x1f44083811f006e 0x1d0439c87890f9e)) (q (w 0xdc42d186130b06 0x6c2e382e50786 0xc0b1800d0f32 0xc39581630376) (w 0x3430985830e82 0x1200dc0170786 0x84403e800d0066 0xaf200fc00302c6)))) (q (q (q (w 0xe34001831502c6 0x10042ae8170804b 0x71424485f10272 0x139427585410a22) (w 0x1e943d6846509c6 0x1bdc13586d50e2a 0xa642cf82bf0dea 0x1d042bd844d0946)) (q (w 0x3430785830b46 0x1e6439e836d0f12 0xe3417f871f0006 0xdcc00f8025098e) (w 0x7c00187ec803f 0x9645a801f8e56 0x20c3bd87330421 0x4cc2a5402b8006))) (q (q (w 0x1c3413581570d9a 0x1ccc43a833b0122 0x84411d81490f82 0x1d042bb8003041e) (w 0x20c00683730c1e 0x96012802b076a 0x61c012838f0575 0x1b5402f401f803e)) (q (w 0x1bd427185410342 0x1dc0af82ff098e 0x6ec3e787990e72 0xf44111872b02c6) (w 0xc3a085c70c1e 0x3438f83770b06 0x961b9801f0e76 0x204c3ea82611075))))))) (q (q (q (q (q (q (w 0xbe03888168057 0xdcc30783d101c9 0x160c00187410e56 0x9400f873b001a) (w 0xe4c06d80048063 0x9bc105873902ba 0x1dac063832700ce 0x97408f86f70476)) (q (w 0x152c39e830906c2 0x12bc2c185770012 0xf442d1827b0e82 0xc400185030e8a) (w 0x7c39d800d004a 0x21d414588528067 0xac207831f10fe 0x6ec05d87390dc6))) (q (q (w 0x5b40be813d118e 0x1f2c04c87d5136a 0x12bc2c185770712 0x140c3a283d104f6) (w 0x3401280310006 0xcc226801f0e76 0x22e406340338e82 0x47c37b823b0ed6)) (q (w 0xcc39e836104ba 0x1d1413d85a307a2 0x9401884af0a06 0x7c00187410e76) (w 0x1caa00fc00d0b06 0x9600f800302d6 0x152c0c185230159 0xd6445a80248063)))) (q (q (q (w 0x6c00fc01f0006 0xe2c008401b8646 0x1ce41fe80290e7a 0xbc00980410f9a) (w 0x1bdc27284eb0ed6 0xdc4257825d02be 0x1d042bf87db0b06 0x3430885a30b8e)) (q (w 0x6c0c3801f0786 0x4600d81870576 0xc008850d0e89 0x4600880170446) (w 0x1f6a009c5030575 0x5e00f800302d6 0x5c009c6e90025 0x1e640ca40178006))) (q (q (w 0x1f407380050942 0x14640b182110476 0x5c00185a30576 0x3438f837d0b06) (w 0x1ba415d401b803e 0x1cec001801b0e8a 0xd9c0cb401b8022 0x8ec1e584af0e7a)) (q (w 0x83c3a2872b079a 0x1d0404185030fda 0x5c00f8003001a 0x4439d40038036) (w 0x12d43eb40038006 0x20c31f400d8006 0xc5c2e240118006 0x6e13f8002802f))))) (q (q (q (q (w 0xa00fc1670005 0x130c001402589f6 0xbe27f80028053 0xa019c4790005) (w 0x11fc001403788b2 0xf623a80028077 0xa021c2810005 0x58400140478982)) (q (w 0x1363fc80028093 0xa027c5970005 0x242400140558b36 0x16e450800280af) (w 0xa02ec69b0005 0xd5c001405f82ca 0x1c63ba800280d3 0xa039c8a30005))) (q (q (w 0x185c001407585ee 0x1f6068800280ef 0xa040c7e50005 0x12d400140858f06) (w 0x22e2ab80028113 0xa046c5ad0005 0x1694001409588aa 0x2663ac8002812f)) (q (w 0xa04ec7630005 0x1a24001409f8de2 0x2a63be80028143 0xa055c4a70005) (w 0xb400140ad8f66 0x2be0d38002805b 0xa058c7130005 0x11dc00140b3883e)))) (q (q (q (w 0x2ee13e8002816b 0xa05ec15b0005 0x6b400140c1877a 0x3164be80028187) (w 0xa04dc09b0005 0x5a400140c785be 0x32e0a680028193 0xa066c1530005)) (q (w 0x89400140d190a2 0x24e049800281ab 0xa05cc0b90005 0x41400140d781fe) (w 0x3761d4800281b7 0xa06fc72f0005 0x2443ce40038366 0x1e72070c3b1000a))) (q (q (w 0xebc00283a50baa 0x2844b482d301ba 0x36c2a5801b0126 0x1caa00dc0950112) (w 0x6c38f82230136 0x148c00b81b88037 0x16040a3800d0162 0x152c04a80490302)) (q (w 0xb4a006c08d0112 0xf3407082950d52 0x6c06e80830022 0x22406d800d12d2) (w 0xa006c54b012a 0x32410840039122 0xe8c19640118106 0xa1c08181a4802f)))))) (q (q (q (q (q (w 0xbca00dc275012a 0x2541438103016a 0x2bc028401b8036 0x40c00d82ff00ea) (w 0x1da00dc2870112 0x74055405180f6 0x22c381401d8172 0x152c0bd809b0102)) (q (w 0x8203bc2bb00eb 0x19a405b82690726 0x49c3f880910306 0x3e402487db000a) (w 0x7403f820f0422 0x743ed402180ee 0x6e010801b00ee 0x1cec04682430095))) (q (q (w 0xc44c64021801a 0x20e4033801902ae 0xc241b0808d0486 0x8400483930e7a) (w 0x1cec1e8854b012a 0x2600685a30c1e 0x8ec12180c90419 0x1ce41ba84b3032e)) (q (w 0x741e8872b0012 0x263a2800d0e76 0x2443cd826d01a5 0x862c080048033) (w 0xc61b8806d0491 0x6414380890041 0x6c03b8009011a 0x6e00e80748013)))) (q (q (q (w 0x7644983430575 0xb4a010c01b0012 0x17404280d9117e 0x2540128097107a) (w 0x26406584bb0176 0x3742a5800d002e 0x8400480990176 0x7200bc0090002)) (q (w 0x9ac02a401d8036 0x1f4c37b876b064e 0x160c30987390966 0x1cec1e283710af2) (w 0xc1c00d801d0e56 0xc00680bb01ba 0x240008009002e 0x2618c80c08007))) (q (q (w 0xbc023805d0009 0x5e02880de801b 0x6e00f80bd0f0d 0x1041a382d50431) (w 0x1bfc289876b0d8a 0x16bc2cf81fd0dee 0x15e41b3861307fa 0x7bc16c401d8006)) (q (w 0xdd41e881968043 0x11e07580028083 0xb62010c0210005 0x35429f8305006a) (w 0x58c3cc805f0086 0xa4017807d00d2 0xc9404040438006 0x11c00d87388097))))) (q (q (q (q (w 0x10c02583cb0486 0xaec2e382e506fa 0x164026401b8e3e 0x2ec016876d0166) (w 0x6c3a282bb0087 0x20400789228037 0x6c06b801f0052 0xae4182400f8576)) (q (w 0xb6401080350346 0x1e6403e853f05ba 0xc014802f00d2 0xdc0b981b08037) (w 0x1cf419b80f90b32 0x1c0528081041a 0x1c7c00f802d0036 0xb94309800f0e76))) (q (q (w 0x2ca00dc2bb0b8e 0x8605d889300d6 0x12a412b882b0e41 0x167c2788023004e) (w 0x16cc0028109084e 0x197c36186f70b5e 0x1dac39a823b0e2a 0x83435086ab0d4a)) (q (w 0x494198873d12b6 0x8408c806f078a 0x27c01d826b0dd2 0x162400f8029005a) (w 0x1cec2bc871f06ee 0x6c3a280250c26 0x6e15d8003001e 0x5e01982cb002d)))) (q (q (q (w 0x5cc0ca86e5028d 0x8619b80f9006e 0x7c00b8081041a 0x1cd2011c02d0052) (w 0x1a413588bb018e 0x1cf2013c60f06ee 0xc1c1848739031e 0x9c12180a7008e)) (q (w 0xddc00f802307a2 0x183c2d1871f0e76 0xaec007801b06e6 0x2401e833c801f) (w 0xc9417d82130bca 0x1d12004c8930176 0x6e3068891000e 0x5a003c615000d))) (q (q (w 0x83401680810042 0x2c0624017803e 0x2e04088dd1246 0x1d1413586151175) (w 0x83437080690f92 0x222a010c37d003e 0x1413383a1074e 0x1c404e8039065a)) (q (w 0x1d14012804d013e 0x4bc010801b000e 0x5c043801f0102 0x8cc005873b0052) (w 0x1e15d871f001e 0x6e034814100f9 0x9b404780ed00c1 0x6c069822704c6)))))))) (q (q (q (q (q (w 0x2c00380010206 0x8cc00f820d002e 0x1e00782bb0052 0x1a005c8910099) (w 0x2b4068400f8146 0x1c04180070e56 0xd9c0cb8018802f 0x90c024873d000a)) (q (w 0xf2c0088211017e 0x12ac04185c7002a 0x460018007002e 0x2600880090e89) (w 0x1792008c0110e89 0x4405d804d00b2 0x236403280ce802b 0x12400280450122))) (q (q (w 0x541ec821112c2 0x2404180250086 0x2600180070022 0x35c15780790109) (w 0x5c0c38009071e 0x4639d8009800e 0x1de4433865103b1 0x100c37a86f70d5a)) (q (w 0x161413d80f70b3e 0xa341b087450af2 0x3e0018011001e 0x4200ac4ab0005) (w 0x2dc003401787a2 0x7e19480108037 0x42010c3750021 0x24400340238786)))) (q (q (q (w 0xa62c28002804f 0x42016c3610021 0xf14008403386e2 0xde2bc8010806b) (w 0xa01cc3310021 0x2402d403b809e 0x10e0048062807b 0xa023c62b000d)) (q (w 0x1a022c007008a 0x924008404b8726 0x13e42d8002809b 0x1a028c0ad000d) (w 0x240a04055936a 0x16606180068013 0x1a02dc7cb000d 0xcd4001405d918e))) (q (q (w 0x49c00340038022 0x18603f800680bf 0x1a015c02b000d 0x64003403f807e) (w 0x660188010800f 0x4200ec01d0021 0x2a400240118082 0x54395403180a2)) (q (w 0x18e13580728083 0x111435086ad0005 0x9ac0048103003e 0x5c008804d00ba) (w 0x8ec0668073007a 0x1406f80670e8a 0x8440098021041a 0xc4020800d0e72))))) (q (q (q (q (w 0x11c01f8029005e 0x12403140038192 0x2603380550072 0x12006c04f0039) (w 0x342009c05100b2 0x640cb8067000e 0x1f6c30a80230486 0x1cac00a80030e8a)) (q (w 0xd400640078066 0xec44988450e7a 0xdc0148211041e 0x340048060801b) (w 0x184c2cf86f70ed6 0x2601980370052 0x1406f80490079 0x240058233008a))) (q (q (w 0x1cac00a8007004a 0x12c00d40078026 0x3c00b873900be 0xb40298027032e) (w 0x12411d873d000a 0xc108820f00b6 0xb4015873c8013 0x15c0cb873901a6)) (q (w 0x15400b82430022 0x26001800900c2 0x23c06280ed0085 0x184069822704c6) (w 0x1402480570422 0x241198103008a 0x54003800106e6 0x180130e56)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h28 h32 h56 h60 h66 h89 h90 h91 h96 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have good : Claims4 f s2483340 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 Z1227 120),Z2394,Z3258⟩,⟨Z479,Z1755,Z2594,Z3652⟩,⟨(R u71 Z736 71),(R u120 Z2056 120),(R u120 Z2793 120),Z3864⟩,⟨(R u91 Z958 91),Z2250,Z2999,(R u91 Z958 91)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u91 (R Z1393 u89 89) 91),Z2457,Z3317⟩,⟨(R Z541 u67 67),Z1830,Z2647,Z3707⟩,⟨Z788,(R Z2112 u97 97),(R u120 Z2837 120),Z3948⟩,⟨(R Z1018 u92 92),(R u101 Z2304 101),Z3105,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1510,Z2483,Z3384⟩,⟨Z602,Z1866,(R u120 Z2685 120),Z3759⟩,⟨(R u65 Z847 65),Z2170,(R u120 Z2908 120),(R (R Z4073 u32 32) u96 96)⟩,⟨Z1094,Z2340,(R u121 Z3144 121),Z1094⟩⟩,⟨⟨(R u65 Z424 65),(R u91 Z1591 91),(R Z2537 u97 97),Z3469⟩,⟨Z677,(R u101 Z1934 101),Z2748,Z3801⟩,⟨(R u90 Z899 90),(R u60 Z2226 60),(R u57 Z2927 57),(R u90 Z899 90)⟩,⟨(R u71 Z1161 71),Z2367,(R Z3206 u122 122),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u90 Z1331 90),Z2411,Z3262⟩,⟨Z493,(R (R Z1763 u66 66) u97 97),Z2616,Z3661⟩,⟨(R u71 Z745 71),(R u57 Z2067 57),Z2797,Z3874⟩,⟨(R u28 Z972 28),Z2256,(R u57 Z3010 57),(R u28 Z972 28)⟩⟩,⟨⟨Z287,Z1468,Z2462,Z3322⟩,⟨(R u28 Z558 28),Z1844,(R u60 Z2655 60),Z3713⟩,⟨Z799,Z2139,Z2847,(R (R Z3965 u32 32) u96 96)⟩,⟨(R Z1022 u92 92),(R u101 Z2313 101),(R u57 Z3112 57),(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1532 90),Z2487,Z3390⟩,⟨Z626,Z1870,(R Z2697 u124 124),Z3775⟩,⟨Z864,Z2195,(R u57 Z2914 57),Z4105⟩,⟨Z1102,Z2344,Z3172,Z1102⟩⟩,⟨⟨Z441,(R Z1603 u96 96),Z2564,Z3506⟩,⟨Z694,(R u101 Z1939 101),Z2762,Z3824⟩,⟨(R u90 Z908 90),Z2230,(R u121 Z2936 121),(R u90 Z908 90)⟩,⟨(R u71 Z1169 71),Z2371,Z3211,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z157,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2418,Z3267⟩,⟨(R u91 Z522 91),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2636,Z3670⟩,⟨(R u71 Z751 71),(R u57 Z2080 57),Z2806,Z3878⟩,⟨Z999,Z2264,(R u121 Z3037 121),Z999⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1475,Z2466,Z3326⟩,⟨Z581,Z1852,Z2663,Z3719⟩,⟨(R Z808 u96 96),Z2143,(R u120 Z2888 120),Z4001⟩,⟨Z1050,(R u101 Z2322 101),(R u57 Z3123 57),Z1050⟩⟩,⟨⟨Z386,(R u90 Z1544 90),(R u57 Z2497 57),Z3425⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),Z2722,Z3782⟩,⟨Z877,Z2218,(R u57 Z2919 57),Z4109⟩,⟨Z1125,Z2348,Z3182,Z1125⟩⟩,⟨⟨Z458,Z1728,Z2577,Z3596⟩,⟨Z705,Z2022,Z2773,Z3839⟩,⟨(R (R Z938 u3 3) u27 27),(R u60 Z2235 60),(R u121 Z2942 121),(R (R Z938 u3 3) u27 27)⟩,⟨(R u71 Z1175 71),Z2375,Z3232,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z185,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z2434 u103 103),Z3293⟩,⟨(R u91 Z529 91),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2643,Z3691⟩,⟨Z771,(R u121 Z2100 121),(R (R Z2830 u39 39) u56 56),Z3882⟩,⟨Z1006,(R Z2273 u124 124),(R u121 (R u91 Z3041 91) 121),Z1006⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1499 u89 89),Z2473,Z3337⟩,⟨(R Z596 u92 92),Z1857,Z2677,Z3735⟩,⟨(R u1 Z814 1),(R Z2166 u122 122),(R u120 Z2901 120),(R (R Z4067 u32 32) u96 96)⟩,⟨(R Z1073 u69 69),Z2332,(R u121 Z3137 121),(R Z1073 u69 69)⟩⟩,⟨⟨(R u1 Z398 1),Z1568,(R u121 Z2523 121),Z3439⟩,⟨Z668,(R u37 Z1909 37),(R u101 Z2736 101),Z3787⟩,⟨(R u90 Z892 90),Z2222,(R u57 Z2923 57),Z4156⟩,⟨(R u7 Z1146 7),Z2361,Z3199,(R u7 Z1146 7)⟩⟩,⟨⟨Z470,(R Z1735 u33 33),(R Z2589 u122 122),Z3620⟩,⟨(R u7 Z720 7),(R u120 Z2051 120),Z2788,Z3860⟩,⟨Z950,(R u60 Z2240 60),(R u60 (R u57 Z2949 57) 60),Z950⟩,⟨(R u120 Z1215 120),Z2385,Z3236,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1229 u96 96),Z2401,Z3259⟩,⟨(R u90 Z482 90),(R (R Z1760 u66 66) u97 97),Z2600,Z3653⟩,⟨(R u71 Z739 71),(R u120 Z2057 120),(R u120 Z2794 120),Z3866⟩,⟨(R u91 Z961 91),Z2251,(R u60 (R u57 Z3000 57) 60),(R u91 Z961 91)⟩⟩,⟨⟨Z261,(R u60 (R u28 Z1414 28) 60),Z2458,Z3318⟩,⟨Z546,Z1839,(R u60 Z2649 60),Z3708⟩,⟨Z791,Z2117,(R u120 Z2839 120),Z3951⟩,⟨Z1019,(R u101 Z2307 101),(R u57 Z3106 57),Z1019⟩⟩,⟨⟨(R u71 Z363 71),Z1520,Z2484,Z3385⟩,⟨Z605,Z1867,(R u120 Z2686 120),Z3760⟩,⟨(R u65 Z849 65),Z2191,(R u120 Z2909 120),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1095,Z2341,(R u121 Z3149 121),Z1095⟩⟩,⟨⟨(R u65 Z431 65),(R u91 Z1592 91),Z2541,Z3477⟩,⟨Z678,(R u101 Z1936 101),Z2753,Z3805⟩,⟨(R u90 Z901 90),Z2227,(R u57 Z2928 57),(R u90 Z901 90)⟩,⟨(R u71 Z1163 71),Z2368,(R Z3207 u122 122),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z61,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2412,Z3263⟩,⟨Z497,Z1765,Z2618,Z3663⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),Z2798,Z3875⟩,⟨Z973,Z2258,(R u57 Z3011 57),Z973⟩⟩,⟨⟨Z288,Z1469,Z2463,Z3323⟩,⟨Z568,Z1845,(R u60 Z2656 60),Z3715⟩,⟨Z802,Z2140,(R Z2858 u103 103),(R (R Z3984 u32 32) u96 96)⟩,⟨Z1025,(R u101 Z2316 101),(R u57 Z3116 57),Z1025⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1533 90),Z2488,Z3403⟩,⟨(R Z646 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2700,Z3776⟩,⟨Z865,Z2203,(R u57 Z2915 57),Z4106⟩,⟨Z1104,Z2345,Z3179,Z1104⟩⟩,⟨⟨Z447,Z1712,Z2565,Z3534⟩,⟨Z696,(R u101 Z1940 101),Z2770,Z3830⟩,⟨(R Z913 u66 66),(R u60 Z2231 60),(R u121 Z2937 121),(R Z913 u66 66)⟩,⟨(R u71 Z1171 71),Z2372,Z3219,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z159,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2420,(R u60 Z3270 60)⟩,⟨Z523,Z1799,Z2639,Z3675⟩,⟨Z754,(R Z2086 u33 33),Z2817,Z3879⟩,⟨Z1000,Z2267,(R u121 (R u91 Z3038 91) 121),Z1000⟩⟩,⟨⟨(R u71 Z320 71),Z1477,Z2468,Z3327⟩,⟨(R Z593 u92 92),Z1853,(R u60 Z2667 60),Z3721⟩,⟨(R Z809 u96 96),Z2144,(R u120 Z2889 120),(R (R Z4002 u32 32) u96 96)⟩,⟨Z1054,Z2325,(R u57 Z3124 57),Z1054⟩⟩,⟨⟨Z387,(R u90 Z1545 90),(R u57 Z2503 57),Z3427⟩,⟨Z652,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2729 101),Z3783⟩,⟨Z880,Z2219,(R u57 Z2920 57),Z4140⟩,⟨Z1126,Z2356,Z3183,Z1126⟩⟩,⟨⟨(R Z461 u26 26),Z1729,Z2583,Z3604⟩,⟨(R u7 Z710 7),Z2029,(R u120 Z2780 120),Z3854⟩,⟨(R u91 Z945 91),Z2236,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u91 Z945 91)⟩,⟨Z1177,Z2377,Z3233,Z1177⟩⟩⟩,⟨⟨⟨Z186,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2435,(R u120 Z3298 120)⟩,⟨(R u91 Z531 91),Z1818,Z2644,Z3696⟩,⟨Z773,(R u121 Z2102 121),(R u120 Z2833 120),Z3883⟩,⟨Z1009,(R Z2274 u124 124),(R u60 (R u28 Z3061 28) 60),Z1009⟩⟩,⟨⟨Z334,Z1500,Z2474,Z3338⟩,⟨(R Z597 u92 92),Z1858,(R u120 Z2679 120),Z3752⟩,⟨Z833,(R Z2167 u122 122),(R u120 Z2903 120),(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z1075 u69 69),Z2333,(R u121 Z3138 121),(R Z1075 u69 69)⟩⟩,⟨⟨Z410,Z1569,(R u121 Z2525 121),Z3449⟩,⟨Z670,Z1931,(R u101 Z2742 101),Z3789⟩,⟨Z894,Z2223,(R u57 Z2924 57),Z894⟩,⟨(R u7 Z1148 7),Z2362,Z3200,(R u7 Z1148 7)⟩⟩,⟨⟨(R u90 Z472 90),Z1749,(R Z2591 u122 122),Z3632⟩,⟨(R u7 Z722 7),Z2052,(R u120 Z2790 120),Z3861⟩,⟨(R u91 Z952 91),Z2241,(R u57 Z2951 57),(R u91 Z952 91)⟩,⟨Z1220,Z2386,Z3237,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u57 Z1253 57),(R Z2408 u39 39),Z3260⟩,⟨(R u90 Z485 90),(R (R Z1761 u66 66) u97 97),Z2606,Z3656⟩,⟨(R u71 Z740 71),(R Z2059 u103 103),(R u120 Z2795 120),Z3868⟩,⟨(R Z966 u67 67),Z2253,(R u60 (R u57 Z3001 57) 60),(R Z966 u67 67)⟩⟩,⟨⟨Z264,(R (R u28 (R (R Z1415 u26 26) u27 27) 28) u32 32),Z2460,Z3319⟩,⟨(R u28 Z549 28),Z1842,Z2650,Z3710⟩,⟨Z795,Z2126,(R u120 Z2841 120),Z3952⟩,⟨(R Z1020 u92 92),(R u101 Z2310 101),(R u57 Z3110 57),(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1521 u26 26) u32 32),Z2485,Z3386⟩,⟨Z609,Z1868,Z2689,Z3762⟩,⟨(R u65 Z853 65),Z2193,(R u120 Z2910 120),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1098,Z2342,(R u121 Z3150 121),Z1098⟩⟩,⟨⟨(R Z436 u89 89),(R u91 Z1597 91),Z2562,Z3483⟩,⟨Z681,(R u101 Z1937 101),Z2758,Z3820⟩,⟨Z903,Z2228,(R u57 Z2929 57),Z903⟩,⟨(R u71 Z1165 71),Z2369,(R Z3209 u122 122),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2414,Z3264⟩,⟨Z500,Z1773,Z2627,Z3665⟩,⟨(R u71 Z748 71),(R u57 Z2074 57),Z2799,Z3876⟩,⟨(R u28 Z987 28),Z2260,(R u57 Z3013 57),(R u28 Z987 28)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1470,Z2464,Z3324⟩,⟨Z576,Z1846,(R u60 Z2661 60),Z3716⟩,⟨(R Z805 u96 96),Z2141,(R u120 Z2886 120),Z3987⟩,⟨Z1028,(R u101 Z2317 101),(R u57 Z3117 57),Z1028⟩⟩,⟨⟨(R u71 Z369 71),Z1535,(R u57 Z2490 57),Z3417⟩,⟨(R Z647 u69 69),(R u101 Z1891 101),(R u37 Z2703 37),Z3778⟩,⟨Z868,Z2205,(R u57 Z2916 57),Z4107⟩,⟨Z1121,Z2346,Z3180,Z1121⟩⟩,⟨⟨Z451,Z1724,Z2567,Z3586⟩,⟨Z700,Z1957,Z2771,Z3833⟩,⟨Z917,(R u60 Z2233 60),(R u121 Z2939 121),Z917⟩,⟨(R u71 Z1172 71),Z2373,Z3220,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z160,(R u91 Z1384 91),(R Z2430 u103 103),(R u60 Z3276 60)⟩,⟨(R u91 Z525 91),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2641,Z3689⟩,⟨Z758,(R u121 Z2093 121),Z2824,Z3880⟩,⟨Z1002,(R Z2270 u124 124),(R u121 Z3039 121),Z1002⟩⟩,⟨⟨(R u71 Z321 71),(R Z1495 u89 89),Z2471,Z3328⟩,⟨Z594,Z1854,(R u120 Z2674 120),Z3722⟩,⟨(R Z810 u96 96),Z2145,(R u120 Z2896 120),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z1070 u69 69),Z2329,(R u121 Z3132 121),(R Z1070 u69 69)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1550 u96 96),(R u121 Z2516 121),Z3428⟩,⟨Z653,(R u37 Z1906 37),(R u101 Z2732 101),Z3784⟩,⟨Z883,Z2220,(R u57 Z2921 57),Z4142⟩,⟨Z1128,Z2358,Z3184,Z1128⟩⟩,⟨⟨Z467,Z1732,Z2586,Z3610⟩,⟨(R u7 Z713 7),(R (R Z2034 u39 39) u56 56),(R u120 Z2781 120),Z3858⟩,⟨Z947,(R u60 Z2237 60),(R u60 (R u57 Z2947 57) 60),Z947⟩,⟨Z1209,Z2380,Z3234,Z1209⟩⟩⟩,⟨⟨⟨Z187,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2445,(R u120 Z3304 120)⟩,⟨(R u91 Z535 91),Z1819,Z2645,Z3701⟩,⟨(R Z779 u32 32),(R u121 Z2106 121),(R u120 Z2834 120),Z3885⟩,⟨Z1012,Z2276,(R u60 (R u28 Z3071 28) 60),Z1012⟩⟩,⟨⟨(R u7 Z338 7),Z1508,Z2476,Z3339⟩,⟨(R Z598 u92 92),Z1859,(R u120 Z2680 120),Z3756⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),(R u120 Z2906 120),(R (R Z4071 u32 32) u96 96)⟩,⟨Z1076,Z2335,(R u121 Z3142 121),Z1076⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1574 u27 27) u32 32),(R u121 Z2529 121),Z3454⟩,⟨Z673,(R u101 Z1932 101),(R u101 Z2745 101),Z3791⟩,⟨(R u90 Z895 90),Z2224,(R u57 Z2925 57),(R u90 Z895 90)⟩,⟨(R u7 Z1149 7),Z2365,Z3204,(R u7 Z1149 7)⟩⟩,⟨⟨(R u90 Z476 90),Z1750,(R Z2592 u122 122),Z3635⟩,⟨(R u7 Z723 7),(R u120 Z2053 120),(R u120 Z2791 120),Z3862⟩,⟨(R u91 Z954 91),(R u60 Z2242 60),(R u57 Z2952 57),(R u91 Z954 91)⟩,⟨(R u120 Z1221 120),Z2388,Z3241,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u57 Z1254 57),Z2409,Z3261⟩,⟨(R Z488 u66 66),(R (R Z1762 u66 66) u97 97),Z2615,Z3658⟩,⟨(R u71 Z742 71),Z2064,Z2796,Z3873⟩,⟨Z970,Z2254,(R u60 (R u57 Z3002 57) 60),Z970⟩⟩,⟨⟨Z267,Z1447,Z2461,Z3321⟩,⟨(R u28 Z552 28),Z1843,Z2651,Z3712⟩,⟨Z797,Z2138,Z2843,Z3953⟩,⟨(R Z1021 u92 92),(R u101 Z2311 101),(R u57 Z3111 57),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1531 90),Z2486,Z3388⟩,⟨(R Z625 u5 5),Z1869,(R u120 Z2692 120),Z3763⟩,⟨(R Z859 u89 89),Z2194,(R u120 Z2911 120),(R (R Z4078 u32 32) u96 96)⟩,⟨Z1101,Z2343,Z3158,Z1101⟩⟩,⟨⟨Z440,(R u91 Z1598 91),Z2563,Z3500⟩,⟨Z686,(R u101 Z1938 101),Z2760,Z3823⟩,⟨(R u90 Z905 90),(R u60 Z2229 60),(R u121 Z2935 121),(R u90 Z905 90)⟩,⟨(R u71 Z1167 71),Z2370,(R Z3210 u122 122),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z156,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2415,(R u60 Z3265 60)⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2630,Z3666⟩,⟨(R u71 Z749 71),(R u57 Z2076 57),Z2804,Z3877⟩,⟨Z997,Z2262,(R u121 Z3036 121),Z997⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1471,Z2465,Z3325⟩,⟨Z579,Z1848,(R u60 Z2662 60),Z3718⟩,⟨(R Z807 u96 96),Z2142,(R u120 Z2887 120),Z3994⟩,⟨Z1032,(R u101 Z2320 101),(R u57 Z3118 57),Z1032⟩⟩,⟨⟨(R u71 Z370 71),(R u90 Z1543 90),(R u57 Z2493 57),Z3424⟩,⟨(R Z649 u69 69),(R u101 Z1892 101),(R u37 Z2712 37),Z3780⟩,⟨Z871,Z2217,(R u57 Z2917 57),Z4108⟩,⟨Z1124,Z2347,Z3181,Z1124⟩⟩,⟨⟨Z453,Z1726,Z2573,Z3589⟩,⟨Z704,Z2011,Z2772,Z3835⟩,⟨Z921,Z2234,(R u121 Z2940 121),Z921⟩,⟨(R u71 Z1174 71),Z2374,Z3231,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z184,(R u91 Z1385 91),(R Z2432 u103 103),(R u120 Z3292 120)⟩,⟨Z526,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2642,Z3690⟩,⟨Z762,(R u121 Z2096 121),(R (R Z2829 u39 39) u56 56),Z3881⟩,⟨Z1003,(R Z2272 u124 124),(R u121 (R u91 Z3040 91) 121),Z1003⟩⟩,⟨⟨(R u71 Z330 71),(R Z1496 u89 89),Z2472,Z3331⟩,⟨(R Z595 u92 92),Z1855,Z2676,Z3733⟩,⟨Z811,(R Z2164 u122 122),(R u120 Z2898 120),Z4059⟩,⟨(R Z1072 u69 69),Z2330,(R u121 Z3136 121),(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z396 1),Z1553,(R u121 Z2519 121),Z3433⟩,⟨Z664,(R u37 Z1907 37),(R u101 Z2734 101),Z3786⟩,⟨Z891,Z2221,(R u57 Z2922 57),Z4152⟩,⟨(R u7 Z1145 7),Z2359,Z3188,(R u7 Z1145 7)⟩⟩,⟨⟨(R u90 Z469 90),(R Z1734 u33 33),(R Z2588 u122 122),Z3613⟩,⟨(R u7 Z714 7),(R u120 Z2049 120),(R u120 Z2783 120),Z3859⟩,⟨(R u91 Z948 91),(R u60 Z2239 60),(R u60 (R u57 Z2948 57) 60),(R u91 Z948 91)⟩,⟨(R u120 Z1212 120),Z2382,Z3235,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2456,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u91 Z538 91),Z1825,Z2646,Z3703⟩,⟨Z785,(R u121 Z2109 121),(R u120 Z2836 120),(R (R Z3945 u32 32) u96 96)⟩,⟨(R Z1017 u92 92),Z2299,(R u60 Z3073 60),(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),Z1509,Z2482,Z3382⟩,⟨Z599,Z1865,Z2683,Z3758⟩,⟨(R u65 Z843 65),(R Z2169 u122 122),(R u120 Z2907 120),(R (R Z4072 u32 32) u96 96)⟩,⟨Z1086,Z2336,(R u121 Z3143 121),Z1086⟩⟩,⟨⟨(R u65 Z418 65),(R u91 Z1590 91),(R u121 Z2532 121),Z3458⟩,⟨Z675,(R u101 Z1933 101),(R u101 Z2746 101),Z3792⟩,⟨Z897,Z2225,(R u57 Z2926 57),Z897⟩,⟨(R u71 Z1158 71),Z2366,(R Z3205 u122 122),(R u71 Z1158 71)⟩⟩,⟨⟨(R u90 Z478 90),Z1752,(R Z2593 u122 122),Z3645⟩,⟨(R u71 Z733 71),(R u120 Z2054 120),(R u120 Z2792 120),Z3863⟩,⟨Z956,(R u60 Z2243 60),(R u57 Z2954 57),Z956⟩,⟨(R u120 Z1224 120),Z2392,Z3257,(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
