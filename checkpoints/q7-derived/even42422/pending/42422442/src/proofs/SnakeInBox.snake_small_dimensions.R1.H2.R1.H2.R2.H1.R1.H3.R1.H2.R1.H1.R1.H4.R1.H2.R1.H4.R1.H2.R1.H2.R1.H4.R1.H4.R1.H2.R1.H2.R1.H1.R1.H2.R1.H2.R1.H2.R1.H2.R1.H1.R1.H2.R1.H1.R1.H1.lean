import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s28658 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 10625756967207314849808) (lf 810731500105793560) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4362592287) (lf 14496784472) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 8707836089169320017990) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 112155286896670) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 7674674273965792755724) (lf 44535388872717) (lf 44535388872717)) (lf 16577781959)) (node (node (lf 5435957261) (lf 13086867486) (lf 5435957261) (lf 5435957261)) (node (lf 3288670225) (lf 810743594733699118) (lf 3288670225) (lf 3288670225)) (node (lf 16309215443) (lf 134150351650836) (lf 16309215443) (lf 16309215443)) (lf 134706483601589)) (node (node (lf 118209782145159) (lf 7822104113566684741648) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 698134917183275016) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 118758396592166) (lf 135804116066455) (lf 135804116066455)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 4295295006) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 81372987424776) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 134154378182736) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 3020005387) (lf 3506553) (lf 3020005387) (lf 3020005387)) (node (lf 6936768500368374268044) (lf 1008922871206674462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 6051207674188580175886) (lf 121510062301381) (lf 121510062301381)) (lf 68726792233005)) (node (node (lf 936828446616682632) (lf 13086752808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 8264961099116549947444) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 7674728322658879438870) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781975)) (node (node (lf 1677893641) (lf 783705503087001616) (lf 1677893641) (lf 1677893641)) (node (lf 4362543157) (lf 10403020812) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 114361021104176) (lf 6510288981) (lf 6510288981)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1008900880973791262) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 7674674271766769500168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 17181818990) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401540) (lf 89619861864464) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510375) (lf 954862082686615592) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 1153040261392826382) (lf 52232104501263) (lf 52232104501263)) (lf 13503516619794991923246)) (node (node (lf 5704425491) (lf 100066497462326) (lf 5704425491) (lf 5704425491)) (node (lf 103916265447573) (lf 954863182198341686) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 91270471270436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 119309428007061) (lf 79169669562384) (lf 119309428007061) (lf 119309428007061)) (node (lf 417835) (lf 792718756635082774) (lf 417835) (lf 417835)) (node (lf 778323) (lf 7969885253729721565240) (lf 778323) (lf 778323)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 963869282075574302) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 1153055654153191432) (lf 44535120453641) (lf 44535120453641)) (lf 16443613413)) (node (node (lf 95667176464518) (lf 95668450738206) (lf 95667176464518) (lf 95667176464518)) (node (lf 26941189365777) (lf 783720897457799212) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448841) (lf 96766955749396) (lf 5436448841) (lf 5436448841)) (lf 16577896691)) (node (node (lf 954862087250813074) (lf 117660831105088) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424767508519) (lf 117653516173376) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 8707836070477622345764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001663)) (node (node (lf 253977) (lf 918817891967811608) (lf 253977) (lf 253977)) (node (lf 4362575917) (lf 828759098861748272) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 114362363281476) (lf 1810525) (lf 1810525)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 83567716073496) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 16375832692) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 130855172161606) (lf 6376054815) (lf 6376054815))) (node (node (lf 79174032212100) (lf 3408241) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307651620) (lf 123151745351710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 107761535320076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976939)) (node (node (lf 5436219409) (lf 117653516083230) (lf 5436219409) (lf 5436219409)) (node (lf 11879694508) (lf 918829986595995694) (lf 11879694508) (lf 11879694508)) (node (lf 1744981) (lf 6789140491931134230550) (lf 1744981) (lf 1744981)) (lf 134705544077493)) (node (node (lf 963870386017198214) (lf 783705503086919696) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 738675560167014408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 135251071254566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 116553870016542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692805) (lf 7969669054559328321544) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714764496) (lf 129756868477016) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 1135030259721961502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 91268994875406) (lf 130306960629957) (lf 130306960629957)) (lf 130307900154029)) (node (node (lf 936845489248239752) (lf 918828892922937388) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638464533) (lf 954862082686713908) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 7969885235038023893014) (lf 134704470319301) (lf 134704470319301)) (lf 1112522164304265398)) (node (node (lf 3825410057) (lf 1134986279256391696) (lf 3825410057) (lf 3825410057)) (node (lf 4362543145) (lf 792718756098211854) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 129754184122416) (lf 6510288969) (lf 6510288969)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 95662343831582) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 1153022668803866632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892515)) (node (node (lf 43432789811215) (lf 89620398456856) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221927) (lf 4832362536) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 1153052356020912142) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7449976913)) (node (node (lf 3556941829) (lf 4832362531) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025301) (lf 112155286896704) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 96768029491236) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532)) (node (node (lf 972878684850667668) (lf 963849490866372624) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 972862741730230294) (lf 1548467) (lf 1548467)) (node (lf 12765696389844770111562) (lf 118759604551736) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 3020251147) (lf 100060390408222) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 82472767504396) (lf 48933166948361) (lf 48933166948361)) (lf 16443547813)) (node (node (lf 1140973581) (lf 10939269150) (lf 1140973581) (lf 1140973581)) (node (lf 3288719401) (lf 94562832351276) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 9002839851673342902292) (lf 5436416017) (lf 5436416017)) (lf 16309182643)) (node (node (lf 1237015) (lf 123158389325888) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1008922871206674496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 17181212708) (lf 135804250415315) (lf 135804250415315)) (lf 140753999085790)) (node (node (lf 4362330137) (lf 1008889885857398808) (lf 4362330137) (lf 4362330137)) (node (lf 499765) (lf 891813891691561016) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 9076770969544670511172) (lf 6241820749) (lf 6241820749)) (lf 3522861)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 963853888912883736) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568176) (lf 6789032397843495747592) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 1153051260267364422) (lf 1827031) (lf 1827031))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 963882476215304222) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 7969930265536739541004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040943819)) (node (node (lf 97316511015049) (lf 123151745310750) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879678096) (lf 1008901980485582894) (lf 11879678096) (lf 11879678096)) (node (lf 64327403610181) (lf 9002749780780306956310) (lf 64327403610181) (lf 64327403610181)) (lf 1103514964915290292)) (node (node (lf 13745439023113) (lf 79169669283856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 936833943771676680) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 101166881374256) (lf 48934106603593) (lf 48934106603593)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 783720896249823262) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115943859833552900) (lf 90169080578056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214430691536) (lf 17181638744) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 1008900880973791272) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 101164599672846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965)) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 918833285130944564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 8781623039076013375510) (lf 134704738771141) (lf 134704738771141)) (lf 7852466233)) (node (node (lf 84122774184073) (lf 783705504295010320) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416630964) (lf 936833944174329870) (lf 12416630964) (lf 12416630964)) (node (lf 123709622509721) (lf 17181311024) (lf 123709622509721) (lf 123709622509721)) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1008901980485435422) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661100425350) (lf 118756383326216) (lf 117661100425350) (lf 117661100425350)) (lf 1990819)) (node (node (lf 81605370651179753903570950) (lf 83567380529176) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 117653516058664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 7969669061156398088212) (lf 44535523156041) (lf 44535523156041)) (lf 202317522370640)) (node (node (lf 117108257235091) (lf 112161125400640) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 123151745351744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 7305793448880598712356) (lf 48934106488855) (lf 48934106488855)) (lf 141304224653533)) (node (node (lf 1269899) (lf 9298113855443775946768) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 891802896575283236) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 135252279214136) (lf 1810587) (lf 1810587)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 1135007169977434142) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7969732107153134878732) (lf 1663051) (lf 1663051)) (lf 7449927751)) (node (node (lf 26939175854089) (lf 4832387102) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 963864884029161516) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027423888) (lf 107762072190996) (lf 14027423888) (lf 14027423888)) (lf 7852679221)) (node (node (lf 84023517438318590189256710) (lf 112163272884296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 1135030259721961536) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1153018272770555942) (lf 135804250415303) (lf 135804250415303)) (lf 135255903944894)) (node (node (lf 204817) (lf 83567179005976) (lf 204817) (lf 204817)) (node (lf 1024061) (lf 13154607172) (lf 1024061) (lf 1024061)) (node (lf 761933) (lf 135253084520516) (lf 761933) (lf 761933)) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 7896161310237346398232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 5534689829625983565832) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 8707836094666878156880) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 117653516173342) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 9002983962463372509196) (lf 114912724082829) (lf 114912724082829)) (lf 7315742765)) (node (node (lf 114908697043081) (lf 94568939094056) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 9298077843139431333934) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 7674674279463350894614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986896983)) (node (node (lf 3825410071) (lf 963849490866094096) (lf 3825410071) (lf 3825410071)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 107763951239216) (lf 6510288983) (lf 6510288983)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 918828887084204062) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 7231916385199915925512) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 130857722298476) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 89619861585936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 95662746484776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 108861181181966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135037413930401964)) (node (node (lf 7748434236364146507923) (lf 98966985769012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9298167918430513791028) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 130851950936086) (lf 121510330671253) (lf 121510330671253)) (lf 1693418338862694456)) (node (node (lf 119307280507017) (lf 810727102998806544) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416614552) (lf 698140415546802196) (lf 12416614552) (lf 12416614552)) (node (lf 123159866687640) (lf 7674728341350577111096) (lf 123159866687640) (lf 123159866687640)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 98960878764062) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 134149546344456) (lf 44535120453701) (lf 44535120453701)) (lf 7315693605)) (node (node (lf 96216999387271) (lf 13086556190) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 5235081256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 7305649324896429572116) (lf 53331750412361) (lf 53331750412361)) (lf 202317522141232)) (node (node (lf 117110136316053) (lf 5235040320) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 963882476215304256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 108862657576996) (lf 65426781003799) (lf 65426781003799)) (lf 1153060608667254972)) (node (node (lf 1279072875734794252) (lf 810731499300306968) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1400987) (lf 891803996086911014) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 108864805060676) (lf 1728715) (lf 1728715)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772016811) (lf 116553870213150) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7305703363693911605260) (lf 15772246155) (lf 15772246155)) (lf 6912794663)) (node (node (lf 1140957193) (lf 112155286855710) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 7822338316140471222316) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 114359142055956) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 100615582834823) (lf 6641512492847125954576) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 1135030259721961544) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1153029267886997542) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 794641) (lf 9297933715856727310360) (lf 794641) (lf 794641)) (node (lf 138551150149804) (lf 13288562758) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980386013) (lf 1153056757691367492) (lf 16980386013) (lf 16980386013)) (lf 3375413))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 303139) (lf 810731501045317656) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 14496522328) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 9002983994349209714758) (lf 6510338127) (lf 6510338127))) (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416781) (lf 5235081246) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 101164465455116) (lf 59928820162573) (lf 59928820162573)) (lf 16577781927)) (node (node (lf 3288473609) (lf 116559171977246) (lf 3288473609) (lf 3288473609)) (node (lf 4362477585) (lf 7527091332868290822190) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 135249863294996) (lf 14430134419) (lf 14430134419)) (lf 139104664461525)) (node (node (lf 819738705199775878) (lf 9297843639466133225488) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 698136016694919176) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1153040263003439142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326211))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 4832165918) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 1153002877594271752) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 135253889826896) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5167489035) (lf 3539321) (lf 5167489035) (lf 5167489035)) (node (lf 8707709976289488486564) (lf 1135023662652096542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 90169483231246) (lf 130306155323589) (lf 130306155323589)) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 783720904101576748) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 98960878862388) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 7969876227838769135638) (lf 119311307530437) (lf 119311307530437)) (lf 16577781943)) (node (node (lf 3825410069) (lf 819734300642836496) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 1062934733606715404) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385289) (lf 118759067680816) (lf 5973385289) (lf 5973385289)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1135001672419213342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 7969822176946659196936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 135256305746036) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 79169334018064) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 1135006070465789992) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028197523471) (lf 129751902421006) (lf 61028197523471) (lf 61028197523471)) (lf 16040943791)) (node (node (lf 3556974613) (lf 954863187500105782) (lf 3556974613) (lf 3556974613)) (node (lf 134702859493557) (lf 1008906378532094006) (lf 134702859493557) (lf 134702859493557)) (node (lf 9002984002601856041108) (lf 6789194542823244169252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347548)) (node (node (lf 119309428007049) (lf 918813493921579024) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007667) (lf 828747553654112278) (lf 1007667) (lf 1007667)) (node (lf 778315) (lf 108863999754296) (lf 778315) (lf 778315)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218129416) (lf 1008905279020367902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933166964745) (lf 6051171644292049518604) (lf 48933166964745) (lf 48933166964745)) (lf 15906676933)) (node (node (lf 95667109314694) (lf 98966985670686) (lf 95667109314694) (lf 95667109314694)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 7674674278363839266836) (lf 6510223437) (lf 6510223437)) (lf 16443662547)) (node (node (lf 7822230218758660702340) (lf 123151745286179) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 123151745400896) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511405016791359471638) (lf 129753378816036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248936159)) (node (node (lf 253969) (lf 83568118448152) (lf 253969) (lf 253969)) (node (lf 532541) (lf 891809493645049904) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 9002947964452679057476) (lf 6510321741) (lf 6510321741)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 918817891968090136) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 16510050422) (lf 1564855) (lf 1564855)) (node (lf 6375989279) (lf 134153707094086) (lf 6375989279) (lf 6375989279))) (node (node (lf 83572078723204) (lf 3441009) (lf 83572078723204) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 138546787188766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 7969885229540465754124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040960235)) (node (node (lf 79724190736521) (lf 117660831105054) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318457409680) (lf 95662746632238) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 7305649325995941199894) (lf 48933972369477) (lf 48933972369477)) (lf 1135041812513980628)) (node (node (lf 963870385950048390) (lf 810727101253795856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 747682759421771784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 17181229094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 117653515862046) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 82472499068936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 130856380121176) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 783720896249823272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1153012773601722382) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605)) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 963869282075672628) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 108861718052886) (lf 117112149942421) (lf 117112149942421)) (lf 7986913369)) (node (node (lf 5972893705) (lf 6420241635954756255760) (lf 5972893705) (lf 5972893705)) (node (lf 4362543129) (lf 828747553117241358) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 130853695766576) (lf 5973286937) (lf 5973286937)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 918829986595848222) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 107761266884616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1990891)) (node (node (lf 43433863553039) (lf 83567380250648) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 112155286831144) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 6051207677487115059220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449976881)) (node (node (lf 5704687637) (lf 10939334720) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 5235081280) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 9076590807967389319204) (lf 48934106587207) (lf 48934106587207)) (lf 114852565098911132447113276)) (node (node (lf 972878684850667656) (lf 1008885487811166224) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 10403102742) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 129754720993336) (lf 1827037) (lf 1827037)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 7181017131) (lf 918834384642424862) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852041) (lf 6789140486433576091660) (lf 48933703852041) (lf 48933703852041)) (lf 15369543845)) (node (node (lf 26939175854093) (lf 4496818206) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 918828887084367916) (lf 35737416622097) (lf 35737416622097)) (node (lf 101553310987325458780586000) (lf 1153022669609173012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1108019665060905138)) (node (node (lf 47830836387863) (lf 138549404860480) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 1135023662652096576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 7231916401692590342182) (lf 119311441748119) (lf 119311441748119)) (lf 140753999085758)) (node (node (lf 4362330129) (lf 1134990677302820888) (lf 4362330129) (lf 4362330129)) (node (lf 8389107765) (lf 12349300792) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 129755526299716) (lf 8389369941) (lf 8389369941)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1008889885857677336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 7674476113383164837896) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1153055658313941062) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1008918473160097822) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 114358605185036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187)) (node (node (lf 114908697059465) (lf 123158389325854) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 1135002771931004974) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 91269531746326) (lf 48933972254741) (lf 48933972254741)) (lf 9298262528114529304756)) (node (node (lf 31337759301653) (lf 918813493921300496) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 10402988040) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 8707691961886615994416) (lf 5973401685) (lf 5973401685)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 810742494416699422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 7231871349203642138632) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 9003074076237361938520) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 1135001672419213352) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 107761669537806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413930598604)) (node (node (lf 14161191059) (lf 95668450885678) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 98961281581108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 9076770944255903072278) (lf 119311307415701) (lf 119311307415701)) (lf 206716105818200)) (node (node (lf 101715094462613) (lf 7822203192758487072784) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717040857240) (lf 10403037198) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622493337) (lf 1153051258790969392) (lf 123709622493337) (lf 123709622493337)) (lf 3473693))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 1135002771930857502) (lf 31339370061861) (lf 31339370061861)) (node (lf 126457193447558) (lf 8781623031379431981064) (lf 126457193447558) (lf 126457193447558)) (lf 8929278100447367282850)) (node (node (lf 81605370723237347941498886) (lf 1008913529116033048) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 123151745286184) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 82473304375316) (lf 53331750412365) (lf 53331750412365)) (lf 202317522370608)) (node (node (lf 117110136283283) (lf 112155286855744) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 138546787188800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 7969876235535350530084) (lf 65426915254295) (lf 65426915254295)) (lf 1153060609204256988)) (node (node (lf 172045) (lf 83565568311320) (lf 172045) (lf 172045)) (node (lf 1564827) (lf 11007123492) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 17181376568) (lf 1827027) (lf 1827027)) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 4832362526) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 90169349013516) (lf 5302231115) (lf 5302231115)) (lf 7449927719)) (node (node (lf 44531361898505) (lf 13086818334) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 1008900880973955116) (lf 26941055115281) (lf 26941055115281)) (node (lf 15034097808) (lf 7969885233938512265236) (lf 15034097808) (lf 15034097808)) (lf 8389566549)) (node (node (lf 84023517546404981246148614) (lf 112155421147171) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 117653516173384) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 7231952430489609371686) (lf 119311441649815) (lf 119311441649815)) (lf 17249050849)) (node (node (lf 532505) (lf 1008889885857480728) (lf 532505) (lf 532505)) (node (lf 12685058221) (lf 13154345028) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 17181474884) (lf 1024093) (lf 1024093)) (lf 3506479)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 94560953106462) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 6789068426640514777096) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 9002983999846767853648) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 123151745400862) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 129751768203276) (lf 130305886871749) (lf 130305886871749)) (lf 8389501005)) (node (node (lf 114910844559501) (lf 107213926793256) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170899) (lf 963865983540903982) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 101165136543766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986667575)) (node (node (lf 5972893719) (lf 1008885487810887696) (lf 5972893719) (lf 5972893719)) (node (lf 3825655849) (lf 792718755963994124) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 108863462883376) (lf 5973401673) (lf 5973401673)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 94563234840606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839618) (lf 7674638242969750470664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925349) (lf 134156257230956) (lf 1925349) (lf 1925349))) (node (node (lf 918813498284261508) (lf 79169333739536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957880799342247591950) (lf 1008901980485435432) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028331806791) (lf 8707754993589701623822) (lf 61028331806791) (lf 61028331806791)) (lf 1135037413527748780)) (node (node (lf 1220629) (lf 1008905283517022260) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 100060390490166) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 134150485868566) (lf 134704470204565) (lf 134704470204565)) (lf 206716105588792)) (node (node (lf 119309428007063) (lf 7822230214356251344912) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 10403086356) (lf 499755) (lf 499755)) (node (lf 123159866671256) (lf 7969876246530466807864) (lf 123159866671256) (lf 123159866671256)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (node (lf 89462576903014139050622984) (lf 918833285130780702) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933166964805) (lf 135249057988616) (lf 48933166964805) (lf 48933166964805)) (lf 7852564549)) (node (node (lf 783705509597364358) (lf 94568939094046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 1135019264605519912) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 7969732111551181389844) (lf 5436465225) (lf 5436465225)) (lf 202317387923504)) (node (node (lf 117110136283269) (lf 13086867520) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 1008918473160097856) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 8707755005684329529380) (lf 65426780905495) (lf 65426780905495)) (lf 1139544861982818492)) (node (node (lf 2080563215) (lf 819738698689265688) (lf 2080563215) (lf 2080563215)) (node (lf 855787295240175770) (lf 11141341222) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 9002902928456405270596) (lf 1728667) (lf 1728667)) (lf 3375401))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 117653516058654) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 7674638245168773726220) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577847527)) (node (node (lf 26939175837705) (lf 112163272884254) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 7896125292435443646508) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 118757188632596) (lf 14430150867) (lf 14430150867)) (lf 68727329169461)) (node (node (lf 118207768879239) (lf 6715299469142098378768) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 1008918473160114252) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 108862791794726) (lf 135804116164759) (lf 135804116164759)) (lf 3219847)) (node (node (lf 794689) (lf 783709902341521432) (lf 794689) (lf 794689)) (node (lf 1564735) (lf 1062958374113345606) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 114362497499206) (lf 14832804045) (lf 14832804045)) (lf 3391797))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7822230218754297856024) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 15838961772) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 1153040265150922822) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432581) (lf 3309935) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 116553870278686) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 8707691942095406694412) (lf 59929625468997) (lf 59929625468997)) (lf 15503777959)) (node (node (lf 5435957257) (lf 116553870237726) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 8264961095818015064110) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16309182611) (lf 17181081620) (lf 16309182611) (lf 16309182611)) (lf 139104664461493)) (node (node (lf 963853893275631750) (lf 79167521800208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 698139315229851656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 129753513033766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 112155286634526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 6789077433839769534472) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 17181573200) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5167521805) (lf 3187075) (lf 5167521805) (lf 5167521805)) (node (lf 8707655931444491223180) (lf 1008923970718318622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 9076536752677232869390) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639757)) (node (node (lf 936845489248256140) (lf 878297596391964716) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929043885775664726162) (lf 918833285130879028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 107762206408726) (lf 134704738771155) (lf 134704738771155)) (lf 16577650871)) (node (node (lf 5972893717) (lf 79169132494864) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 738675560569667598) (lf 3825639465) (lf 3825639465)) (node (lf 48933972287513) (lf 8707836077074692112432) (lf 48933972287513) (lf 48933972287513)) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 810743593928343582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 101164197019656) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 17181868148) (lf 1990887) (lf 1990887))) (node (node (lf 43431850270731) (lf 107212047908880) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015240155303) (lf 100059853537320) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 130851414065166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040911023)) (node (node (lf 5704458261) (lf 963870386754863158) (lf 5704458261) (lf 5704458261)) (node (lf 101716973625493) (lf 1135007169977516086) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 7305703376888051138596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675347516)) (node (node (lf 828746454143238280) (lf 79170072215568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751533025017898) (lf 891797948437413910) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 7969930289725995352120) (lf 680011) (lf 680011)) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135006070465789982) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 78074720927756) (lf 48933703852101) (lf 48933703852101)) (lf 15906676901)) (node (node (lf 1187857) (lf 100066497314846) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 7527082324569524437036) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436448785) (lf 7969822183543728963604) (lf 5436448785) (lf 5436448785)) (lf 16443662515)) (node (node (lf 954862087049461892) (lf 123156241842240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633159703) (lf 138546787237952) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 134151425392676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248936127)) (node (node (lf 532511) (lf 954846689523646488) (lf 532511) (lf 532511)) (node (lf 8389140541) (lf 936845489918836784) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 118760409858116) (lf 8389402717) (lf 8389402717)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 83568118726680) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 2097307) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 135253218738246) (lf 15101321431) (lf 15101321431))) (node (node (lf 83572548509830) (lf 3457393) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390292645) (lf 112155421147166) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 108861046964236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906726091)) (node (node (lf 97316511015053) (lf 123151745048606) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457409680) (lf 954858784151830574) (lf 97318457409680) (lf 97318457409680)) (node (lf 64327135158341) (lf 7969732112650693017622) (lf 64327135158341) (lf 64327135158341)) (lf 1135041812513980596)) (node (node (lf 1253401) (lf 819734300642754576) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 792718755695558664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1153052357631524902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3375433) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 123151745089566) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 8781325793804024987656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 134154915053656) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 94562295316520) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 96766553096206) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573)) (node (node (lf 5570224147) (lf 94568939372588) (lf 5570224147) (lf 5570224147)) (node (lf 64324987297813) (lf 1008905279020466228) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 114359276273686) (lf 134705007239381) (lf 134705007239381)) (lf 7986913337)) (node (node (lf 5973155865) (lf 774698305040252944) (lf 5973155865) (lf 5973155865)) (node (lf 3825541145) (lf 882790748645785614) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509781) (lf 134152230699056) (lf 123709622509781) (lf 123709622509781)) (lf 3211543))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061863) (lf 954858784151683102) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023044231) (lf 108860778528776) (lf 127008023044231) (lf 127008023044231)) (lf 1925315)) (node (node (lf 43433863667727) (lf 774702703288090648) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 5235015720) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 6789077440436839301140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449747505)) (node (node (lf 83418980840614172431630340) (lf 4832387136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 116553870278720) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254355) (lf 101166076067876) (lf 65426915254355) (lf 65426915254355)) (lf 141304224719085)) (node (node (lf 972878684850651272) (lf 1134986279256588304) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 747687708499165220) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 130854232637496) (lf 1810643) (lf 1810643)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 3154468875) (lf 954863182198259742) (lf 3154468875) (lf 3154468875)) (node (lf 12101460473106039095364) (lf 7231862344203410636812) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1099008066820014244)) (node (node (lf 44531361898509) (lf 13086752798) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477615) (lf 94563235004460) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 7674728321559367811092) (lf 123709085556881) (lf 123709085556881)) (lf 2007157)) (node (node (lf 47832447049751) (lf 138546787147840) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 1008923970718318656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 7674638259462424887334) (lf 122610110881991) (lf 122610110881991)) (lf 140753998954686)) (node (node (lf 6509813777) (lf 810731499300388888) (lf 6509813777) (lf 6509813777)) (node (lf 499757) (lf 12349038648) (lf 499757) (lf 499757)) (node (lf 761941) (lf 130855037943876) (lf 761941) (lf 761941)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1134990677303099416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 76974940848136) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 1153056757825585222) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 1135019264605519902) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 118756651761676) (lf 114912724082885) (lf 114912724082885)) (lf 1071986469458493610)) (node (node (lf 114910844559503) (lf 138549404860446) (lf 114910844559503) (lf 114910844559503)) (node (lf 3691421747) (lf 7822338317239982850094) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 7231916392896497319958) (lf 64327403610133) (lf 64327403610133)) (lf 1135041811574325428)) (node (node (lf 48929945346069) (lf 79170071937040) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 1071941932593037320) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 9002839867066505691184) (lf 48934106603545) (lf 48934106603545)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 94562295316510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 1153051261475323992) (lf 843811) (lf 843811))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 95661806960680) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1153029266276384782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135037413930598572)) (node (node (lf 12013723795) (lf 95662008434734) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 9298077846437966217268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1153040261929697302) (lf 134704738771093) (lf 134704738771093)) (lf 206716105818168)) (node (node (lf 119307280507029) (lf 810727102059282448) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717040857240) (lf 1062934733740933134) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866687700) (lf 1153052358302613552) (lf 123159866687700) (lf 123159866687700)) (lf 3490077))) (node (node (node (lf 1543626759) (lf 3490133) (lf 1543626759) (lf 1543626759)) (node (lf 26940786647049) (lf 819754091852234782) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575395639430) (lf 129751499767816) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1876069)) (node (node (lf 81605370723245044590043142) (lf 1134990677303123992) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 138546787123240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 1153003977911222292) (lf 5436465229) (lf 5436465229)) (lf 1657385143260282928)) (node (node (lf 99516071190661) (lf 112163272884288) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 112155421147200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 107763145932836) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609204256956)) (node (node (lf 499725) (lf 774702701744472088) (lf 499725) (lf 499725)) (node (lf 1466539) (lf 1062939682415673380) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1153051259327840312) (lf 1827019) (lf 1827019)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 112155286831134) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 91268860657676) (lf 15772262603) (lf 15772262603)) (lf 7986798663)) (node (node (lf 3288473615) (lf 112155286593566) (lf 3288473615) (lf 3288473615)) (node (lf 3288703017) (lf 1135001672419377196) (lf 3288703017) (lf 3288703017)) (node (lf 123159329734800) (lf 108861583835156) (lf 123159329734800) (lf 123159329734800)) (lf 8389566517)) (node (node (lf 100615582834835) (lf 684626310210977808) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 1008922871206674504) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 101166210285606) (lf 135804250415255) (lf 135804250415255)) (lf 17249042656)) (node (node (lf 794649) (lf 774702703086764056) (lf 794649) (lf 794649)) (node (lf 16980091061) (lf 1062957274601717828) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 1153051260133146692) (lf 15101305045) (lf 15101305045)) (lf 3522863)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 95660598951966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 129756331606096) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 138546787237918) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 17181016076) (lf 112713566560397) (lf 112713566560397)) (lf 8389500973)) (node (node (lf 114910844559497) (lf 95668450738216) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308936883) (lf 9298167915131978907694) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 8781478923887937257494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880279)) (node (node (lf 31337759301641) (lf 1134986279256309776) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 882790748511567884) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 8707755012281399296048) (lf 48934106505241) (lf 48934106505241)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 954857684640038942) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284410613892) (lf 96766150443016) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990885) (lf 135255768875116) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401546) (lf 107212047630352) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91277957943850287122169870) (lf 1135002771930857512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 114358739402766) (lf 44535523106831) (lf 44535523106831)) (lf 1957999)) (node (node (lf 1677893651) (lf 100066497396790) (lf 1677893651) (lf 1677893651)) (node (lf 99517816152213) (lf 918834384642506806) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 135249997512726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 206715971371064)) (node (node (lf 101715094446217) (lf 9297969740255699828752) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 738675561106538518) (lf 516147) (lf 516147)) (node (lf 761939) (lf 107764488110136) (lf 761939) (lf 761939)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 10920724719606218145828) (lf 98961281417246) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 40136939708425) (lf 17180983304) (lf 40136939708425) (lf 40136939708425)) (lf 7852564517)) (node (node (lf 79174434898054) (lf 94562496643102) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941189365801) (lf 138546787237928) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223439) (lf 90169885884436) (lf 6510223439) (lf 6510223439)) (lf 7986913395)) (node (node (lf 810731505810817156) (lf 116553870237760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 1135019264605519936) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 114360215797796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001711)) (node (node (lf 6375596047) (lf 83567178924056) (lf 6375596047) (lf 6375596047)) (node (lf 1548349) (lf 1062940781927301158) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1153030369411907652) (lf 1663131) (lf 1663131)) (lf 3424553))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 123151745286174) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 7969786150348663422988) (lf 1679437) (lf 1679437)) (lf 16040911047)) (node (node (lf 44531361882121) (lf 10939383838) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 9298113870836938735660) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309199059) (lf 129752305074196) (lf 16309199059) (lf 16309199059)) (lf 139104664576213)) (node (node (lf 118209782161559) (lf 684626312492679184) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 1008923970718318670) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8707755006783841157158) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 4362280977) (lf 783709903281045528) (lf 4362280977) (lf 4362280977)) (node (lf 4362592311) (lf 1071965573368102982) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 9002947965552190685254) (lf 16980353237) (lf 16980353237)) (lf 3424565))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 819738699360550936) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 15973179502) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 129755660517446) (lf 6376054863) (lf 6376054863))) (node (node (lf 684626317392527492) (lf 3375473) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 117653516124190) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 7969876222341210996748) (lf 59928551661581) (lf 59928551661581)) (lf 1925227)) (node (node (lf 44533509398537) (lf 117658683621406) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 95662343979054) (lf 97318524526737) (lf 97318524526737)) (node (lf 8929188018558074372242) (lf 9003074038853966594068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664330421)) (node (node (lf 963870386017198226) (lf 774698303697960976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 698140414741495816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 134151559610406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 5234819102) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 7674521149379438624776) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 9003074071839315427408) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167489029) (lf 3219847) (lf 5167489029) (lf 5167489029)) (node (lf 8707709976289488486540) (lf 1135024762163740702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1153011674090078222) (lf 130306155323533) (lf 130306155323533)) (lf 139104127639725)) (node (node (lf 936845489248256136) (lf 94568939257900) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 98961281515572) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1153029266813255702) (lf 119311307530389) (lf 119311307530389)) (lf 135805189939383)) (node (node (lf 31337759285257) (lf 954842291477217296) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 747682759824424974) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 8781623053369664536624) (lf 5973385241) (lf 5973385241)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 95661806960670) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 8781478916191355863048) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 17181884534) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 1008906378532012072) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 17181032462) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131407344877742)) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 1008906378532159542) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 7969786163542802956324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020088513050675216444)) (node (node (lf 972861642219094152) (lf 954842291477413904) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 936833944711200790) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 114361557975096) (lf 1007691) (lf 1007691)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 100059853537310) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 6051207673089068548108) (lf 44535120437257) (lf 44535120437257)) (lf 16443547845)) (node (node (lf 9346855575561) (lf 4295254046) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 9297969755648862617644) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510223433) (lf 101165002326036) (lf 6510223433) (lf 6510223433)) (lf 16577880243)) (node (node (lf 954862087250813060) (lf 123151745310784) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855654) (lf 963886874261880896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 135250937036836) (lf 119311441748167) (lf 119311441748167)) (lf 16577847487)) (node (node (lf 794655) (lf 963853888912605208) (lf 794655) (lf 794655)) (node (lf 4094074925) (lf 11812429872) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 9002983993249698086980) (lf 794717) (lf 794717)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 954846689523925016) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 6493884492663606050824) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 17181491270) (lf 1843423) (lf 1843423))) (node (node (lf 83572548509828) (lf 3482023) (lf 83572548509828) (lf 83572548509828)) (node (lf 130304007577771) (lf 954875276826345502) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 8707754992490189996044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059)) (node (node (lf 114908697059469) (lf 123156241842206) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879694480) (lf 963865983540789294) (lf 11879694480) (lf 11879694480)) (node (lf 46734814781461) (lf 90170020102166) (lf 46734814781461) (lf 46734814781461)) (lf 1135041812513849524)) (node (node (lf 1677910037) (lf 79169132412944) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 882790748243132424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 7231952435987167510576) (lf 1777753) (lf 1777753)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (node (lf 25841275035655) (lf 138546786926622) (lf 25841275035655) (lf 25841275035655)) (node (lf 97926681115941660810297348) (lf 1153003977105915912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 135254426697816) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 918828887084204072) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1153018271159943182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845)) (node (node (lf 10134659219) (lf 107213927071788) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1135006070465888308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 118757322850326) (lf 121510599237781) (lf 121510599237781)) (lf 7986683961)) (node (node (lf 48932092846089) (lf 7822194185559232315408) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 891797947900542990) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764505) (lf 135251742343216) (lf 119311441764505) (lf 119311441764505)) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663433) (lf 963865983540641822) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200121538) (lf 114358336749576) (lf 126458200121538) (lf 126458200121538)) (lf 1925283)) (node (node (lf 81604190059559036492267526) (lf 89620398735384) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 116553870213160) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 7674521155976508391444) (lf 1712209) (lf 1712209)) (lf 7315529777)) (node (node (lf 99516071190675) (lf 13086818368) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 117653516124224) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 8707691955289546227748) (lf 65426915254343) (lf 65426915254343)) (lf 141304224719037)) (node (node (lf 1269907) (lf 79170072281104) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 882795697320525860) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 134152767569976) (lf 1810635) (lf 1810635)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 7181033515) (lf 1008906378532012062) (lf 7181033515) (lf 7181033515)) (node (lf 12101460473106039095304) (lf 7305649320498383061004) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1892455)) (node (node (lf 1140973577) (lf 10939334686) (lf 1140973577) (lf 1140973577)) (node (lf 3288719377) (lf 954857684640202796) (lf 3288719377) (lf 3288719377)) (node (lf 15034097868) (lf 7969876226739257507860) (lf 15034097868) (lf 15034097868)) (lf 7852679253)) (node (node (lf 84022336846697872777953286) (lf 112155286896675) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1135024762163740736) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 96768163708966) (lf 122610110881943) (lf 122610110881943)) (lf 140753462083774)) (node (node (lf 6510092319) (lf 819738698689347608) (lf 6510092319) (lf 6510092319)) (node (lf 8389107757) (lf 936856485035114564) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 134153572876356) (lf 8389369933) (lf 8389369933)) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 83568118792216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 78074452492296) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 118761215164496) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 116553870327838) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323595) (lf 8707836057283482812428) (lf 130306155323595) (lf 130306155323595)) (lf 1941613)) (node (node (lf 97316510998665) (lf 138546787147806) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 7896125293534955274286) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 96767089967126) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 1677910025) (lf 954842291477135376) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558569) (lf 698136016963354636) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 1153022671488221232) (lf 53332287348809) (lf 53332287348809)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 94562832187422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 91268592222216) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 1153056759033544792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 95662343831592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 7969885230639977381902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1067481769849749676)) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8265096207105371308084) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 129752439291926) (lf 134705007206597) (lf 134705007206597)) (lf 1693418338862694456)) (node (node (lf 101715094462601) (lf 810727102596153360) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416630936) (lf 1071941932995690510) (lf 12416630936) (lf 12416630936)) (node (lf 119311374647448) (lf 7305793459875714990136) (lf 119311374647448) (lf 119311374647448)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 98960341893150) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 130851011411976) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315693637)) (node (node (lf 96216999387275) (lf 10939072542) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 112155286896680) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523155985) (lf 7231862348601457147924) (lf 44535523155985) (lf 44535523155985)) (lf 1657385143260282928)) (node (node (lf 117108257235077) (lf 10939383872) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 954875276826345536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 47834326425623) (lf 7969885242734605287460) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609204125884)) (node (node (lf 761869) (lf 783709901133430808) (lf 761869) (lf 761869)) (node (lf 1466523) (lf 828753601303609382) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 7969885260326791331908) (lf 1826971) (lf 1826971)) (lf 3309863))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 40134925950981) (lf 40134925950981)) (node (lf 11745452171) (lf 5235015710) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 6789194529629104635916) (lf 13758980235) (lf 13758980235)) (lf 7986798631)) (node (node (lf 5435957263) (lf 112161125400606) (lf 5435957263) (lf 5435957263)) (node (lf 35737416605713) (lf 918828887084433452) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 7969930269934786052116) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 118207768879251) (lf 6420151563962208682000) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 1008923970718318664) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 107763280150566) (lf 135804116164807) (lf 135804116164807)) (lf 3162371)) (node (node (lf 532497) (lf 8264916047727113371672) (lf 532497) (lf 532497)) (node (lf 16980091053) (lf 13288824902) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 1153055658179723332) (lf 15101305037) (lf 15101305037)) (lf 3244337)))) (node (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 100059182333982) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 7969660047360073564168) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 130855843250256) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 963886874261880862) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 6051198666989325418510) (lf 130305886871693) (lf 130305886871693)) (lf 7315497005)) (node (node (lf 792713258540826760) (lf 10939269160) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 819754092523339828) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 1153022669743390742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880247)) (node (node (lf 48929945346057) (lf 774698303698042896) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542185) (lf 936833944040112140) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401625) (lf 1153030368069730352) (lf 5973401625) (lf 5973401625)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 963864884028997662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 7231952413996934955016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 17181802604) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 774698305241579536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 98960341893160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 118756785979406) (lf 61028331806735) (lf 61028331806735)) (lf 7449731119)) (node (node (lf 3556941843) (lf 100060054945846) (lf 3556941843) (lf 3556941843)) (node (lf 134702322573461) (lf 100060793143350) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 17181098006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1024123)) (node (node (lf 119307280490633) (lf 819734301314039824) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 747682760361295894) (lf 516139) (lf 516139)) (node (lf 761931) (lf 7674737348549831868472) (lf 761931) (lf 761931)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 954862082686615582) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852103) (lf 1153051256106614792) (lf 48933703852103) (lf 48933703852103)) (lf 6778560549)) (node (node (lf 95667176464522) (lf 107213926793246) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737416622125) (lf 1135023662652096552) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465169) (lf 91269397528596) (lf 5436465169) (lf 5436465169)) (lf 7852679251)) (node (node (lf 954846693886673028) (lf 117653516083264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772698647) (lf 116553870327872) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 118758262374436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249001695)) (node (node (lf 10551960982613777367054) (lf 83567715794968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575925) (lf 1071947981182058534) (lf 4362575925) (lf 4362575925)) (node (lf 999920077649821850) (lf 7969930296323065118788) (lf 999920077649821850) (lf 999920077649821850)) (lf 3457321))) (node (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 138546787123230) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 96766418878476) (lf 59928820162629) (lf 59928820162629)) (lf 16040911015)) (node (node (lf 3288473613) (lf 5235040286) (lf 3288473613) (lf 3288473613)) (node (lf 4362477609) (lf 9298122878036193493036) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 130851816718356) (lf 14295916691) (lf 14295916691)) (lf 139104664576181)) (node (node (lf 118209782145171) (lf 684626313432203280) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 9298167936022699835476) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 114360350015526) (lf 122609976533143) (lf 122609976533143)) (lf 3260675)) (node (node (lf 6510092305) (lf 6715425574329711493144) (lf 6510092305) (lf 6510092305)) (node (lf 4362592303) (lf 13959913552) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 118760544075846) (lf 16980353229) (lf 16980353229)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p28658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e76195851702993e6e33884c308913e6632586c69f2f0ea45114f95841221622a3c1b10115150e2a185cd0a8d110620e84409f27034c3d1882a9f2318ec3634f8f8bb217542c14f8d87960b3a3d5c8a50f553e1e20e8f8686730d0419c83da82e704ac0b94f8b89fe177a7c4c6470c92007a7c3c041095a10fa7c2c4ab093a177a7c1c5770bbd112e029844a9f0300f40af4f7f8d161ada7bec40d07b5090e1bc82429ef71a2c3634f17883a3c5a2c5c58b0d653c9e370874d0e15207e793881e9ef3081433b836504693dde10482429eeb0abc1194675855a038a225c4170cea153c2254f73838602327b8c007002e199c29884409edf14cc0af456f8ade15ac2ef4f6d856208ca7b5c6b50b17192c38545898b12174c2c54f6980e23ae27b3c5af1ecb13ec2c34f638dc2199c3294f618cce14c478e4e57883a395a3c9c86d0f253d7e0dc845580c2022a1c6c68100ca11521c5c38b079e0e320b8c05503b605c244ac205055e08cc06787d30f4722543d14f5d8016001c0c14f5b800e0612227c41f089d1ebe44187ae86b701ac229435786b60f241ab4f598bea1834314485980e221627abc571089d0626205876c830f062400981869eab081c01f82208e2b0eb41d48a008e1f04bc0ae46bb8e2a18f438746b98d7618ec35c4f53878e1dcc3b747e7911e1f9a7a8c6f50df22daa3f4c81d0fd13d3e13382bc845319ac1144f4d8a56177a455c2bd115622b43f64f4b8dc21c327a4c60f0c513d1e20483849e8b388470b87311b8d0856101802d050a0852318c6e10e2118be31885cb0c5d201e44e880683e307dc0f881e313b902ee0e880ba9e8713f43754f41841609cc00f4f3f8eba1baa791c0531e45112620b84489e7b0c641ed4f3b86b20ee279cc0f7182d3ba60dc8ee89e6f1cb43958dc89e6b01140af4f33841219fc3294f3180a2014c6bd4f2f840a065c1b2807d046a3cb6070878e9e5704dc2b5850693a3023402f8124937b27444de86f31375274637a86f913a13ca604087c98f923c9e45387908fef22543fb4f258a46177a791c41708920204414c829114a1e3a790c5191e3f22bc429c89d10a5394639f8e509e3b107401d84409e3707944c24f199776074c5d04f17808a110278ac4471bf53c4e1ff8410913722bc39b87878f0e226a3c2c8ab0f0a226439e4f1185d208b46b7442d882a10b2787c8a510513c362e885dd0961000600080aa9e17080c10a4c8399ce074c64147458e7e1d12784c061010d3c1e63f81d319c131ee07c8105020631ea666c1a1032e06a46664f0592ea07944be4f039842074c60a47438e7e1d0a780cbbb0342063c5c98eff80c22f2a5dccbb9170e063c5c24bb98342065c5dc4efd8e7e0fac3a24efb99f63be60e98c949def324c0e98cf89deb33c40e98c889de71b8c2ef40c18e0e1d5a05ec0bd00120302778c6110e4a1db22dfc7030dfa194a249c3ef0d421d22246c48d0b7e124a777c5ef0d363942776c85d0f753bae2ff875882cf1d5c3ac86e10cc2194a0b0c1610016059a047c207007219a41a38226811b023c003808c9dd30184046477b808a10f23bcc0050ef61de2773c69108f5115e037841f0b021a0422b4ee5881a1dc2771c2091dc53b1e20f8ec69dc70ddc1214ee188161daa29bc5290a6e177a76fc32107b53b762fd84b49db70c641c34ed99b8e385c3978e229daf00640c24451883e114276ac41d040e011c00f4ed389f6177a768c6630952110a767c27105412ede5db85de9d9b19ac023843e904b21b44124ecb914e1f22764c6e10e5111462b984509d8f15cc22a409d83a20272762c2c505820f6a761c41f08a13b0620f84529d7f1a141684eb9883e3ae275ec4c70f7b1e243de4ebb898e21044544eb98d0a114a75bc68304853ad609781829d6705440ab801e9d63192c3864eaf84e20b52756c5fb0a7d3aae20f84569d53107c753c68508ad0916104868504892086410879b912a1e6a752c6570db5210645b88409047208c3d4c8830f51220644a88809d471b843854e559caa200e2fb84b08f1b1e344014ea1914e207a42cc6850485211e45b88588f131e2442347e3915a1f8a430c87910c121763c3885c9d3f218443c88089d3b209443687cc8f631ff444e87b09d37074406e4e998dea0fac3a34e978422352274ac7fd113a22ba749c27105a13a46455869d0f0a222436d4e8f9cd61a7445886d7111b1e244464e6b87da39aa73ec3e91cf93a361c78e8b87aa0b62744c20b041a0f6a743c271054d3a1623b85de9d070fdc358875a9cb71cfc72d4e81838e0ce40e54e7f80be022400480dc9cfb1cfc2f986f50e8d39ee73084109cf31c5c73bc6bd0ee11fee45687fa9ceb108421185de9ce7164c27c851c9ce313e42b04e6f866e399a736ce4f0db539ae2f9869d0e9139a618c8e6784e20fcc1ed4e6586f61dc2731c73f07421bd420887451cc3393440a499183ee264272fc8ab0f0a222436c4e5d862a0da272dc5f30e8d39660ac81cc9caf199c22047cf8f8e038645287ce81bf037c00880e09cab13b472a81e31cad206e3c6881a8feb1e343fa4e5789da39540fb8a729cab27044c8c1e513211fc644787f08fd722dc3f54e5389f61502728c6d70e92393e4448e4d915a22aa3dcc8b70f711efe43c87be9c970fcc15147b5877e0a2a3c5c78b0f69392617686bf0db1) (ReplayFast.packedGroup 6 0x3f5c6ae89cf1a823574002816f1fae02340728d0d022e13ac50b80551fa220ac3d185b901a2024463945b982de05ac5b944eb80aa31bc0ed8091142e03440c7819b0f3e33646ab884d006e336c2dc84ea9a1b22dc687489d855e08ca0b7cca302de018c75480051aba354401d808a8fa70f1c1c7416f9fae357445b8005113a05bc6a68d0f139e1f4a66ec5d50c591f4e0ed808d01ca3504686805519ba31cc08b8d49055e03543d187d3046e0d741db4cdd9aa23eb40e98cdc82df02340728d510076022c0098d411a1e01541af8eef1d1e045c6ac8fb918e612f40cc809101a21e943d7816f02563dbc66e4eef9a1e06640ed89d29a1b19e46ac4d0b86320d4a66bc03b1997018c045400599463f5c0028c9f916e35746ac84bd1996343a002cd5d000a3f5c6a84005800a328a636c063011100160028f871aba3f5c63681bf19ae045c64f4cd79aba22dc68581db01ee3432636c89d1ec222dc6ae8fd703863f524dcc9b907422712633c31f027122767eb889d1ab90cae7478d4c800b328c6ae88b7000a0cac0df8c6d1fae319c66584bd1ddd31b67eb8eef08b231b40e98cd686570cac6514d118a7e17642584d098baa18a2599c0631cd50cae6ae88b7000a0cac7eb8fda86573d8c6af40059946001445b8d5d1fae3f740df81c31ec20d5c77784bd16660cac665c1db15050cae6658d0906563442633cc6703a6332a7eec8b71aba3f5c0028fdb9ab212f45b98d5f0aa2343a7ecc53b1cad3f5e0328ec29a1b357426d89949a17343422f8d0a800b22dc6ae8fd700ca018c0028ca29faf328c45b8d5d1d8622740df81c31ec23f566a683571a1e076c6ac8d6519ba12f41958a5c9fa711dc04e4bd197a2177a002c89d038635340df818d1ab2105c02c8d0f18e6350466e835f0256076c048802b040a05bc3d780049d1b10247464fcd87360e9452a4fb983b6343a7dac48108593dd60308184939f12f46ac48b7939e018445b800b0309273e7da8d5d116e00ec01a8f75006e02144e74f7580c23dd27dac0611d853dd67618d519aa235627b1c4651aa922de03088b7011606dc6a64f2f812e12747734e998cfa3aaa6a8c4591aa9336e23e8481090635446ad8c638cc610fa45bc0611d86022c7af81b1116e3a646ae8c6316e62b647478eb71ab2336c6af4d4b9a96351a74cc061011606c404481171159336e2a78d66916f02246ae88b719b604947c38c9f993e117c6a386cf1ac1327e64f8d4499b7045c777845f19b6074c6384c6398c6356264fc6cf1ab5318e25e8ca2939f3a644e78eef097a327c0e98c629ddf31bc0e98cd89d3303dc0808c62913b22746af4d4b8a9e352a747cd49049a3502735c2c91aa719fc12048b7916e355c22c8d52916f119422f8d50915b3374453c1d318e516e630985b88f531ea400248a5942607944f4489d88be356244ace751f69223e0278f2e9107015c44a487f8e7e3bba43ec73f1d1d21ee20e8fcc90f3017c7dc487780a23dd2436c41d1ec5124e39f84928e971cfc3a5421984060862109c2030425085e1018216885710542154431882a10c211bc205046d08ce102823290d71cfc735481d8e7e3a623a3c73f0e8d1d2639f87489017207440547c1903a1f023dbc81d0f6d203e43c880e90ab21e443b484990f2215241ec8791091204643c883c8f0720443c1479590221e523c0c86d0f011e9e43687a68f3b21b43ce483b911e20ea419c88f10651f7e44787de9063227441847fd913a1ff23eec89d0fb91dfe456877e906f22b441b4863916e218a402c8b710091f1644187c48f33229c3cc4777914a1dda31bc87f0c6d21a643e863690cf21ec31b45c990ce1722432c8690b91218e43185c8901f21ac2e4477f90ca17221e2c80f078900163bf80048efb1df400247778eee00123c0c78100091e0e3c180049ed71d343308f6a9fa319e402e84bd08913f3e33e844e9f3701647cd4f598b5a3d62225c46308950d6e20f835a8453081c11442158cb20852795c4231e553d4e3078f529dcf1084773477b883a1dea228c06f08a13b4620e8ed09dc701b47714ec780de3b1a09cc1cf027109061048240847f082411f447b884211ea113c207044d088e1038222844b081c112423d841208f221ec41d0879110e20e8442864b083419245078846141a110c2070441396e1f88e5a887f107421f443b883a10ea75bc06d1d6d3bc62058ef0848b01c41224ecd883a3b32741c5ff1d053f36252843e9f9713ec2c1433f867e0f6a155c06304120b1c12042a5854a0f2c1554fc980ca3f1e33e8ec0871b107c2b8838c9f8b1a2c3594f878cc63e1a7e1c30f1cce0c42734c4091cd13f0603182428fb320443ec4fbf88ee12d27dec36f07b53eee01d8f5e9f7304440434eb784120e0c75b4fb784120de4341823e848708241214f578d023d5a428c8ad10a13ed677985df026e141a7a6c1330bbd14e629c8f4c885f10542174ea7883e01c47534235840a08d27d9c3f507b53ec633d8f7a9f5f039c0404f278cc23c9a42cc20910b13db61028f6c9f5b14cc0e085b690b30ddc42c4fab80d63aaa121c68304853ea634685de9f4f06f47d04fa59e5a01f27c1c57d1f05149e29385de88a7107c03284528f3f22943cf4fa3837e3e8601b808a9f3f183c3164003800605ba78bc5331e2d203645b880d07893dd6102824f1ee9)) (q (ReplayFast.packedGroup 6 0xfcc1fb8b5316461bd472d88af0ffa425c459878b0f0e0f2c1e383c907221cf439a87171a0236b42d985f515920fdc5a985f3129e252c1f983cb07ba0f1c1e4909b0a7e199c3868645213a33840e38c3d03a60ddc0be901d18fe35bc5a78d9b0536092c6a54d018e2e425c2d985f515922d4c2f98b23129e252c680909b0a7e199c3868645213a071c1bb817d203a2d3c2a78c4d049e35ea84ec1b7010602141c78139003e090421f80ad08ee035c04e509b827606f480181d9013e0a9409484ed204134062d985f50dea2b241c8854102760cd412a8d00a1332d2c27b85d310c618a4239909389da2d22680c6f52126340284bcb5316461bd456483910d762d340a583351b5a340412a9093837a3162846c60f09da18a21b9d05f20c20dcc2e685cb0bea17e40f28b3b169a2d4c1d78b230d761bec1d78b2302962b246808dad211a06f40d98e2d18b2164c1278b4f1b0e0de42c34373a0be41840f2894b129e2cec1d78ac9164642345a583730276074c0a58b4d21262c1c17480cd18fe32b40878f48a12709c42049093059e08e41b78377211207441ed5093881209c406b80d921120dc40ba801f01662e841ed5089838e021400f831f136f13fc09c4373a0c22b241d78b23211a42244db8cfb19c22eec1748b0704e210241ed837306de0dc468182d1059e334c2a990150b122d3a4dbc3af16462d2c072839102ae05440de9093041e089c80186650eb62d4c37a83e9066a1ff445789b6a1272b244a7894b21262c1c17486bf019a30f46d58d49195a14bc84ac24b1add424e1388409054202b400f90918472423e06c82cea113418456483af164642341c8908f0366183c8308ac9211e2c8c5a686f90c5218ac8448dad1a2e1aec801874d03b60a940878caca11318ac5918b4d0df20ba45838271081242243b983130d7630241ed508f96462d3437c8cfb19c234042c982e90d762d3c583860d02fa09c4314862b038e1d3408c82a6a11b0fa41c8858f0b6216cc0e081c3169e2d342f686f9029613e46708c210a3a0954845c8570f1a0cd2844c60f16460fa483080e50c5218ac5a584cf09da1dcc5a48b530bde11cc34d86f5136e22bc45887fd10760ccc843c1d3091d42163db8856a107206c451508185fe104283fc60b019a077a83ec665044d41ee19987fd115e1d1a83cce6d0e8541de27d85848e6f1be439b50758c1a16c431549b787e217cc73e8749136e1a5c34d8b31016e13b474382a7024a04a4139808301c541ce23984caa0e3342425a506f82b20d52836c069003d407e31e901ea0d713c431750699166215430b5067816e0a9a832c5eb1039418e1a486baa0c341844efc1f303ca277a830ca0903c229ca82fc1e703ca2d4282ec69b1691416e34d8a80a0b31a04227505787d61bec0a5833310021ff43c588af03b21d2c04f8697054d3af6305816d088e3af40ef503da07a132a74ace9506654156726881ca0a70d641ea82a2a0a30f44151504f8bd61bcc3a3504d8de6396a825c8530a311ece05487b2a09314942ef5047888e159281fc60d207d1ece21390450f661232822c3e70bd202a4821c14b03b141062d985f50c5540fe2d6862aa07b1ef40ef503b8fea212a81cc787115d1ece41d87b2a06f00e404550358d02114a819c811116540c63348222a05f1e1c39e502d997e076c697502b88f6177a814c8b11076123a813c2a104ea1aca812c5410a7a408e0228c62a0431984386901f8c961aca110c043044140760378ec2a037197c016497792fe25dc06689749f6700e41124f298e221c2c18c8fb28fe300b407d8f28878b0af43f883c4a03300f405f50178c1e1db280ac06b1f8d14be034852e9f3319147cc50138cd6011c1124fff8cd63ffa808c2550cba0cb403e87c9042d403e01e81648007076c001500d848239a47bb500b808210f2804c66b008e110a803c0971dcd4016325863b0e213fbe1638fee9f5f008c0268faea007010c1a78fe4a0030d1c1134fff808e11022b6c56d0ace177a7fec4950bbd3fee299877a9fb301147ec487b808221ea7fcc48f1fef20ec4324f6d8ce63db27fac345044d3fb6339802301ce3fb27dac65f1f693fce338802301fa12ec791469588ea1a527f8c31907113fbe08a830a9fd70c9c7f54fed856a3cb60408f2d04653fae1ae83b09fd31a141204829809a3e6c414807e9e1306e47844fe780720222016c02d04fe3c2a7f2c669044d3f8e2e585869fc30fcc7434fdf816e12ca7eec1591ca53f6e0bb8138800701543cf87ab0006033a7eac5d30c513f460db84549f730184044442f8cbe3c2c74e842e9f5b3ddc12082271cd208927c9c66b044d3d8e1e882a69ddf1e6c3be4e8f852608926abc0390441354e0328d5180760222686c05f011112e601a8088896712cc2e784b8916f00c445b452f859a354a293c52f0a4d336e02c8f9b05663e4a66cc31906a1327e341824098e70c847a14b7383b6156c54c40d5855a035229dc53b0885285e32186b29043164c4c040d580aa035232bc657012200bc14180ab104210b206ac1db01a9273e4f381e5142122de289842a909b102c1ed45b98bf21d4a275c5f50a7d05be2fb84ae800b328c00280631d5205bc64f40d182a604e2002cca31aba22dc0b78fd701a2343c002808d01ca35640ed8d41097a01547e8882b0f4603541578d4881a3) (ReplayFast.packedGroup 6 0x2a42f085f91516124c459878b03b21a847cb86d705e2288a1b7c0a7146e0f841b788f3099e13b45408a8308e61a7c3b98a8b0bde1d24458883b0152123a479c36f13be029c51b83e10c1e1dcc3148a8b0b1e16cc2d882f90d3a2a1454384f90de617ac82788af10a614747cb86d7916a206c45887e7014e28dc1f08411077e074c145436f814e28dc7cf8a83099e13b454080a90be211cc17c869f091e20dc444860f218a1b5a14dc6610e22192c35b40a7a0c228244c88a0905364324504829b07c6029c1c8836f078e0fcc1fb8a591516365437a88af11621e1c4468a4911e61cf42c7905a94930a6c51148f385fe1cd436987170d7a23be307877086df0a6c50483e3014e0e441b782db060e29247898815102e39343c390871b2a2a2c83d858f0e7a1bb4853436f853628241b780a686e31e34451436f87c60e4447988ef14460bfc6d88be70ee62a2c2f98d95115e22d43fe87871036104478983fb077a0ff45248a6904e239a41ed8a5906de0dc437a9057059e0ccc39e8a8501b2035c09d858f211136562f9904d218216cc54247bb82d21582053c29b1412029c54581fb15123e5c3b98dd2885f08e47a340a7941226448658a0907ca0a6c053842f150a413445a881b1f2e43342088f1307fa2924534830717c239a2217c5f50b6639647a4811d14460ea485c40a78536432c2f98a0907ca09ec52c83a11cfa1bd445788b1116a1ff441d881b1b2a14242fa85b31e92416c26784ed15062a04239848f0912074c05387bb066a0ef4840842e9b2b0f9452c8e7d116a206c86386f507421d0435d8d95219b0bfc51150cb94120a6c864c1fb1511431e16d83071492288c1cf8f12a18b1af435f876f081a2922860d05b0e91421e2f085f70bf22a04545869b0e91416e34b90c120b541761ae822d073635d484e8dcc94130a6c53949c18c2e253e42a88a08aab0c541ca87ba8a1b072401a8fb88537078414d81e51412417c0f189c10a1a163c2d885b3169e2d3427c85ed0aaa2d4c1fb85f9129e20d4427860f0ee618b43ac8757099e13b434b86ed16922d2c28e8473210d253e4a7894b108e39c459d8d4b8bf20fdc307877308161d643b6876f0d4e352a2aac5b3169a17b42d88b4f09f2163c3a086f3209a22a4457860f108e214c738851d167604ec0a5840b16460fcc18c835506a219a438586e10eda1dc41c383890c4a14bc0dc81791cd6049a286c1e31382417c28690a916a60fc42f9874711521cfc2aa8b4b0c16218c239860f1692171627685f70c51155628690a916a60fc42f987471162223445488410f72417427b85c10aaa2d3c3068b4b0b8a11142c185850e4a05a459d840503be130c25e86d0a17f02cc85f45c58b8a133c26a86290bee2d222e2c5c10b8a43122aac5c10b8a2d4c1f885f30e8e22bc3c388a9108213e45a685f51e922d2c2678555218b131c26280c3019a1af4583909384e20c1c20682d48aab15542a587328a1b42a45a983f10be641742868b4aa0bb1a5c34d90c116911436305873f0e9222a4458883b0c1e41742fb85f516922d3426a847310c61434244505d8e9222c441d88a90e7e417431490930dda1354239886309121094286853d1699430e1cf9080a18313b42fb80b720e142fe056801ea17b033465850bb8baa12d285cc2ff1b2142de25890b58cc61102407c80f116539ee73d8746a1671e3442b50b18df61eea14dc1e5053542be3c8807ea15b10447308748a15317e483d5099a066122282ec73f0ba6426431488a909da41743a4480788e6122214dc80721520a6c82f50a987e60fdc59186f516a50a6e4038feb0dda0784504829b215a078c4e090a911522d2c30590a716a61cfc37a86f30be642645918b4d02b21502856c3910b1e16c47388b4f108e1c6c855c8970e7542a640381e114120a6c7f586ed06ba0ec48528b53214f1dcc3ab50a59fd61bb437985f307e21d245a681590a82174c31484ed20b93fae2fa85f9169a1bcc5a9480783c2282414d88071646417c7f590a9214e17e485250a98722163c2d88e71169e211c38d88970e71429e83d90a59cb62d4a7f5c8a9108e39c41c881e313823fac85090a38c162d2a850c5f916a61cfc2fa8b4d0bee2d242f088b1107622bc3c388a907222d2c23988630d3613548504e718b1e16c42d98b4f169a18240b6871b1ce13fae458883b115e1e1c4548b4b0c163fac5a685ed20f62d4c39f860f0c52133c2768b4908e61a6c43190a18912142c39e507b8c1e1dcc3154feb87e605647f58b530ee603027f5cb4b116220ec454873f0be6426429f860f084a18a426784ed169211cc34d8488900f3fac14d47bb87d641ea1b4c4050c1205b438d81df06d2201c3dd509f8cce10fa84ec67f047d426e03482d4a12f1dcc3ac429b85360dce0f281e313810a6e0f0829b03ca0dca680c5ef0e8d0dce1c88a0916760ebc5918307160e0b6c82f8d0106e5352e33d81669a032c1c6808b4b019a338408a8773198d34062c785b10b662d3c5a684f90bda1be40a5873d0a3a212642488a099c31dcc317437396a61bd472d88af11621e1c446873d0e6a163c38b8ce108160dca670c4cf0db21afc5a5437396a6183c3b886290d7a17dc82e86d28537417c1b9906103ca2cec1fb8b5307e62c8c37a85f30e7e0f7472d88a9115e1ff484b85f50b662d2c305909907ba))) (q (q (ReplayFast.packedGroup 6 0x73c1e681d117b6093c15882330fae1e4c040845d17e23b541508bd304fe24a2796caf303ce28d2758ceb10d692e2e12a901a926308547c48bdd17ce2e845c98bf1004603ec4988f2d17a6406c32f87cd0f262e743f88faf00a22ecc5c58bda973b11745ce4f2d972624c47968f3f0cde19f433f8f3117b602043c7848320f53cfe34586651e7e1ad283dc0e110ee2eca79fc207079a17441eb85db0cea088c00788b30ca63cfc3ab49318d16093c12a825917b62f4c5f582090cfe199433a8931001e194a7c4c3d9079a0a840538f2d83a2073c76a8fc717263afe5f88cdb88ba2fda5fdc3d907a607440718ebf06b52f763318bdc97eb14c421d4bef855a237a5efc10701f62e7a075c09101d6130c66d4bdd89463dfa5eac68b1e652f3e32186b6979b073c2b98184976b086c1504bad8cc62e96251843e9747243c0f28964971f073c0e88f888f931f2403e421597ce08546024b85809e064403e492d812203ac0554215879a0f641538ba1050617742e88215084a121c25b847f94720794575421588fe08544968ba1171e01140e98b84925b2e8401b865783a62eea10acba1125a11fc0108b9d00a6195c5d988df055a0b345ed824f0cf208cc24187d108ba3b2c5f88215008e2f4a32bc053082e03ec01080910cae2fc4023804517a62eec1018255042a1f1c3e687770f2604f403e465781f6117432b4b9d9f8e2fda5ccd01517ed2e2e0e882cd01c5195e243865692630f5c2ed824320f61baa497c3771eb924b63658c069257013c0c8817292530ac41278aaa924b15c41c4492392460acc1578bde924717742eb85d10bb62e9c1588bb691bf0744071447f88fe2f9a33ac1cf03a224a223fc675079a0f6415381cf03a211fc140828312522e62241c1d101c63a6c15680e51e5911fe33a83cd07b20a9c49285dd039e17440e88931096e237c241847f12462e8c5c48929844a081c31f801e92470f341ec82a71235120e0e781d1125224ac00f447f9246120c23f8b9c92472e7c2438bee91bf0f640e783d303a20b3c49188df003e24b446d8b8b1251237e497892b11be2e2e0668bad090e2e5a48dc1cf03a2246448d801e97132e24123825517152e265e6824f17112d365a68bd292630f341ec82a703a2073c20e801f0c8224942ee85d1087e12d44988bb5169b091c5ed493183a2073c20e801f11b63b545e68b4d1d3613b40f38930969b07440e7841d003e3b541e98b4d174a0abc4914bb583a2073c20e8919003d2e8e0898e9a8ceb0f341ec82a7124a073c0e88ba317ba19d400f820717aa09fc12389188ceb0f341ec82a7124a2f745d181d1083a107c5fa8bfb005e19e402e8bb517aa09fc32f82471e1619d43e34bb58c7e089233ac0e1113a08cc33a8bb4924b073c0e88209003e30142e885dd083a12dc492828112562e8420e848717e1249631f841d124a0a0c4958487044a2f3a492c2251731248e0e781d1124a248c00f40c18bfa0fd4060507b868e088a830c6630cc214f272ac6910bbd2d361058209059d2ba620e8421095d178e2f186d691671bfc3828652903b191431c87108f1b1e2442f46a18bb217542c345e183f216560f3898e89273784627845d1bf5029e053906085af17ac37d874b1e3e0b5a248c68d08f50b5e27c85950a39029e1b780a720bd0b4e16b83d105a50dce2f190690925029e1b780a70f1a079457483730bc217dc5a485f916a617d45a686a10e7e02a41f6881d115222c4459883b0f1607645a5860b08e6218c287849086e707945748373169611cc05485f10d3e1354247883711122b24591c2f50db50dce0f28373169213b459190cf16a52d3e04f8120964707941b984ed21922d3c3048ae90e7e17cc40e88a9115e214c7a4858f0b662d3427c86f310c6147428c84710c1e04ec0a584250c5a2c8c72a84af016a3dac7cf8356903b17cc1f6837303ca1d1c83d881d214a2c8a83dc1e50b6641345a6503f89f2218a7f5c725207d142e28588628e6f0e8439b4e71881a1dba542c3e105f210423c6c36f014e1e341d78a8503ca2cec8518b531fd616cc7388b4d10b639348264feb8c1e2b245a98ae90d3a0bd443588b1111a1b6c26786291fd64282542c36f0f1a17e41b983f5075e029c0f28ae9167641ec3b990cf0b6639c43ac84cf09da2d3442d8b4b0d2e2d242f6883715091e361b780a70f1a432a867c5f90c1e1dcc316478d83ca2c8c57485f906e61e3426784ed16962d2434f85f1015211cc247883f0f6e4114867478d96462ba42fc90c9169e1e34867cb4d0b6641ea3c6c5ed02961be42c984f90a3a215c3c6903b1591432e1c880a721962ba45918b531592433637a83ef0d3a1d1445788b10ffa1f9c52450cb83ca0dba864c60d0b6218a2863c60d0c5543161078286a1831a0c11f50898df240ea843c069047942061718267045a0ae282dc4571d520e1a82bcd3703b6330a81fc17d071140f617a8db0a0770f9c10883a506693e7e33282249f2f101c35f860b08e6033481e4e97857a40ec2654d958bde1d22543c2f51d2d2a1605486d6950701b411e4a818cca088a15bc22d056d29a62fa903e94930bd4108828907820cc2504c8b1111a1b4a1b7c36f14e5264611186690cca1d6a1b7c36f1321277e2f7849286df0dbc86448f388220ef419946d788e6123a1b7c0a7146e0f841b785f71502) (ReplayFast.packedGroup 6 0x2f1c6004bc9823a2f1e053846517fd2f1630a84bb036e070c2eb85d101c200ec09186290112029c08885a917962ecc0ed890e93a3042c088802c923712ec0e180a7085603845fb8c0108be2ffa30ac4bb036e070c0328083014e246c30a8bc71792117c5e246158976017c03280831236274225dc4bb1dfe18540168a19806a022a16bc29d05ad185630a84bb1dfd185625d85d70bb6185450c8bcb06f62f7c2c18fbb011a029c08e80eb97fe03ac5fb4bdf89762f2c5e68c01011a022c053811d00762ffc2328bf09433073c0c18bca8c2b073c0c28bca8b7700e45d844bb8c2a16ec321868b000e00d40168b9f097524060f88f048977001c01a802d006e02340888ec115ee12ec5dd890114312e7e08e808c9433074c5cf45bb811a18540038035005a00dc01c803b0bba175c2e8811d09622f7c31c86b31d3a1d3431683b9076e03042dd8bfd0d0228625fec16907a60f5c5fe4e9d879a0f5c79d4bfd871e1a142414bdf8c2a00dc01c83cd07ae2f7c3308f3a97bf0f341eb86b31e76003400788b30771185630a808a885b073c0e8842c93a32ffc5d98bf710f312f40ed80f71329185603289d110f22f7c30a8bff014e2ecc0ed8bf7097a11644f18bf1103e3c0230ac5d70ba218a45ff8bb303b630040cd861513d127464e8808b00c62d3258dc55b163527465ef8665176227441124bef8cf61b1a4e8c29d13a200b25efc08d023204740168063169a1994113834517bd2d365a68be697bf023408c8f18976f116c0534a198bb6174429f85d702d216145dd8bf117ee28646004bb1852a3e7a50cc5510a26065450c4baf822a3a6a5d2c6692001223e33b888e86bf09241af8a1e9737199c5fa4b998f9e3c2a224c45d089112e608c84b8972f073c0e8820900e2007a5c6c461014d2e2e2ee85d103a202f405c8041095d25a616389688143073c0e880a0970316c42274b31971e3b0257bcaf714ee07845064af783e62ae60f289e2935f001c071497183ce29d24b7c1e5151925a60e8895b80d2038a43bcad303ca28b22f0c8770bc124c62f983f10e91246e0708065011a070c2154901897e12f45fe48cf919e078447448c580e23fa207ec0fd118a039c0768b90918b2e040798b9e81fb2e0c5cb80fd176122fe1e985d70edd12ee2ee85d70ba2176c5d88bb709762eba45ec4bd157121de0fd81e51335207e0e78f6e8fe32f6c1278be68f530364363414d8f52053233ac67d1ef5195e0ed8994820700b40818b9b01f203a45c6805f1751040e08180ff01ea2e0402f8b968c6722f40f288c48bc317844e54483814e10ae5f8842b17ed10b631f8641003d0386331803b174900b601680e1024610b2070cba117ce0f641e68207001a08241508bd3169a0382216cba1005a073c0e881d3177600dc00f841f17ee00dc5f8808b037e029c215c45b18010c1648081e512b50b5e01c86748467079c4b44147828e0b5a10acbb3055e2f6a091c1cf03a2107401d801e81d711645f840e184fe246a051c459014d02861038039003d02060f28304805b2f9c01680a30bba073c2e881d117422e4c5ff8bf700462f7c230841700a60384091827f17a6081c76a84b117e225bc4b880a1003e010c5dd81410f22020403f824f04b206340c88bdb01d62faa0a0cea10ef20504215412397422e4c5ff8bf717be03840298461004617740e785d103a2048c5e982071daa12c45f88af712e2007c021821b17762cc40a1814b00fe207c215412381c2014c230802303a209547f980810fe2301c3c886330f3224b45d9848301c60b345ed40e180a6118401181cf03a212045f88ed517a609543f8863309aa3c8a051c02d17ce2ffc05186cd180d028e5f3802d17262ffc5d081d1039e107c0518209003e00840918bf101c22f4c021865681c3119c0708b8a824708543458ba103a2073c20f80a30412007c0168be707b20f343318ed505422f4c101827f0d6e01145dd8b9317be2e84010847d086a40540918bb3135e22fc0268091125a050477740fb80a23e947b640e19d3a3ed2051c445005a2f9c1ec81cf079a07445d08b9317fe2f6c07d824f0d9a301c0518bf11daa0a845e9827f133e2e6409140a380a2093c07d80230902119c04087910f1e3a84070842d0c6621dc1198bef176500b65f389311742301c5c9802d01463ae45ed824f00a23db43e88ecb1d822e3c022804317e22e2c5e940a3805a2e4c5f38ba101f624c460383d9039e0f341e981d117f60b545d982b301463b541508bd304fe047c4d540a397ce2e4c01683d912620f4c5fd82d501462e845d98c0717762fc47c48eb917b53e2620a8091009a008c1028fed1eda11a43e88c010ef211440958bca9e7f047c4d040a3849e3fa45ed402d97262f9c5d08931042a0f640e783cd07a607445fb80a305a2082446f841d0cc63b54251801f054201140168bf51e633004494c463014d237e5fb8b9317e21f1e22e80a68cbb175c1e982430ee104f612c8bea81d724bc5e540a3972624c46038ba117ce24a410480a317e2117407588df1765028e5f38ba1042a0f640e783cd03a210743318ed50946007c1508045005a2fd4600846301d6038c5d9402d97762f4c13f82550406014c20b80fb00460f341eb8c0906b219741969011005a2b9409e87c701461dda494c931180e19c45c9805317ce2e8407d802307b2)) (q (ReplayFast.packedGroup 6 0x2fc4014845d08ce2fdc5ff841f009a2e5c06d80bb17b6043c16782150cea287460381e101f501362348c0108ba2fdc01483d907a6001c01e80e7173a2eec6038bfb17660b5402680f500fa03ec3c78bdb0f561a1475482451d8e15241ae8173179503d60c68191179a2f2a078c207007e007a073c0e501e23a6c5d940db81ca041c05d8bfe81ab01c47e340a181423014053802d000e2fdc06a846117fd035622e8bad17e102865f3802d07a601ac1ec8071059e040c03a804f0142248c79f40a187a600b403583d900e20b3c33a8c04809f301402784830fe2039c05e802d00e2120c0738665017a00b4003822504f603541138347068a1fc4034806d0096005c08183d90bae0f4c2ed8be717ee2eec5d08bcb176600940c880f501b6028416a8c070b1a302c1598b1a81eb02445fb8665079a17441eb85db098612f46038bff0d163ccc375875d0eae1acc23e84a301563afc3cc90ae81cf2f9c12a8bd281b71a2c1eb85db0fe219fc06a8ee317ce09545fb8bb317962f4c20b805301e2199405e802d1742005c003802301223ccc1138225068a0d1c13d8bbb0dd604ac7db82ad01a61e843d187990ef220ac4968635089211f47668bf081ab04f45f340bd807e0c12050c3d907a63edc84d824280ff011c5d8404f980a0aac0508b93014212ec027800700d22ecc03f80e501ce0b5c5d0407f81aa03d405084bb01ee2f2c600804f00e22fdc231806917662f4c013819f105213d4603404f81aa03d405084bb01ee2f2c5e980271802067c02785d70bb6090c6058587017a03f43c7807f08c6036a07ecf0f0896036e7548bf6817b028425d80e501b62ecc07380f317422ffc14c84a7017903de0e785d70bb601b475b837710b2160c0c540f5814203dc07a8bea81ef028409180d50cca2ec414a8043007e0084023822301ee3fbc5c98bb3009a30045f58ba117e22eec23481af01ce01fc3ca8827116e11f435c83cd07ae0d543a68c0c81ef048c0038e6b004225a407e40d581420354091896901ed048e0918b9281ef0c2c07b8bb1008e00fc0108007008603540508e6b01fb2e4c6038bff176612fc07e85dd0ba212c40268beb17422fc45dd80910902105423381a712e601fc0a0879081ef03545f580a101e9035618580a101aa03dc14a831081ef12ec4b488791cd612ec48d81bb0bc22e445ca8b83170e03dc25f86568bc32ecc5ff865d01e61a145c085e09237301c5d9896117fd21e625d807100da19765d98bf717fe21e45e542d783a20b5a06ac0d5053219740038bb10616028448d84ba81ab19740038bb101ca0c2c05084bb00e201a403684f51726301c5d98bf717962ffc26184611f3620ac3d180d50611246e03481208cbb0c2c05081cf03a2246c32e8bb1052a3b5449286b70c863b045c98bff171a2fda4c1c0e30241197605084bb1cd6197240fc045103d258625f8af6923702843318665123512ee25d8b92924b17742e880b50961246e4b08b9286170c2c08d891b1762010c78c491b9236120c185811b014e24944b080451e31258605384bb17e23da466d4925897608240e781d1003e2eb420f8ebe9237120c0038bb1175a12ec0388ebf014d13d633f82c91ef5048e0918bea89772f6c1258bd28617120c27a80a700f201ec1858bad008e12ea185c0a707b20f4c5f88f6917b6092c5e98bb1052a001c1858b9d1d360b6227ac0a70556120c03c807b1d7e12ee1e685d107ae2eb4251866317ea011421d84f506b218942d9875712f2260c37a8c08890702845c942ab9762010c01f8f18824709445ed40f59726095c5e940a1879a0f4c1eb80a101ea16ec24180a709760824031812312363e8c1a882ab0d0a1a0c075811d011a036c0dc83891f9a18565d981db17950aae1e680f50b760f5c05084bb00c6029c48d8fa306a208240918b3309060aac7bb861501d6047425c8c07176618cc5fb84c31371185603183d307ae1854754491b8412018c0918eb90855242e0be81c88977120c07a85bb0975036e0e882c701b518ce5d980e9174118562b98924890702845f542d7853202e207ac0a107b20f4c24182d700be018c1678615010618cc5e18be117562f5c07a81db055e2622319c2d70c2a020c05083d707a6120c031838500be001c4d9890b03b618cc08180f701ea02ec5f24633931e0e5c4c6461585ae0194031805f014218cc57b8bb317d618542618c0692172e9c1268ba88c672bdc34583d305ae017c1ec8063059e019424185d70bb62fbc2c680a705ae017c5d980a117d60b5c0328063090618544d9844703b606644f343058cca0a7411242d7805a00d4045802d006a0b5c0e781d1060a007c1048b4c860b00b420f891b0c6604640538bbd1216111c182490b8ba2242c4b090c904670794119496183ca2582485c5d1177e43244854bbd81422ef45f44483839e0744030802d006a0b5c5a682090246007c20f84550372120a5dfc8ed03f6244a5dec5dd0bae17442ed8be3005a094c16b8bd093672efc1268249178216ec5de461597b209345f144bb97a609245ed40a18bae176c25d81c3036e185405082090486048c2c38ea90905246e0f181f711d902ee25380ba8143185448d841f014212ec0e181bd07b20f4c2e885db169a30045e2853f17e22f245e384b91d363f1c16c8c0717b62eec5d08bb3056a144c07489b2978f) (ReplayFast.packedGroup 6 0x3f6e18d8fda8b33079c0fd8598a0033b34800499f868a267a7f5c0691fd6421a800c53f069e14f2296c52d209120a61f988289fdb07ec7f64ff383ce23a27f7c5010e3a161a7f6c1e714413fae64f8fe988161dc24b8c1fb12e13f9e1f990529f9b079c0fd81f513b93ee6331843a9ecf0c6c1ac4d479ece0ea41cc8a1e946328c46a34fb7805a177a7dac9c70de627327d7c0651fcd3e963c88770909b0c644264f9b838e0d140e549ef93de0e644f84f919f223e6c1248257186d3e6e6ba824b18893e466a68d4104a230c27c4cd5f18a2092c6c04f6f8cce1c2a7b6c3f30082011429d4f3f87aa0f2c1ac4e899ade30f41288d9097770e440e545958c8a141a17bc31b029e04e20fcc1f903f61652170c2f705c1267e76683470a85246e744891b07b50bce032812685c30bcc79f82e115590bce5708ab505e626c217ec3cf0ee10bde17b899e85d7191431c870a85cf081c1068bba85cb0b9417382eb05fa2872172c989131e0b944c242e7948e0b9c5104bbb8ca219045dd4d479442291c16e8a3498fb31f41428d4686cf0ff41b34f6794420e6c53342e185ba0b844d245998b3229ea518ca31143a0b7c50d4a3185ca0bc45184bd786aa1b8432ecbd70cb9267e4cf89ab05e2268217bc2f705d60bf4555497b873225ea7abc39d137d267e16f82e5133d3cfe17382dd13593cee009800702c9365e304816d03bd320627086da93ef29040f089f6982717f42df875698230ea46cb437f86fe3b125bfc6c50e512ce6334870c966f2cdc5bf8b38966f1bd459b40ff98f6304c07f8c3a81f303e40808105182103e664080f918810376004800701b91c4e33387129e6740c454087529e4718447384f1987d217b48214f0f83ee078c53e4f0582f6017c0e54b378de62cda3a2c69d0e8935c615a8d709e030f7c1994eff8ce61b4a777c20f065d3b561f287488e8b1bd43a24ebf9c9a17820d7c3f7035d3af62fe8b689d730fdc1ed4eb185423abe34586650d652dfe37c8b7e8dcb1b9438646e98e4a3d9a192c6e90a060c92756cc770ea90526756814916593ab61d0839516853aa6190838699b7052c66d480d863e0e2213ec27d10192e8634b86ed0eb52c862058ba08de31bc437b86368f07052c37c8332857f1bb415f47378b261cda0a4c399164104fe09f81490f053a863308eb09d3b199474740a5814a22c274dc31f07b53a3e01c8226857f083c19842bb857e0efc15d4e6f8be6052c8584e63806e05726cac6390e19350e0238f9299b71ec41994c77854e0a8c619c03f1fc9302e2ea84b085130f8414447998d861e62145c3e105152ffe003815e924b0fd4492875a97fb0fd438385fd0eb5056e21a815b1d592fee2fd84b70bb215125f4cbe900720d42451cf5d010d202e40588a297eb082c10482d097d7364c6a1828518ed2fa61a88bd704492f962fd8ed297c3140c2ef458b8456162a5efc7170e652f6e726904e97b322a48274bd786a219a41aa492586a619944924bd3806e057a5e8c0670305158638d84f90b2605b42b04bcd977a327c1c44bcb8b9614fa5e4cd49212a30f25e3c05f00c60b3a5e2c179085d2f0e12c824f1ae92f061268c32977b0c641c24bbb8e160d4a5d9c06103052ec61ea82a0975f00d40434bab8a0e177a5d4c33d07b52e9e0318f76917b103445e4245a182091411e806d0b111d1e1f2874697431c943b84b9d82b20d5a5cbc6c51dc922f636286c311791eee38b87ba972b39d40b34b9187a20aa25c3c0410a7d2e16213848c970717342ec84b6969b083448d4b318b9642ea58dc27507b52b1e22384c693a307347dc81c893731afc5b149b3839e0c6c733497980da090232ec70b06a90296052883b0cb925ce1d48399158d25a61ff840114a1258631c8f90925b0e6453746eb863a1baa492c35306aa010c1124923911a206248dc31b003d22f61f98e671d120c7432948b79c9a1d2a3c8c7230f21227620083fd14dd21e62068eae905718f431c87288a7714ec1ac482987b63a2413a8652904f08b46b847ab80c608f23d0c27107e6013473782a08f331b143294795866e0aa23c8c71f0ca51e3e35e86d88cbb135c36b465784ea1a5231ac6c30d29178e01f8e8e8bc31a6c6ca458b8d7a0ae229dc3d5055112f615282a904e20c3a254c4051d79041e0838bfa87d7102c7f5414787d6051a253c4d30bc500960128b8489070e94866448180ae2272225c065097111260378bcc86db107c7ab436b87ca398a0a0c66702810c2e20f8b968453011c11443058cf61ca20c4cecd1f0e0a820a6c60f031100ae048802b02990b5e1768f1285570b4416a809320d9090e1f2904e842b011429c90b4835f1ac4775419f893612a42ef417386da0ef41b54141808a14ea09ecc17195a093c65440f1839e0744078410780d62eba081c6610b1503f60038ec081f7019c07140f783ca289a07ac1e516b502ee02f89d0809b013405d806501ea2cc206dc0b70d6501360268b92817701340278c0517ce2e4c5fb80f501ee02ec06d802d1742018c02f806117b62ecc5e586790122076c44140f797ee01345c98be7009e30141ec83d317fe03dc031805f17660b3c10a88bc81ef00b47c380eb014d03d60038035005902ee08c80ba81cf00cc32f8f0a81b7039405d81028143052c0a28978809b029c0508c051f0e2f9c02783d907a6)))) (q (q (q (ReplayFast.packedGroup 6 0x9c4474f5b89f616b429e4ea987aa0f2c1a84e7b808e404c7f08f929ae335c479681e5148139d600780af208530966668c1b031e30924f6ce7513e20e844f64e75874e0eac55f4e4593a607944f84db5801e19945ea40f1801e03c40164d9d80163d6a6bac6e11d5103d64b880f5152535c60f381fb146907d60f381f513a935161ef90c2995f0ebc7f84c7990a620e261cc271060e0b5261bc60f0ed130d61838fe09783102c3b74ae98c2241da4aac6110b0523ee6578d711b69193662e824b1b150cae195864d04a6091c6ba464d9b2209246b7463f98561184695441f816e12c214ccd5d186a2f02119c255048e30da007c00f0466133c867829915d2029c27088fb03ca255214cc64d0c7e1a5c35985f70532013461c441d9c8a391c3968dd281d707042a2400f8466003c07586250c3e303461c40eb883e107405380eb1cea38924a7c3e50bc1248622384c492271af426548ed8c2e415443848d3929e1cf23fbc4d508e640a236bc3990821191e2f686f91ce513ce8518c4489a7135436b44af85d22f22215d0830e79108e379842187ca39ea1b9c4d306e5104e1ac81c106a50a66326863f0842107425784b105321ad2040c83d112101761238d80805718342c2400f814e00ac20e805d001e107c21584230fed003e015800f0b5216ac469400f8056003c22d805d21d210740408113023232cc64485a91226076c69281b121d90206279805c802f36746a2828518f1003e20f841d0856017487486470c7e005c00784131b860204044811d1b36094c1268d591f5a35ea040c0811241104e02e90e9002e003c044811920350176015841f00ba116c2328dfa810300ac040805d11da107420f842b084613cc04090e9083a0474209840f1b31104e0158413002e43a408c8081083a3e9c77a50ed83a633c2040c0810056119422d88ed21d2107c20e842b1bf6108c08e84f2810343a400b800f011200ac22d841f0102103c6cd40818056119422d841f1bf643a408c802b08b6020480dc41f191a005c7d38f0b83a633d2040c45b010123b601587f7883a1fdc22d8df28fef107c70747a58cb23c2a209c41d0102116c6de4081883e370a02ec41f083a376422f8de0805710746f290e9001e005c044841d0fee43b408984b9010218fc323841f08563eb43d2808b044e0c9c0c680e50826360464a8cbf040a017433c88ed049a37240db808f068a34bc7168cfb0a2e00aa476ccbf0122220c0e988d9a05a06c467d47f7883e37fa3d2c00f002e43a4044841f083a1e946ff4081883e37fc007801721d2022420e80810f4b43b408e8da28103003c00b90e90112039420e90ed0972044c3d28647002e10746f28d5f192a32fc13f901b01ce1f2c6c087f704820ab404088d88f4b43a400780170112107487681130972039404586471abe325412382531b02372412081b7055a23b43d250ef84fe325a876ce1708b23792874c41d083e43a4836d06d08c611a46ec50eb88b6312a874cc51083e43a422d8c4ca1d310746254ae98bee2ba2211c42108461874873c6230bbd439613f80e6a13317cc84c8930a1c71afc870c2e90db139d6310861b1ce9437e1f885e09873183c73a425984b230e27dec51708610dd61ba8fbc979f18e45e750dd80c63e9a5e5c4fb179641da86dd0a518794366383889a87df0fbc34e85e50e91427e0f281f313a53fd62cd85a3153d3c3e29f909f0a812efe76680b72025272e2fa862890ef3fb443b47c59b8e094c6d0423384662efa3d2c18d197e02448168d2f00aa033c3d287c50402074c2078cfb037a37223ecc0431fe91b7610286dd06ca18dc3ec8236933707e4787899b03ca272a452cfcd114a1f3e0f081f314f91206276843e81cf19e412384810f9e039a86bc63d0a0d3c2e1408f0a98e30a0463850d5800e10f2869c61f0ad93e963338e52986710247d2457d868e30ca2a3c061006e151a03ec57d20b10006000807c805704ac01550d18526404a019c033043143362ec85cf0a7942ae3069076a0f717ec29e4bff80262ffa559c69f1565394e2fa85ad1ca51e561f983d50f293ea68308fa90d6541be1cd873c91370c641d7906e8e8f226c3a3505d911a21d23b5c40d0ed5416e42390aa8d2b1a9434a4ff38d561c0c3ad45618c121582083d015020d35b61f18d6c9b2f10146cb463584f218d25fac3d9009a1a5c1e682a685572fd41554fdb855a4172524c3e71491363e037905a9ae7091c6bf48ed8c2623b26b6c3ed20f535ae0fd8ff2987f004400380be9877053c7ed4bc19876092c6b648ed846607ec476425984b235cc1278c3e84b309645e04c39987235ac1288d8ea197199c22150bb80de3aaa05cc011000e02e2858ceb70b0542be1258d7ea14b366422e8d9aa14736f422e8dc28213042421e50a1a0da314263dcc7b18a141268248544a13717642e78540a12b0fd43ad50538266057a61ac24704aa30d27b6c20720a501a60348f6ca0f70fc457a40d189fe0342744cfff052612ca5e1cbc31d1141b66f2845d1bfd414e10582a29fb7140c7ed4f6da10e327c7f8465d8a0a1972699cecd08761dec333835698f7093c6c04c0f8e3634ca084c0471ed904061fa88b30eb503fe07f8c7b020204246074bc3978630dc1268c4497570c6c18e8baaa0933b341ab5043816a007a808c31908160e12068c31b01a1) (ReplayFast.packedGroup 6 0xd9468b465191ae19241048f108c83235c32080db85ea036a320c91f11b625ac32086510e1a231c3248dac923f236c470801d0ee9236e46d88e191ae192447048ed8bca16a430184d911d923a629385b6918f1bd449c487d89da433a388c5f50b6d1ad617c80da8c9f0fd4388464990fa36d447489570c9e192400a801b0d6a1b1c49980e3019a1afc662487d9b1a2e8a35acdb5118e0c1c493895705b625ac35a86bd10fa136c4a546b59b6a231c183892712d61a74320864f0d6a103448f82090416081c16c81111c4f361462a824b1ac536d65d1801d1b1b231c3b990cf023a235c10382090c99353e1248d8a8c9b19346b44d078752108a426c3f31099339679585de9173103445c48f3915e22d43fe881b11e50dae1d083e506d63bf41de8e9499c713ec2d685869997010c2a14cc99d663ad2619cf95216130a62ff875a8eef427486087688703086c5a6437d87020df41ed4055825601543bb47cb8e9a040a3cdc66b0fb1084e0e18cca8003084c3e587cd0f361e4c0004c1f800e3b0a489c0c31225128621f8441094212547924c1d8072332a5d5c1cf20362fd25ccc42721311d265178a25144e17bc34d87f70e91259672281e1213e28823e2c7c51ab925462048271059e08e41fb89512036073c74d495187ee10241388bf51dbe36d2374c6110dd124ee2d78c1c8c8f052c323493780623ef248ec46321d51ba60be86e8923317d467249158b5a42fa487c5f51eb5241e1fa90d88cbf17fc7f940338cbe00ca083c06b020d127e24f8c328caf1aa432b41099f720422481c3d717551d1614a8e8887cf0f9c3a248fd87223e4247bc6111dca1a5487d48e58c2243ec3b648e38eea3bc2467c4ff0a7d230618f81751e8d08363b98b9883db0fdc358906681b70b6c47188cf11ca0b6c0f680db11ed07b616d864f0c8208241058207078e0fcc47e82cf03da08345d188c9053e1acc00e85f709da183c094862903860cac48f41ed83da0074460420d840e0a9410686410ca202dc0878ba3003a25ac4a889570e1a1a6c26a86f51c4d23f649981fb003a24da47bc1ed19c6007447448cf855a0ba446742b185b60ac466482af1b1923064608301123d239649382ff1231036e32786410416081c15080db1ed9233e48f82ed1239232646488ce91c7238c46bc91f03ca235a471c8db11c3082460f8db1048e362a46dc7731745231e770907311810e4e1c983151e0122e6307876e83ff141c81541ed83da23a445c81ff121d07b646381ef03da2302463c96503d6231a36bc1bb076d0b9e0db81c30b0d083649c893b003b23240f28907122a17cc00e83fb0816103447288e105da0e6421086ed0de630a48808902803b241c83981e5122a16c432786490c820054173801d099e13b447e8ec1014e1acc47b84730d364264714845b1c0d007648a864f0c921904328820d21923d642e885f712061c2c41486b311ee1bcc471801d0d36052c68342e7922a0f8c32786410416083446d86b505f221ac34e88b5180a206c1ed83f90dae05f417346d79a9e1b5c472490783ca2324838860f0c92190400680150ca2440c48391051c6616cc38589031d56110405386f3220f382c6f784591c4138ce32786410ca2272c314870b120617dc37985930d6623dc34d8e32a20b18940f2864f0c8241cc48384ed014e1acc47b859b0d3638a2881c1e50c1e193c320907321461acc47b869b1c7d22ae13386bf115621aa464c1f303ca2322839c1e503ee22e2838c1e512293f762768d189b270fcc1544bbd8bd61bcc2c987468903190400685f509f63d64240853e85cf08241068207075e2ef41e3835102b20b9a6b5c60f139524ee0fd893a9a9f10041fe88e499cb18342d6862699a31a8425a4caba1061cea642c69d20f10ac635e88fb05660ac46554c438a463e12614c6f511c5307e1038d689837353c6c9827f19092e8e6b58ba29833068c60c41ad983e06940d581ad1835307e6148c430346307a614c1a9034233923f3c7e71852065c0d08cd098531f9c60f818f18511f9e0d281ab03363062145c8b1116a1f9c40d828b077e1042770c0e519c607dc4744d198bee41c200ec00d003a17d40b24ccf8c16333a671c1e503c62302667c4731ff131063c88ee0984f13548394c1d8e0e3f725eacbd5184e34640d38cce97ab2f5460e819d19c52f560c9819118810b5616a8bd5059d39760b683950e36101472e510182b2394a87fc319075e0d5287ec44709991a5613c8694a1f71c8438e86529b6b09c461c8307059e3a1c6da82a0a1f3109c24450f78ee643d61fa87569733183c2fc876d21e61dba11ac027049601445cc8234a1e719ec3ac868b02cd43c62d990a8a1db01ac76150e98d1619f432950c3896608a46ae50bf8c1a3f2a851c5f709da18b282ac17502f239d2821c84d0e5140a6333875a98671a3404b847a801f003c6194829801e20a2080c00f02012d360078b4c9237003c48d4c13801e304a3ccc00f0f3122f600788bc8f23003c3c842ab801e0aaa5eac00f17a93ace0078eb29167003c459501b801e42fa6a5c00f1a953d060078f408b7f003c2df4167801e059a329c00f0ca5007e007801e9f4f3b04321847a993f044c6864b35824a021a573c03b08790e2664f838904792b9681a858493ef27dc34e869b15c927de59a869f15cd07d60fa89f69f27)) (q (ReplayFast.packedGroup 6 0xec6314be1839e2f8270cc03b008a071a4ddc04502c9260670c80b1003d02860508981028626ea759cfff216a0aa274dc2711ef93a567668f9092f725ec4be4b1f87563d5a49ec8bd05551a4634883a7813211ea0c0c181127a0e9a4ffcbef0edd060649e89fe82ff06040bf801e93ff0eac1d089fe874f281c1d38b1e9d273d4459786f316510e761ce8ac49d1717347f14e8986320e3a354c6af0d52036a70cce19003d0856258821509691476379851c9ceb3d0404e4e619a863f9429e445d88ba317272fce550cad38ce219907a9c333d047e94db59ed240547494d8d8032140c8154afb82f62bea688c17b0b0a01940e34ceb863e3ae22d0c5a114f133262d480a6995f179430186bf0c2e310682e86d88a1711cc285848895f705dc00f41638026001c0b149c9832233aa4ccc773035d25b62d186f90e7909e616c82790d6d259e35f8f4e92bf1ab435380da92bb1afc61349598bee18742ef495780c2062a4a9c5b3086a150a052c3f10be61a6c05285e0928f16cc4e5448b884e122a48bc917128d25361cc82d6928f23ac0f18a7a927f397c73e493587e643fa48bc1f711d5244672f904c8f031e044344909874a1cf2482c69b0d3a2bea468c08d1f21220609c801e90cf220443341fd91a2110202ac1fd00a91b760fe86dc8de307f4378413f83fa04fa3bec1fd0ef9219e0fe886690d307f4434463783fa18da3c0c1fd0f011de60fe877891ff38647dc8dde91f3109424545a78b4e1bcc3c2904c91d726640f289c891ab21ac7308a8491a3002c28348cd87720e2a464c4db1c91230e2fd870d086a34423c6c6110f1922fe30884fb0bfa1d4c3ac87030f1b0f1c1e688c91caa1dba3aac3f7035e10ec7dc86670ea91d86333843a83fb07f40f381fb11d51bae2fe82070ea50c861c783210ca519262fe87570ea60f2435586a50ca222cc7a186528b7b102c38f87708a3f140437544c58ede22fc1e386490bbe1a343ac41fd83fa24440fe81e512cd106e3ae876088330f4404e43738c060dca20bc03b216905ce116817283fb07f44ac81fd11d61e344b690cf099e1dcc2de851f12be25342c88417019a24d420688b9202e1af438b84c4882f147c0fe895f11d618243c6896d219e133c3b985bd129a164420d84170832131c2548845127e2174620814c8f1b07f447585bd0a3e07f44af894d0b2218244a345bd83fa25640fe894d0f1a230c26d88cd11a216f447548cd83fa257430785b32152272c4b684ed195e254a3c6c1fd03c623aa2dec51f03fa257c304894d0b3a16f442f88331b1a2562262c41b082e106430384c50f1a1572465c93917361d4a28fc1fd11d6147c2d881fd03c2234245dc47501b5147e28f81fd129a254c27090a9195e25b228fc60d03fa17dc31484ed0a3e078c461451f83fa23aa20ac6f90a3d07f60fe88cb03ca23e20fec60f0bee07f42c788d483fb07f420a8db503fb07944ab873f014e183c48288cd03fa17cc2d6890911fe106c20c8d8d0c0e218c41641fd8bee18a427681e503fa22ea466c8cd0bee16cc46ac62909da07940fb88ba919b255c0f28904882b233448b8415219e1dcc66448cd814e105420b85b311aa433c3b981af099e233423682f91062222c36c86db0d7a1a5c7a98eea9b6b42a448bc1e5122d363620a841709b611b2671c60d19c5360e320801f086a14fa6a5c0411cad345e2278ec30c72001c21f4c79887e243a46ec06f1d81233646681e911b9310638b855c91ab23540f4891691e3122463c851891970794465481190222242465c47d03e623c448b88cb082a310486787730b6633263188df2998b13542624caf882a10644b54c41a152245a609c3d3079a08325f3c40d041923c620a841911e223e4270896a90ff0bb41f284d50d7e21fa0fec1fd11950fae18c83af07d52f663768e5297573c843a548db860e236a5d1cff709152e562fb8f489387218c5ec49938e4a16224b5c69b2131255e20a841b04871bcc2f58f21048525462058cae928f17ac4a3494b881608324a3c4150836106439f86f3209617222dec41b082e05ac2af451f8a3e16f4290423586ca08d24a2c37905921dc24a1c40d07920f2c1c7875d05b1017602e8d5e801f194c00749419ba631741288d8a88bb37cc22e8e0e927b0e641ce8395140118c62fc89390eb21d4c1e383f50cce18c480b493989463ee2499cd8306ca34d2493c2770139247e13882d891ef0f3c74548e5881a0c1c74948e18cc21a3406d400d801a332246dc00d12a1235e0068baa9193003447248c7801a23da459c00d188121b600690548f3300348744791801a43ea3b0c00d21e50836006820c8e1b003473a400f801a003a080c00d02011ad60068c128ca700343cc4651801a1e42324c00d172919060068eb28b7f00344594481801a406a105c00d1a950826006886c840f00342df4167801a059a06dc00d0ca5007e006801e803b016c7bc401b808e2e9200ac9c303ca264a006c8c9001a192410488d7040e0caa006c8d7040e082432480db0d6a2f240db81bd038619041d788d7040e082432488e10d6a2f24006820b002a006c0448d6f17ce368c68b848106ca36bc3b0891b17460fd400e4481928216a42cd85a3128e2514240894281b7235c06d8641075e238449e88d70ca224cc20686490412082c168875d040e2f246b78daf036e) (ReplayFast.packedGroup 6 0xd9e48987b11e310afe54d84d508e60f8c2f8821f14de227420683070c0e1c6c15f8a63145a0bfc2088813102a205c1b3878706260f0c39d8e670efe0c2c2a58be2857f2a6c26a847307c617c410f8a6f060e09c41fb83150e6e2a842fe83670ff220d415f869709a6027c0e98eef05410afe1fb82be8e6f1c6c39b837112250d9e420880506cd236e38d85610b26416a10fc40d060e09c41fb88db01b2235c6758edf043e08ec36288e4958f2b1c1f181e51536135435f8a2d0752438449182d6958f079452849138296244a4aec0cd12b928462058edb1fe243043b84a0b941635c42f880a903ca1a7c26a8473091e20dc444869f164628b2507c3a11509282e0f28a9a940313845c249fd87420b5a4fdc14f02aa007a489c6f9072515361d286f50e6a153439e4367860e09c420686070e360d9c11588e512260b3a4fcc5af09f641824f8c7910a3d279e17f82ed157527862d78fca938702a457940c98e7a154c39a40c7818e27f406489d690f3191c8429044891717c4245451d89f214723d9c4f91385086e10d801e85370bc41d484108183229414d80c0898b214432344a98c0e40fa14dc9010c1e0a6c4ee84a914161a6c2f787410e7e24c445488b1108220ec4468a0d08e6135430584d3100e218c04f842509ee1314053876d1902109c35e86bf05b6283c4fd804d0bea22e443c8ee50bbe189406b847b219a3ea431d8fe11e9513164ee860b14161354239869b014e320421382db141e04947ac80c3158e284214dc4a905360f942f088b1111a1a6c0538c8105fe2592254c4c5141612a450a476d89c21b42254c5f107ee17e44ee820b2152433c3b98be7140e133c3ac89fb014e283434b80cd08e61afc30584a90996284442185ad106e3ab450744c59ea60a6c1fb8be70eda0bb4262476d83ca275a262c20b098a0fdc2fc87730eb21a5c05387570dda42a42c78c81073240bc44544c583ca276a245c0a909a5030624580c113e203043a089f90bde3b54458883b03ca275405484d313c50306060848b94160a6e0f289e081830304452414d8bd211cc268848a81830a6c7d8814d13aa275c34f90cf0ee6030445c84cf07ea1af44f180a713b217c405487b309a6279441a8a69108224844f3414d83ca27d44fd869f219e1dcc06088b9099e0fd435e8a0d014e28042f880a90f66134c507883514d221044908a1081832f9c0a680c085370ab488b8fb10183183c2fc90a90ee6304c060829b0ede1db47cc867b17de446439440c18c1e17e4854877307ea03043ab87590b6e1c145e78f7f186e15a4262429b878e1d5c3ac829b0a5a1c0c87551198ad2395288bc2ad029a3ec650a8f5383ca27aa0a6c40b0c1e17e4854820d0ee6304c7a9814d1de23ec288ac3f504193ec65f78fb10b6e395429287529243181c23984d11241444e24082a4a217442c2275111860e3a1a887c6510ee1423e18c835886170c1c46b8007060e09c41e988d70616423a886cde11c2e11a462742f39d820d6c179510ba1da3aa2675c271081233aa44ac47b11294426507814b14013aa633e8f6905a51c564f683a50e290a461488ea893e327d44ef88b1111a283426a89f08b17102c3b8858b071d0afe15182bf0eb544161468ea89e7b09dc79e510387aa0f2c1aa50fb87be0bc4108828907820cba874d0e910e943ce1fe840114d541862fe9061117d43ae34686b693e327d434f8b2313e13cf62048f3c9eb7035c06c801e9d5b109c403495f881a1844738876d0e3a1b14138830707ee24f44af8eac927b0fdc206830704e226cc49e85d1009a2fd434b80b31c961d6c155821d0dfe194a49ec40d060e09c47ad8fe11c9602cc10e893c874727b41d18714a1d3223459145558dea1552840c403210143662d4861690d31c242a14825904a21a2657c2e9195d1a4e349847aa097412c6bf50c18cfe25e2825c24d1b8d3e7661f811e93f31a6c34f89f89ef31a6c34f8a42843f12044af82a7054a09d47a0821f01b51a4e34983da975301148254945881a251233bc0311f39016e02d867692a71b3c7bc434b86962ea249bc15712a522ae32d89368dbb0b8c455428b87c20a2a33bc6770db942fe1fa85bf0ead3b5634d8ed4a16309cc13a847a8c0b180c3028a76a13f0ba45104ccb9d9a332a84ec145165142663088ef10eed35ce6b98d5c9a3f00ec22141899d9a062415142358cee08d23a8c2a10546025c3a885de939317ec219853e91f7272468f42b1856223ea83dcf41054135ce6b98da0a0e706dc0d9804915f540ae3a886a7205541c637c8aa2932705f44c9506787aa04e47a045cb8b9a172c2c24b218c222c8282ec4fb204e406c043505584e60272825cc631fb21d6a813c03b006e14fa80dc06100ca41da7fbc2a71eda1aca7f9cf69206a0e2a7f1c75d0b11017602e8da29a9f353c6e94fbd9aba371c1248d7e9a9f353c6b44a178c72285a192c5db06492e0e5c185829efb368470e8f798d96387a065d0270549031e06380cb13c53db6153866505410c9619283da927717f449d4b3b96822cf42138b3a9dd73db47758a769edb03240658a469eb7184435386ad117a1e4477241098876199c0844f118eba3c427abc7091c653d4627d858300de3d92790c5ff02013c4632b87909e031bf477ec653118d3bae0638b0a9dc3161c2c1817b1f8d3ae67ff82a49d6b))) (q (q (ReplayFast.packedGroup 6 0xcc60078b1114fa101c57982e316da18245b186bf019a3d3c3f9883d04d62d42143c00f0f9e284a137c5af09f6196c30888c71dfa1c74770413f827e09bc37586490d4a1aac37e8653116509be3b1875f1d19003e6b881f3001d09ae26d90fc801f079411782f904d627a4007889d14de24b454288151032205c3fd888d0f0e0a1c28f826e850f29bc54d85ff14c6244c55082870b5e13ec361813b07261bb429e8a890866136c3c788c6850f24b4537826f954a1c6c1c3400f83ca09ac11789e90bfe0be41f1823914c6003c1d0817d16421c9437486bd154221dc2f6814b0df240ec3ff88010ff622343c588990db21b4c0ec873d099e1a5c04f858f19a108e62ff83af063224941fa840d0e0a16fa007c26b03ca08bc4f482f907c6298c1d0800f141e0efc1de823901b22a9454d8a8904d33b0c26d84471bf604546cd4239954a298c0248aa110ee0844137833104d2016c1908239013e3d541438ca70fca1d7c3b187dd0ba23a32198caa515362a2480e832f888e166c6ff81bb1b8509be5528a9b1aae2a247eb84471ab109a653182111536103402d83210472027c14387e50fc61f743fe878711120974197826f045604ec1344239954a2a6c08f8a89088e08e432490311ad108e62e985ff0ebe1d8c34a8e8d047208ec75382c1040e35641b482290a890c8609f822b06f2251412e8ee5024e1f7435e84cf11161b6209fc40d027e0f244a1838f06621baa09fc40d0cbe12fc1908ee480b707141108d4c8093191c8598782801f09ac0f28a63154a27a411785ff07c6205440c88170fc61fec42887df111a1e1c3238aa100b6035c06c813f0c8221b40ba801f010a10d40248a810c6a12dc5fd85d50dfa19a4007405b83ca09ac1178aa514c62054428864715422a6c40c87df102e1e1c44687e30ff60eec1d089e905f221dc108825d00b62a2480e8313888e32e2135c1e505f20f8c4f48a5104ce09ac1898a6f1536253435f88130fd6420443b43138c220ffc0be872507d61ba45318aa1074227f440988150fd61fec2c583130f0509ae0f28a5107c62a941358a6f125a1c6c4a688170f0e0e1e54482b98b361cea135c1e5154a294413383ff13d20be41f1826b120e0ebc55084f90b262a6c35f86070512204c14d88768513102c3f58847057208ac80887bb1db509ae0f28a6314a20ffc50781e514a208bc40a88190fc6223454d86bf14c6099c17c83e30dce1b7c3688286827f036406b86410742243420682f9145a084412e8263045601d4028813f04d31a5c31b413f84220e8417c8eff0512292487d826b04d21bdc09f405b84560ab42ff805b070e1bac4a1865f083612fc74646eb8c6a192437587030d8a22ca02dc21107420be434b833115020a241378a4904d6328465286f700b51bc67cc85bc8dcf133c72446df813e1b4c34b82852186136c54446d1842221da28fc6d10d4a1aac77e87910dfe147a368c5ff212a18d479087050d8a231a361c4fb0bfe15044e48f008cb71c0c71945bf8dfe12fc3298edb0d2a08ec2df43bb8742102c45285ff05f2030c43b821104de098c12e869700ea08ac1c383bb0c6e21b40dd8121099e1b64053901d0986166c6ff4637838e163c39d873d0e2e1bb41c783c918510eee06181c5039a21b409084cf08a21b642618dc2870f0e84205813b077640ec1e483cb0dda0b643a9875d128606cc1c3441b8cbe17fc36186c50836194c35a820709fa3d0c3b18c290a8a0f5c0cf454d8c1215322e8c22b04b915363058b7c897f17fc20d86950ca10eee87d8ba120750da60a886410e1a3f4a198c6a50d561942192c4db0db50c7627090f8862f15847768d9685ab0f3c15fc3d5063a0b52117c22f01e909be59184bf0da509b63bb8826827f04fc31b86f1062e0cc2118c0ad09022bec04181ca845f0afc408832516e217bc34d8b6308e61354569822f162229f43058ad3009e2dc439f8775126222a445788b110c61e1c44686d10d7a424c4728f230ed603645b686830a9a4034596422f92c60da453e812d85d21afc26a84730d3617bc39f860b080e309c74b884310960eec136826f106e39343bf87c10fea134c4038d0103be0aec017865b0dbe04b411782310f010c9615f881116c628045a183f7064a2b4c1cd86e704e20c1c743809f01660aac5968c77062a1d6c5058ebc85570fdc13882a31d0e10344d9821d05561b1436188bd0ba20402373c4d516221afc11682e906d20aec3f5888721c10c965b184d514022d0c34b86ad15a6013c19283b10dce2c441388307081a26cc45e87a101660aaa373c6bf045a0ba436a88870fd60aec1b4c0cd14f90c9634b8ad3009e2d0c1cd86ad07ee2e141388307081a3a6c53e836916da18444af893d064a40ac004907d0ea10da6189840d060e09c438d836901860b543738dd0970b2b4c5b18b110d7e3f6a563c71b073605b42b08e9f02e51e0e1f4878294170fa478c86f919b5280610f8a7d16222d8c26a86bf0c1603346138841110e438456949c39e32421432344c5898a2262408caf30d3e270c2f88b6309aa134c41b888916462b4a402cc811022280215fc2bf100a1a6c41ac1e5155120160f28aa9145a2a6c1f285e105fe135473647b19ef61dc239bcdb3081e37522a5c083003d0f0e2cd902c857f282c563821f060e25cc0f282bf154a24f41d890b91459) (ReplayFast.packedGroup 6 0xaa2352c69b09a51a5617f82f513e9197e850906d123a3132290c4611bfd06760ce85208cb701b47bb46538d6e435c2ef46499b4638ac3658e288c6f37a42ad8d228c6b0c1c13883f31769056e27d815a8bff05b460740c7818e25da2a5c6d31cf21cca1f7ce9107dd0ade042854a84cf099c16e82b68bcb04a4092805f0115171e2a681fb0b8e079c53d45c78b8e33242f2412d819a04b22f2c1e714fe184c53b84dd195e21da2e3cfcd1276171c0f385a08b8f079c2e345d1816e0a922e3c6050bce184c53b84dd0d7e185c43a888d21c221da2dfc2ed05c628d226ec4dd14ed162e2f283ef09ce41a22a6c1e703f6291a2a2ceeb1361069e3228d94833b23ec0d3819d19a914866178c490326308a26cc61710ea223487141738e360e6c0b9880b0e75132e1cd873a897f109c0a681d30a3512de30184d921b110161cc8404885709cc7e944058e362ef201ec03d006e047a1f6c40720fd0f062fd8d82859b30541278c74857b02140de8880845f1a74736886a81030b34596822f05b60fb41838b11080a030c08a811116c6003c5b885f314fa101c05b860b0d7e10ac34b8fdf084a22940408b6920ca1bec0a588a9115e1ee43f5885303be0af429081690782163c5dd8e6e81033b742388b5109b6132c04086d888571afc20dca091261101616683ed060e2c44596800f16e20b6c5b186bf080a133c49f4405859a0fb41838b1114fa03345a884db19790fb61668b2d001e2dc4579848315a50f160ba880c859b0b341cfc1e514c50b36166800f10690b361e2830712d20f1418383df05b60e7c2088819111a0b321cfc39f10ed0f1643b84831ae10b360f28a51059a2a6a1dfc5eb0f650eee2598edd086622ea1c2c3851ac90e4e1b88c5087130f243e943878016001c0c543859b0e092c62c42519b9636141288c5486f3074c64d4371a21a11942358c4a86d3019c76b80fa866b011421f43318012001c4c1432f801226ba190c12f1e690c4e84387ab02410b5e1c483848577279c58882e915a50a26003815c850f42c42ef400f801e0b5c53e400f83c2003a132c17902ea12020d7d003044e02140e640c980da072a007c22f05ae003c74186ed0bfe02dc35883f7222206bc5098b63162203245a1826517fa1c145b48ad314fa08b417484030d7e182c0668ac705762db43f787f30fd63c443c387bf110e41bc0ef90e10b1e05a42678cd084cb003c1fb86b1016e444458880c916c61afc5a183b11fb62b4a064c00f035e0fdc35880b722222c445b186bf1d061bb4143840b14fa2db42a680cd080e032418c8907075e1bfc3828b6915a617b427c859305d20c4c7948b1b04ca09cc32882891db6213c739895b03a63192189c5d714221d7460340c9801e0fdc35880b722222c4453e8b63019a3a0c1438b6d01920c4c15240c9965a003c1fb86b1016e44445888a7d080e2d8c066854d16da1afc74186ed05b62b4c1d283130552099415e87ef0fe61e1c3df80c903bd0c4e7f28009000e038c0538ec306250b7e3c1837112d90b5e16b822f001e0fdc05b86b122220f8c0f28a6f1536294416f894c85af003c16b822f1d06003c10f88a5050f2c841f586e9050d0b5e117800f1d061bb41f1821f03ca22945528a5115360c845318907154228b42c983a908560b5a190c3e313fa0b7e40c888d059b23245444287903a4014363427d97d20712131cc3f04c509a67548ec084c702fc3208b8684730c7c0a889b6840f168c5a841a997c21c3209fc2f105be2aea075c727071d016e02d81a9033230b202dcc47032e3472007c13f00b60a1c117800f14fa2bcc11c851f16c615345a18b6d10ee1c6c0b682f50736236c5b48bfd16a21a5c19280eb10c2224209fc00f162226e4007813f16862bcc58882e310ee0c2411690810fde1fac3ee88870736098403a8207210e35ba103c127099e438209fc00f040e04fc53e420793722c4209fc00f1622101c143822f00b6241c5b485ed06320ebc579826705c60fd41f685ff124a1bb41f58b6d0c1213e42c982890fc2213c739813b03a6431466c405b801e29f41988b2d050e08bc2068b6300b62d0c0a48315040e1af409f8b6d0c2209bc3b88b690e2e1be43c187fb11321cd2103c00f15e6081c17a8876840f003c596805b16860c5453e840506620a1c117814916c62bcc1f6820716da09bc5b4878314161fe43ff888d07622d445f684db04fa1b52103cb2d168629f45b1813f8c1605b438d8e5d101221845a880eb8b36411a02dc00f06620a1c1178b6314fa2cb457983ed10ee0bd41d2821104d2098c35e8b2116da0e1c5b4832f0d7a1a54590813f1d4e0b3402d8d571945016e09f823b040e17fc02d832106f2174c63980db086603ac32d42cd83b6130c6954269850e0cc4117800f081a17fc06c826916da05f45908725059a0b2c1c783c913223522134c54916c609a45a84263874a0da45b686e916d2052c37c83350ffe20043ef888d0f16098c36c8f1900ea133c5a74369845e0e945b18549070e2da41b4813f065f05e45a88ec3065d0da65b1822b04ba1f7444583690db10e1e0a586f92116191a198c00f162229f42038af304ce0b8c59683ed06622d0c18a8b630c161afc06683c50b8e3a5c1b4c4db16a10cc60078b1114fa101c57982e3050e0cc43748b6902961be45b180cd12ce1fb43fd903b10ed)) (q (ReplayFast.packedGroup 6 0x79455186470092215c1de881b1a8a28ba375c4a90dea0e8473e88af0f0e139c05346e7881639da254c6130952079453244a989521a660f28a60895300a41cf86130952133c276869903ca297c52e8a5b14b21a6c2398b988d3316cc34c81e514ba296c52c887f0b36111c5228307221637fa254c6990c1e251c2f983e50e7e079452f860109f2164c82788a9115e214c28c842514ba12a4238847314b6107e2fb841e8c27184c014800f21e200a41fb800f17ce0fdc2fc87730eb21d5c353881d02ce3dec61b46b19192248c1ef46ad87422a7c527896d21060f7a34cc1e51465184e014800f10fa184a30bc0292152003a309c029001e17e40f28a392152433c3b985b3119628f451b84271be518165908fc9132518063008a5f0de62992300c6f520e117ee2fd8e2d1b9e1cbc72145fb9e6e38bc3988dd08bcf1a7c53a42078052081c5b44393894a402a1b8c39306e244342338de483db18440f645c78b8e2b7c37a8ac08b8f1bcc37c8ac288b7382c6f7845b1c5916a67278c808b43197c7c88ac88b2f2bd434f8b5c8a8318241dfc73f077d147e5518a9d15161be42238e128a3b164c78f851c89e71a7434d8af889cf166c39e434d8d3a1a6c575421b80522d8a0bfc17f0b0d07e61f983af069a181418c8cd9178a086a014c02903f1138e17f898489bb100437e44d985de0bec1808aaa896f25743de83ec8857322c0e98cf287d344241cac14321390cce7eb8ec3062b01ac08f42b982ea319a014c0291f99087e17f8a2a83f71ba41d841ed8eba161a014c029014d079e3ae8ee08053079c2d482b9043e07b43ad83f10052179c0fd85fb0dee0afc4388ebf14e907b615c8029055607b210fc327062a07b601482b904e20c1c309821f03da139c27783b11a8e371a16fcc7b1b450ae62d485e705be171c30084e70c2e21c472682b906ba0ccc25b42b98c02179c2d481e709ce185c439878709c61c6c6a382b886671d042d084dd05be16a40f3802909ce10ac30989070ec604242da842709de377a16fc1e703f617ec52382df062b1a643ad42df83ce139c01485fb07d216a42f3874107ee13642d084f309c60e5418a851f05be165c199876289e71d042d085fb03ce07ec2d485e70ebe1bdc35f886f10e221044288921082a165c3748762896f00a40fd81e70eb6299c73e86eb1cb617ec0ac86ed12690cce2fe85af09f612dc376873d113222843fd883710aa0ccc30b813b03a6170c47c853e896f17f42a08ba90a7910560a5842708290b56279840f21b50aae183840d0c6a26cc1558f5b0d2e1ab416a804d1ccd0f0625b83c08d3323b43af4605875e1b9a18ec5e9063909ae303826a8a3b17ac28e4403800e18121b5c6f506d5099e201826686e3163c1b846738c7a27c21efc3df13f918d60598634885715242e340b1816210aa318c1cf1b19181600588c28c071dcc31845bf87be23ca2d0c61301ea13760f381fb14fe136601480b703ce07ec2f386b107ee44445238cc91fda18143af84dd09b1162e223846c8a3f16a427386011382147a2a6c69d152914262848c7d050631c2284cd6121de3692110c2211aae0732253c387038910c612a8c4e86e71ed4507426fa09e299212ece1d1bc2121c649423982ea08e2014c1e7199207ec0148a470b7e179c3af84dd0dee1afc62041ef911a1b62014c1fb0bce28d401489710d3e02a42538750805307ec2f38a3511ce0dcc52b81ef0a1211f405386050ebe137437b858b10ea21cc3ad87df106622343c3826f0b2e111c237846d00523fb417a821116460e9436c8ea504ba1a6439d867308621c6441244a7906e129a25bc1d10a99129e253875e83df079c1b985fb0c2635c40f787630296179c2d086030ded07be0f785a103de1d8c2f38373096e17ea3a8c8710def181426e86168c0721c43fd90891fd912de37c83a1014e1d7c46984b68bf707ec0f38a568b3305940e78f4c8b2f079c3a8454d8bf6177c23b83c08a3f0e5438d82b887df0e9439a43738bce0dca0b9c16d02e50dce7e681e706e6171c1f786010a9a16fc05384e70c2e21d444686d90d7e1d7a1f7c5490b310dce3098d7103ce0fbc1b983af07d61bdc3a883f50c02165c3ad437387de184c6b881e7014e139c27185a906e61d44300871b0c2e21cc3c38d470e750dce05385a906e6147c3af875b0c06162a1b9c0a70b5225c434f876b12761d6c1b9875e8ed725c405385a909ce184c3b1842709de23fa271c1fb14cd0fbe3098d7103ce163c30980a709ce0fbc3af8603096e162c43a875b111a147c2da8bfd1fda1a5c59143ef814e139c2c789710d3e3fb417a84e316460fbc2e1860111121d6c3a8883712760c743b1c1fb14f11d7e0fd8a768def1b9c37b81cc8b4307ec2d0475b83f629fa3a8c1fb14f50a6e1f0829a8e0b1b845bf4597814e165c2c544e38d3e138c87486168e072dbc0b68b448dff1a5c026819e8dfb0ff453846fb920a2bfa37bc319075e1b9c5f446eba09a29e2363cf950d8e3dda12bcc5d1ba6095c6b446e786322f144fd834d83a23cf219fc34d067d19de45588230ced1b7e17c82f513490afe20689b307e60c1c05b82bf17ea3a6a15fc3f304e20c1c05b80af0c6a0a9c7b682bf003d1b5611d8e88815f09dc06b8477015e027215fc0d9057d1b465e3808a8d8f1a0c2c446c385fe0bd44d646ab9f0a) (ReplayFast.packedGroup 6 0x93c61847818c9a21da3bfc65f014d1db61e48bb0857b06dc15e4763816e1d8c259465d8cba0bda3b5ce171bfe028c6f243e587ca42b23b1cfff0ba11d7e04182408dab102439386d48eb717a4478475188e617a421384d111e11ad627d85f90c1a304c45f89f90bbe1a343c687910d6a30dc33e89e08e83183c85140298052279a15dc029057504fe014813e810300a4040400f8052003a397c029166d052601481488e3b00a444e4719805225ca388c02915c51c0e0148a508dfb00a458e46f780522dea375c02916091b160148b468d5b00a45a1469980522dd2309c029154117260148b688b7f00a45be45a980522dda2cbc029154916460148b6c840300a4100458b80522a4a2c3c02914dd160e0148a7c8abf00a45b8455d80522d6a2acc02916a1147e0148b2c89cf00a452044c5805227ca25fc029156112de0148a2c895300a4569448f80522c42242c029153511be0148aa888db00a45bc442f8b52253a20acd871aca09246e744018772353c4b243e78c1e18bc388862c873f07cc0ec431d84e23ac4743426b94fe07640f189cc83b300a45b880d503b22dbc2d8851f1429076653f802916a603545b884e70b662d9426d81d916ba13b41358e930d763882135c02916e2139c5b281d916ba13b45a984db088e03541358d2d08a237ea135c02909ce2d941cf885f0f122d4c22384db01aa2dc42c781d916ba13b41f3846f00ea0c7421285f70c1215240b4870303b60c641d7826b098e071435f8471029e2c4c258842f0e190e7e0148b53088e03545b885b316d613e430485490b1e0e7c2ae81690e061c5c4a843e780522d4c22380d516e216cc5b584f90c1215242c7882d105e211c428839f0aba191c0b487030e2e2544597431d805203545b884e70b662dac5a98b650bda111c27c86090a92163c262882d105e211c428839f0aba14640b487030e2e254474941d9805203545b885b316d613e45a9858f084e17a426284bf105d03565a980d516de166c0148a7f01aa2dbc5b2860716a6111c5b8860f0b8a2d740ec831d1242211442e856502d240b48768dfe863b00a45b8860f01aa2dbc5a98b65088e1af435f8b131dca41646ff41d980522dc43078b650e2e076435e86bf1dca2c4a0ecc0290e2e2dc430785c516ba2d945a98a7f01aa2dbc223892110961f040ec855907da2c4c77286c5089e37fa0ecc02901aa2dbc5b28b710c1e17145ae8b5312422104443884510621e24239860718061db4262848510c905fe392817e829b106457d40d580522d4c5b8860d0b8a2d7406a8b6b084e05342d1840107cd0536014848f0b8213dc5b8860d0b8a2d745b284cf14fe053458986bf0abd053601480d516d62d4c2d18b710c1a17145ae847308da20dc428831d029a105434b8597013e0762236c02916e218342e28b5d01aa12a450a8b6b16a6168c213882f113211b4222858313261c5c5a284cb15a9123e0148b710c1a17145ae8b6508e6133c5a980d516d6109c2f885a3180629fc3058ba3097e21942e4809f0152210c41d885315ea257418e841516261a5c0eccc35165d03560148b710c1a17145ae84fb16ca0354390854b0b0e2c4c0b48a7f0c1612da06ac02916e218344e585c516ba17d45b28473099e13ec2f880d515ea35b42cb86b90152123c41f87b703b204ec729853f0cce21ec64d40d580522dc4534860d139613ec2fa85c50b16103418380d501b2035c087835b11ae41dc48a8fa90e4a1c747f082a5001a2ce472940d5860e09c484982cf0eba035448a458b80522dc430689cb16ca133c2e28b5d16261afc53f860b0abf2574420888721c22b522a5c721172d147e0f08a7e89cf078450a44c589b6162a1f3cddf07ce1dec0e98cf6897f20dc42884be89532d4c5b584270b4a11f46f28b5316d616943bd814519f510062688b6487cf377c8058c90877b103480b43a1878e3d8a1cfc60709f21644223855e85ab0b6c60d8281050631aa137c04900522c4453e802916da003c5b88b2d16c6033435f8e7d115221041358b50843f0b540534049805209bc254826f0092183c1cf90cf21521dcc26784ed0b661a641d08e710d7a0ef42008a99043e2a421dec2f9141e07be0f788188743079435680a6873f1a6414583bc84df01241378029001e0e7c1458834873f00a41cf426f809209bc1d0851f05160f9c27690cf03ca029c3008aa3098a139a1f3c3a103ca029c1b58647109225b21b5ca8f043e2a5a145c3a105f20f9c34e836b03a60a2a28fc60f05f216cc4a390a9099e13b40f2851f152a087c54e451f8dea17cc642426f8c1e0be41f0854b0b7e17dc27690cf0c52163c0f28a5f14ca1804137869d080a22bc458851f14a916fe2a582f903ca296c52f80a90d3e201452c454b8c1e0be413d85b3128e42a427689f703ca299452e8a5910d6393c192451f8f0e2234205854a86e739e4369421f85f20f842f884d501521a7c239848f107e206c3f48372809300a4024821f09530794552421f809212a4309821f077b0794553421f87421bd473e88af116222d43c3888d10360f7c0f28a4f081a183c10f8a9f014e16cc4e584ed0e6a2a4438b869b0ee21af43b6421f874207940a5821f0b7d012601486130dd620d437584a90c2601240f28a43153a2a2c223859b0d62294c183910b1bfe16cc31286bb0a3d01261d0860f128e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18942c7812d01620c1c16d904d0de622bc2d4878712121cf4837873307221c5c17e80b70e8a048447e852f0ab10bf659e8a11164903de00081d9014e04d424286250b62163c0968acf15a217b482686f307e213e44578a2110a6150428c8471084a109c20f8aca800304d42d88049064e029c2428625025a02c40c6827b01ca0bf42498fff021211f405b800109b603da000cd5d1926313c013800089270bf409a80a705b6121431285b1025a02c423085fd09de13846f0842f084e2b7a17ec1350b6201241f980a7090a186c312812d0162124c23085b505263f3c5c082eb0d020bf420945b58b6a11822fec0b70b6b43b40904493826a12142d880490c36189409680b1060e042405b8121092614bc7f545599fd2421a249cfff07e63e4419790b51cae1e54209430589da02dc090832f06091186249846108ce11646264461989611846ec4485826a183c85183070b6204b405883c5090a10744b0843a890b2f043b4882b0876107622e80a6878b0db47e78c36826b02c4183800f026a1dd484c8877128219340e0829306df0f1468241fb85d6107209ac5b5025b02c418382db025a16bc2d9800f01021dd41f981350b660dbc0fd840383ca1c0a0fdc5b303f61afc1e1c1e5090907ee62e85b30b5e39047e7845d1c1e14c4230889b07c61b6438c89231e2504d624785590436164435f84471c823f3c707412d826a056404085f5211a04d40ac8081080606cc0fd85fd05b60c1c024860f215207644a3812d099e0f245ac83c314e917f609a8159010217d408a8f4883f704d4201815903f5100e09a8159010217d40a8815701620c1c16d81cb02d2100c0248f5909f608c457d817b02fa133c2768273047a39847c885fd0cba288c56b8ad91f2e2ada32ec14102b2197c76090a9034d17f681282a907ee029c277842f15ba2af43588ac289df0794512442f8d3610ba201c13502b20204183840308b742a40ec4403810217d416d8f4909da04540968f49099e100c5808b090bde1bd42d4440387922b2c5928a7516aa0e9485e43c98d361e4218dc0cd043504d61e481350636100c854845a880713b4201445b816207341e4813509de267c22d44ef879204d4003831b016207340e380a7016613bc7618efb1e06118c2ddcf0b191913be30684fb02fa0ec41f982870552285c7d48ec1172630042318bf688b7350c665853f0dc62ce2143c3d9050d0c6e007831a879317f42fa831a826b185c09a831b8eea34141e484ef06350f2605b83c583a6327209ac60f0b8a3c3c0588947023617140e385d90bb613ec80e83c507e604d21e2c0b1038e04dc4a3811b022a176482a801f02f20ec40e64135839a267c09a82a91e7e14dc3bf413598c61dfa058c0b1026a0474867437da16a10f472b8c2886a3173c66e432380923a4a182c5f721462cc42ea90b684bb173c68441759d1643220a6c5f71816171209cc37d150504d60a680b1023a04d47a481b9037e432430789470222045c0428083014e05d44c08fd704ba42d425a85d90272419c1e48eb284bb12c47ef85d90d5e04e417b86e51d26441a0bac111029a0764058811d026a3d240df81c30b1e432408b83050c1e251c0428307087a05d45ab8a7515962c245ac904d0de60fc45638541115e2cf423887870816415439982b70e2e0f120bac0a704ba1f2c0ba8e9309c238820a6c0b1023a04d47a481b9037e070c864811702220c143078947010a0c1c02483f3220a3acc0a681d11fa621340ba80a706460976270825c86470c8c4b784db1b8e351c0668cbc86471eac58b41758b761f2c1ab414d810a020c15b8b4d0cb904d608e8117022202c4182860f128e021418385cd0b9e17dc310843d20aa0adc0a68fd706a206c47e88175026a0c8c1f98bd708b6029c236c1e51a8e3fd46e4445b823a0c1c06a812d0f763b621a8c2f70647012435d80d51d26116c096cb49129229cc5838ac9025a2d2a0a6c5cd03ce2bec57285cf1d1605343b843058c5e06e40df85b104ea183c31685cd0b9e027415b8139079e0c7c1919017060a1dba058c00f023a02c418dc7751c4a1bdc05340b181020fcc0078111022e04740428083130202c40a7831b187611b41aa83511fae0dbc2dd8745096614c43ba87e088db0adc61d808501062d3408e83af036e0af40e180d10b9a174c314800f0eea11b47eb87e19c4a38c422f8e0e88f309cc056809d08f23fda390c083010a04640898e75056d060e2fa860f1f8e3b0459086430e4218c40c18ce284eb183c1e8827104ea27fc80b47dd80f631723e9c5f921ed1f3e2fc90f4897f12fc17f82f51e591efe3df8f2d0f830bb438847bf85c60be424746f789b6138437b47bd987a366c2318da28f77136c2708b548f6f3ee475c47b589b63c523d9c1f301811eae5818b191612101458a47a189da189a3a3c6f30bd61d1a064cba701923dda279c4f315f90dfe0e788c106fe0f123c8ce6d1261064e6828d3f0326374a3c7cc25199a30622a6cf790a9a28e23c6c69d13511e2e01680f107b20f34026869705462e2a3c2c7f117251d0e3c287428dd7161c06686ea8d8b003c3ba44bf89520be425f438187e60f6c48d838101661db21b7d05f06dd1a6623781e50abd16a6270869b20f111b623685a90ab21b1420286988f13123c11686ac8d9b254c7be86cd1c711e0e5e482331a82) (ReplayFast.packedGroup 6 0x35620ebc1d718a10a3e3388e40851b2f043bb42579aba42bc62741d7800a03dc22f8c4c81ef11ac2904005989e385c2318dfa8003001400088a4800b03dc0028001060e05aa0eac62506da30da0b5c1e103e62bdc35f8a46821318040f48e9281ef042407b80050002029c0b5811d023613b409a896500f62e4c6258c15090e3154147829509ea09cc7c8416b800a03dc86780a700020e7c0b584db15ed05ae000896500f6313c08b8c9305b607540eb8e5107921a5c7ef8134826307cc53c410981ee001400080a712ca01ec6f68c57023a387c0988fd702122c841db8dcc826b07840f98a748263116470441098346066469c854719fd03de0b5860f0b8a04244e59009026a00040b083f302823cd40988353072218a42fc800501ee0e7a09ac10902d604d4224860f0076272c21e41838b9a3f5209ac10902d600140d683070002095c6b58449076e40240c1813502420cbc8654257877206b20c1c0b701660a4c865813482d7060c0848005000205ac08b8f6104ae17d429982a9076e0ee409a8295051a3b3425a85dd04e50aa62998965075a08fa14bc3ab0739095e0b580010076022c7b08183000a0c1c7ff8f1d17fe25842db8b21076e0d5c1d1823f99ce063c68d416b830604240028001060e05ac7ff823f016e17dc090832f0882395c85a89611f7e038c5ff85b716420edc612835704ae27b20b5c183000a00042fa85330a62148c0b58ecd052e0edc09a83b8852f41241d18c2482d7148c29981091eb217d40c1800500020c1c05b843302420f9c5dc861b0bbe397c876847712b60a5c1db8c2517aa0eac1d68d4715922b440b5863e852f102c3288e891199060e084800500020c1c7dd8139030618841548f59030e367414b85311d9a10fc09a83b9074610ba154c23f016e048419780fb216a3efa14bc0b706d204820c1cfbb021200041838183060a08fe21e900b0661060e7ac83e6826b0fcc847410980020c1c08d84ed1d9a04243128183047e16b46ce8135087e18e44bc8400847f060c08484ed0c4a3b3408e8001060e10ec31c897905f9060e084861909da2e6c30f86251d9a046c08e800500020c1c0c1843b087a18e4003824105f9060e7fd8ecd0a46060c14b8663083e0d5c0cec35906320eda0c1c19d050e364c1dc410989da3b3408d811d000a000408487e7008a1dec811852b087e17d431d81830c3a0a1c15483cd07e6177c0ae801908f5060e4b287dd014d04262768ecd023604740028001060e042421f863912f20bf421f866712c210f42fa8c631d9a18740c1823f1ca6061a11fc1ad06ce39920c1c52b0e1e0a1c6c94109800e01146ce8f5d035a0dec0c181090771060e0c18914825b04b47c441398a660c82002c001018213b411f8005052a3f7c0238139071f3d6422041398002030427689cf0002030405b8139024243b41ba41399fae0dd2002c001018202dc27680051e1a3f7c14783070bee12c423b835104e6391414b85d50bb208fc12b80a7082a09cc72280c11e2204e47de838f09b628321c7c4db157104e646281390b1909ce1db884d0771095e090895b1f21001611f8001018213b405b830704ae183c2248e45000a1bc4205845b02423e4425d83b90632213441482730e4603ec1c7445b800208fc06084ed08923c742d684159fae273c1bac0a70f6a2bda002c0c109da0edc7c88fbd02223c747b080a70b5a14cc002835703021054673832d09b6280a189ccdf03a631d212bc001018213b42fb80b7060e0c4c22d8351214612d42eb828f052e0dd47228cd704ad116e1838001018202dc276831308b6195c11f84490c36102c887445b8a5e2ccc090444989da2e5221bc54f0aa234f211fc001018213b405b83070c7a18e44b086af1fba3f7c1dd866b0cce10dc11f4367878e2e4211fc5b7164208fc1db8e451f22022c5ff83570302339c88481e503a627944ed836713b110be31c8d430a6630944bc8f9112c9107e1dc80c11ff610ec21f83a3184a16b46ce42fd8c9a25920b9c449177104d61f98b9b175a3fec766853a825b06940d58c2081ef07cc2d381e114f102c634d87f721bd01a62f58d068003000409680b1060e01a400787751c623174053846908c637cc7078fff118a1e0206ac1e508dd01a60538001025a02c4183806901aa107c07b8a21148e29e453a8a770bda109c35f90e1111220dc0b9880681ef0b6c1838001014e02c4096806901aa03dc1f182fd0269107e26d84e1151904d609a86bf151a10bc54e4135826a258421d83710cbe133c7e78fc70db205ec44981cb10360e4478941359c563fd409a8b211bda351c08483b11b990bf600090a881ef292c07b90a914a503560f280d4826b11a462b40d5860e02c4096800100d2029c16d87bb026a2d545ab8b090d7e42a448880d483bf1b645ed8888826b029c16d8001026905ce34d845a826b03dc22d406989da02dc68c814d02420cbc85a4001825a02c409a85b100021dcc3aa83c508390006000812d02e60bf40348a7882e70b6c053800103b203dc09682fd16ad03de27083c880d304d4242812d000203dc2c785b116ce0c1c58681731682102c30481d90c4a02c405b8745024201a4376832307e60ebc685406981862c342038e5b115222bc3dc878703be242439e816916520e4403488fc85fb00040ec85f3014e03dc09a84850c36)) (q (ReplayFast.packedGroup 6 0x4454245455b8002235a2acc4472129142e2f4850a846302cc11841af8cd206ba2a7cfd706e10a2600982888a7714c473142098bea183467184fb1ca61a0429f8ec1000e0822266c7bd014d119623280a6899313342e184c886371efc34e90ac827f04fc3e0430f8636160a184c30900020c3a29ac2ff05f20bb4555452d8bee1e82294c69b159504162d280a681df041465e80ef189d04160828f388a4b1d6432787528783266c2d985f70c5210dc27d8525078205445f08495119d14962d985f70a421c5c27d8629099e029c305817b1a22406c83b81cb088a1a041ad83910a4a243c3768735205a225c420852917ca11c426381db185611a4692452997e211a45c94525892a185429c452189f63d447b28177078111b60f289c688b307944df443783ca271220fc1e314e90e5e21b8d2f0ab638ba1c0cd2b1bfe154c70643218d26177a183cecd1a662e742948709087e409c72c42a78d9a11647be423f8af215fc0cf420b8c961a34672413183e207cc047c1e1131d00f60078521007a185c312808f0386374c290800f0c2e189401e808f037206fc0898119041604c463481d319a504c66a381db198d023e1fb841f0a42003c30b86250eae00f4047853517fe3e82047c3f7083e003c29084ed007a046430b86190c4a1d5c3ac86a7018200045fa81310a4a14b42d6828708f6023c00c8f75054e08fa098c3f7083e003c29084ed007a185c30c86250eae1d6434b858f0b6e0c1c06082a702610c1e007852109da107c1fb86170c4a1d6435386190c6200f41058bb28263030437680a7047e023c14384f7026204d2153c1a30332334a13ac2e91611052e567814b157d00f6007803d215106b67ad82d282bb07340d680c0807b00f40ae800f0a4213b420f800107ee189430c87590eae1a5c353804d03de177c2968ef31e56141c09981c50702030201ec15d001e1484276841f00020fdc30686170c4a16c42d6875901821a5c353804d0c6207bc1838381007a057a0aec00f083e0fdc0ae90a6833704cc09b82a082bb003c307815c807b000402184b10079057613a82a70e0e066c007852109da107c00083f7050e062429f83210d2e1a9c3a6804d2082177c23d800900320572190c41f001e0fdc84b42a7883e003c29083f709da0c840cd82a70c1a11b440e8349072e1dfa236c0a7089e197a153c41f001e1484276827503360a1c23685df0c56003c29084ed00020fdc3a682a7054602b41a3900508f511b6007852109da107c14383f700022fd402686970afa0a8a1cbd01d0543071c1cb4275801e107c1fb90970ba6066c007841f0e9a18aa0f7c49f08f6026408f419b801e14843128275083e0fdc3ac80010d2e01342768b9b014e09cc2d881ee82632bdc0f087510261065e0cb81ab033630b20cbcd31032e314a047c0010232023c15042bd814e020c0c182bd08d914c6005801301151486867800e8a07120483d44f581320492270c81d1d81136e00c801301c512c600080b31d9e0cba1b8c371014d124e27080a68917003c4cd4447883e17e44cd42e78072019481a8fd70c1a122c22383f30112022c09285c51876007c3908f4108f2176415382e70e9a17ea245c6250b622cd2223c4530c723a3a1d6cecd1ffe12545f24281888e029a00bc017075a31bc1408c8e875b09fc1418d5a852f0a5c1d683a90736281a14bc29713dd121658f897a80f701ec0534005800a029a213c427014d118e2b285c10ac5117626d80a6878716ac05341f9936607e20ffcec30022004c0ff43978fce03021c0cc2503321e3a1b4c5d50c550c760f08a7a857f18340c18c32855710fc7d2843c84b7103447742099cae199c104853708ea10fa115c165038d03de15b850301ed07be1e2845c816317bc3529033129d01c615f807101622a340f28b54816301c415580b103b2079454e40b180e202c43078635081a26cc7ad827100020b3c15582bf07e611e41c0806d178e30e418e90070d36013474d8af7024e3a042d9861f0b62240a038c071078608aa038c1ef016218d420689b31eb609c400082cf05560afc1f98479070201c45e381e5024e2d240c4865f0c4a1172115c1ef055607940ec421d8b62071a0f7c635081a26cc7ad827100020aac15f83f308f20e041b48c390d7a08740ec8a71145e2a5426e839709aa0bfc1f181ef0821087631a840d13663d6c1388001059e0aac15f83f308f20e040388369178e30e418e809f045617cc1f88749078629ac53a90f305fe0e5c85684110d2e206415187df024e083c10e825b10f6429405343c3857e0fcc1558001081a18d44d98f5b18720c7404f8462816318d420689b31eb6000415582bf07e630e418e809f07861a642f980b101e90f0e1e1821a88c717cc058438191ae0e021edc09b07b5075e754845281ef020c15e4005800a03dc0eb446188c2029a0a1c14303c228ca22dc03b0da111666d486c91b5510be2c78742883f17e400744158d3a100643588b107932234192c325014d0b5616a8bea87570eac5598ada87571a7434d8aae873b2b6c2458adc86d310248484331866231e21a9c1a1032e3352198c90f008a394a190c43b1f7240a20cacc2b032a3082183c61f0add0c1675b852f0ee10bf60b083b919cd064669f8c5d03223412154c9611f3219d433e88bb09690a5660b8ca90496328a149cd7b0496) (ReplayFast.packedGroup 6 0x15f2133c5b1009103163768e530b8d02964c78a7514ee029453f403187e612f2014c04b0062070c0de80c500ca022401d803503d6099c02580c500ca022401a8029038606f42fa902709f6245c2908efa84cf04fc21382670b3a33ba133c1d30b3a321a09fc13f08da265a09fc1e3027d07ae00a81f7083d06de0f181e513490316062804b006213c2062c0310052070c0de8183018a035601d8239087903160e18029030606f427581c3005242a40e181b7005200c402581830056099c120891705d61aec1d78ec9018a14842ff80d503d62cea062c18300560312133c0c5215209820f5c1eb08b109860f181e51f690316062876a848309041308de3176e386a130c45f0146379a120ce031bb611946fe42398bea3c3a02ecd5f1ab22edc6aa404b8562044c08c811d0386098413380490106021401881b7037a0ec413a843d18c610fc76682390c72199c15282b7213605c4120804b00ba148416ecb2b150e2bc213ac1c30052099c158826107623f5c0898119023a42a40248085006206dc0de80f505ba17d411c853f0a860adc2ec902102e24154518804b205a415c13a85210d3e1bea16ec3230d7637bc7168bb71c150ac60e180290c1e42a413382610062251c1918ae70d7638846f784651c59099e13081c30c0a0ec2130c083005206dc0e1826118760adc12f82670c1e04640898fc7206a1a8420c877084cf098461d82b7006200a40de80850556070c30790a9036e16142ec81830e42047408c81130d7203d40b88a3103ca099a137c34d03b109860e180290c1e00c47eb8261128e2b9c30789470ed603140f285210b3a2d9a133c1d9069a415a130c1c3036e00a48548031037a047408c81131e0e098402581e505f20bb450d80711439012e510804b15a1098617f82f505d2098451a8071148d09860ec902d04c21ae40388521161d098682b834d0d360fcc8888b0884bf18340c18ae502e908262e7836882e33d6c49340c58a42167454f40318052070c22481c3005206dc01881710c1a39fc0f180c482e3070c0db8031122e39fc025c521205900c60e180291cfe012c1168031036e06f40b889171fae0a042908c8b01d232da0b8c63302e207dc53c859d1df505c6306820920ed012e01881c3005206f41c8898f130a012c48b82ff215218144ce898d0be60ff4211842117b2265a025c9950a923f5c1408521085500c60e18031009626540b889171fae08f62908207850237fa0b8c0310096263c0e180290bee06dc0de83912192112c2528bcb0b12265c38b859d0e8e42a44ce404b806200d401481b70386012c48b860d1a1a03161e0846d0b3a40b2025c1c3006210dc01a81b70a923f5c29082810096076c694403183c600c2025cd0d1fae14841408cb6806300d40e180290bee06dc0de818d040e3d2422584a51a1a0224636804b1bca33ec6978cbf1b0200c40958205045a37fc06282810ef21eb40b8422d83ee29da103c0290bee06dc0e181bd040e4324107c521122d081e22584a50a42167448b8bcb027f07dc53c40f59b32366c5db8da281ab18dc6eb40d181a2269417489b081a30c041778ab48053266c007802911c6034401483af001e070c06a86bb0e5e38b206ac029075e003c04281b70472012413785831eb60982068c029075e14840248590815f366c6bd82471ab101d66bb8d99048e3552014c3b113360354000800f0106021443b81b7038606f41f980af005203dc06882f718763d9c3718fd705d61c2c39486610b4e0a941c080f5023216fc2688d728053070c0db899b0106035405783f300ea156c000800f066e00a406882f718763ffc2828fd71d36136c3ba813f0e5219ec1588402827f04fc11682071a6a33047028933041d08b66bc8d27196a37741b2820f8dd62dca103cbb71c1d04fe70a8e37176e37e2057c071047900a64cd8085001e03541f982b7015e01d400080290eea36c2057c0011eb602bc23c40759336020c06a855b010a21dc0db81c307620fcc116813f066e3a6c107821b0d5a020c0de839100ea123c3c4825f0fb61ee42c180cd1b2e164461d8481062504fe1f9800101ee0344103805c81ef000428140d5933604fc0078877036e0e441d882670e3a0354273846f07c20bc403484110c2620540688e4d056e277c057858a81ab266c09f83b104ce035400781b704c103560db800f0106021406b8f5b169a03dc06880d503ca161c2cb84050c25099e1d8899b027e020c04281b70d5a160c13380c301ae3d6c5a680f701a2164418b85c884cf160c00782618eea331c0ed8d3e845b3f043638f950702164209fc877072201d409f86ad1e5a123c3c482dd04c21f6c3f5830f04cd04fe43b899b072201d438e813f06360f8c11681e50b0d08b6116841110321f7c130431b801e1c4437e83e10be60c6a053c469014d01e603c80a680ef01dc05344298852029a268c4d1014d16762d180a689d313a4053446788ce029a235c46b014d166e2ce80a68a43166c053445f88be029a1cbc5af0a410e061cb8380896312c406e41758b6205d20a6c4ed0299170e000876282ff18440bf45c1888e24922dad00b0f6d16ae3b986b4851b39c414643a3831a0e8a2d4c18d026104e60da81388b4f00042e845a58c9619ca2bfc447217d040622381008afb07644e6448b8f9e122a2b2c7d30915152e308854a8ac7))) (q (q (ReplayFast.packedGroup 6 0xdc41a7854b0ef6344476041e78102000435c8115023a0afc306800d01820c2413b80d50316404c71382c103fe188c206854b03ce3b0427d90d485831ae41d5834e84ef0ec418482c905820cfc2e685db067241d20f3c1e711ee0b641e583d904ee0c8219fc60d1f2a30cc01542bf801a0304000833f023a0e7435c83db1a2e0afc1a743398c3a10343b883391d6e071a1edc001067e1ae408e82bf03150e76854808086d742a41f7434f98aa38a44948e06867f00a419f834f087a0dc21a7c0810bea3d24040433f8012001c1c381c713f60ec219ec639057b3aac7d5836a8417082c22741c580021ae415f8c5f1c221f1c6fa418b98aa37ac0538e288237179c51a40d580020afa039c3db0bbd0036060800d00e6045c088811b01aa06e40df80010d72320c6a3850d20ad035600086b90612020c042811d022e0444040818304ba3d2449385f501aa3b0c3b581fb169a050415e83ee828314146f5411b823a106206acae70c820352039c00d01020304000811b0b6605040c584610c4a187c0398007070e07140aa8043009207ec1058f771f220c3e5688acb159e2ab443c8abe83f7012400086b906461aec1f78e3a80e7046c04080c1001a16cc0a0818b08c2187c3128073061e0cf47bb868303f50cf600080c1001a020408d85b30316050423086250c3e0c3c18483bd105608947c881fe861f02041848001067a22e41878f7e867b107c3a9420b8c8a18e45e7852480e702042d9814108c2189430c830900e60b14164876e80e702042d9814108c2187c3128619022a0004039820b128207fa187c82b0779082e008830f1826082c009801108f6194a187c7590ea60f341fa9005112907fe35c83ab1c7d062e04080c1023616cc00680011d4e062c30c86250c3e3b0c22780070c8a18e43218bcf044a14940ff8f91075630120c5c00d183e00340008ec321da004405f8120828310f43bd84a6823703040e5800d02ba04bc0c5806d00de0e1c0008141105610fc1128f91023505060e5815d025e062c036806f070e00040a08f9104423e7c1a7833d0b82094415fc3ef02e307942a6414182ba00040a0811b04420d3c2fd41418282057208dc08100020b6c2d0811b03ca286a08dc4ef0d3e0c3c44488371c9a253c854839c801b0204060860d0b620c2415f84d1023a046c08a81cb02ee00340048277067e05c2006c5b102ba05ec006877b0a963b043bf44d1861202042d88f5909a202042d8825d0222045c042892715f6097a15fc0c1061202042d88c3b057e044408b811d056e097449342bf98760c2404085b10c1a072c0ae817b02aa27ec7ad8277057e046c493833f8bb2082461981e7081a0b6215fc309010216c40ae81cb02f627ec13b81d1187605547ad862f057e103416c833f0eba17ea286c1e507dd05060a085fa89a3072c0ae8371025e26ea1f4c3e902c23a4c67444c785022b3214dc29b075232aa254c63b086611ea247c45d09262d5220cd0cf01010fbe000826e83e318940d28c50811f07c4047426d83c209b2071c6d501c50fb68058ae70251086e0ac8868801f266c10d88a5001e02044718049075e1dd443b82ff1821086e4cd800f0abe086c28f86f511c639f42c888af0f0e12a429089088437003c040821b00e23cb425487752079086e45283ed0436160c247840707d61644007855f019a0fbc36e8f2c87df02dc040800f0eea0aec14083331b3d0fb64528583091e0fac2c88609001e157c2f983f10e7e157410d80cd08e615042e4815907de0fcc87f86ed1cb622a43dc884110c60fb42ab84d1098d0fbe007855f114a0fac2c885830aba086c239848f019a182479689df11522104268841885af0ebc18c827d078e0b5a1b9c37307dd14165db8e068a0714846d14383870617ea273c4e912fd136e43386a289931b3c71f4479892a14e2237c3c71f1911b62048271178d11a656786f315a9116617d82a51cf60c0a225ccbf19722edc659442f80521432215cc95191a2edc644442385d617ea210c62518b9101604b8404883f0ef438288b8845b078c116441188222d7a1a5c34b02c90c0e072830301a10c0614084c885f70c0417d83031559106614084c6882b0c0c0f18301144110462138b54880b126423d4403886e2652200c60d17c90f8e003844087c33f5c8768126863731647108b8d1c1505160a2831a86d730fc090416fa02605bc05e8802851704fc136c3e1147a09b452f861306d61dcc551828b14f10dae309860f04da297c1f08a3d21460dac53c43e1807a29e4000826d14520bfc30086bb1b5909b63098a2907c228f417a860f07c61dcc1fa8be712962934184826d14d90f8e1f08a3d15461a7451482f508022a5a1f0c3e100e229321f0c03d154617cc51482e914f20ffc1d483e5007a2a8c30986970d362a3c27685c283f310240fc43c188ba0e061408dfa86d310242b1800105b60da40ec841513e90da600082db0812158c0f289eb082a275219bc6251c7d0c9633e90ba86371474827431790d622c4446869d05b60c92189c1c5038e0e44217430f89261b6a040c08100020b6c18788a5075e00a400788770eea1a646b8869d0f2231742338b8d1be6383c8098f950c990c3e00082db001e21dc3ba80e51ba60ea42be8f2d0d3a1e4422e821a85e30c4c1248c828563023c4be42758dda1be437989b50aca) (ReplayFast.packedGroup 6 0x15c7e48113028207846f58cc300023f246d48d850372018408c90371936381c8728d6283c3015c7e481410372307419b81e080af3f24089800101ca015c33f81411986415c69b8229031a07d4014875f0c4a2e9c39b82ad06ba000a114c1191936039460e81e10452074c0cc8cfd21ba372a02bc1190226050402b8279037e00040728da91936330c70390571b0a024433c8883049a091c6e58d63068a14ea02bc05700b2330a02bccbb00ae35f213cc00101ca37ac6d48c9b1986361469b8cfd005e0244157820502561df43d19057019d06a625581a88413114c31c8fd70232019400080391f66089c04582e7187616c4104872084ab000409441f58d8a38fa0f0c1f5000209e46d48d6318aa09540f084c484f336a46b18c5504aa12da0facd63000236a408c8c9b054a09fc0fa4141828238a212ec0150d3626740f2857c845f0f1c828422b98c237dc3e38e12845303042768974842316741454027804e1f243d241f39f06416208bc63905e5044631280d5986e0ef44b040758ee616e2006c075014602ba000c00d0222000404ac1f30639020619a85390c7212a40088ec0800302043068117000203542e286b901ca02542be834d0422003206ac0810ee6035208dc1f303c2046a108c3c31c5106760ce83b881ab045c040860d042214b411485f9001a0354082826c81ab000435c80d51c6908a608b90c70101084604085f5022e431a0fdcdc71b7a119c62241c5892604d208ecd2d08ce349208bc00d03f601ec08e808103f6003403d85ad031a071408b8c4f0417117457b41c5801a063457b845d038a14c45e98ef6823b020408e842083f700340c68964838b01ec6274111822203940e280950afa000451a869d05b61e4422e8a7683bf117418041c583c20032088c081001a15240c6877321522bdc1e2810d8502383a04ac1f3001b020400685f709da044430790cf012a16cc086828b2192163c00082db0612103413b81c5154e0f0454e41c58bda071453b8a3b144e1a7437983a90e85071622e83c10f221a7451f410d83ca020404a8111038a11742d9800d09da000416d810d080e033435f90cf03b235b436e81df15dd043604081c5021a003427690cf0102025422e861b00020b6c0ec85f303f608bc57041fb81020254088845d0b6600342fb84ed2192000416d840d04ee0f045788b670de632120e2c081012a043430d81110b660034276858f00020b6c867830903ca07645768b5f10d61a74379841b115e1af43c38bdf1dc904865678ad113862afa088c111141a020400684ed0242433c50a41218222000418b89f4822b1dcc1de411183ca000404089d5021a1dcc4f5811107fa0ffc4ed89d713c6274c1b4848313b10446088871700022754040810d0ee627ac34e860f05b621ac46a88b1073222344ed86e70da504464e9800113aa0204086877313d61a7404a858f05b60ea439d889f0792278a086c0810e820032075c1e51262076204ed01d038d02560408449001b0004060800d013a071404a811d022a0c240758049021a04840b28f69022105963bf8c63069d04861b58080822341647e7901d1d19043620480071d861dfc1148e19008a05741bb8121069e043408841218cc62f7413c411195e22ab42908f88821b09f40868f89042235644948c30821b1a7c56540eb82fa071c0758007008a1dfc7b48ec11f8e1c9c74640eb82fa071c204810d0efe3da437481651e760c7c0758ec0821b1ba43bd409581020004088811706e2010405f8019012a05f47ac822a812b0444000811706e2010405f8095000a30fc086830908123a6475382d882230c24040825d00020444090802903f642a41fc41118002044416382cb06e20014105828d1c32110c590833c851b00041b88229000a02040be8049057a0c3c5e7836b1c4d082e0408f591a2d07ee2048121124e0dfc15b41e79a1e30ac1258d12838b030404e81e703f6020418482ad0c3e189430c8115023a16c42d9800d06ba00040728049038a3ccc105830f0402000c14682b884030afc659400383b6000c3e18200857f305c3e38cb88573349469587c718550a360bc81bb1f2239ac146427d8d3e2c920fdc0810c3e18942d988cb0389079e060809d0832071604085b30b6207ea04ec00d010203040008319075e071408e8083013a16cc2d881b9037e2b9c13e82d707ea079c35c80d5053738746f580a31c0d0276041811d022e044404080010306097404e82b713f60ae204ec3af0632027449383d107962fa40d88bcc838b030400681c5075e072c0be8e591a6607fe80e877e838b030400683af010216cc2d88d330632020418481e708c218940ff81c507ea237c76241ff8612102400085630d7207fc06a825083cf10247538d8f1e8d070670e846718a9003600681c107620fd40408be706110706060800d03ce03540e081c3010216c42d981bb0b1e0a6c0f281d907e207642f982bf05822cf45ab85610de622dc42d42c183b217cc00082c1168205b435c8d36858313e421386f317550afe2f982c116cd0a6e0e081c3010216c42d981bb0b1e0e4414582bf00020c4c26e8aa7145e290c538871b05350c4e2f682c18de60c4a15fc1d914f6299c1f885f30e361bcc39c90390e9509de7e790590ee1079e04090a9057e0034060800103ce035435c80810c1a060c7ac80290612)) (q (ReplayFast.packedGroup 6 0x14d455682e3156907c60008453067e046410482a51b5212b41d540a9800202a20eec01700020fbc223855700520bcc3408422835f079451740eb855a368a054c33f05e5005e00b80011b46005c0148dc9081e02142a8822103ba07c408c8017000202a40708ecd054a142411c40a9844202142a881dd03e204640418001005a005c0148c95015208e401e826b01d6160c2c381af064103ae5658acd14421a6c2f784730c1603ac0a040a985ea02a4565423995da081c5784221895a00a400b8dc90aa22b9c00b8de50aa22b9c00080f5081e005c0f88119192a021464f82210472074c46c8a748473109c2438acf02823abc2c14221802e38ac2a88ae7000203d420781f1023232540428c9f0896074c6ff8cfb098606c48168a7683e3005c2a8855703e1086e6e08dc5014636ea0f8c00107da1daa00bc55103e22b9c00b82d50436103c1b482810b3a2b3c5b3839b00562d0210dc00101e907c6042801705aa15440ee821b044201240f88521074a2caa110c41b0052000418380f48437103c0f88bb708be14845b08b5905ea11cc578896b007a09aa0f8c4c715a1077657484fb036208e200bc2d50aa20214041800106d6327c08c802d03e2103c00b833f01c2112c110821b0aa22b2c56684730be228840ee84ad01d7106c34b8fa903b203ac27b873f101d086e041808505aa00041b58119005a15440f88017067e0384110840f0435088612685831af619947d6421b8b3a2b3a00bc2d50aa20dac0f8840f0232021464f80010aca112c0a0821b0626005c01482211f6618e431d8669020237646468e0b050614442794313881e00f40ec831303b634ac0d885ba8437154408c81f1081e1594042800104360a942c38fe506430c8486684ff0e41161e20d81592002233c2ec8720843700a400b822104363eca00bc017155a160e129805c8acb000476682a5002e2ab41298d5883e300046cd400f83e2003a03ac075001d045608a800e841308240074563a1ce003a088c111001d035606a800e843b0874007426784ce003a0b7c16f001d08e611c800e89d713ac00744018802003a062c0c5001d15864cc800e88931124007425f84be003a2afc803001d0aae155800e86630cc4007417582ea003a0eac1d5001d0f161e2800e8abb16ac007414d829a003a1a8c351001d060e0c1800e8ab741d40074557928e003a1f3c3e7001d15462e2800e877b0ef4007454d92b2003a2a1c937001d1506609800e8a7f30dc007453b8c06003a296cce3001d149668c800e8a3f4104007451d9232003a286d101001d141648a800e841b083400744f9a146003a277c90f001d13b6670800e89d3394c00744dda1a6003a268cb81001d1326864800e898b433c00744bf94d2003a25bd06b001d12b6854800e89573d2400744a79eb2003a249c60d001d120e30d800e8887186400744378b5a003a210c5b3001d107e2d8800e883717d400744198ee6003a203c4ed001d0ffe317800e87f318b400743f58c56003a1f7c629001d0f6e313800e87931894007439d8c46003a1c8c621001d0e3e30f800e86ff1874007437b8bee003a1b5c00f0b8a251c1b584651bf50dae00083ed1bb10da62ce8b5e85ab00a416a8dc2869b11946db42d5801e171401480850002117c5db834d193e04646de800f15ce038476682d519620a9464181b12156346c0ed8551147d0d3600780290002251c1f68db8868b072401481c685b3003c27680010efe059449c90231f0e002c3f3815d023e367416c8bd0867f2f3c01e8a1683df1a340f743399b62132471243378c1e003a12dc25b001d02d600780c109da000419b8129016a049c2fb83390c1a171419f806b0ace3f1c1798b8f0bbe127c153433f81820ce419b81a9801e18342768001025202d40938461071e12b424e86390c760a9c3d481a88673003c06084ed0002082c1f08338866f003c19b8fd7041603042768339939e0e0457b4337801e082c06084ed00020ce405b83371b410ce619c800f018213b41058ef6867b003c2768f590bee200c25a82bf21690ce60078001018213b4092805f0c1a3e8c2e243378d2a2592190c00f0bea398218fcdf118b6119c711431d811e240218cc2bf08c10c5e00784511a310c56007860d0d061a142c643138d3629d2180c4e90926005217dc8b9001d0aee33e828d9d82052600080650629003e007899b0d8a266c00084bf1b61003e4cd800f05761b140a4828d1ba50aee4cd86c500e2266c00082bb1b610bb6000812685cf00041f042bf800200ec15f42db8502245a16cc37b12290b2e3318d1e80d307dc034899c858330f46d0846b1b4505f617d86df057900ae01582cb1de100ae77882c102fa18342d8862305b200a47f9890b20ee00ac01b83eb05b50b6677882c10c4616c40be81cb075e1ba416c85b1038e1834015877f0bb238642cc42d98b6205f40e381cb075e1ba416c42db8bb2166216ccf3b1f8e2c8216bc0a71be50b0677882c10b620b2e362899a8583264c0be82c100523fca160c17d1ed21c941c48175038e0dc402286e906fa1dd215fc04102510af64d681e5130d0ae609880c0855f10dc06681e50a8909c61388db5059d06b600081ac855b36642328da0851b003c1d8427d83ca0a2a039c073064109e6379899c848f0bb44d04229877207ea0fac2ff01a10786000812480af) (ReplayFast.packedGroup 6 0x2a416584610d2e00040268483009606fc474405f8002127c27a84908097032c1e4804b098a1ae2025c03d00be02a406583c90596118400084830722012c03880c10b6e02f481b81250eda030c4db80f707ba0e7c57b8135012a1784239860705023aea07bc4b101ed01c634b8001009a0cfc06583c90842070c3e5803d000238846d0832301f64034825404b807a407c05480cb07920b2c23086970002013419f8483038a123c06084210092012c3e5910307e60d548218071079e1ec205ec6970002013424f8f8b0901017e05480cb07920b2c230800100be018c0418125017a03040e28d7312c902a606583c90152032c1e482e3089e131450b42e381960b6620f813081af34b40c78cf881970b8c06b82d9019602341b842e381ae0b64278823102ea153a06bc2d9067e035c00082f304610b6606b8fb904ff106c25541eb8a4238ba0a4c2e1061a03d2073c1eb1b85035e1e480cb86fe1a5c073827f09e2000419f80ad009a07bc7b48ec1089e158c037814909f615dc04c80bd0f96035c61f807101950b466cc8da3014e30f213fc4f10182039c1e4837f0d2e000419f81ef05b201342b1844f0aee3b042bc8f5117fe0a82073c3c909e20cfc0f884530a62039c2a38bd315d20b8c06040e7879213c40008eb5067e114c07a8113089607c4060811905a2115401c824100ba06940d18c951bfe37946e4827f01ce3b8c6c042d1848206940c78d2e836f0b440db42e395ee02542cd820685ab03040b5819685970afc63140fd88762b9c21e863901fa0012157c49308364172118c2310ed504c60988900836f06dc51042ad8422111420f837b002e13ec8138ae9050e1412120c24119f507ae6e48bb71b79005e249841f002e0ab41088445055e05ec0f5876b06f60fd47f181b100c233ec25c8ef8855f0ab4108841f0926005c222817b045a39fc71584c3089508b61168402855b00a4573837b09920e4c249841f07ea00ec220865508fa395c7ff90b50422005c2fd875d027e05ec7158c951abe38a471686710d12080c14286ef0de6136a143c49315f615ec1174279894e12fc27d84f1092a1532122cd8519860ad471c41eb827e07ac0bd84271bc90846143824504f200a420f80611e0a01942258d2b1bfe076c1084287848a09e40148493083e005c1438037055a339c6de8dc90a2604fa156c41f00520a1c01b81c9006a00ac01c824504f2124c00b82ad1f2a160445682cb1dea0bc415781d30a263252168c1f71e350b2e6818cdf06c209244d181e3143d0abe14581e3134d0ab601b80350b750a1e249841f002e022213cc493083e005c20d84fb04e3406c8138088848b124c20f8017048a406c6a842459ffe124c20f80171aa635641228493083e005c6a980291b850916249841f002e354c01d802b048a34340448afb1972018c69581db06be35ea11bc7790fa208da131c4930b9e1a843ae83da84c31b3c71442318462117c2328dd8846308c46f0424580120044044424199e22edc67a4239976e38c2118cbb71bf501a609f82af131e0b94034422f86f607447424227844e005426f8b54844f139426a89c48413198475141d989f613aa0dec4910bbd06be2498fee82eb132425381d9035e107c1ff8371037a06c40ba8f270926107c1b8801709920dec11382091e89089e249841f06e2005c264837b002a107c20184d51e8908260f584d7045907660ec841f07fe129c264837b0f9507660ec8029083e0724264837b094e0b2c11382090ed61cc412042278b0217ea111c1e5133907660ec84a709920dec7dc41d9883e0dc20d7c0451da106261308279027d05ee2ce813e82ef00047e1416580020c42065c41f0056091418484ad019603ec6d68e431a76361c62c84151f2503ee23481af0de609f2065cd650196357a06bcf89179208cc1c280cb8e56359a04cc41f02f63cec1a2403f883e124c00b803f0002032a01fc03f083e02b42498017005600047608643067e05940bb857903b2062420d84bf01ae026408f8263080a07442b14099820e03ec04c856281af000413480d7020e3e9c2b1403f883e02b4249801700023da47608639067e089c111803f023e0e8411741d9815a115c03781d8845f09c419741d989c20ec42fd41898002444a0b2c1f10762072a0aac17b068a04bc79d414f83e2062c0d980ad00023e6c740834102aa053c1a485590cda086c72580f707b21694000844d029230fc117882882bb07c4056834503960004761844f066618e43ec8c3f045e0cdc13b412f83e20d140e581590761032e25383ed06e10326266834f0c921b2c704892918ad02b625681f10efe3b34056815d03961dec19a8fd92046396431c834f01960eac74a83830191032e0f881cb02ba04bc00082a50462099402480c903b22f0c29440ad83e21dfc7668005000208e42da82ad06fe02b40b2834f1c3210e40208fc5142e3b8c359811f01961a3c1e382d1065d02b600085b508363b3434b82a510f602b433384a905aa0d142958539050e0f340c442d580021a5c15281b304ca3f9c1d842ad800207c43bf82390b6a0cdc28f426b80560ec211cc1f10d720d3c10dc17104dd082610d820908be0d32104cdb9176e36fa0f8c337002d07767078e31176e37ca00bc029010a020c0008551002e077464f81191ed2114c1348209067e0cac15281f10443)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c000840701aa0f447b686b9023204445e082fb1056107c05a816b028e38e208cc639080e00041ad84531f3a3b02088c1dd15ce032206cc40700020f24025810f0c9202b4057c3c3016901ce03983c9083204d2039c407015e0044773896101b2046400080d5022201cc1c78135825e053a039c00112c2046405780d9080e004477380d50222004c20683370c7a00fc09a814f023e2f1c1ea83cb07b201cc2b48506826b3da47e782cf07b23e0a088c013081a0cdc31e84470a8208342ef83cb08de141c5e38f690ad21dfa057c9610222045431c84190c7615fc223803d080e3f1c01f8001095a04d420f80491e660c3c0aa82dd050202bc2dd852f037e047a0aacaed150e2c9a09ac0b50b6e058477885750766064a088cfc7029e0f2408c841d1f8e053c1e4803f022206fc1b74111822625847e3814f079204441c7803f000200b408c840d066e18ec20380b50b6e18c477885690bbe2f4c238847b01360b3c60e8fc104da02d420384cf028e0e7c09a80570bde109c330848906ae20ec0c088b1129e0fa20a7c1190efe07c405a83c3028e05043308e2d02870e7c379826c82330cdc01f8407000210f429d8009000e3b9c0168fc70286177c1c781188287101c21e800b0a7618f428381190ad2044208cc40715ce00042da8939023205c41a7412d825a0eaa097c03f0575046620380010b6a2b9c49c826f069d043e01f828c81e300fc0008437066602fe1e4841c816714dc3a940998926106c769409788860e3c004800708f63eda01fc03f06fe110c04b403f807e0e3c1ce80978342046402dcc5d05ae38c201fc4070132101404b8643007e0f2402d845106da3e9c22784d10026001c29680b50232057c0c8405b8132050c01fc11903421dfc2028643080e401c000811903de025c0d08fa7089e01bc150818b05a2016c05980c1005604bc01f40b38232043a02dc1190342000416881cb016a1b2c02d409981320f2405f85db016613740784147880e04d434d839e816702cc04c8143879203c608c81a1083902ce04c83c901e202d405f85db023211442278ec30c8a004c28385270321026607880b5016602fc0d081190002062c168877f013240747e7810f8d96065a04cc1a102321dfc203819b09f615e47c082a0807f053c04c803e81e302cc05f80f1034204643bf84070336043c27d85790542072c0a7900e821f068408c877f080e40740ae40f1834204641e480f10c8a134420e40f1883e10841e481a10232141c0098ec3083902ce078803d080e012c34b80bf09ee027c26780b3021e147c05a8af7073e04d404a84730e7e17bc3038ff8821f101c19f844f007a407c14e829f00961a5c27b85070266040c08c81a1007a027c7b3810f064608aa087c03d080e133c05a8af7073e09b409a809501621cfc2f58147199e295a059c0f10166101c02583f5017e176c08c841f097e15bc05a9053032103c608c8407187e012c1fa80bf0bb603c425f851f0a4e13fc05a8185032103c605f8697080e012c1fa86b9067e30fc76081190342176c27b809f099e03c42ad810f02aa050c20841558002087c13383af091615fc764868b0a7d050e02586970286109c0868b5882870a2c5ab8b670be20a045fc8cce821f068420380011b3205540a1827d16be17c4087415588fe0be45ac8b55050237620a1c58f013e133c24685e91072214c28c86ed091601240878b610c8e2c9a087c1190342043c04f84cf08e62fcc1008dd909822e8a078c58f0342027c20384cf000202d42db8af704da04d42b785e9084e134c23988390eb6214c376851b0916050c1ca818f05f2345205fc0010bbe013434b85df03560fd40d08119021e101c00080bf007a30fc07882d10efe3da41348b89044102fe1ec81cf079a0f4c0e881a10232101c00081bd003e02fc151877f00de0c2c13b81ed02fe0b547cd8154837b02cc000804d080e086a0d5c5df079230320d0c407000221ec8058ecd00823e1c31d841b080a068422185230bbe0f341ec81bd0859068608c840700020714805887b0c7610140d180b5034231346288b93034a308429c849301ed06860d58c01034233ec19b8538838b21ec31d84050c723e1c766900b1d82345c24984bf09f6158c1e683d9037b0a8c61f41a3880e1084056417387fe108428e83e681ef02541408af681971c54114405f80be10dc12a8001024e024c01e80bf187e3b0c18c405f84aa0004093809307da118403580f700be107c761405f8b6e017c06540f7812600f480c40cb888e01ac7d3856c80bf05cc060404b8d2e032c1e483910906012c07b8c630346000419f804d1d8e118402f81b90bbe15bc09bc1371ee9068e02580cb08a203dc02580cb1e12318c1e4846081ef012c06583c901ee10840dc8fb901f503de02580cb079203dc15c833f1d8e0c6207dc45108c103de01b80c101960f2407b80011ee60c0467c81a31b8d03de02580cb072203dc21b8d9c81ef1a5c02680090b6e12442b740a99c4237bc0518e0a80e30f84230404b81960f24054804b060201c4060841f122e02f61c0822c80e306340658483009602a41c883c9011a11847fd8fb918c62ee429180090379012e05480cb09060e441e482cb08c2017c0258be1086e107c5e980cb0096107c060843707920b2c13681c5026a109c676818f1a41012e06583c900be) (ReplayFast.packedGroup 6 0x28c2128421083e063400881c3010606fc0dc80c9015e34ac6e1812b0cee02a405180011b36370c2078d2b0d2e01340088037098a08247b586bb05d63834148900d109a0d8c6bd824d158900f6025841f002200041f080378146383a012c025006e00be00d86cf002200041538c3d08ce2e346cc8d9b005e3f3a01bc025002200041538127202a00dc230402f8022000401740379ffe004400082a7004a00dc20f8255024e027c29782670532048201bc01100020a9c01285b7005f049c1f690150351009601780250022000414d8fc9054d00be0088025098a3d840008da91c763a4c300840f03d200f46e54025806e0044000802f1ec200946d084c51d26180420781e91b8e00f60e180b4806f0044000802f054e3d84367833900ea00046d68037021202d201bcdad038636443ae872d1b5d00be0088001054e00bc3678d9901463f246cd402f8022000401786bb054e025c0128037038606e469686010b8e076c825852f197900de00880b5006e01840b180d6806f00440458035006e3bda017c03d083e0044000802e807b00f400880010b6e070c04181bf1aae01241538e99008a1b3c028cd990146366a022c01100021f140a58cf8805f0ee438a8d910d9e371a012c011000236b43678e208037008c00d8c551c3a2e347034023803600441a7802f09e2301400e8cfd094a0de200ec38f08863fec0228533092a12842ef863d003a04cc20f8506803b0114829401b801210940c5801b079238fa00dc1c10013002462a8f691bd636141028051003a093c03b8e2704a236a47ff801b0f3643442748cfd1936113c80e90ed1f9e41643378d371986091471e83650256024411b401d9ed23614602808101a611441b68d371c7a0d9400e87d10faa3b2c3d780250a92124c2b3843712563e147ff8cfd1936358c78b80230caa18e410b8ec1064e058a012c08106da38f47b48d8508a234dc00e87d70f2630140398e1d019e43b42998cc319fa03cc01240819ed236141bd8c05003238a42358e1d092a035471e8081203a245c2a98d36810330142a484930bbe15e469b8365003a1f543d7892b0e5633f47ec8e3a801330146f58d17092602041558009000e3b047d38639087614dc198407d80fa0354340905901023b0400382aa81ab0dec24a81f2810302043bd40cf9d86033c22740d3883e10842688ec3019f18e41f14073871e110c24a80730bbe159c761844f00261652064c01105cd030e67c80af99ea028c67840ad8e2a0bf204dc48302e502662358c5a812f00440008da080330064224801104fe03f202cc3b91d120eda02bc46b032900fe20d837b2015006600c801100ae0dc200cc0111c2e00441b8803f003232fc08583ff029a012c130403f802208c4000803f07c2124c0008011046219f402c8551067e192201fc011007e114c118403f818600fa02cc0c300220004093805783e202ba01fc01105d90066008800101d5004600c803f080e000402c8011088a043c1998fc904220cfc21b80af0c91004602c80190836101c0008057007603840d1843f012e03644b0833701aa1d9c1fa801100e60f6422d4011880e00ec21f80190952004404540978032016402b81a3016a000407083c9012e0f0c32440978032015c2038059007610fc3ae850501c2199c03a81a3079202d40a3809501ee166c700405780b2101c04b83c9009607c405a80570281025e7078019034602d425f80f680b300fc000811f0132016404b877e8133006401f84070002043c19981070c860e9c04c409780b203c400c405980b2000404b86390cc6043c04d409780b200fc0008019080e0cd421f80090016001c01680ad013201cc68b8096815b3e9c248809b81920f2406c4097880e0a8400c81a3030901ce20d84431e49016601f8001023e0064203812f0d2214bc0d180b500b23b340398335022210fc1528007005a3b3420d83370a6e177c03a8523025a0d3a039c4070d22006420d843912c23d6c19b81cf1f15016609780bf0efd006600080d3003201641e4812f01b1016600c8f69088a034c2038073087600fc00080591b5231fc6cc810f05a235bc6d184870cfa044c7eb8211195a36ac0eb80b5056a041458a405980321114069840700e610ec01f8001025e0364324837f073a043c19986430c62016410880b517a6025c36581a519f9025e0d28cfe80b3062c3658ded014e315a00cc0d3080e01cc21d8019028202b405a8057828e00f408d401981a6101c039843b00020f2406c8019083900be62a8deb0f8e381a00cc113026a0f24221838f080e01cc21d80d3007e00040728057181a32746f98e0f198e0a0c243802f012201640558797019e177c72a8ee7012e006404d8f5f1a7e076c47a8a3900aa0a941d0834b1a09033e01f83c9193a03940898cc7012202ac3cb879f080e046469f81db019e0ba45124135879200046d840d3880e000402580d31b6104660dc856b026d034e203833f021e101c039843b0222012c01f80e51c8232746f9841d1c1e044c11c828f198e024426182b300b2034c3d3888502321adc34386c0823300fc203804b193a110c1c7807300021a5c026803d0d66074c3468d050bbe06fc01b90528223101c7e2803d1efd036671f8e410d9636c2039c63b0c720cdc03980d901aa1dbc1e38111088e059a088c03f066e01cc31c80d90ede)) (q (ReplayFast.packedGroup 6 0x3b0c07a40bd8076020e024802900a6000c4e840698092000c03482ad0a06245a034cda1009213c2029c1b1005d01260018018804f12b4001c003002203c2001c027000601a2013c41f004e0b9c034402780d237ec210818d01ca00046d08049189e118409480531ffe3e1c6ae801b01b2009a024c1b9009101a6210813f083e245c11680bd08ba3f5c75390ed01a611440418d2d189e01a46bf80ef1bc210a444740f18792107c48b822d078a0432034c917045a0f042628068806308b4018841f08a20f2408689168063047409282ad0056044c07d80f1027e37240d983b119f600c43bf8de510b2145c7c483471c5900c67ff8939072603cc0188310824b14840bd89170227044c0ab8493024901a619b84211f9e43b482c8277045a075412d83fb08ba03bc0348cbc816f3e240f3855318b636241258d66812f26fc0b6898e805f00bc22282111fad00be024802f012e13c4156811b122d025e024802f04be02f448b4049805e04b420f83c9026900be0f881c3009206fc210841f0006004400083e1012e00bc051840f025e2b445b38de105ea109c5788ef7016e2d62097c0110006107c00083e1012e00bc207812f14ee2b340b682e905ea0e9459f8b0b15da07e4593412f80220f02096c133025a3f5c097411f86f6047a09ac9171fae02f605e845d045904ce0f8800300223892097c91701fa383a096c41f0422156c22285ca82570c04090c37b07dd03a622580e9085504662908da68227107c24981d9086a049204ec1190842056404e802901ed02760ac8421038e02740898119086a106c255837f0242049614383968243006408ec917203a046a04ec4210032056420d855b122e0474014809d0235047e19b83f4823b04640ac842101ed046e00c823d04590466210815909d6046401481c900c2060c25c81d91fae10ac0e98240823310840ac81d903fe071a089c421003213c420d84210955044628084fd0b6d043e21b82ae82130dec1fa41078b6e0062082c01102e503fe0088001067103f6140822c81e70a9407940fb80f2314207cc2931899026623580990aa630aa076c25701da0a5207bc019039a00ec4e840f38a120af204ac41f06e2025411840ed81da03cc60a40f187520e6c4df4095888a0842041c41f01a60252036c06d031e020a075c0a3031e030a070cbc9046630c45c6829281b310c46d04083810630aa00ec81f0039029e0cc81fa814734b40518d248107020c69540a3814634aa021c43706e2029c0ec80c509f6106c24985df092e1264144804281af0c3417082d0808710dc0ec84ef06e21dfc0088ec10d02069c296870f008612fc3a784bd062203260be82d0818b13bc38084fb086e106c0a981591eae056c249801120ba1dfc00f85df014f2e4c60080a717e1007e23a847701b6113400f40ad89f610dc20d849304e102a66228dc3171a371a036cc2119ea2e3467c405180ee16da020c311123e0c2201fc03f066e102c020857308ae0c943b84041817e0b6401f840b066e02fc0288fbb00ee3ffc2db81bb036a05e426280411a961d8433386bb0e1635d466c85bd0dc60f341f98e6b033e05f407f801b1a920af41428c7e8083131419b8357063626f42e380ef060a3e4201fc041083e00fc05f80511f7601dc7ff80a91cae1b5c09c835700d902a6020841f1eb901b614b80ad01f20282020c05100ee010403b85b7007e01447dd80771ffe06ec0da8357070e10f485a8441062e18e406484c50b8e0c6a020c3871cad00fe05f805100ee00fc020900b1a961274220863d1e56031403680a88193196c7c8406d80ee11047dd8fff07ae0f34216818706fa104c03681bb1f22171c60440c580ee11047ff841f0ade0f5c1e6881f085a0df41ac806d076a23440628c08817f01447dd807704aa02be02084410c7a3cac8058001024e019c21680a9866e3e12028c05101f500360068d7280a306e42988bb30a8e115401a8451015200e40618051000225940578d73125e1f12057c0af005e0ddc00640af84a6229a054cee901f5026e08e8c2a812b416418f4085817e1182041cb8d1a5901de2108077026102067128e0f171a3172017c02f1b8d01161db8297008a371a03bc421086e01dc05a801106ea0252028c00100a2025a03bc011000201c621b83e0809b00440008127024a019450c404b87720e8c0174045876e0a5c017403d802200042f240378022026a017cdbd0146370a001c03d084200bc0df808500063ffc72b90b50089000e20f8037007a000c01781bf0372012c008800107c200440008d990d9e0a6a025c04b1b7a351c65981db1a49012e000810b00963664026848e8097004400080c90abe36646de80af0bb211dc02682b705ee3a740258d54805f004420f800100e2108400882bf216a00ba02fc011057e1102026c40f1b79012e1298329157d000e01e84210022000c15f90b5005e01262108011057e42d472b8fff037e01161ab802480070d7401e8037031a00040728045037e06e46cc800302163bd2001cdbd1a4a32cc20781db213e000a022c41f0022000412a812708c23a9c03582591d561a041c5886d04ca017c19f83ab003500f600881c304aa000420f803d1f0e01c201ec1c3084200ba01bc41f006e032405184250022000414d86cf1b3500de008841f00020f8401b84250022118201bc03d08fa) (ReplayFast.packedGroup 6 0x8e02d80191a7e391c2a98917092616247b28fff12720e4c0118f6918ba35a464e80419b16196414282348073006406b40319de6199c2ef853703f900a66008b9312522fda00ec0030415003600f800d0022245c290801d0efe33ec01c877f001a00bc03081d3097210aa00ec77f00a600e2007c029173d003600f8230801704140834009808201e4004800b001a0074002877f09461294018800f092a00645c98c510802083a020c0090016003400e80050efe128c2528031001e125400c804112fe011402384011e622fda023c019047a245a022cb93189a100416d4041803a00642d440318efe00640b280470999003e3bf8fff003212f41f983f702c200c403c8c21001e1c4c62c400f98a21dfc0028fff18620cb428a8a05001e3172018c161003202846108cfb125233d200ec00d00120214018800b003a12941e4836e806301dc006800b00123ffc0188041003e0114590852f024e04c2018c0771ffe0034005800900963e4425d83b700620ee2025c01f008a0c241648b20808b0a5c1db80a88083038414c403d866e3fa2006c00b001a00e600f8038801b00f4006800b0082002403b853117a60234000803f016a03ac20b8f1d12c20a9a01ec49300160104090403980320232006c00b001a0004046400d8072003401d800b011200f40228063177e0caa022c03b0a62006404482131eb601dc7b8846f17a63ffc0ce403980160232006c009001601040468531003202fc00f8493001a3074031870d1f4612cc2af85d90b1a0c547e088e10f8a0d5c02580b4801b002c0468019003e124c0048041017e14c41bd800d007202240d6804502de17642c6875d07f10116236804480830044046403580ee0062019c0350111002e00580331a8602747ff40338012002c02480030efe00e4010c02900a62742005c0030012002c0108005094a1dfa010c00b0092000c029842e80170024020805300520ab4001847d00b2014403180890016008401d842b01ce08c4120805d0b06133c194820300d20c240b28e6b058e09ec32b844b012202ac3cb879d00aa1f3410c80330caa349406d823b12ad0146004804100a600a400180f700a2039a02cc0090082014c0148049000603dc73f80e880a301741248d811af62edc6bb4041800600143bf84a300a2059402484bd07e60f340208003000a0c2416282c90efe12541bd82fb06fe1dc475b81c71c3211e42cc405180061dfc02484cd054a011e22c86c28083000c002877f094601247c480f9125230c411984cd02ca12f41f9804100923e4413589168083012407e403182ca39a418440098082011c0048f69006200040088049003202fc00f84930ace08bc5e180cb00fe0eda023c06500720222018c04100123da47d78031008e000c1b6845107160a5c0fd83c91281011e0048041006201447d7804700b201bc2a58ec080b3072c09840519f5e0142018c0411f5e00240188051a0b23f3c00f825b008d00c60208faf001204c4001802b012a0ec40188f9a80833da4222804100b2000c1b68451011601cc46883b700a2037c14a80c700f630c411983091791022e2b384510006124c7b4800106560edc1dc822f00ff0134035c35b00d6038a02cc041088a006402c80738422023202cc019001201042498f6906f612ec7c883711f12011c03980590af208bc2ef849920e604c2039c37106f61a047c18475092e036c336872500320ec419d8343081a3a6c0bb80c880b300642498f6502f50146015840900b1011e00c830903ea0b42020cf691fae416480e801f0032011a00fc00300a1004e04680ad002d00260458f6906f6002400880490032034c24e82548013022c00480130cfa036400f804100e60dec25a8f691f2212ec7e3806f1f9e0aa413183110586000c139407381163cbc7b484bb1f9e124c1bd85df0ada060a020c66b1ffe178c1dd401f9f8e001c7e7849301163da400f8fff075a048c5d2879b09d1007e2528fc700de022c7b484bb1f22035418884bd07e60e241d840138012022c7b48013003e12ec039804120b24074023c0b7122d01067b4808b09761294251849506220d9c020835b0c72037200fc0090cd6011c112865701b61a0412d830880270024009801f0cd63ffc2f180770a49007e00f804f800604c200fc08b1ed2095c7c4801f06f6124c1f740139ed20dec24d80130006034a009c08b1ed201fc12b8697009e3e1c7c48057002643b482c80ed013223aa009c08b00ae3e1c24d837b1f06004a02bc23f2039004e22e837b0132245c2498175042a015c273400981163da400486970946126c331804f0026011c1128fff0d5201dc200868105be0b0480e8917013202f2009cf6901161e0a004c01300120a9a00fd059203a026448b4009803e022c7b48bc310f600247ff8047174a1e6c73d807709d243b480e8917027a19242cd81c7018d002600f887b092a022c21280091ed212ec5e482a5059a0a0c072910b05a603762498be501ba1102072cbc909b212bc4d5401f9ed2022c31c866b06b62f2416981f480273da404580130cd61e0a009cfc7000e004c7e784931ed2022c220801f0f0a2f9206cc6630f31034e04580770b6e3ffc25d856c817b35fc1278c4e8117019405e408981160124044402d839e00b4386878a817b354c01d80490115020e03484cf000602f40418007012a))) (q (q (ReplayFast.packedGroup 6 0x271c28788630c16263a007c001000e002c2be8005002a437c458883b115e1e1c45489c50d361cfc113800d12fa02741f5898f138e26fc30582750a160102006c0010b51002e0008005004e0ae2003c0070002002c0018005002a12b4111825d129e17bc457885303ca00344c5809d027e0624007891707d626341fe839909c60f92007ce730b26074c64c8103192d0036000833703ca001400a8003095a088c4a788b5103622c444688af0f0e097437a83df131210340db82ff06e5002e000809f0006001400a84ad044602c411640078f660016000801d006e001c002800f009a002415e800b09de00b401a801700a63a84009801a801700340054017800200fa007c33706f6003c01b83ee801f000400284a3001e005c13c800111d6007400382bd05f200dc0248019081a1d9418681190d7e07944c440198002007401b8049008e23aa00bc001000e0af400e8037000a002460280138d3a088a007c337006e0422004c33706f6150427684190012128c24a80b280130004004800d0aba043a004c00900170cdc3bf8039081a09da004c55d0085001601b84ad0002001c15e801d001e0be401b800502ca0b42002c001003a001c00282bd0026012422e8017001e0be401b8fff001205d41608d5d00360c34142854b192602e47604009800200dc002800f001606bc0048007057a128c3c6801a802f0cdc002801d001e00dc00580190b09004e0008130801f00040098005800200dc00e88eb000a01242068046800b000401b8007000a003401d8441082e23ac170830d12c2020c0258648801b3f5c0064005866e001c01b800504ee10340678038800b0cdc00e803706f60014014877f0946125421285df006213dc03a80508017000401b800b203a013a005c001066e001c01b801d057a0be40058021002e01840438baf007600bc7c78b830abe000400e8007057a0be401b814901ea0ef40078f6b0bf500be000801d000e0af417c80370e4a08c407a8485001e039a010c001066e007401b8007057a0be4005837b004215ec02280048043007401b8955003313dc002877f084a14ec028400b80020cdc1bd845700de15e47608fc70a962c843b8830d07a600bc16085df092a0b42003c337006e008402c80070016115c80e806f0af21dc401e8ee5078e0f441e9802f00323ffc02b86aa805f000400b88a28017000400580370ac20084098817b031200bc01190631c59002e02c905900a9001e000833700b200dc7e78fc700de1584005875d0d42001c010837b026205ec0c4802f004638b41a485988017002c22b806f1f8e14fa02cc337003a1584010803706f6016c212805d0052001424a805880bb00040988001006e0ab4027405b8002008401b800d0efe005c09840598bbe13dc028c001027e088c0bd824280430004010803700a223ac08d8055866e0004475803721da407413b840b0a4207ac38d902d1319014619b80010a0a0e5c7a8810f1f8e010c3b883d304f1008600080210dc200240db40218042416422b84ef001610cc7884021800204c400080370a86008400080370efe00a413c804f823623aa026c337006e0482025c0010b3e2082024c00103ca265201bc001009d007600e8037000200ac0984047866e148413b8206806f0cdc00088eb003a269400486f10e3e04542be8047000601dc4be8037138d011e00089a50012271432288eb0a42113c10340458efe00a47fe401d803a0004158401d866e00044df837b000612b41f783f50afa01141568047003a1114014877f04f212540c4854d1c5a14047b74047800217cc001817b024a02741a289b50276155200ec001131e00742a5804702d237fc1ad902c803b00044e280df003a32fa023c54b1bfe23746974045800227144df88eb05021c6c290809708c6211c44b84cb1349010683789a4807f043c021403787e2051201ac0c5005900be017821c8067000c4c9402d886e0762011c0030045009620d853c804700bc0e5401f80a6398a00ec001131e0004066854480330c241688303000207d412380d0802311cc6624001800200640248011009a01941c690150112096c1974011809202d400c8011007e0074051818f00320124298801100ee00745e980c28003004400e8019007e026c02480b5014e007c23080010252049c04980cb00d60eda00ec01d00320044000807707d9007600c8049003a04440048964803b00dc008802300323d8400086ff006a017c02480b50c7618e40128101003a050c7104023809202d40008011025200dc01982bf003201240118c431f0a02bc829806c8047000400881270092207c011802c806f00640248493006e041a019c0190022000403880110002045c02f402380ce2ee2005c04100920044011803306a200640b985b702160cf400580bb0ada111c07f8a1708a500ce011800b00ca00cc00881e08017012400584930022147400c8049008a008c69f84f90182063c0618bff1f450116011804100220114249851d09f22b9a022c04900150106020811f096d010601180030119008e020802300060044098404198ba38942338023000637cc02080c11ff60d4a020c4671be602040118d3f078a303404084930a3a15c42b38f851ffe391c0cf8c9d1ad23da4020801a8047008c7188e2508d63172011ce310046011462e89291c1d0116606807d00b5) (ReplayFast.packedGroup 3 0x413c00a8a570dda143414540098ac2002200ec04700290026004853a80030004092401b800205ea002c0fb0009006600080a4802f3bac00240158002245a009c1e3000900460fb8004801f0004186400b85de0012003c001066e133c0954005801600040028007011e0302005c001000e271400788eb0c0e001400a800b0afa17bc34d873f08e6089c00183f121be25ac1df88a9084a271c43184f7004a13ac0ac8151003e408400d400f8002001400a8007001615f42f7873f138a11cc11390df12d622a44208013001e26d42aa89bf16421af44c7831d0c1600cc2228010802700042128005002a11cc003813b005a)) (q (ReplayFast.packedGroup 2 0x8c04e83b0800b0034009801113ba000c0028a208013003400980110011001e00680130022001c004c9dd000612b400c4007801a004c0088a4700162774001800709da1584267800f001201a41684007801a004c0088a47001627740018a7f07e2001c53b80170d7e1b644438889108239340ef8e7d1cb6) (ReplayFast.packedGroup 1 0x2600340088a770012001c20689dd000600741568005001a004c003801114ee2774001840d0012007401580010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28658 : (runProg 6 (evenMask 217) (s28658,get4 s28658 0) p28658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h56 h60 h64 h78 h79 h80 h84 h96 h100 h103 h116 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28658 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z802 16),(R Z4980 u96 96),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1556 29),(R (R Z6630 u52 52) u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z7777,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z164,Z3813,Z164,Z164⟩,⟨Z1108,(R (R Z5268 u79 79) u100 100),Z1108,Z1108⟩,⟨Z1937,Z6984,Z1937,Z1937⟩,(R u113 Z2615 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4224 u79 79) u103 103),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u56 Z1220 56),(R Z5510 u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2121 109),(R (R Z7280 u52 52) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2982⟩,⟨⟨Z558,Z4744,Z558,Z558⟩,⟨Z1403,Z5954,Z1403,Z1403⟩,⟨Z2235,(R (R Z7612 u52 52) u116 116),Z2235,Z2235⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R Z930 u84 84),(R (R (R Z5197 u79 79) u84 84) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6758 u52 52) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2473,(R (R Z7805 u52 52) u116 116),Z2473,Z2473⟩⟩,⟨⟨(R u14 Z255 14),Z3863,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1142,(R Z5293 u79 79),Z1142,Z1142⟩,⟨Z1961,Z7054,Z1961,Z1961⟩,Z2754⟩,⟨⟨(R Z401 u80 80),(R (R Z4272 u84 84) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z5593,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,Z7354,Z2162,Z2162⟩,(R u127 Z3042 127)⟩,⟨⟨(R u16 Z576 16),(R Z4785 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1426 60),(R (R Z6078 u52 52) u116 116),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),(R (R Z7661 u52 52) u116 116),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u84 84),(R Z5217 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1762 u100 100),Z6831,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2510 113),(R (R (R Z7839 u52 52) u64 64) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4006 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1175,(R Z5345 u84 84),Z1175,Z1175⟩,⟨Z1995,(R Z7157 u64 64),Z1995,Z1995⟩,(R Z2813 u63 63)⟩,⟨⟨(R u14 Z466 14),(R Z4474 u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1345,(R Z5656 u96 96),Z1345,Z1345⟩,⟨Z2185,(R (R Z7495 u52 52) u116 116),Z2185,Z2185⟩,Z3158⟩,⟨⟨Z607,(R (R Z4849 u96 96) u100 100),Z607,Z607⟩,⟨(R u29 Z1477 29),Z6246,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z7698,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),(R Z5241 u79 79),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,(R Z6882 u64 64),Z1825,Z1825⟩,(R u113 Z2553 113)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4198 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1204,(R Z5420 u96 96),Z1204,Z1204⟩,⟨(R u56 Z2042 56),(R (R Z7232 u52 52) u116 116),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z508 u78 78),(R Z4532 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1369,(R (R Z5726 u96 96) u103 103),Z1369,Z1369⟩,⟨Z2212,Z7547,Z2212,Z2212⟩,(R u127 Z3244 127)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4928 u79 79),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1502 29),Z6450,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R (R Z7742 u52 52) u116 116),Z2329,Z2329⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5002 u96 96) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z6662 u52 52) u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),(R (R Z7783 u52 52) u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3827,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1117,(R (R Z5272 u79 79) u100 100),Z1117,Z1117⟩,⟨Z1945,(R (R Z6995 u52 52) u116 116),Z1945,Z1945⟩,(R u49 Z2682 49)⟩,⟨⟨(R u16 Z373 16),(R Z4231 u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z5533 u96 96),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2136,Z7309,Z2136,Z2136⟩,Z2992⟩,⟨⟨(R Z563 u79 79),(R Z4770 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1409,Z5974,Z1409,Z1409⟩,⟨Z2239,(R (R Z7621 u52 52) u116 116),Z2239,Z2239⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R (R Z5201 u79 79) u84 84),Z934,Z934⟩,⟨Z1727,Z6772,Z1727,Z1727⟩,⟨(R Z2483 u80 80),(R (R Z7818 u52 52) u116 116),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u14 Z267 14),Z3873,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1146,(R Z5305 u79 79),Z1146,Z1146⟩,⟨Z1967,(R (R Z7101 u52 52) u116 116),Z1967,Z1967⟩,Z2770⟩,⟨⟨(R Z405 u80 80),Z4334,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1321,(R Z5601 u96 96),Z1321,Z1321⟩,⟨Z2170,Z7363,Z2170,Z2170⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z582 16),(R Z4797 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1431 60),Z6122,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),(R (R Z7673 u52 52) u116 116),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3686,Z87,Z87⟩,⟨Z991,(R (R Z5225 u79 79) u100 100),Z991,Z991⟩,⟨Z1788,(R Z6838 u64 64),Z1788,Z1788⟩,(R u113 Z2514 113)⟩,⟨⟨Z309,(R Z4054 u79 79),Z309,Z309⟩,⟨Z1181,(R (R (R Z5363 u84 84) u96 96) u100 100),Z1181,Z1181⟩,⟨Z2000,(R Z7169 u64 64),Z2000,Z2000⟩,(R u56 Z2843 56)⟩,⟨⟨(R u14 Z476 14),(R (R Z4513 u96 96) u100 100),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1349,(R (R Z5708 u96 96) u100 100),Z1349,Z1349⟩,⟨Z2189,(R (R Z7506 u52 52) u116 116),Z2189,Z2189⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z614 u80 80),(R Z4853 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),Z6266,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7712 u52 52) u116 116),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),(R (R Z5248 u79 79) u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R Z6926 u52 52) u116 116),Z1833,Z1833⟩,(R u113 Z2557 113)⟩,⟨⟨(R u16 Z355 16),(R (R Z4210 u79 79) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u56 Z1208 56),(R (R Z5454 u96 96) u100 100),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2049 56),Z7245,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u113 Z2939 113)⟩,⟨⟨Z512,(R Z4536 u96 96),Z512,Z512⟩,⟨Z1383,(R Z5733 u96 96),Z1383,Z1383⟩,⟨Z2218,(R (R (R Z7556 u52 52) u64 64) u116 116),Z2218,Z2218⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u16 Z783 16),(R Z4932 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6498,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2334 45),Z7752,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,(R Z5006 u96 96),Z894,Z894⟩,⟨(R Z1628 u64 64),Z6720,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7790 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R Z5279 u79 79),Z1128,Z1128⟩,⟨Z1949,Z7009,Z1949,Z1949⟩,(R u113 Z2719 113)⟩,⟨⟨Z385,(R Z4235 u79 79),Z385,Z385⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z5537 u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2150,Z7317,Z2150,Z2150⟩,(R Z2996 u124 124)⟩,⟨⟨Z567,(R (R Z4774 u79 79) u100 100),Z567,Z567⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨Z2244,(R (R Z7637 u52 52) u116 116),Z2244,Z2244⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5208 u79 79),Z943,Z943⟩,⟨Z1737,(R (R Z6800 u52 52) u116 116),Z1737,Z1737⟩,⟨(R Z2487 u80 80),(R (R (R Z7822 u52 52) u64 64) u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨Z1155,(R Z5322 u84 84),Z1155,Z1155⟩,⟨Z1972,(R (R Z7122 u52 52) u116 116),Z1972,Z1972⟩,Z2780⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R Z5608 u100 100),Z1329,Z1329⟩,⟨Z2176,Z7379,Z2176,Z2176⟩,(R u60 Z3068 60)⟩,⟨⟨Z593,(R Z4815 u96 96),Z593,Z593⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6138,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2275,(R (R (R Z7677 u52 52) u64 64) u116 116),Z2275,Z2275⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5230 u79 79),Z997,Z997⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6863 u52 52) u116 116),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u113 Z2519 113)⟩,⟨⟨Z322,(R Z4079 u96 96),Z322,Z322⟩,⟨Z1196,(R (R Z5367 u84 84) u96 96),Z1196,Z1196⟩,⟨Z2031,Z7181,Z2031,Z2031⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨Z489,(R Z4518 u96 96),Z489,Z489⟩,⟨Z1354,(R (R Z5712 u96 96) u100 100),Z1354,Z1354⟩,⟨Z2198,Z7522,Z2198,Z2198⟩,Z3198⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4887,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z6366,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z7721 u52 52) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R Z5256 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z6952,Z1871,Z1871⟩,(R u49 Z2587 49)⟩,⟨⟨Z359,(R (R Z4215 u79 79) u100 100),Z359,Z359⟩,⟨Z1212,(R Z5458 u96 96),Z1212,Z1212⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z7251 u52 52) u116 116),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R u60 Z2950 60)⟩,⟨⟨Z534,(R Z4556 u100 100),Z534,Z534⟩,⟨Z1389,(R Z5745 u96 96),Z1389,Z1389⟩,⟨Z2223,(R Z7577 u64 64),Z2223,Z2223⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4941 u84 84) u96 96),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6546 u52 52) u116 116),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7757 u52 52) u116 116),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5036,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6748,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z7798,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,(R (R Z5286 u79 79) u103 103),Z1137,Z1137⟩,⟨Z1954,Z7019,Z1954,Z1954⟩,(R u56 Z2738 56)⟩,⟨⟨Z392,(R Z4254 u84 84),Z392,Z392⟩,⟨(R u93 Z1281 93),Z5557,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z7345,Z2157,Z2157⟩,(R u60 Z3002 60)⟩,⟨⟨(R u16 Z571 16),(R Z4778 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1420 60),Z6046,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R (R Z7646 u52 52) u116 116),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R Z5213 u79 79),Z979,Z979⟩,⟨Z1758,Z6819,Z1758,Z1758⟩,⟨(R u113 Z2506 113),(R (R Z7833 u52 52) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3982 u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1170,(R (R Z5332 u84 84) u103 103),Z1170,Z1170⟩,⟨Z1976,(R (R Z7139 u52 52) u116 116),Z1976,Z1976⟩,(R Z2784 u120 120)⟩,⟨⟨Z455,(R Z4426 u96 96),Z455,Z455⟩,⟨Z1336,Z5645,Z1336,Z1336⟩,⟨Z2180,(R (R Z7384 u52 52) u116 116),Z2180,Z2180⟩,(R u60 (R Z3076 u52 52) 60)⟩,⟨⟨Z600,(R Z4830 u103 103),Z600,Z600⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6170,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7689,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,(R (R Z5237 u79 79) u100 100),Z1006,Z1006⟩,⟨Z1819,(R (R Z6871 u52 52) u116 116),Z1819,Z1819⟩,(R u49 Z2529 49)⟩,⟨⟨Z332,(R (R Z4192 u79 79) u84 84),Z332,Z332⟩,⟨Z1200,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1200,Z1200⟩,⟨Z2035,Z7206,Z2035,Z2035⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,⟨⟨Z501,(R (R Z4523 u96 96) u103 103),Z501,Z501⟩,⟨Z1358,(R Z5719 u96 96),Z1358,Z1358⟩,⟨Z2205,(R (R Z7533 u52 52) u116 116),Z2205,Z2205⟩,(R Z3208 u125 125)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4924 u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1496 93),Z6414,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z7735 u52 52) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R u93 Z1083 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6973,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u16 Z364 16),(R Z4219 u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1216 56),Z5474,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2084 45),(R (R Z7266 u52 52) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2962 60)⟩,⟨⟨Z546,Z4738,Z546,Z546⟩,⟨Z1395,(R Z5781 u100 100),Z1395,Z1395⟩,⟨Z2230,(R Z7596 u64 64),Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4964,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6579 u52 52) u116 116),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2358 109),(R Z7768 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4983 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z6631 u52 52) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z7779,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z1111,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1111,Z1111⟩,⟨Z1940,(R (R Z6986 u52 52) u116 116),Z1940,Z1940⟩,(R u113 Z2616 113)⟩,⟨⟨(R u16 Z370 16),(R Z4226 u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1221 56),Z5523,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2122 109),(R (R Z7281 u52 52) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2989⟩,⟨⟨(R Z559 u79 79),Z4749,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1406,Z5958,Z1406,Z1406⟩,⟨Z2236,(R Z7617 u64 64),Z2236,Z2236⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R (R (R Z5198 u79 79) u84 84) u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6763 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R (R Z7806 u52 52) u116 116),Z2475,Z2475⟩⟩,⟨⟨(R u14 Z256 14),Z3864,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1143,(R Z5296 u79 79),Z1143,Z1143⟩,⟨Z1962,(R (R Z7089 u52 52) u116 116),Z1962,Z1962⟩,Z2759⟩,⟨⟨Z402,Z4314,Z402,Z402⟩,⟨(R u93 Z1299 93),(R (R Z5598 u96 96) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,Z7355,Z2164,Z2164⟩,(R u127 Z3043 127)⟩,⟨⟨(R u16 Z577 16),(R Z4787 u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1427,Z6082,Z1427,Z1427⟩,⟨(R u60 Z2256 60),(R (R Z7667 u52 52) u116 116),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z986 u84 84),(R Z5220 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,Z6832,Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R (R Z7840 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,(R Z4007 u96 96),Z300,Z300⟩,⟨Z1178,(R Z5350 u84 84),Z1178,Z1178⟩,⟨Z1996,(R (R Z7158 u52 52) u116 116),Z1996,Z1996⟩,(R u127 Z2828 127)⟩,⟨⟨(R u14 Z471 14),Z4486,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1346,(R Z5658 u96 96),Z1346,Z1346⟩,⟨Z2186,Z7501,Z2186,Z2186⟩,(R Z3179 u64 64)⟩,⟨⟨Z611,(R Z4850 u96 96),Z611,Z611⟩,⟨(R u29 Z1479 29),Z6250,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2303 45),(R (R Z7699 u52 52) u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u52 52),(R Z5242 u79 79),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1827,Z6887,Z1827,Z1827⟩,(R u113 Z2554 113)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4202 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1205 56),Z5426,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2044 56),Z7240,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u113 Z2927 113)⟩,⟨⟨Z509,(R Z4533 u96 96),Z509,Z509⟩,⟨Z1370,(R (R Z5727 u96 96) u103 103),Z1370,Z1370⟩,⟨Z2213,(R (R Z7552 u52 52) u116 116),Z2213,Z2213⟩,(R u127 Z3245 127)⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z4929 u79 79) u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6458,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),Z7745,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5003 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6666 u52 52) u116 116),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2397 45),(R (R Z7784 u52 52) u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3828,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1119,(R (R Z5275 u79 79) u100 100),Z1119,Z1119⟩,⟨Z1946,Z7002,Z1946,Z1946⟩,(R u113 Z2708 113)⟩,⟨⟨Z380,(R Z4232 u79 79),Z380,Z380⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5534 u96 96) u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2138,Z7311,Z2138,Z2138⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z564 u79 79),(R Z4771 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1410,Z5978,Z1410,Z1410⟩,⟨Z2240,(R (R (R Z7622 u52 52) u64 64) u116 116),Z2240,Z2240⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z5202 u79 79) u84 84),Z936,Z936⟩,⟨Z1734,(R (R Z6773 u52 52) u116 116),Z1734,Z1734⟩,⟨(R Z2484 u80 80),(R (R Z7819 u52 52) u116 116),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1147,(R Z5313 u84 84),Z1147,Z1147⟩,⟨Z1968,(R Z7106 u64 64),Z1968,Z1968⟩,Z2777⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R Z5602 u96 96),Z1323,Z1323⟩,⟨Z2171,(R (R Z7364 u52 52) u116 116),Z2171,Z2171⟩,(R u60 Z3055 60)⟩,⟨⟨(R u16 Z583 16),Z4799,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1432 60),Z6126,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),(R (R Z7674 u52 52) u116 116),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨Z992,(R Z5226 u79 79),Z992,Z992⟩,⟨Z1789,(R (R Z6842 u52 52) u116 116),Z1789,Z1789⟩,(R u113 Z2515 113)⟩,⟨⟨Z310,(R Z4055 u79 79),Z310,Z310⟩,⟨Z1184,(R (R Z5364 u84 84) u96 96),Z1184,Z1184⟩,⟨Z2001,Z7174,Z2001,Z2001⟩,(R u56 Z2844 56)⟩,⟨⟨(R u14 Z478 14),(R (R Z4514 u96 96) u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1350,(R (R (R Z5709 u96 96) u100 100) u103 103),Z1350,Z1350⟩,⟨Z2191,Z7510,Z2191,Z2191⟩,Z3183⟩,⟨⟨(R Z616 u80 80),(R Z4854 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z6270 u52 52) u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z7718 u52 52) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),(R Z5249 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1836,Z6948,Z1836,Z1836⟩,(R u113 Z2558 113)⟩,⟨⟨Z356,(R (R Z4211 u79 79) u96 96),Z356,Z356⟩,⟨Z1209,(R Z5455 u96 96),Z1209,Z1209⟩,⟨Z2052,(R Z7247 u64 64),Z2052,Z2052⟩,(R Z2942 u125 125)⟩,⟨⟨Z519,(R Z4546 u96 96),Z519,Z519⟩,⟨Z1384,(R Z5736 u96 96),Z1384,Z1384⟩,⟨Z2219,Z7568,Z2219,Z2219⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u16 Z785 16),(R Z4935 u79 79),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1507 29),(R (R Z6510 u52 52) u116 116),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R (R Z7754 u52 52) u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R Z5007 u96 96),Z904,Z904⟩,⟨Z1659,Z6723,Z1659,Z1659⟩,⟨Z2435,(R Z7795 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R Z5280 u79 79),Z1133,Z1133⟩,⟨Z1950,(R (R Z7010 u52 52) u116 116),Z1950,Z1950⟩,(R u113 Z2726 113)⟩,⟨⟨Z386,(R Z4236 u79 79),Z386,Z386⟩,⟨Z1254,(R Z5540 u96 96),Z1254,Z1254⟩,⟨Z2151,(R (R Z7326 u52 52) u116 116),Z2151,Z2151⟩,Z2997⟩,⟨⟨Z568,(R Z4775 u79 79),Z568,Z568⟩,⟨Z1414,(R (R Z6006 u52 52) u116 116),Z1414,Z1414⟩,⟨(R u60 Z2245 60),Z7638,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z959,(R Z5209 u79 79),Z959,Z959⟩,⟨Z1755,Z6808,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z7824,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1158,(R Z5325 u84 84),Z1158,Z1158⟩,⟨Z1973,(R (R Z7131 u52 52) u116 116),Z1973,Z1973⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z441 65),(R Z4378 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5609 u100 100) u103 103),Z1330,Z1330⟩,⟨Z2177,Z7381,Z2177,Z2177⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z594,Z4819,Z594,Z594⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6146 u52 52) u116 116),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2281,(R Z7681 u64 64),Z2281,Z2281⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,(R Z5233 u79 79),Z1000,Z1000⟩,⟨(R (R Z1814 u100 100) u103 103),Z6865,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u113 Z2521 113)⟩,⟨⟨Z323,Z4104,Z323,Z323⟩,⟨Z1197,(R (R Z5368 u84 84) u96 96),Z1197,Z1197⟩,⟨Z2032,(R (R Z7182 u52 52) u116 116),Z2032,Z2032⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,⟨⟨Z495,(R Z4519 u96 96),Z495,Z495⟩,⟨Z1355,(R (R Z5715 u96 96) u100 100),Z1355,Z1355⟩,⟨Z2199,Z7524,Z2199,Z2199⟩,(R Z3205 u125 125)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4921 u79 79) u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1491 93),(R (R Z6378 u52 52) u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7722 u52 52) u64 64) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3501⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R u93 Z1076 93),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R (R Z6953 u52 52) u116 116),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u49 Z2588 49)⟩,⟨⟨Z360,(R (R Z4216 u79 79) u100 100),Z360,Z360⟩,⟨Z1213,(R Z5459 u96 96),Z1213,Z1213⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7258,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u60 Z2958 60)⟩,⟨⟨Z536,(R Z4589 u103 103),Z536,Z536⟩,⟨Z1390,(R (R Z5762 u100 100) u103 103),Z1390,Z1390⟩,⟨Z2224,Z7578,Z2224,Z2224⟩,(R u127 Z3293 127)⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4947 u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1531 93),(R (R Z6547 u52 52) u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7758 u52 52) u64 64) u116 116),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z5193 u79 79) u84 84),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6753,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,Z7800,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R (R Z5287 u79 79) u103 103),Z1138,Z1138⟩,⟨Z1956,(R (R Z7022 u52 52) u116 116),Z1956,Z1956⟩,(R u56 Z2748 56)⟩,⟨⟨Z395,(R Z4256 u84 84),Z395,Z395⟩,⟨(R u93 Z1286 93),(R Z5560 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R (R Z7347 u52 52) u116 116),Z2158,Z2158⟩,(R u60 Z3009 60)⟩,⟨⟨(R u16 Z572 16),(R Z4779 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1422 60),Z6054,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2250 60),(R (R Z7654 u52 52) u116 116),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R (R Z5214 u79 79) u103 103),Z980,Z980⟩,⟨(R Z1759 u100 100),Z6821,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2507 113),(R (R Z7834 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3983 u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1171,(R Z5335 u84 84),Z1171,Z1171⟩,⟨Z1983,Z7140,Z1983,Z1983⟩,(R Z2786 u120 120)⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1337,(R (R Z5653 u96 96) u100 100),Z1337,Z1337⟩,⟨Z2182,(R (R Z7385 u52 52) u116 116),Z2182,Z2182⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z601,Z4831,Z601,Z601⟩,⟨(R u29 Z1470 29),(R (R Z6210 u52 52) u116 116),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7690,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1010,(R Z5238 u79 79),Z1010,Z1010⟩,⟨Z1820,(R (R Z6872 u52 52) u116 116),Z1820,Z1820⟩,(R u49 Z2530 49)⟩,⟨⟨(R Z347 u79 79),(R Z4194 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1201,(R Z5388 u84 84),Z1201,Z1201⟩,⟨(R u56 Z2036 56),Z7208,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,⟨⟨Z505,(R (R Z4524 u96 96) u103 103),Z505,Z505⟩,⟨Z1359,(R Z5720 u96 96),Z1359,Z1359⟩,⟨Z2209,Z7534,Z2209,Z2209⟩,(R Z3209 u125 125)⟩,⟨⟨(R u16 Z729 16),(R Z4925 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6426 u52 52) u116 116),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),Z7738,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3508⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨Z1095,(R (R Z5262 u79 79) u96 96),Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6974,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z365,(R Z4220 u79 79),Z365,Z365⟩,⟨(R u56 Z1217 56),Z5475,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2110 109),(R (R Z7272 u52 52) u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965⟩,⟨⟨Z547,Z4739,Z547,Z547⟩,⟨Z1396,(R Z5791 u103 103),Z1396,Z1396⟩,⟨Z2231,(R (R Z7599 u52 52) u116 116),Z2231,Z2231⟩,Z3320⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4968 u96 96),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R (R Z7770 u52 52) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4984,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z6654 u52 52) u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z7781 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z178,Z3824,Z178,Z178⟩,⟨Z1114,(R (R Z5270 u79 79) u100 100),Z1114,Z1114⟩,⟨Z1941,Z6987,Z1941,Z1941⟩,(R u113 Z2617 113)⟩,⟨⟨(R u16 Z371 16),(R Z4227 u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1222,Z5527,Z1222,Z1222⟩,⟨(R u109 Z2128 109),(R (R (R Z7282 u52 52) u64 64) u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2990⟩,⟨⟨(R Z560 u79 79),(R (R Z4768 u79 79) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨Z2237,(R (R Z7618 u52 52) u116 116),Z2237,Z2237⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R (R Z5199 u79 79) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z6768,Z1712,Z1712⟩,⟨Z2478,(R (R (R Z7807 u52 52) u64 64) u116 116),Z2478,Z2478⟩⟩,⟨⟨(R u14 Z262 14),Z3866,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1144,(R Z5298 u79 79),Z1144,Z1144⟩,⟨Z1963,Z7093,Z1963,Z1963⟩,Z2768⟩,⟨⟨(R Z403 u80 80),Z4316,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1304,(R Z5599 u96 96),Z1304,Z1304⟩,⟨Z2165,(R (R Z7356 u52 52) u116 116),Z2165,Z2165⟩,(R u127 Z3044 127)⟩,⟨⟨(R u16 Z578 16),(R (R Z4788 u84 84) u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1428 60),Z6114,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2257,Z7668,Z2257,Z2257⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,(R Z5222 u79 79),Z988,Z988⟩,⟨Z1765,(R (R Z6833 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R (R Z7841 u52 52) u64 64) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z304,(R Z4008 u96 96),Z304,Z304⟩,⟨Z1179,(R (R Z5352 u84 84) u96 96),Z1179,Z1179⟩,⟨Z1998,(R (R Z7159 u52 52) u116 116),Z1998,Z1998⟩,(R u127 Z2831 127)⟩,⟨⟨(R u14 Z472 14),Z4490,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1347,(R Z5661 u96 96),Z1347,Z1347⟩,⟨Z2187,Z7503,Z2187,Z2187⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z612 u80 80),(R (R Z4851 u96 96) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6258,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z7705,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R Z5245 u79 79),Z1042,Z1042⟩,⟨Z1829,(R (R Z6895 u52 52) u116 116),Z1829,Z1829⟩,(R u113 Z2555 113)⟩,⟨⟨Z353,(R Z4206 u79 79),Z353,Z353⟩,⟨Z1206,Z5434,Z1206,Z1206⟩,⟨(R u56 Z2046 56),Z7241,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z510 u78 78),(R Z4534 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1380,(R (R Z5730 u96 96) u103 103),Z1380,Z1380⟩,⟨Z2214,(R (R Z7554 u52 52) u116 116),Z2214,Z2214⟩,(R u127 Z3246 127)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4930 u79 79),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1504 29),Z6462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z7748 u52 52) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5004 u96 96) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z6670 u52 52) u64 64) u116 116),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2409 109),(R (R Z7785 u52 52) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3829,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1122,(R (R Z5277 u79 79) u103 103),Z1122,Z1122⟩,⟨Z1947,(R (R Z7003 u52 52) u116 116),Z1947,Z1947⟩,(R u113 Z2713 113)⟩,⟨⟨Z382,(R Z4233 u79 79),Z382,Z382⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5535 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2144,Z7313,Z2144,Z2144⟩,(R Z2994 u124 124)⟩,⟨⟨Z565,(R Z4772 u79 79),Z565,Z565⟩,⟨Z1411,Z5982,Z1411,Z1411⟩,⟨Z2241,(R Z7629 u64 64),Z2241,Z2241⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5203 u79 79) u84 84),Z941,Z941⟩,⟨Z1735,Z6775,Z1735,Z1735⟩,⟨(R Z2485 u80 80),(R (R Z7820 u52 52) u116 116),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1148,(R (R Z5316 u84 84) u96 96),Z1148,Z1148⟩,⟨Z1969,(R (R Z7112 u52 52) u116 116),Z1969,Z1969⟩,Z2778⟩,⟨⟨(R u1 Z421 1),(R Z4338 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1327,(R Z5603 u96 96),Z1327,Z1327⟩,⟨Z2174,(R (R Z7371 u52 52) u116 116),Z2174,Z2174⟩,(R u60 Z3056 60)⟩,⟨⟨(R u16 Z584 16),(R Z4802 u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1433 60),Z6130,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2269,(R (R Z7675 u52 52) u116 116),Z2269,Z2269⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z994,(R Z5228 u79 79),Z994,Z994⟩,⟨Z1811,(R (R Z6850 u52 52) u116 116),Z1811,Z1811⟩,(R u113 Z2516 113)⟩,⟨⟨Z320,Z4063,Z320,Z320⟩,⟨Z1193,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1193,Z1193⟩,⟨Z2002,Z7177,Z2002,Z2002⟩,(R u56 Z2850 56)⟩,⟨⟨Z483,(R (R Z4515 u96 96) u100 100),Z483,Z483⟩,⟨Z1352,(R (R Z5710 u96 96) u100 100),Z1352,Z1352⟩,⟨Z2192,(R (R Z7516 u52 52) u116 116),Z2192,Z2192⟩,Z3195⟩,⟨⟨(R Z617 u80 80),(R Z4857 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),Z6350,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z7719 u52 52) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),(R Z5251 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1839 u52 52),Z6949,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2574 u116 116)⟩,⟨⟨Z357,(R (R Z4212 u79 79) u96 96),Z357,Z357⟩,⟨(R u56 Z1210 56),(R (R Z5456 u96 96) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2071,Z7249,Z2071,Z2071⟩,Z2946⟩,⟨⟨Z531,(R Z4547 u96 96),Z531,Z531⟩,⟨Z1385,(R Z5738 u96 96),Z1385,Z1385⟩,⟨Z2220,Z7570,Z2220,Z2220⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u16 Z786 16),(R Z4939 u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6511 u52 52) u116 116),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7755 u52 52) u116 116),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R Z5010 u96 96),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6725 u52 52) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2453 16),(R Z7796 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R Z5283 u79 79),Z1134,Z1134⟩,⟨Z1951,(R (R Z7016 u52 52) u116 116),Z1951,Z1951⟩,(R Z2731 u125 125)⟩,⟨⟨Z389,(R Z4246 u79 79),Z389,Z389⟩,⟨(R u29 Z1255 29),Z5552,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z7333,Z2152,Z2152⟩,(R Z2998 u124 124)⟩,⟨⟨Z569,(R (R Z4776 u79 79) u103 103),Z569,Z569⟩,⟨(R u60 Z1417 60),Z6014,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,Z7640,Z2246,Z2246⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R (R Z5211 u79 79) u96 96),Z960,Z960⟩,⟨Z1756,Z6810,Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R Z7826 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1167,(R (R Z5329 u84 84) u96 96),Z1167,Z1167⟩,⟨Z1974,(R Z7136 u64 64),Z1974,Z1974⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z446 65),(R Z4379 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z5623,Z1333,Z1333⟩,⟨Z2178,(R Z7382 u64 64),Z2178,Z2178⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨Z595,(R Z4827 u96 96),Z595,Z595⟩,⟨(R (R Z1463 u84 84) u124 124),Z6150,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7684 u64 64),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1001,(R Z5235 u79 79),Z1001,Z1001⟩,⟨(R Z1815 u100 100),(R (R Z6869 u52 52) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2522⟩,⟨⟨Z325,Z4115,Z325,Z325⟩,⟨Z1198,(R (R Z5371 u84 84) u96 96),Z1198,Z1198⟩,⟨(R u56 Z2033 56),(R Z7187 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u56 (R Z2863 u52 52) 56)⟩,⟨⟨Z499,(R Z4520 u96 96),Z499,Z499⟩,⟨Z1356,(R (R Z5717 u96 96) u103 103),Z1356,Z1356⟩,⟨Z2203,(R (R Z7525 u52 52) u116 116),Z2203,Z2203⟩,(R Z3206 u125 125)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4922 u79 79),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1493 93),Z6382,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z7726 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨(R u93 Z1077 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R Z6965 u52 52) u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u16 Z361 16),(R Z4217 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1214 56),(R Z5462 u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z7259 u52 52) u116 116),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u60 Z2959 60)⟩,⟨⟨Z541,(R Z4734 u79 79),Z541,Z541⟩,⟨Z1391,(R Z5769 u100 100),Z1391,Z1391⟩,⟨Z2225,(R (R Z7582 u52 52) u116 116),Z2225,Z2225⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4955 u96 96),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1533 93),Z6550,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),(R Z7762 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R (R Z5194 u79 79) u84 84),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6756,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2469,(R (R Z7803 u52 52) u116 116),Z2469,Z2469⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1140,(R (R Z5290 u79 79) u103 103),Z1140,Z1140⟩,⟨Z1957,(R (R (R Z7026 u52 52) u64 64) u116 116),Z1957,Z1957⟩,(R u56 Z2749 56)⟩,⟨⟨Z398,(R Z4258 u84 84),Z398,Z398⟩,⟨(R u93 Z1287 93),Z5579,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z7349,Z2159,Z2159⟩,(R u127 Z3037 127)⟩,⟨⟨Z573,(R Z4782 u79 79),Z573,Z573⟩,⟨(R u60 Z1423 60),Z6062,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2251,Z7655,Z2251,Z2251⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),(R Z5215 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z6823 u52 52) u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2508 113),(R (R Z7835 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3984 u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1172,(R Z5338 u84 84),Z1172,Z1172⟩,⟨Z1984,(R (R Z7146 u52 52) u116 116),Z1984,Z1984⟩,Z2787⟩,⟨⟨(R u14 Z460 14),(R Z4470 u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1341,(R Z5654 u96 96),Z1341,Z1341⟩,⟨Z2183,(R (R Z7386 u52 52) u116 116),Z2183,Z2183⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z605,Z4836,Z605,Z605⟩,⟨(R u29 Z1473 29),Z6238,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R (R Z7691 u52 52) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1011 u52 52),(R (R Z5239 u79 79) u103 103),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1822,(R (R (R Z6873 u52 52) u64 64) u116 116),Z1822,Z1822⟩,(R u49 Z2531 49)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4195 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1202,(R (R Z5395 u84 84) u103 103),Z1202,Z1202⟩,⟨(R u56 Z2038 56),(R (R Z7209 u52 52) u116 116),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z506 u78 78),(R Z4527 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,(R Z5723 u96 96),Z1360,Z1360⟩,⟨Z2210,(R (R Z7540 u52 52) u116 116),Z2210,Z2210⟩,(R u127 Z3242 127)⟩,⟨⟨(R u16 Z733 16),(R (R Z4926 u79 79) u96 96),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1500,Z6430,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R Z7740 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3510⟩⟩,⟨⟨⟨Z162,Z3773,Z162,Z162⟩,⟨Z1105,(R (R Z5263 u79 79) u96 96),Z1105,Z1105⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,(R u113 Z2613 113)⟩,⟨⟨Z366,(R (R Z4222 u79 79) u103 103),Z366,Z366⟩,⟨Z1218,Z5492,Z1218,Z1218⟩,⟨(R u109 Z2115 109),(R (R Z7278 u52 52) u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2978⟩,⟨⟨Z548,(R Z4740 u96 96),Z548,Z548⟩,⟨Z1400,(R Z5823 u103 103),Z1400,Z1400⟩,⟨Z2232,Z7600,Z2232,Z2232⟩,Z3321⟩,⟨⟨(R u16 Z794 16),(R Z4971 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1554 29),Z6586,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z7773,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4991 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z6658 u52 52) u116 116),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),(R (R Z7782 u52 52) u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z189 u100 100),Z3826,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1116,(R (R Z5271 u79 79) u100 100),Z1116,Z1116⟩,⟨Z1943,Z6994,Z1943,Z1943⟩,Z2681⟩,⟨⟨Z372,(R Z4230 u79 79),Z372,Z372⟩,⟨Z1230,(R (R Z5532 u96 96) u100 100),Z1230,Z1230⟩,⟨Z2133,Z7284,Z2133,Z2133⟩,Z2991⟩,⟨⟨(R Z561 u79 79),(R Z4769 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1408,Z5966,Z1408,Z1408⟩,⟨Z2238,(R (R Z7620 u52 52) u116 116),Z2238,Z2238⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5200 u79 79) u84 84) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,Z6771,Z1723,Z1723⟩,⟨Z2482,Z7809,Z2482,Z2482⟩⟩,⟨⟨(R u14 Z265 14),Z3868,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1145,(R Z5301 u79 79),Z1145,Z1145⟩,⟨Z1966,(R Z7094 u64 64),Z1966,Z1966⟩,Z2769⟩,⟨⟨(R Z404 u80 80),(R Z4326 u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,(R (R Z5600 u96 96) u103 103),Z1307,Z1307⟩,⟨Z2166,(R Z7361 u64 64),Z2166,Z2166⟩,Z3045⟩,⟨⟨Z579,(R Z4792 u84 84),Z579,Z579⟩,⟨(R u60 Z1429 60),Z6118,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z7669,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,(R (R Z5224 u79 79) u96 96),Z990,Z990⟩,⟨Z1770,Z6835,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R (R Z7842 u52 52) u64 64) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,⟨Z1180,(R Z5358 u84 84),Z1180,Z1180⟩,⟨Z1999,(R (R (R Z7162 u52 52) u64 64) u116 116),Z1999,Z1999⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨Z1348,(R Z5667 u100 100),Z1348,Z1348⟩,⟨Z2188,Z7505,Z2188,Z2188⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z613 u80 80),(R Z4852 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z6262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),(R (R Z7706 u52 52) u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6918,Z1831,Z1831⟩,(R u113 Z2556 113)⟩,⟨⟨Z354,(R (R Z4209 u79 79) u96 96),Z354,Z354⟩,⟨Z1207,Z5441,Z1207,Z1207⟩,⟨(R u56 Z2047 56),(R (R Z7242 u52 52) u116 116),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z511 u78 78),(R Z4535 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1382,(R Z5732 u96 96),Z1382,Z1382⟩,⟨Z2217,(R (R Z7555 u52 52) u116 116),Z2217,Z2217⟩,(R u127 Z3255 127)⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4931 u79 79),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1505 29),(R (R Z6470 u52 52) u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7751,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5005 u96 96),Z883,Z883⟩,⟨(R u16 Z1623 16),Z6719,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7786 u52 52) u64 64) u116 116),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3830,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1125,(R Z5278 u79 79),Z1125,Z1125⟩,⟨Z1948,Z7004,Z1948,Z1948⟩,(R u113 Z2714 113)⟩,⟨⟨Z383,(R Z4234 u79 79),Z383,Z383⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z5536 u96 96),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2145,(R (R Z7314 u52 52) u116 116),Z2145,Z2145⟩,(R Z2995 u124 124)⟩,⟨⟨(R u16 Z566 16),(R (R Z4773 u79 79) u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨Z2242,Z7633,Z2242,Z2242⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R (R Z5206 u79 79) u84 84),Z942,Z942⟩,⟨Z1736,(R Z6778 u64 64),Z1736,Z1736⟩,⟨(R Z2486 u80 80),(R (R Z7821 u52 52) u116 116),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨Z1154,(R Z5318 u84 84),Z1154,Z1154⟩,⟨Z1971,(R Z7117 u64 64),Z1971,Z1971⟩,Z2779⟩,⟨⟨(R u65 Z434 65),(R Z4340 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R Z5606 u96 96),Z1328,Z1328⟩,⟨Z2175,(R (R Z7377 u52 52) u116 116),Z2175,Z2175⟩,(R u60 Z3062 60)⟩,⟨⟨Z585,Z4806,Z585,Z585⟩,⟨Z1442,Z6134,Z1442,Z1442⟩,⟨Z2272,(R (R Z7676 u52 52) u116 116),Z2272,Z2272⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z995,(R Z5229 u79 79),Z995,Z995⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6857 u52 52) u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u113 Z2517 113)⟩,⟨⟨Z321,(R Z4078 u96 96),Z321,Z321⟩,⟨Z1195,(R (R Z5366 u84 84) u96 96),Z1195,Z1195⟩,⟨Z2030,Z7180,Z2030,Z2030⟩,(R u56 Z2856 56)⟩,⟨⟨Z488,(R (R Z4516 u96 96) u100 100),Z488,Z488⟩,⟨Z1353,(R (R Z5711 u96 96) u100 100),Z1353,Z1353⟩,⟨Z2197,Z7517,Z2197,Z2197⟩,Z3197⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4860 u100 100) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z6362,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R (R Z7720 u52 52) u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),(R Z5253 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1843 u52 52),Z6950,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2575⟩,⟨⟨(R u16 Z358 16),(R (R Z4214 u79 79) u100 100),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1211 56),(R Z5457 u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z7250,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u60 Z2949 60)⟩,⟨⟨Z533,(R Z4553 u100 100),Z533,Z533⟩,⟨Z1388,(R Z5741 u96 96),Z1388,Z1388⟩,⟨Z2222,(R (R Z7572 u52 52) u116 116),Z2222,Z2222⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u16 Z787 16),(R Z4940 u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1509 29),Z6538,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R Z7756 u52 52) u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R Z5013 u100 100) u103 103),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6742 u52 52) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z7797 u52 52) u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1136,(R (R Z5285 u79 79) u103 103),Z1136,Z1136⟩,⟨Z1953,Z7017,Z1953,Z1953⟩,Z2734⟩,⟨⟨Z391,(R Z4247 u79 79),Z391,Z391⟩,⟨(R u29 Z1261 29),Z5553,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R (R Z7337 u52 52) u116 116),Z2156,Z2156⟩,Z2999⟩,⟨⟨(R u16 Z570 16),(R Z4777 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1418,Z6030,Z1418,Z1418⟩,⟨Z2247,(R Z7642 u64 64),Z2247,Z2247⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,(R (R Z5212 u79 79) u100 100),Z962,Z962⟩,⟨Z1757,(R (R Z6812 u52 52) u116 116),Z1757,Z1757⟩,⟨(R u49 Z2505 49),(R Z7832 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1169,(R (R Z5330 u84 84) u100 100),Z1169,Z1169⟩,⟨Z1975,Z7138,Z1975,Z1975⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5633,Z1335,Z1335⟩,⟨Z2179,(R (R Z7383 u52 52) u116 116),Z2179,Z2179⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z599,(R Z4828 u100 100),Z599,Z599⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6154,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7688,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R (R Z5236 u79 79) u96 96),Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z6870 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2528 49)⟩,⟨⟨Z329,(R (R Z4190 u79 79) u84 84),Z329,Z329⟩,⟨Z1199,(R (R Z5373 u84 84) u100 100),Z1199,Z1199⟩,⟨Z2034,Z7205,Z2034,Z2034⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z500,(R (R Z4522 u96 96) u103 103),Z500,Z500⟩,⟨Z1357,(R Z5718 u96 96),Z1357,Z1357⟩,⟨Z2204,Z7532,Z2204,Z2204⟩,(R Z3207 u125 125)⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4923 u79 79),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1494 93),Z6406,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z7734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3505⟩⟩,⟨⟨⟨Z157,Z3762,Z157,Z157⟩,⟨(R u93 Z1082 93),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6971,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u16 Z362 16),(R Z4218 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1215,(R Z5464 u100 100),Z1215,Z1215⟩,⟨Z2083,Z7265,Z2083,Z2083⟩,(R u60 Z2961 60)⟩,⟨⟨Z542,Z4737,Z542,Z542⟩,⟨Z1394,(R Z5774 u100 100),Z1394,Z1394⟩,⟨Z2229,(R (R Z7591 u52 52) u116 116),Z2229,Z2229⟩,Z3317⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4961,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1535 93),(R (R Z6578 u52 52) u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R Z7767 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z5196 u79 79) u84 84),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6757,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2472,(R (R Z7804 u52 52) u116 116),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1141,(R Z5292 u79 79),Z1141,Z1141⟩,⟨Z1960,Z7039,Z1960,Z1960⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z400 u80 80),(R (R Z4270 u84 84) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R Z5587 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,(R Z7352 u64 64),Z2160,Z2160⟩,(R u127 Z3038 127)⟩,⟨⟨Z574,(R Z4784 u84 84),Z574,Z574⟩,⟨Z1424,Z6070,Z1424,Z1424⟩,⟨(R u60 Z2252 60),(R Z7659 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u84 84),(R Z5216 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1761 u100 100),Z6829,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2509 113),(R (R (R Z7836 u52 52) u64 64) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3991,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1173,(R (R Z5341 u84 84) u96 96),Z1173,Z1173⟩,⟨Z1987,(R (R Z7152 u52 52) u116 116),Z1987,Z1987⟩,(R u56 Z2797 56)⟩,⟨⟨(R u14 Z465 14),(R Z4471 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1343,(R (R Z5655 u96 96) u103 103),Z1343,Z1343⟩,⟨Z2184,(R (R (R Z7387 u52 52) u64 64) u116 116),Z2184,Z2184⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z606,(R Z4838 u96 96),Z606,Z606⟩,⟨(R u29 Z1474 29),Z6242,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z7697,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1013 u52 52),(R Z5240 u79 79),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1823,(R Z6877 u64 64),Z1823,Z1823⟩,(R u49 Z2532 49)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4196 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1203,(R Z5401 u84 84),Z1203,Z1203⟩,⟨(R u56 Z2040 56),(R (R Z7221 u52 52) u116 116),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u49 Z2901 49)⟩,⟨⟨(R Z507 u78 78),(R Z4531 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1368,(R (R Z5725 u96 96) u103 103),Z1368,Z1368⟩,⟨Z2211,(R (R Z7546 u52 52) u116 116),Z2211,Z2211⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z750 u13 13),(R (R Z4927 u79 79) u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1501 29),Z6434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7741,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3512⟩⟩,⟨⟨⟨Z163,Z3774,Z163,Z163⟩,⟨Z1107,(R (R Z5266 u79 79) u96 96),Z1107,Z1107⟩,⟨Z1936,(R (R Z6976 u52 52) u116 116),Z1936,Z1936⟩,(R u113 Z2614 113)⟩,⟨⟨(R u16 Z367 16),(R (R Z4223 u79 79) u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1219 56),Z5497,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2116 109),(R (R Z7279 u52 52) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2979⟩,⟨⟨Z554,(R Z4743 u103 103),Z554,Z554⟩,⟨Z1401,Z5845,Z1401,Z1401⟩,⟨Z2233,(R (R Z7606 u52 52) u116 116),Z2233,Z2233⟩,Z3323⟩,⟨⟨(R u16 Z797 16),Z4979,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1555 29),(R (R Z6606 u52 52) u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R (R Z7776 u52 52) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28658 ok28658)
