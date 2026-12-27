import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 9076861042636729712710) (lf 57349)) (node (lf 11745452171) (lf 94568200896536) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 9371900864724097204300) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 882782497342226444) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 138001057775648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 96768029392928) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309074) (lf 774702703288090648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 7822284261949826400280) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130538759554515012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247))) (node (node (lf 12819030159) (lf 1008900885470511148) (lf 12819030159) (lf 12819030159)) (node (lf 12953559221) (lf 1144031961552699432) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 96768029392904) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 9003074048749571244070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1153055660864077932) (lf 1335435)) (node (lf 97318390292621) (lf 105563585773596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 138002668584968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 9076861011850404134926) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 117661435084876) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 1130504672546062372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 140748628738080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834823) (lf 963853888912908312) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 6420241642551826022428) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839052823) (lf 1130533264412213352) (lf 5839052823) (lf 5839052823)) (node (lf 17249001705) (lf 8560118002699601379364) (lf 17249001705) (lf 17249001705))) (node (node (lf 1400995) (lf 1144013272338382900) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 7822338316140471222316) (lf 1581247) (lf 1581247)) (node (lf 14832738461) (lf 1044926379994693640) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 1044949474571255888) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 15033172008) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 140754333827084) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1062946279015677972) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 783709901133512728) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879004368910) (lf 1130533259983028262) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 202317388120144) (lf 140749836845088) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3825410071) (lf 954870333855924252) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 7822320292945868685340) (lf 12953526425) (lf 12953526425)) (node (lf 6510272597) (lf 1044912086343319560) (lf 6510272597) (lf 6510272597)) (node (lf 208914994790492) (lf 9076734923155465437220) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8265060175009817395246) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510223393) (lf 936849882931986440) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 1153030368606601272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 112161863598126) (lf 131403384971407) (lf 131403384971407)) (node (lf 127557309112518) (lf 1130517865612050452) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108541542600) (lf 6125057705276382412822) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108257235091) (lf 14228414548) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 9371720692151699734552) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034097864) (lf 17181925552) (lf 15034097864) (lf 15034097864)) (node (lf 16443662517) (lf 1107999865461932064) (lf 16443662517) (lf 16443662517))) (node (node (lf 12349284502) (lf 117660831105064) (lf 12349284502) (lf 12349284502)) (node (lf 2056383) (lf 963870381587218472) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 1044917583901540360) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 7674674288259443916838) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 954875284275494988) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1107994367903711240) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 1153035866970128452) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8781713142954398154832) (lf 548875)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 138005219033115) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 109964048269376) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 114354578259995) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 936838887815544864) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 819744752580083736) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1130533262130511942) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 828759099465728036) (lf 16577781975) (lf 16577781975))) (node (node (lf 14899724438) (lf 819754099167117364) (lf 14899724438) (lf 14899724438)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 936838887815544840) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1044936280431722552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 117658213859356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 138005084798984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 882786895388737556) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 10939990040) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1130531060825522212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 127555160834080) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 11511025036863824265240) (lf 7895981168451274506268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038389123694614) (lf 140754334580840) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985273) (lf 1153022670682914852) (lf 17248985273) (lf 17248985273))) (node (node (lf 88253503491431971867082756) (lf 900819991971561526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 8264952088618760306734) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 140748628738056) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 140751448440912) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 100067101294636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7047094345) (lf 1130531059349127182) (lf 7047094345) (lf 7047094345)) (node (lf 16040911047) (lf 8560181044298291658772) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 900803493189976088) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 140754334040102) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1062957271447273504) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 954857684640038952) (lf 499739) (lf 499739)) (node (lf 6510272537) (lf 747678904554258440) (lf 6510272537) (lf 6510272537)) (node (lf 1711431637323710524) (lf 9076843009546522525732) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88858040197222780681601030) (lf 1144021520621748288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197695665) (lf 9371954891426951331886) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 140749836845064) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457321) (lf 1153049060304551992) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 139649654702126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1130537656821645332) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8560036930209727168534) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 14362632278) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 7379481339386699038744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1130531062167699512) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 1108015258624950304) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286173) (lf 139651063988264) (lf 1286173) (lf 1286173)) (node (lf 1126004373065187498) (lf 954873077803057192) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12765570287955020955674) (lf 91262015504392) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249067201) (lf 9002839861568947552294) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 9371864829330008408128) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1071971067906097160) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 9076861041537218084932) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1153055658985029712) (lf 1204357)) (node (lf 33538124849165) (lf 117657945423896) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 137998775795720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 123158187999296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 138004547862560) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 140748494503968) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 900803493190197272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 9371900836136794882072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 140754334302278) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421687) (lf 1044931881579905060) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 53328528777241) (lf 900818886352986164) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 1098968476816801800) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 1044942877501489220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 11677319208) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 138000521592844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1098959680723746836) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154239499) (lf 10940022812) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025331) (lf 139653010145376) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436399631) (lf 1130538757407031332) (lf 5436399631) (lf 5436399631)) (node (lf 7449976937) (lf 17181311008) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026202252887867526) (lf 878296495806578716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 9371729701549977747484) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 1130538762238869612) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153056760913526968) (lf 1153029267752779812) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 7822239238048180518958) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 114361021104136) (lf 15101321431) (lf 15101321431)) (node (lf 3326241) (lf 1071986465498316908) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 97318524510375) (lf 116559775957036) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 137998641659924) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 9076861015148939018260) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 12885450816) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1008889885857480728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 138002669371472) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 936857579513495584) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214797321) (lf 100066497314856) (lf 2214797321) (lf 2214797321)) (node (lf 417835) (lf 963865983540641832) (lf 417835) (lf 417835)) (node (lf 5704851481) (lf 1044916484389896200) (lf 5704851481) (lf 5704851481)) (node (lf 1720444884563509310) (lf 1153051257985663012) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100617059360903) (lf 963880277192015907) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 7896107282434980642868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668560) (lf 1062957271447273480) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408175) (lf 1153055657374416952) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740061028098481635332) (lf 3178869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8707745990788493377558) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 7084360455804573614104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 1130538758749208632) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 1108019656671526944) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 85837127663781805736280076) (lf 900827139401121836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 954875276826345512) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 108856349032456) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1153029267886997542) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 1144030864524427348) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926090784102505085681668) (lf 8265105220901695832128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1099005860212703240) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 8707800060372300988486) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 9076861061328427384936) (lf 1204359)) (node (lf 11068532857727317475340) (lf 94568469331996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127008023060679) (lf 16845766664) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 792723703900438542) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 117661166649416) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629957) (lf 138005219033120) (lf 130306960629957) (lf 130306960629957)) (node (lf 909359) (lf 936839987327189024) (lf 909359) (lf 909359))) (node (node (lf 118207768879251) (lf 954852741401444376) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 900805692213231644) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 1130534362313244752) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 1107982276363206692) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 963869282075697204) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 828753594659684360) (lf 15101305037) (lf 15101305037)) (node (lf 3490067) (lf 936857585956028486) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 13422362664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 1130531059214909452) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 7674584206371291693076) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 1597480) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 7379400274593406222360) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 1130511269750145062) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1657385143260479568) (lf 1062950674377408544) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143619768329) (lf 878307490923020316) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 7527136358968959959068) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 140754334629998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864818872) (lf 8560226089090658467876) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1026919682631049378) (lf 900825483422728227) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702560) (lf 7822284274044454305838) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1827031) (lf 135251742343176) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 1108019660563857524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3424615) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 98967723868206) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 138000521658388) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047028777) (lf 891795194289324054) (lf 7047028777) (lf 7047028777))) (node (node (lf 83417800140907063963435012) (lf 13690830883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 6715389545532692463640) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 138004682637422) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 1044949469739221024) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640532) (lf 112155286634531) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 954862082686615592) (lf 1548459) (lf 1548459)) (node (lf 1549291054145536024) (lf 738672804676943880) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 140204310388959) (lf 936845490657034278) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1035923583015338118) (lf 1144024264971190339) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 7527172402059630149686) (lf 581699) (lf 581699)) (node (lf 827427) (lf 936857579513495560) (lf 827427) (lf 827427)) (node (lf 3391797) (lf 8781541999571487998020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083657170950) (lf 3309941) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879694508) (lf 139650057355316) (lf 11879694508) (lf 11879694508)) (node (lf 59928820162573) (lf 1130533258909286422) (lf 59928820162573) (lf 59928820162573)) (node (lf 893005) (lf 8707908120375079010326) (lf 893005) (lf 893005))) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 7084369463003828371480) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820741) (lf 1130531062973005892) (lf 6241820741) (lf 6241820741)) (node (lf 13798700558169410289718) (lf 6789149506826970382372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 120956816359564) (lf 954870334929666092) (lf 120956816359564) (lf 120956816359564)) (node (lf 499765) (lf 963886874261880872) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 130849265942536) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163))) (node (node (lf 7181033515) (lf 1144031966183538774) (lf 7181033515) (lf 7181033515)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1108015258624950280) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8707908146763358076998) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1153051260267364422) (lf 155653)) (node (lf 15772016811) (lf 95667712540696) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 9371909876321398472788) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1062926485121400844) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 107756703186971) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 828752495148040224) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 783715955561054232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 140754334285892) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783975) (lf 8707610890496253411364) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966513807) (lf 1008913530458210348) (lf 14966513807) (lf 14966513807)) (node (lf 12953559213) (lf 6641611587432091074604) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 828752495148040200) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 9076861025044543668262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1153056760375722092) (lf 1597579)) (node (lf 130304007577771) (lf 109961632350236) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 138004279394312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 675621310113693716) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 1130511269615927332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 101166881374240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879239) (lf 1008895936929988632) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 6715389547731715719196) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 1130534363923857512) (lf 7986667543) (lf 7986667543)) (node (lf 17249001657) (lf 8707691955289546227748) (lf 17249001657) (lf 17249001657))) (node (node (lf 1466531) (lf 1144013269854871604) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 1062940778772611080) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1062963873080770640) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 34637770711055) (lf 17046683688) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028805) (lf 1130493675953225742) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 7674674278363839266836) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 810731499300388888) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 891820483057057824) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143619751945) (lf 963856087936163868) (lf 18143619751945) (lf 18143619751945)) (node (lf 864792845495992472) (lf 810742494416699432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839167561) (lf 675621309442588680) (lf 5839167561) (lf 5839167561)) (node (lf 208914994790460) (lf 1153035864822644772) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 30239724216359) (lf 963875879145463872) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171377) (lf 9371864819434403758126) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600452128) (lf 1044936275599491080) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 8707800052675719594040) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 127557309112516) (lf 1130531059751780372) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 792723704437309462) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 6641611576436974796824) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159329734856) (lf 1130511270958104632) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 140751447654432) (lf 16443547861) (lf 16443547861))) (node (node (lf 12349284500) (lf 123156241842216) (lf 12349284500) (lf 12349284500)) (node (lf 1466539) (lf 1144014369366392872) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 1062931982679457800) (lf 778315) (lf 778315)) (node (lf 9445881521099197104318) (lf 8560118003799113007142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112241189) (lf 963882476215304259) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 140750776483848) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 8707908145663846449220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 9076861048134287851600) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 109961363914776) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 137998104625160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1062946278478807052) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820592747806859) (lf 3219847) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 138002668584992) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833036972) (lf 1044925280483049504) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7896107267041817853976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 1130534361642156102) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 882802294994272292) (lf 16577781943) (lf 16577781943))) (node (node (lf 14899724430) (lf 878301994975412276) (lf 14899724430) (lf 14899724430)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1044925280483049480) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1062950678941237304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 123155772080156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 138005219033096) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 891794094777696276) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 10201096216) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025196665124454420) (lf 139652204838996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436432455) (lf 1130533259848810532) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663150) (lf 129754184122400) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12282159239) (lf 89620666974236) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 9371720694350722990108) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804116164807) (lf 1130534364192292972) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 7305793448880598712356) (lf 16443580601) (lf 16443580601))) (node (node (lf 88255274414894044227608610) (lf 900819985864613942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564847) (lf 9371756733043346669614) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 101166881374216) (lf 778327) (lf 778327)) (node (lf 3473693) (lf 1062977067220303976) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882795696851353733) (lf 3490145) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11142328842320922066958) (lf 105564659515436) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436416009) (lf 1130533258372415502) (lf 5436416009) (lf 5436416009)) (node (lf 16040911015) (lf 8707754996888236507156) (lf 16040911015) (lf 16040911015))) (node (node (lf 945853788350218387) (lf 12214362166) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 918817891967893528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 138001058758712) (lf 663625) (lf 663625)) (node (lf 16443662515) (lf 1098986069003108384) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 1144000075715338268) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 963864884028997672) (lf 516147) (lf 516147)) (node (lf 5839069209) (lf 96766955520008) (lf 5839069209) (lf 5839069209)) (node (lf 2089087) (lf 1153049058962374692) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118384) (lf 7379517383576880857140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 891820483057057800) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391789) (lf 9076861034940148318264) (lf 3391789) (lf 3391789)))) (node (node (node (lf 891803995751956615) (lf 3457393) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8781442908838841073806) (lf 100067638165556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1130538756333289492) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 882802294054748182) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 7895990173451506008088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1130533261190987832) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 140753326932000) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143888187405) (lf 878300894926897196) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 963880277192015912) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 11811422216) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 1153022670817132582) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31338833158153) (lf 963886874261880899) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1098992666072973320) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 1153051260133146692) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1153056758496673872) (lf 1335429)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 16844587016) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9076861010750892507148) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 138004682096672) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 96768163627040) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238889312262) (lf 900827138058944536) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1130531063778312272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323415) (lf 1062946280089419812) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 53330676293661) (lf 900827139937992756) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 7822239236948668891180) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1107975676205760520) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 1071964475265761348) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 12080021544) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 1130504670935449612) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 1107966880112705556) (lf 7449927751) (lf 7449927751))) (node (node (lf 1215997189164187654) (lf 10469531676) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 702645107438092312) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747471) (lf 140754334023716) (lf 7449747471) (lf 7449747471)) (node (lf 7449976913) (lf 891813885987192864) (lf 7449976913) (lf 7449976913))) (node (node (lf 1253401) (lf 810737553593761820) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 140754334613612) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134904) (lf 7674737337554715590692) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99517413499013) (lf 1008913531129298998) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568160) (lf 8264961095818015064110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 17114603743) (lf 127555160834056) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 1108015262517346412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510351) (lf 117659287601196) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1153051256911921172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 1143997876691861528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 138004279984232) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 1044943972181000224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825475609) (lf 109962102112296) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455200006170) (lf 819754091852234792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510157849) (lf 1062930883167813640) (lf 6510157849) (lf 6510157849)) (node (lf 1720444884026638398) (lf 1153052357497307172) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 127005875364007) (lf 963880277192015939) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 8265042163909842763828) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589652176) (lf 1071964470836232200) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457327) (lf 7674737355146901635140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143286557491204) (lf 3195253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921869) (lf 138000521674774) (lf 44535388921869) (lf 44535388921869)) (node (lf 893035) (lf 1153029266813255702) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 7379508360984463310872) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 140754334187576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 140753863868448) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 963882476215304232) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 114354578259976) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 10920940896786378424328) (lf 1144030862041055299) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1108013059601661960) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 8781587036667273412678) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 9076870070726705397868) (lf 1335431)) (node (lf 11068532865973856059404) (lf 95667980976156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118210990497927) (lf 138001057775624) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 7674584203072756809742) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 123158724870216) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 17181925408) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 1044926379994693664) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893319) (lf 954846689523949592) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558569) (lf 918820090991149084) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839151175) (lf 1130537660848177232) (lf 5839151175) (lf 5839151175)) (node (lf 17249001717) (lf 140749300858916) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 963877534721294388) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 7822320301741961707564) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 882796790993436680) (lf 15101304989) (lf 15101304989)) (node (lf 3522835) (lf 1044943977013116998) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 13690830888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 1130533258238197772) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 9002749779680795328532) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 7526974227183351070744) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920481182422974478) (lf 1130512369261789222) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 202317522370664) (lf 1071957873766367264) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 2214797335) (lf 900827138327379996) (lf 2214797335) (lf 2214797335)) (node (lf 106115288703129) (lf 7822284264148849655836) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108003719927611542) (lf 1130538762775740532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 8707800041680603316260) (lf 2089211) (lf 2089211))) (node (node (lf 1026915284114751620) (lf 900825483422752832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047669792) (lf 8265006131814288850990) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 2089183) (lf 17181310984) (lf 2089183) (lf 2089183)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155279) (lf 100067235512366) (lf 105015240155279) (lf 105015240155279)) (node (lf 114362699792580) (lf 1130504671472320532) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282128667113555558440) (lf 936831191234117654) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 13691543628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 7084324427007554584600) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329734856) (lf 138005085290612) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 1062963868517138464) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268885140) (lf 112163272884264) (lf 10268885140) (lf 10268885140)) (node (lf 2056381) (lf 963869282075574312) (lf 2056381) (lf 2056381)) (node (lf 1549291054011318296) (lf 747680004065902600) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 140204310388927) (lf 1044931881714122790) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035927981061849222) (lf 1144024269602144328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 7822320307239519846454) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1044943972181000200) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 1153030369411907652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083657170948) (lf 3342709) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105564995961004) (lf 105565330604086) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551661581) (lf 140754333909014) (lf 59928551661581) (lf 59928551661581)) (node (lf 892973) (lf 9076861016248450646038) (lf 892973) (lf 892973))) (node (node (lf 117110136283269) (lf 734172511369134104) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433477) (lf 1130533261996294212) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086115580952630) (lf 7231871364596804927524) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 120958896808084) (lf 963864889196724268) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094009373) (lf 1008922871206674472) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 135247849324552) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 1144037463741677664) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 9371900862525073948744) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 140753326931976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 9076843028238220197958) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 8707908152260916215888) (lf 155655)) (node (lf 15771984011) (lf 98966247473176) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 16845766683) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1107962482066194444) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 138001863180320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 882795691481792544) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 8265006119719660945432) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1130517868967493702) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 9002758795676143108132) (lf 17114783959) (lf 17114783959))) (node (node (lf 12751913102) (lf 1144008874291871788) (lf 12751913102) (lf 12751913102)) (node (lf 12953559197) (lf 6715398563727063498796) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 882795691481792520) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 882806693846089784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3408207) (lf 1153055660998295662) (lf 1335443)) (node (lf 95119232770189) (lf 112160655638556) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 138004547862536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 747678904554356756) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 139651667968076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 1130512369127571492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 108863462883360) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118209782161559) (lf 1144003925751349272) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 7084324429206577840156) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426781003847) (lf 1130537662458789992) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577798329) (lf 8781478931584518651940) (lf 16577798329) (lf 16577798329))) (node (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 1098969576328445960) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 1071971072335528016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899512329) (lf 1130504671069667342) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 8707691946493453205524) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 12080930868) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 819738698689347608) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 1130537658029604902) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103080490516530) (lf 936856480001851424) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31338296188949) (lf 963877533110681628) (lf 31338296188949) (lf 31338296188949)) (node (lf 516157) (lf 900814488306286632) (lf 516157) (lf 516157)) (node (lf 5839167513) (lf 81366008102920) (lf 5839167513) (lf 5839167513)) (node (lf 208914994659388) (lf 8707908128071660404772) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 56628003282983) (lf 1008913531800387648) (lf 56628003282983) (lf 56628003282983)) (node (lf 141300197728441) (lf 9371900848231422787630) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490641) (lf 1062950674377408520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 1153035866164822072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 117659421818926) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 1130533258775068692) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7674584207470803320854) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 6715398552731947221016) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 1130512370469748792) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1108013059601661984) (lf 16443547829) (lf 16443547829))) (node (node (lf 237595) (lf 123158389325864) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 900825483422728232) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 140747554865160) (lf 778267) (lf 778267)) (node (lf 9408965512754617893054) (lf 8707691956389057855526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174537) (lf 963882483530252364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1044949469739221000) (lf 1876163) (lf 1876163)) (node (lf 3473719) (lf 1153049061109858372) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1153051260938453072) (lf 1106053)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 137998238859272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 8707800028486463782924) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 116561118134336) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 138004279394336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1098968476816801824) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256632912558071889926) (lf 864780748853870616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 9371846792941266337816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 1130537660177088582) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 891809494249029668) (lf 16577650871) (lf 16577650871))) (node (node (lf 122058542596238) (lf 864790095440904244) (lf 122058542596238) (lf 122058542596238)) (node (lf 864795044384964764) (lf 7527082324569524437036) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761941) (lf 1062939679260966920) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 140749837828152) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 139648446742556) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 17181925384) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 936830091722489876) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 123159664394326) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376005703) (lf 1130534359360454692) (lf 6376005703) (lf 6376005703)) (node (lf 139654017630382) (lf 134152230699040) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14429642887) (lf 107212853018652) (lf 14429642887) (lf 14429642887)) (node (lf 11511056563710483300376) (lf 6715398554930970476572) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 118211661586583) (lf 1130537662727225452) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 7674728330355460833316) (lf 17248886969) (lf 17248886969))) (node (node (lf 88255274378863047984037892) (lf 954863182198366262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 107763951239176) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1071984266475061352) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 109962706092076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 1130534357884059662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 9002947938064399990804) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 954846689523728408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 138001864065092) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 1107993268392067104) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410069) (lf 1144021518205829148) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 900815587817930792) (lf 516139) (lf 516139)) (node (lf 6510256201) (lf 828743699054886920) (lf 6510256201) (lf 6510256201)) (node (lf 1720444884563640414) (lf 9003074047650059616292) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88859811120682653817520134) (lf 954873077803057187) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9445602264933595545776) (lf 7379562419573154644020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668572) (lf 936856480001851400) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 1153051259327840312) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (node (lf 8781505959783715651726) (lf 105565196386356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 140754333892628) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 936845489583292438) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 9371729699350954491928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 1130534360702631992) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1108016358136594464) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477261) (lf 819749701120606252) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575925) (lf 1008916274136809512) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 101158828113928) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 7305793449980110340134) (lf 17248821441) (lf 17248821441))) (node (node (lf 57728185999397) (lf 963886881576763476) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 8265096213702441074752) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 140751447654408) (lf 1892547) (lf 1892547)) (node (lf 3309881) (lf 1153055658179723332) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8781713156148537688168) (lf 1597573)) (node (lf 11068316684945203691532) (lf 139648178307096) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839069255) (lf 137999715434504) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 1153051256375050252) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579237) (lf 112163608428616) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301325) (lf 138005084799008) (lf 121510062301325) (lf 121510062301325)) (node (lf 1040495) (lf 828753594659684384) (lf 1040495) (lf 1040495))) (node (node (lf 10268893331) (lf 918823944382414872) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558581) (lf 774704900767809564) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1062963868517138459) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323383) (lf 1071953479344177188) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 53330676293657) (lf 918833290969448500) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 7822284272944942678060) (lf 8523358271) (lf 8523358271)) (node (lf 761885) (lf 140748494503944) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 1098986073030033476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 12214255656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 1130512367516958732) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 140747420729364) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 6420169582758764707864) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449665551) (lf 138000521805862) (lf 7449665551) (lf 7449665551)) (node (lf 7449944145) (lf 936849882931986464) (lf 7449944145) (lf 7449944145))) (node (node (lf 13745439023113) (lf 878300893853155356) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 7379517370382741323804) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951430) (lf 1130537662861443182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 8560181053094384680996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 9371765740242601426990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 129754184122376) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 140753327489132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 123156845821996) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 1130494775867523092) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1153052356423565332) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 6420241640352802766872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 138004548419692) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1107994367903711264) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 109955995164712) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 900818886352863272) (lf 1564861) (lf 1564861)) (node (lf 1549291054145634328) (lf 1098959680723648520) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14093884494345342271550) (lf 828759099599945766) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 819750800901554310) (lf 963880284506996808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620096901296) (lf 9371846808334429126708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843877) (lf 1107993268392067080) (lf 843877) (lf 843877)) (node (lf 3522863) (lf 8560181070686570725444) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152082650513412) (lf 3228021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105564995961004) (lf 117659824472116) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162629) (lf 1130504671606538262) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 8707754997987748134934) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 17046986878) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7822230218754297856024) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 140753998102560) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 103914386137229) (lf 954857689941966892) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 1008918473160097832) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 127550328406024) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 8707755006783841157158) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 140753058463752) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 9002947965552190685254) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1153052362329145452) (lf 1597575)) (node (lf 11068532865973856010252) (lf 98966515908636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127007083520135) (lf 138001863180296) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1153022669206519822) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1098969576328445984) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282175639) (lf 954870333587488792) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 963856087935942684) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986667603) (lf 1130538760359821392) (lf 7986667603) (lf 7986667603)) (node (lf 16577896681) (lf 7231952429390097743908) (lf 16577896681) (lf 16577896681))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8265042159511796252716) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 891803990382395400) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1071965574777389126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 14227767336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 1130534357749841932) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118569510) (lf 9002758786880050085908) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 9371648634557661675544) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879407054862) (lf 1130517866820010022) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 202317522370640) (lf 1098979471933243424) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 31337759301641) (lf 918820090991370268) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 7896071240443822080028) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 140754334679156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 8781587017975575740452) (lf 2056435) (lf 2056435))) (node (node (lf 1026919682161262724) (lf 900827140743299136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187618913452064) (lf 9371810776238875213870) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1843297) (lf 882806686598234120) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1153029269094957112) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221903) (lf 105564793733166) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747652) (lf 1130511268542185492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 1107967979624333334) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 13690830915) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 7379472332187444281368) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027423944) (lf 138005219508342) (lf 14027423944) (lf 14027423944)) (node (lf 13724904574675183108148) (lf 1071971067906097184) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640532) (lf 116561319460904) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 900819985864507432) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 96767089754120) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 140749300875302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 954875282128011340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7896107283534492270646) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1062958370958917640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473717) (lf 8560226106682844512324) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138699) (lf 3211639) (lf 1138699) (lf 1138699)) (node (lf 12886352046) (lf 109963377180726) (lf 12886352046) (lf 12886352046)) (node (lf 100344827939109294114947140) (lf 137999715434528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1153051257046138902) (lf 7315497005) (lf 7315497005))) (node (node (lf 6641530511650192507012) (lf 89620398538776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 7896026202248525037592) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704818709) (lf 1130534361507938372) (lf 5704818709) (lf 5704818709)) (node (lf 17114783987) (lf 7305658340891777351716) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896808076) (lf 963864884029186092) (lf 120958896808076) (lf 120958896808076)) (node (lf 499757) (lf 1144030862041055272) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 17180131336) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 9076843010646034153510) (lf 3416479) (lf 3416479))) (node (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 9371909869724328706120) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 140753863868424) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8781713137456840015942) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 1153049061915164752) (lf 548871)) (node (lf 8633859947400709554314) (lf 100065759117336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 138004682096667) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 792723703766220812) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 138001997414432) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233580) (lf 891802890870751264) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309060) (lf 810731500307120152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 9371810764144247308312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 1130531063107223622) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 1153012775078117412) (lf 17114783927) (lf 17114783927))) (node (node (lf 14899396750) (lf 1144021519413788718) (lf 14899396750) (lf 14899396750)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 891802890870751240) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 891813893100847160) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 116558702215196) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 138004682096648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 828743699054985236) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 117661971955796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 1130517866685792292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 114361021104160) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159251) (lf 1143997876692082712) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 7379472334386467536924) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 1130538761970434152) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 9002839860469435924516) (lf 17248985321) (lf 17248985321))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564855) (lf 7084360467899201519662) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 1107976775717404680) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 1107999869354557520) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 98967589650476) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 1130511268139532302) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1153022669609173012) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 864774695634141208) (lf 134702859460773) (lf 134702859460773)) (node (lf 663629) (lf 1130538757541249062) (lf 663629) (lf 663629)) (node (lf 16577896691) (lf 1044942872669356064) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797333) (lf 1008895937198424092) (lf 2214797333) (lf 2214797333)) (node (lf 499755) (lf 918828887084204072) (lf 499755) (lf 499755)) (node (lf 6510272585) (lf 738671705165299720) (lf 6510272585) (lf 6510272585)) (node (lf 208914457788476) (lf 9003056033251550101540) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 56628540153895) (lf 1144019866924638272) (lf 56628540153895) (lf 56628540153895)) (node (lf 141300197728433) (lf 9371909855430677545006) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474257) (lf 1098979471933243400) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408169) (lf 8707908139066776682552) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 123156980039726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 630859) (lf 1130534358286712852) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 8560027923010472411158) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 14362001443) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7084333434206809341976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933395) (lf 1130517868027969592) (lf 5704933395) (lf 5704933395)) (node (lf 16443416757) (lf 140753058463776) (lf 16443416757) (lf 16443416757))) (node (node (lf 221203) (lf 139646432993320) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 918844280247222312) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 90162369658888) (lf 680011) (lf 680011)) (node (lf 17249067233) (lf 8781478932684030279718) (lf 17249067233) (lf 17249067233))) (node (node (lf 57728185999399) (lf 1144026463994478659) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 9371846814931498893376) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1062963868517138440) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 9003074065242245660740) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1153052360450097232) (lf 1138821)) (node (lf 59926403964941) (lf 116558433779736) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 137998641561608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 9002947933666353479692) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 3391869) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 117660629778496) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 129749620097051) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307430383788) (lf 1107975676205760544) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10256777027746147745798) (lf 864774695835664408) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651826838) (lf 7822338305145354944536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1130538759688732742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421719) (lf 936845490522816548) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 35736342732825) (lf 900818892459933748) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1071946878649925640) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 891820490170613828) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 11543085096) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1062930883167911956) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 139652339056726) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449747527) (lf 1130537657895387172) (lf 7449747527) (lf 7449747527)) (node (lf 1144045712696983726) (lf 135251742343200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429905047) (lf 774708756574732316) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 7084333436405832597532) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 1108015258624950299) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134952) (lf 8707745998485074772004) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88255274414891845003001860) (lf 954870335600754742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 7527091332868290822190) (lf 2089151) (lf 2089151)) (node (lf 1040479) (lf 108863462883336) (lf 1040479) (lf 1040479)) (node (lf 3522845) (lf 140753059053672) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 112161729380396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047028745) (lf 140754333843470) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 8707908119275567382548) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 963853888912687128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 138001998282822) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 140750642249760) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188937) (lf 107214463729704) (lf 31338296188937) (lf 31338296188937)) (node (lf 516123) (lf 918829986595848232) (lf 516123) (lf 516123)) (node (lf 6510256153) (lf 891794094777597960) (lf 6510256153) (lf 6510256153)) (node (lf 1720444884563640382) (lf 9076861023945032040484) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 7822320306140008218676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1044942872669356040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359023) (lf 1153052358839484472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 109963242962996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 137998775877654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1153022669743390742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 6715425574329711493144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 140753461166112) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663781805736280084) (lf 864785690951942188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 1144024264971190312) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 107756703186952) (lf 1810635) (lf 1810635)) (node (lf 141304291655872) (lf 8707745999584586399782) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 9371900858127027437632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1062977062656868360) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 9003074085033454960744) (lf 1138823)) (node (lf 11068532865973856059428) (lf 10469310492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 137999849668616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1107963581577822222) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 116561655005256) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323533) (lf 135247849324571) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 891803990382395424) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 918817891968114712) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 819740897712603164) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 1130533262801600592) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 1098975077108449316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297071879269613592) (lf 954862087988478004) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4228309039) (lf 9371810775139363586092) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 96768163627016) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 1107993272284790852) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 12885426216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 1130517865075179532) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 792723704303091732) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 1335336) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 6641530511643681980440) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 1130504672680280102) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315726417) (lf 1044936275599491104) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677910037) (lf 878301993364799516) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 9371765730346996776988) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 1130538762373087342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999036600) (lf 8707755005684329529380) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 810742502000967812) (lf 1144021519950659638) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568160) (lf 7527136368864564609070) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 17114587351) (lf 134152230699016) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 140753461706862) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 96766955577364) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274537) (lf 738672804677025814) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 6641602569237720039448) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 130853695766555) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679221) (lf 140750776483872) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094462613) (lf 109964249595944) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 918833285130780712) (lf 1548467) (lf 1548467)) (node (lf 1549285556453179416) (lf 82465519747080) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304358953199) (lf 882802295128490022) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1035927981531652258) (lf 1008916280780783688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 942181) (lf 140750642249736) (lf 942181) (lf 942181)) (node (lf 3375413) (lf 8707755023276515573828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105564995961004) (lf 123157382692916) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 8781587010278994346006) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 9371756720948718764056) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 1130517868833275972) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386258998) (lf 792724804888477732) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 103364630315148) (lf 954857684640227372) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074909) (lf 1144026463994478632) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 129749620097032) (lf 2056415) (lf 2056415)) (node (lf 3285391) (lf 8560226090190170095654) (lf 3285391) (lf 3285391))) (node (node (lf 3154485291) (lf 1144031961552699459) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 7896161336625625464904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1099008059235991560) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 1153035867104346182) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 9076897092324469669996) (lf 1204363)) (node (lf 97318390292645) (lf 100066027552796) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 138001997414408) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 8707908115977032499214) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 138000521789476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1107976775717404704) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429659287) (lf 963859940656201752) (lf 14429659287) (lf 14429659287)) (node (lf 31339772715033) (lf 1144000075715117084) (lf 31339772715033) (lf 31339772715033)) (node (lf 7986667591) (lf 140754334384208) (lf 7986667591) (lf 7986667591)) (node (lf 16577896633) (lf 7674674287159932289060) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 936839987327189000) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 140750777352262) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 14362001448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 1130537656284774412) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 828759098391986196) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 774702701744554008) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 1130531060959739942) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317522337872) (lf 1107986671322202144) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1677910025) (lf 954852741669879836) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 9371810766343270563868) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 140754334695542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 9002947946860493013028) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 9371846805035894243374) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 891813885987192840) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 8707755016679445807160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 109962840309806) (lf 96218744414351) (lf 96218744414351)) (node (lf 127556839325892) (lf 1130512368053829652) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241481) (lf 140747554947094) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7822194189957278826520) (lf 65424767508519) (lf 65424767508519)) (node (lf 15034097868) (lf 17181311003) (lf 15034097868) (lf 15034097868)) (node (lf 16443662549) (lf 1098992666072973344) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640532) (lf 117653516083240) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 918834384642424872) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 882787994900283400) (lf 761931) (lf 761931)) (node (lf 9445881521099734106302) (lf 7231952430489609371686) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31338833174565) (lf 954875276826345539) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1071965570347876360) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 12886352044) (lf 112162400469046) (lf 12886352044) (lf 12886352044)) (node (lf 100344827885064449117683724) (lf 137999849668640) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 747687700647411744) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 774708756306296856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 7527136356769936703512) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433429) (lf 1130537660042870852) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 7674593222366639472676) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651824268) (lf 963877534184423468) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 499741) (lf 1008923970718318632) (lf 499741) (lf 499741)) (node (lf 1126021967398977738) (lf 747687700647411720) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3449251) (lf 1153049059096592422) (lf 3449251) (lf 3449251))) (node (node (lf 15772000427) (lf 10200875032) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 8265096220299510841420) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 8559955859918876213260) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 9003074066341757288518) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd410981aca383030408151bf81f20b3a8dec081017146ee04080a8a3731a547db51b7831603040408028a36b15dc1b44fa59f463e943588fa0a367224444f5075a0ea15fa8cec0e5233946c632781dca35f1db42e84485873e12128d6c699229946ae34b914ca35302e40fe80810479174e1ef85d2a34f0e841e545d38b2e166420845d18ba615ac2e851a5914e1fde1a988050fed468e2dc8534a3430bac8cfc8a10fc7221c3f1519d8b3e05ea8cdc3df0c4a44240728410a33316d42e551978102029a8cac81310e7222c4395193855e03f28c8c1a103fa00a28c7c2df039946361cf83caa31709043545189803617ea8bdc03122f5461e1ec805d082d46163db887790ca21da8c1c28506d146060cf864b0bf545fe0e6917d8d5a1e228bdc199086a078402981ad22f301d43dac7b522ef222c3c551758d5a216a8b9c81111121e228b8c1fb04cd31a6677829d18d11b362fd873d0d9a15fa8b7c199216e06c28b6c39307691d0e1b987428e83161c3a0516b87ae0fca8b4c8891021459e16f8b5ca2cb06640d6516382d6285a8b0c3790e851b2639e86c90afd457e14e8605007206ba8aec6030886196a8adc3290f7a22243f35159818203fa056c5bb075e1d8a055c0ab001e02b282ac3a720a9455e2ce83f9094145561d1873b0dfa1da43b0511b8726446a8a9c37d0cfe1d1a8a8c5c30772453e425884d1001452e2d9914a890b07ec139826c88ff11fc2af8484a29b164433c9046a2971cec3b5914987461d8a8a3c16509fe05ba1eac4cd020f1a5480741018202004408343d387aa0d541e94775808e102a3b9c78b0017002c3ba8772a28b19ac2375143810a1224054513f80ce44fa8a0c5c30ea643ce8208846a11f09cc8474007800e0004879513f87c214cc3268428a27b0eb4887513b8c2e102289cc6190cc144de2ab90f10f191d961818764958318140d64765830604743b28ac10d3e2b4a89ac19f03b144be0cf912ea267095c898c19f0ca20762897c2f903b51d7e1d4875ea25b140c283857ea25719140ed5129833e19140ec512789ea103a2ebc6f90bae196a892c28d06d1448e2ce84a4a2431b9c39a511f850a0c2288ec0470205446e1b983b8a233011c2858102a22f43ec3f448339112216a3bbc7771066155a88ac20904f5444e0608130a2230dbc819510f8e761d923f5c8650fd544360cf81d4a21708ac344510987be06740248028a20f13a42bf5105856a0b1c1b4510388a643da857c61d0932104243cd1030cb500160028001215d1e76445879c8ef31de443c5103a1f62172880c6250092103287fc845101942be06d90af0aad43f641890fb91161ed287cc45521ef190c8764b0989fa2c223ddc0c306d11dee3bd87baa1eb09541288368a1e7155c85883f4a1e3219441950ef87c2108a876c3e1084943ae324865104d143861f090e0a1d30ad431186cb0dd541462d48695097e1d4c413d051104d439e33286a4a1cb208c44650e38e760774325864f0ec943863288424a1bf193c0ed50dd833e077286dc4d70b9543662cd87aca1af0e2c1de50d581ee039401450d381c203c401443bd8b3e0ef2868c59d0a1d433e1f08428a19b42f42e150cb87c2194421450c9833e19440ee50c78b32135c25050c589d214523cac87f0f29208e44e88228f3f21943cf50afa15e1e72861c88b1011430632881da8f031e0441350bf91221f2a85ed04310911dfe3bf882ca177168485cc38502f942de40688450f7142d61c19084a167155c858c809215f222c418502f8b4240ba81ac5dd206a201a3afc73b0ebd42b632d90ab9012222c42e50a9a13a429e332868690cf219c35e50a58fb6221c44950a38c8e1a92850c1fb04d1427e2f585f10d4942762ef85e10d49223e3c188968efb023433890848d83223c33d877d10d21b0284dc6952122226e35f88679136227443350998d2a425284bc0fb080a145a84ad06b0cf6225435e886b8f0221aa835c37b20d5424e820888ca12316bc34a874ca11f0e0c1e55039867640e2846c36304e1422e04f817ca11306840d18368a10f16bc1ca8695210342041db508583f608ea841c0af031542068188752a0671a54819507f88d615fa82dc39120b541f63c383b6a0f71ff43d4c8910f5141e63c383b4a0ef02dc0c55075819206223ecc8910fb141ce1f183e50afd41c605081b30479411682286c0a0df033436a8510a0db19ec10d506b8b2a19ec3a35069850a419e0fd838706d140ee0b2859502dd1e1e82187fc8abb0df433d86bd10ce21a43c3877d1046223c3a3855d207541961c4906381d605ea830c27d0475417e505818f144541760be81790712040a82dc28305d541662ca8744a0af03cc0b15055823a0622428c621081d1ab644487bc8d571aac2f486ac9007229c1da87858f0a200a3eac7850fa91dc63b888510bb9414e8268752a0a321b4451504f82420582826c8a30fa721b43e947cf913a1f3a825c0c1005141262748510a08f1af43a3904590d2410e448888ea083227444d503f811a08ea81ec89b11461e1c3c0888d104e1d1c81dc55f097940e61c083caa06f0e1c11b503591122142819c3950b5e1d4c1dc9031913622743fd502f81461eb61c5817c8f071e0c3d6502d899a40ae2d385c2877b03b40bd43bb877a0d141dd502982ca16241b8819302dd409e18e83910775) (ReplayFast.packedGroup 6 0x105c91f851905ae487c90e48158a4220523d1cf1f00ca39947998d890f4648d293dc61300f549e62f886a8902b0f6440a52778742061240ac1e510291e8e17087a2902b18ec40a927585ba48fa1f9c3f31b1149ce0cf90c0a4e3463c36188538df2214c3e2512b8e1a0c3228bc19f2255144e289856d0a2d490e02e9242a4df1e943fc8836a4db1c3429d4e8987be103a40ace89082d1e5e3cb8814a4d7167c0bc52698bc21aa2933c5790aea14d2932c38502ed498e44487a0a4c317642ea925d85ba0732704c3df0086382292ac25306d1494e15d82af06d1490e9198e89231f066c8c7523785be0b7492a8f409013202427e888b1062156a81ac663206948c605e8110a44b095c8945219848202e2744d2251031382624e840c8937126c246857e8a5714ac2bf43f39e720fcc74492191c123cea90cce890c0e3cfc3958f1f03ca3bfc322925d24323cca111c2530446021c1034e898bb217549188f41246e3bfc929805305be07343de88890f123a2403c5237a46248dc9218f1ea46f48dc79986450bfa19842298f431e5a1c9c3068f3ea4b7122c2bf46fb80aa48ca1f9cf3907e61bea927c4530cc10fce1f98e099c12494a921c72b1e7e3d040cf864503b644bc16b8e650f463ccc1f0924f027e014493047a3827e18dc3d14e098c26079477f8f0f033e19140ec82570cc2386c027815524323ccc2298e091e59214e3fc8884901b222c42985dc8ef3067c0ed43f387e6496a214c77910190fce92184291e82190c1f08f3b033e076c0ec82d7074a497478f912f05e6399429183f3249d4976321819f03b2055478782571c36013c70491031e59382601980730f16222c404853d24b910a632183e10e4a3c7c0f28eff033e076c386842887e704fc0288ca707ae00cc039878b0f12222c44488090f4214f41f983f502223cfc23d84f509fa02ec7048e39007e0b0c0148105010605d41b452618066497e29e917700e5490e79992430c8a496e77f81e524a5490e929921983ca3bfc787819f248607623d1c05507b2148420b8811102e222443287890f4601cc00181108df73ce437d921924b6494a92ecf3f0e4e3d0a92dc15500f21e2c44588090c86184c33084531e5a00cc7a183d707ea13ec3938f3ea4b3066c029918f8c72463a03dc6650d1101e603c800100f5495e17d81daa4730f5c01983f4a4331bec79c8f3300aa48e477f819b0c76486432087251e3e055403c878f108a1f0c0e5824124921a6479e52498cca1aa2889c157222548e67998f39033e191491c8f1f225e1c9473281db1e8214ec09f8527247548e6799923780aa48da37dcf3924721bec77f925300a6190c1f0815500f21e2c3c7888b108a20243e1925705ba0b7c7328f410a66492292bc19b039a18e491a52558a66399237dc6fb24a73c7c928c72d1e851bee0cf8f3b0df64302926c20306d11bee0cf864307c20b5c37d8e6505fe0c0c926924f9e5a114c212524d82aa00cc926807b22ef45dc404524d82aa329c1eb803307ea0fcc27e807b09ea11ec71c878f1c120304422803f0fda00a4194808305260da4925c17502091bee16b815500a201e43c587891116222440487a124963d0429181128def1bec2ed86f6a497190c1f0870d24931c742138f3f08a63cb4923c0330a7949160cd863905ca073291cd2391e71490e917825724833cf425a8e1aa47f066c31d81cca47b1914897517f833604f416e917f00f13a260a78e88a47348e439292199e6601547a09233102222243c49218a4770ce456752399e66015478f923782aa01e43c887f9103648cc91ad2311e8148ce1ec86370a3e105a918c7211e8548be12c9128a45b0ebc2dd8188a457218432d5229845a08841b452278586040a912c8450f85488e2ba849ea44317fc32d521d833618ec21c83d91c363a240c581510b7601e43c8878f0ff2211440d87c3082e072c25a851f0482487290fc0651dfe019c799863b1b1210e41ec805f1c3604b402683ab075e3a240a880790f221fe440d8417096a147c90ecf3d1e82191c38c85f10d5d486e8b4885aa43301e490bc1511d1148560c08368a42708b40ba91d28a7b0f5c30684fb07e914ee29d85730a79438603490e0a42313a429c46c78d8e18842fd520f89fa0fd2428c3df10a148360288111000601da900c2e52401482e018802d1c1148261ec8417021e47e440b5207a3ba0154902c861240701dc187c8450f1d0c36186835d061d457e0cc915ea403066c8fe487f84821aaa3cbc87f0f2d47fe0cd81e5039645f403b51fd8c5e01640e6442187c210828fdc7c123f321943d142d580c61092168c2d506ae0b428fbc59723eb16c42e550c180d243028f9c11f0b7214e28f8c0ed0b3e14428f7c4d723c51bd62ee86f510a6222c43e51ed86e60df45c451eb82aa052c713475f8e0e1d7a8f4d1e923d63a2c0f58eb6a3d707bc0f88e82a3d335d46b681ed1acd479e0ce8041036d2be6192831706422be28f2c0c101f9478e2cb85ca8d1f007c04c905c8d171a3c2f0868aa3c3086c8efc8950f9b21b43e651dd8c5a196a8edcf430e363cfa8ecc1f70499475e31281bea3ab14142bf51d3810202928e8c6952299473e1aa91cd8b6a062a8e5c59b2331472633d9046a38f0e9418351c58c3a12743475053a0a609328d9c7f910c51f2e8d987caa387187485341ad8332)) (q (ReplayFast.packedGroup 6 0x67c18290de82270fcc6c481dd03e23c7c089805525323cca089c3f31b1207740f48eff033e07c478f8f0f03aa4a5c03486512182399420781d905ae3d0412c8f3d0a4604fc08986f70f491e3e93781108def1fe434a88850ded07561f98d891e6607740f48eff033e07c478f8f0f03aa0fcc6c48f33087618b41ec8e65027e148420b881111121e24904800300e51a3e0cf82fb0c9e075a0edc19f03b6076417990f48baf1684347440f833e495a0eecd8907e6113c6c485d71dfe014c1f985d71dfe18bc20783e110c6362470d8e3903ba399429685310f423cb46538861108a1e3c90b80788f430fcc90b92ae83bb36240ee85d71dfe0fcc3178f0f027e4abc79687a10cb648843008f3b1e7e47149058e0900ed1e866c48863027e146442d8861111221143d0878f00ee000c0874e1b9b12218c0ee8519253e1e443fc883724fa3d0a704c78f108a1f0c900871f1e81175e20781dd10c614649508d888a670f5c301920e881f218c28c8d8907e61954799846107b218b402a841710322044422888910c21e24947929f1e7e38e48ee915d0bfa3cb41ef8047081d07764318f0f1b123c7c7048533009a014c028804f1dfe399470d819f0ca2095c09781dc8a673c7c70483e11b1205541f988630bae446429685330a623d0431592af1e5a4acc653c04707e6329c32d92210bfa180479d8f3f0a161044857925aa2333c7c70483f310c63624732920d1e82446420d80691dfe48dc3868b5ca233218c1f98f1f1c123624732920d1e8244643268f0f224e476c314862f1e7a3bfc12c81dd0e2e1aaa893cd8902aa4aca88ccf1f033e3bfc91b870d12a1175e78f8e091b120fcc43185191c724a7c3c8878f0ff221143e191190a663d048c785d71dfe0b5c939511990c614646c48f1f02aa38e494f878911121e8473280bd021d38266c4815507e6218c28c86551e6611841ec862d00aa105c957881910223cb4422888910c21e2432d922100ee17f479d8e092415218e6c483f3224e48ec90e8f410c56487c0ab80c1254e019c94b91131dfe0b5c0cd8053039a1f143fc886322314a9e1f9921d1e82195479984612547147c5b5521fa43a3d0491d91271b1238e490f8f33252e3bfc0298d89243a3d0471c83f30c56449c94f87910ff24a8a90fc055246645cc94f521da476449c6c482fd254e38e4889804d00ce019402f921f1e66487477f52a7a24e48ec6c483f3254e3ccc32680670e3e44bc79f8eff0c0218bc8d9c0530cb646cc94f52a7829600bc1f992070c024a9a91dce651b1204fc893923b1dfe4ad403c52b7a0f60eca95ac3f30c5e1e443c787f9108a218c3e1865b240218047a092a78e3e3cfa91dcd89027e449c1f9865524763ccc230852116d54a6e1ec929aa24f36241f98f1f02aa449c77f862f254e4ad47a052a79b12014c1f9862f02aa3c3c8c782df0f8a1ef43fc888910c61e243f3922100ee0cac9538f3aa56b476c959c861256321143c78078a55f00cc902915ca55b1b242bf80c909e5471611791c4a54f482c1d8822f04fd4836291920ca54b095c8de5127a24e490603490caa3ab03142bf45098a1247528edc3f323b6196a893cd891e3e05541f986551e66118402a92411cca449c7a092a51dfe4a9c03c512780aa0fcc31681552466147c40c881113aa211444488610f1220bc32d915d00ee155c2fe8f2d0056449a952cf33254a3c3a920cd891e6605542909240a41b0b8409e85d70ff248322ebc62b0bad4aae28083f587ae0fd2954c19b039949760cd862f24b9088e3348222a4830fcc31683d91b12015420b881111121e2403b80032411075617c806524820752953c19b07e618b43c8878f0ff2211443187c3039609049108f3b0d323cf43239248a54b49048d8c065033e0c148d8524184ae0964920410d91121e8408645d790c622142eb52a187e6113c0cf90c1252e0b5c9508e650ff204fc906c7910f4a4832951c8630cb618047a152a1910a218c1f982d705f63d0431585d6a233457432d8f2d0c023cfc1619118a52f067c94b523b833e430417d8f410a4648ea94fc02f253b052c03b4f439e7e1ca47a1529b8a42105a8edc60123b54a660299299033e3bfa41ec19f05f64302416c569105a221c41e529980a6014477f8e65252f0be48605295807e00a2949c0850afd4a4603190cea51f18048ee52578c9e495a333c6670afd4a0e30d92518cca1a128d9d1b30f213ce68bb807687e7362479c92510c860fcc215844525054a3605e8137022114ae297852aa51710ac876528987c2019c2998426a50f1674288440f8a16103a938c1e500a618e4938442587c201a421252858c7e1982941cf2d2503185c330527f82920a843d152519e660fcc21c8d888fdf183428086dc8f47079416f915b231d1d6e2d985ce8eb322743f7835287e73ce41f9804d0f4601a40338eff1cca36243ac87250e563d0479f813f05ca18e429186c30df222143fc87a502251d660348eff033636240338e65009a3c7c0f2813d05ba1d640e487bd11121e2403c475980ce01a477f8d891e3e01340318e6522fe18e47a086351e7a090435587590eb606328bfc1e522fd1e8e79c83f324a21e8a93ec14b09fe155a91ac66d0d511e8e78f8f33009a36240aa87a31dfe079440a8e6500be3ccc31d8d8907b2013403c87910f1e1fe4422881b0f86) (q (ReplayFast.packedGroup 6 0xda2995cdf91a623ecc86f8f8303c207947a78fcb0c3206f40dd8227043e0ab41b4930984b60efc13e44359bf210ac21a843126114bc66fc932b1e9e07847c18fb303de406486f81eb1f96440480d92f104aa0612978d0df25e244a2999d2f103b54cc66fc932f82723ba2978ce2100d24bc2995cdf926623f2c9958f8303d24cba998cdf903e24cbe7d99019265b08a498b532b9a6208c47d9532980d20184993d001264b12d47104231846208a40dd91e70bbe178415681db21ea005c0eb820705ee0da2118c2b904614c8e23b8b66a64300ec14e81aea63f016416e92a8a62b00f42179315035d4bb6976885ca63b15ac29c531b8bbe43b2842c38721094c6608c80caa62f18640dd5315a1f621748ee53138b823ba2988c03d0c224c3414e880f0ef606ba987d0f920154c3627e83f4a6171b9c2894231846206da984d00b1fd2185c44353078c22459485b83f4a60b191430c93038ef244d40de8f0f03754c0631281bca5ff0d7c11d52fd8966388297dc62503754be635a900aa5ef08a40dd505b8a42416a97ac13725e74a6c29087778eee205a8b1ce131ca23ba40bb9162a5df4bbc8004879a292181443c52f1896a4002977c4b120154bb687d81aea5d70e9c1b452e988e213723cfc79f0f6d4b9e90c8806a5cb03ac1c492e38b4205ea71cc03d07ea06bc27a8e38a5c318bc0f481ca8953014c0f4929e8947128c2b784a8a4eb1ab490c91c5003e49d2963c03b258d486631d805d0d5a48640e550dd84c6192c86e507784c641da96fc3a706154a6e02d929aa5bb1ad478a52db850a0b2a96cd0c322d54b5e10185faa5ab148c37c52d38a161042968c5e90d094b3e3368083040d4b361d083d0a5971b9c28652c98c7e4922963c4fd07e14b161498342a5870ec413e52c187520da295fc3c904f94af687888169d0f48cc28f8e86a577427c38c52b9848209f217ac2f502614ad602c8e1a90130e7c1e7480590122012959c649219d4abe2cb850ea55b1c8c78d52a78e363c6a950c3af253316ec0c5528f8c06196a946d0b107dd4a262cc849ea4ff180c0e6527da18621748ae527585ae04c2938c0e7019549be300865aa4c318341fa525d8a463c6292dc3550621495e1c2817a9d0f205c87885589caf395c743523f850e032a91ec28b0195425e84b8f08a47716840bc52378a1e15e425052278aea172a912c5b5030d395e2908e5690a3142c428521f8b76063290ec46b0115485e652857ea41f11dc8b5520d8c261982905c085091a4512904c3a50611481e31f86610ece42728ffc89f208641aa8fec76d07a547ee3b385d0a3370b5c38c51938b3605e28a3c5990b9d438e2b98510a12f3c440f38ef6a117096483bc64b2269109e3288426a0db16248a35069a0e64ab282dc05b2411414602991fe9e5b10ec90346f78c5e1bda3d1c0530f45205602e8814958301248cd489d899a4142448c19f21c5222e1be906c910f0f7c8344881886e4a3a437c2df24e121b6029927e90cb016493046c787be1b1a42cc05d24e9215e061919290ab0664560484d8b3a425a0b7c16502dd212e2d0908a835706640d541b1833206c20d4c199035106be0cc81ae82e305940b8417382ca05ca1f7c3d707dd0fc61eb83f087ef0f5c1fb4845862a416a0e7c19b039d07260cd81c8882f0f6420b41cb8336072a421c3ab20ed20162218f2c817f201405f47af900a1eba3fac84d0fe91e6642687989043213442547f9909a20823d8c7f90f611e463fc8790906b211441a4819908a206240fc86d103d1f2643687c88c7b221c31e47db910e1f6a3f9c8910fe51e6e448879a903b224440e4839913a20e23efc89d0fbd210643288808f27222c3c946c590de1b1231ec8590c79177642b85dc907f21542ee4569908615a241dc83f0ad120e641c85688feb21042b447f3907615a21a9c7f506a51fc63f983528f371fc41a940bf8f3602fa3ccc799017d476e2f88686a3af192421051c580ba48fa37dc4390df50b561f082d4a2bf06748eb41ad8c1606b28a2c3e3228945260f6915e8eeb0f7c3ba508f873e423a8a0c73b229144ee1ef913aa25f019489751278c8a44e2369c73d0da5081e0d082068ebb1cec3ae47618e761d823b1c73b0ec5075e0cf81d688df0f8c23741bf833a06fa0dec19d037906e60ce81b8837706740dd440b87be102a208c3df082119be39f866e884f0f84213429183460a42279c3e509e506de0ce81b6a0b30dfc82c440d87be1032204c3df0811075603281d4a2331934944510180ca48f2111c1a10445437e0309224815b1cec05650c980d24322860c3df220142be27a855aa0d3124c2064f4386c60d7c18441d9805217b40ec4f4189d214d279fc11500513cf62de876e8f4b110c3d241cd8c5e066c1f981cc847f0304913423984720d6411f4f3b8a7a42c42ad4eff8ad20d4c77f88409e6701640cd928d23f647f2299c4430a65108e1f0851908453cb601d85329e3f007c05248338c9243b23dec62d0f7a20cc8ee4f0f874a41a277fc84d0fe9399632586a49c730a4c08147c58ff21f1270dc1e724b938262b68534902341748ac47bd83360f643de8811039a105c16b8d898a3204c2653c2f306d122262db913c910b0ec419648638c8e19942fd47a58076457485585328f4316a48a046f783ce463c1f9d1750cb5077600780b883ab) (ReplayFast.packedGroup 6 0x4d8c9b28031006600bc7a78fe91ca2124c8cb8ac100be4a6c73d53659dd24d8c0408df900aa406c06d90190c5244cc0a8929b00ee39ec3c4805f017248647c182571f654d8e978900b1bf20154899881b10321e44430936302a201da9b1c0db203244cc6fc8031006600bc7a78fe91ca2189424984110a16220480f40db81b63eca9b0c61708ae221a9afc04926094d6e0238850910f010c4435355889637e29a9d20f1fd14cf630b933ca69f18649a5c2bf03794d0e0349102a6470a7c991532d9bf24bf4038532b80ce43da983c61122d51256321932a81b744cc06d849520164cb49838617203612bc9a553238c1e06ba983d00b1c2637e47f484a308824c8a24acdf9092a4c1c7f4861726a64cca983cdf901b6384c016930722664d0c407879126aa01da9a1d32d1bf2036c709802d0a7a407c30a93530cc14cb69968f4f26864d3c8055343885637e406d8e13005a4c1c899901b00ea1e2c861920f26863fa2907c611241d4d3e215935aa65b4d3c99693538c864d4a996c6190cc24cb4805934f26b711549a9d001203618cc6fc80db1c2600b4983913300ea1e2425a86ad1c42437c7c1869903954cb69968fe9269e37e406d8e13005a4c1c899847700ea1e2c861916b0c1a4d368118727203d4cb630c901b265a4ccc80586612687114c2579000a667115c330532da69e44cc80d8643200212bc8058457147145fe234866e886b0a1418540db9bf2036c0158031265a3d3a06dd357260e44cc80d8df922fe3e0c31a80db0f1201dc21584352002190c16a86611c4218641228f4f2666072a06dd01b0c6a036c7e5930722661ab498f81cb1cf6090412282791c4208a4116805f235145fe06d8fcb22fe4d5c9839133203637e432290df1c424d0c03b878d0fd612d4800845524e6449c33082d71e9e1854194829f203d4d0e322842b086a449c33090011e9e17f430a9273203e0b5c14f81af222f445c19453079bf2014c0278f8321be388206dd17f26ae44cc6fc934301b600ac0218041007e3fa47a78e5109fa1844983930d0412203c13f8791068201dc564805508aa400206dd17f26864d5c89993531ca2036c56484571fd213f4566872b0a254d0e6fc8495a69a11149a840db9bf24d4c728802f26ae44cc1a0827d04fe082411480db1e9e09547c18053268601c206dc34104fe08b49ad917f092a37e49a98e51005e4d5c899827d04fe0824114822101b63d3c73d91011f0609c40299343232e01dc2cd842b09c54d6e6fc93531ca200bc8bf935722660d0413e827f041208a41108f4f01b639ec8808f8304e205ec0299343232e01dc249879f888a3fa206dc2291e9e08246fc802f26ae44cc05e872b203e183c27f82a322ca1e7c06d5353a6a64d6c9ab913304fe27fc6fc82291e9e00c4817820902ea4d5c89983bd02ae39ec028872b203e183c8b287b9061e01dc21584450eea3fa29add17f22664d6a9aec63503954d6e9ab89ff02ae4d6c13f91d3077e06129add3571a6227fc0ab8df9041208a47a78031068209f41d59229030a062415780c3232e16d4082849309c213d47f4935988564c1a9abcdf926ab054477453339bf200c43e1830f00e110d66fc84350862010c7f4530f9bf24bf60a78ee8a2ff402c80d9333261e406c97e901b0c6a44cc8bf8ee8a52b0b745ae517f9f9637e40a7844b13fe22e445b80811bf2014c7e5917f1cf6017c0b1811525294cce99993538792408a999d01b1a6209fc11693531f06191486f9332a6a737e4805935304fe08a47a78031041244cc0298075268737e4018878b21f645943079342a6a737e4220934d26a3185c7f4530f9f06437c97e517d8c6a014c122807522fa072a978c4af203544ce80d92f1226640649a88fb322664064015800d1bf24c3c7c181e103ca3d3c7e58049008a3fa4728930f1f0637e4029814b00e61e2c861853d26871cac80f532b88aa0b52994c14b1bf14c3e86f8e21096a4c3c8005133805600340078df903d207bc7c18fb31e9e01240228fe91ca244cc80084b51c42095c05c51338c0637e422381ef1e9e3ecc0f88fcb03d23e0c6989133252e19447108e7b03b6013c09a8227057201cc0dc878b0c46430c955d2ab203d4bc680d8df91a624bc4709932926563d3c9a8901903d207c421d8f831f963ecc9a19000a6a34cac7a7934f8c324d362158df908724d2e80093478c861982995cdf9085607bc0f090191f064cac800806921ed4cae21c8df8a65337e4995932920324d1c7a781e103d63e0c7e59101265e39ea9a3cdf91a6218640de933f1cf64d247c181e5268e3f2a9a4c06526094d1e6fc9345857e052c728533f9bf204f409a8fcb057e3942994cdf91a6207a40f881ef1f063f2c7d98f4f26524cee9a081db0bbe06f40dd82ad043e43d41b482f722194cae6fc802d1a624cac800933b1c42013c039878b0f264cfc80c81e903e207bc7c18fcb1f663d3c9a1c0690ca2076c9a0c227057206da99fcdf900fe4cfc7a781e11f0601a4987c4b3261d4cfe3218df9005a18640dd8209012a11c499e8fe908ee402c22a8660a67b114c206533b9bf244cc80c8fb321be3e0c0f28fcb26731cb4811513380c637e40f48f8322663eca995cdf91a6212d4710932b203207a40f881ef1f063f2c7d98f4f00c2095c886913505e60bdc2ef9337837a06ec15c9335843e)))) (q (q (ReplayFast.packedGroup 6 0x48ac06d8f831bf238840278789061e1ab44308e1b203218bc227885125524d5c9458fca9c371e3487885d51c2606a40238e21005637e431f861726c2402c9aa84b12002114c74484f521ee108403385191cf604fc2ab4851861e218406d8f831bf218bc227865a8bab06a402380db1f0638846fc85d5203207a43178e1b10a2407c300844f25f1462e8c581ca9c37036c7c18df90baa40643178e2103d210ac21187890d5a013c954830f10c24a2c70d8fcaa4f317ac93c528b81b63e0c3178df903d206a402382dd1cf6196c06085fd0c0a18047a7901f0592142c0df8425205e041270dc0db1f0637e471085d5203218bc0f48423061e21849b245d59c424aac30b9285005506a672881a90baa0ec46fc92bf1f96052406d8f8303ca00bc710804f00e21e343f58e1b1e9e0cb414982a1203e458e31181b89c371e343f58df902920a7419641a98baa39446fc92bf1f96052406d8f8303ca00bc710804f04120e0c7d980710f1643ec0d48f4f0452458a2eace1b0baa39446fc92bf1f96052406d8f83005e3ecc94592b920a106a614e81a8a517386c2fe802b08564a9494290189c3739446fc92bf1f96052406d8f8303ca00bc710804f00e2036c7c1932d203218bc7288df9257e3f2c0a481e5005e38840278789061e1ab44308e1b1cf64a2c7969000a51700ac32480672516196a996d36920163ecc7288df9257e3f2c06d8f8303ca00bc710932d0f121ab413e824126d54cb66fc804f26594dae06d8f831bf20794710804f0396072431d82dd200239ec22a932aa6d337e422592bf1f96036c7c18df903ca39440178e21009e0524038878b26d24064015863f218612c4800930d1fd2493e30b924ea6d337e4728802f01b63e0c95f8fcb03ca3884027814900e20c3c430862f089a196a95fcdf91ca2036c7c18e21009e4ce480c8fb3089e12a43c486ad25c2090495f9022a6cb196c9abc5fd0c0a18047a7901f00924d9a9a8c62526c9036e06d8fb2a66f01149a74e398c2238e2977c5b903154b0e8008e7b0a76148456752ab88a6115c97746cb8d960a42925c03f249549563128049260548be2fe86250c464aac7f45133808a188c16481bca19714c486744258c4a01242084231840e0da206dc23101b50cae3368206846300ac12c864b24d200ac12c864b226a00340eb8df91a6208c480c81f103de3f2c7a782f705e64cda118cdf9005634c499c8fcb03d63d3c0dd81bd044e087c142836907521aaa06dc02b04b2192c7108df901b64064917806900ca075c8008e7b084a08c43c687eb06563f2c19c853b0a4204fc567432b85ae39ec6fc813d25860caa212cdf9085610c49a8866081b700ac3258e211bf2036c118842b0876109480042319bf2013c2118e1304623d3c0188074846300ac12c864b1bf234c41148041226a06ec11880650c4a3f2c73d8fe9027a406e019807681b700ac12c864b1a62036c7a7913503ae003435586a90752178433681bb037a089c8c140db8056192c302901b200201a4945802b04b237e4325860500621e2c87d81af0526036c7e59323203e406c80080690f1a43c40158df9219e1aa428c85f10bc205542ab84f50dd5406e18788611bf210ec8ee40db8f1643ec6fc803110aa082401582590c9634c40eb82f705e61aa413b866d07860da2015c02b24aa44cc6fc8861061e432a015d01b2266495406d901900563d3c30293278c52196a992c02d00e94be608784228ecb095c13c4423805a013c03a402b9bf2406c0158f8300a64be43c486ad01b6406434c92e080574be40158e7b01b6406480d8df91a62019435a8fb320164da47f4804926763f2c0aa876508464c9a3b2c02b1cf60194899901b1a623ecc12b876522194be692a9133245737e4865d35700f100ae92a8df90056384c016913300a24c9480d80db20324be43c491690d5a432c7a78df900a2495480d80db203218a494d813f200248ac211d3691fd211442115369861e218480d80db203218a4899915c88471e3487886250092108c7445367858206f2211c4f524aa108c2ab536580923a229b1c78922d24a6a992d32f00ed4bc6028802d10c20c3c03a50cb81b640643028df900a249540158e13005a406c3149133027e432a952c44f1bf149566fc80db089e4062915c0db2032406c6fc806900c63e0c9b28e208057036c80c8df9089e3ecc6fc802b009e38840298f83009a4a92015d35701b640640158f4f0c0a4d8c80d8629226637e4865c077021f0c3c915402ba26637e492a8e5100563884027929f25e23eca015d2551ca201040ce9363005640041f080db203244cc6fc808100c600a405d9329219601dc3c486ad24c64c9428c8129021e39ea865cdf900a2014c73d8f830252432a92ac02b20024d9c92a8e20a64b018c6fc80b9219e09043289324a4ab01041f0819d00c6020401480c31a6202e41d58fb3242649529b3cfb31bf2013c9b1913300ea4bc6020830f10c24bc29b2c24525c14d8e80d80db203200ac8008df900663fa40188f4f0c4a4be4560c451110d00ae560802b0086010401f8fe91e9e39448998df900aa4d8c187929ca6c7036c80c90231f66180c89987b9264221547e58209079209fa992d2e11f052b0680d8ac126494bc680d80db203218a48998229037617f432d4ac1a036036c80c86291bf2020477492f12016) (ReplayFast.packedGroup 6 0x412a163c0c50051099631d81ca8423030c148420b80c243720d4c0c501f9036e30280310f161e2487d86ad10aa06bc970837503ee02ee317805325c212ac954402b8352036c057802b0d2237e469785d51f06014c05d8f4f00620b1c132806300ea1e2c3c490fb0d5a14cc8de8e130fa24064317860510aa4b8495481af0422082c255c283072e12aa3e8c02b01b609942998063237a384c1638df90baa3e0c02981a901763d3c01880750f16430c064845508a64d4c80545338056036c12e8fb289f30dd414184ad872e07dc255c79b0fa20932132d0010a6600ac06d85d51f060b1c6fc80bb1e9e00c402981a90956099480c8075061e21848ee42658056036c2998265058e37e405d8f4f0baa3e0c0d48d2f08ae3fa431d803100a601d43c58789218643ec356916922d60fd48b281af238a072c20b846709ca13e41ba8283072e07dc2d58efe89574004299802b01b617547c1863b058e37e405d8f4f0062014c0d48d2f201601d48bd84ad09561e2c3c490fb0d5a45a40d791c50396105c774837505060e5c0fb851b0b820d4c52087f50b024662299c0bb1e9e181480c860f26990996299901904ca402c015863f01b617547c182c71bf202ec7a7803100a606a433085fd0c2e3fa403a84c725b21e2a132c02b0c7e036c33085e1213a1aa413284e1240e1e762d987608a6706a416380db01763d3c302853300be39ec3ce900b09ba477423880bb1e9e18141638df9006206a442e92f12186384c8b584931fd11e7605d8f4f0c0a00ac06d85d51f060b1c6fc81a920463ecc12e917b099a08243558b6d0ed609da299c0bb1e9e18146fc80310352036c01585330f6645941048fb304ba09e2299cdf90056036c2ea8f8300a606a4356921925c2021c12080bb0056036c2ea8f83035248647d9808104f209f41c1823c858f036c0158df90856032421c90008193018c41940bb805637e442880bb085620cc800843b203218fc89c40bb81923944899901f1bf200ac06d85d51f06014c05d900110a220cc16390190c0218bc02281a90cb6217486192471fd218940de82bf0e690b1e02281a91bf2114c9a78fe91f96089601981551e7214f2064c85101764004015864901b6433c28c8df90baa3e0c02981a9005e03247f4932900ee13f489b40d9805e4a7c8bb85328193214405d90010056192406d90cf0a3220cc6fc85d51f06014c0d484512016052c94f878d21e24c4c2ac40bb90a200ac06d85d51f0637e46988225203218641638e51005e02ec06480d91cf6388415682c10572407c3ce81bb20ee44147f483df2322485283bcdf9005e014c0d4880f0f224a723cecdf9005e06a406d800f00921e747f44e21817637e41638e51005e089480c861910a200ac06d85d51f0606a40de800f00923fa4395901f0f3b4b9c88240d99bf20b1c728802f0056036c2ea8f830c76014c0d480d8819302ec6fc82c71ca200bc11290190c3200ac31f80db0baa3e0c31d819d00a606a46988011037a0ab416082b9019239ec06cc13520ed032601380c90da617ec3369214817737e41638e51005e089480c86190056036c2ea8f8300a606a46988fcb1c42052403b878b0f3a456c00880bb018e06f40dd818105260e1c06c515b8056036c2ea8f830c7637e402982c71ca200bc0d48fcb029201dc3c49169082e146435691c505ae38844288163026144162809260858f089480c8619005618fc4288df901b617547c18053035201149a781bd1f96388415982c501820b1c3c4930f251601da163c02b01b617547c1863b1bf2014c0d48d310d5a072c1208181246a0da2112cdf9035248ac11282c71ca2011489982bf203e06f4300915a858f0894915802b01b617547c1863b1bf2014c0d4802f00ee1e2c3c486ad0396090416382c1203e180479642c79bf200bc861922f10a2036c0ee81bc844b48ac01580db0baa3e0c31d88511bf2014c0d48d311c424a94728802f00ee1e2c18790c30f3a2184917926f203e4aac3018fe9009206f40dd8293056a0b1c1128181220908966fc802f01b634c4884818101760366774836901b208940b58e12a55706a46fc922b1c424a94728802f1e5944160078087220a06f2952c8510352036c6fc91330182407c3008f2d251700cc0168fe91c260204884522b9bf248ac97e8fcaa45737e49a28133266239ec91593291ca148ae4288df90056036c2ea8f8300a606a402280c1037a17f43de48519bf2036c02f8e7b265e21428adc6251fd200cc796505b897a1e0441d48518056036c2ea8f8300c6400431d8df900be39ec42890190876456c001905aa2b737e421d863b00a606a483bd36300ed388601580db0baa3e0c73d8df9102a3f2a428c02b01b617547c180632002017c73d800d035218640de8293267e21447e5885905ba456a428c00d0c32036c02f8e7b037a4cfc06d805f00c606a419f92c28353036c01585d503523e0a2eac06120ed06a66fc81e503d23f2c99c901881b737e406d8f83035217540f08851008a3d3a70dc30f10c221fe317865a8f3f21fc0e545d581b63e0c2ea8fe90f3e37e4710804f006601d418788611c3640643c590c30a7a4d3270dc62f22b91e7e6fc879f0bab06a402385d510a306a406d8f831bf207840f281e91e9e3f2c9a790188bab17547098e1b20324d84805935510a1386e6fc844f10a3)) (q (ReplayFast.packedGroup 6 0x52861d7818aa93f0c6c1dd50f3a1e61d42a4ec39525e1526e2dd83af0ec115a6233858b0ad14db62b585730dce4db2a4cc11d074e0c1aa4bc59502e14e1e0238509270d52562d0817ca43f0ebc90f4233808208cc0df5493891612642bf549180660bbe3018f2d0c5a180c8ee803310ba216c861916907ea1514a2442ed85de0d2c176548f869220eaa46c0310c0a3cb2a45c0c30d954b8602992e09c73430c87d8e38a5a7011c9695489807a18441fa527f83ce49faa43c6490d49521615181aea9070034876548185ba0732a3fc4910d0951ee308803d28f5462e31d805d0d5a462aa3ec03d0c2245928c4c01d231151ee8b590b722c950fe22b943ea4074c840a492030f712c260a58b088fa318443e853218c224c82a3cd479140a034c50e547981ae03544fe54778c0645aaa3ac45128e543368668746a8e71244860546d808251b2a38c04527891fbe02493c4885310a43f7546f8c960964924546d8c3e08cc0dd546b8c264d1aa23c6470d514f1611593c4a6cf188c9b3450b8a16511a927c643249d45e68bc9164a8d3078403a546785f24432a32d367037a0afc28854638b2a0dfc3a3513180d244c2a30c6492491517e3828534902b10e440a545d827e14846fc545b8c8a4832a2cc12528af1c3418540cfa186002c06783f0a8ab052414e8af2a29f453c816545386660b3aa0fc045283d514628c9448a89f18fc35248ed91da1504472544d89f62572947c30f10c24a3aa25c04723c9512602a8416a88f0b24082544587be0f8422f543f8c3a50faa21c62b0cb551060d98234a87f1244206543b80aa07aca1d543d83ca50ee0aa8076a8730b7c5a954378a3e37e23dac7b5035950d68b7916aa463014409a92308eef147c3bb9232a4ab19440349254a8670b040dc5431812205c2a17c3e507c214daa16c61d0c361432a15c5b90e1a04bc29c54298e7e19ac2bf54278b3e0224040857f06b605f2a12c58922b54c2e07d930aa847064c0ca89fca84304a40968028a83f0b249fe541d87be0f8c24f541b8b0a1202a0cc3a70b7204bc0c4541788c6116c32190cea82b0e9c08e8184a82716e408f8186a82316e408f8188a81f0e6c34f9052a81b0e9c0958184a817027c0bf421d8af215d429c4219843a0d1c10c540989c2128a21fc441087e37d2a03cfe11bae11347f254058b223e0c9d0540381d60b42a00c36f27454ffe6c68f4503d23c0a9fec623037d4fee1d6826f8e0a16dc3b0426b84de0d7c13553f981da49aa9e3c389278d4fde2728838a7eb4e143a353f381da143a9f8c12302c14fbe33e93ed898e4e629f5c5b30ece4fa61d68762a7cf166c83253e5a0621d429f1c3a30ed64f3a3ebc7df0fad4f8632781d6a7bf1b6c15453dd873e09e29edd39d0ba24f662cc84dca7af0e7c1c293d586821db41e753a786824e9a9e9c76d0b994f462cd876b27954f3e1c0833b079d4f36030910ca79716cc2e653c98d22453281ec69520794f1e075817690cf19e42698866a78b187c0dd47d5849a1f5425e5329819a4ca27f4c37b1fd21b6c3d7889927414f0e2c88746a7830e041e753bfa33e1d523adc76b0eb54ec604693b0a77b0cf41e753bb80ca44329dcc61f03714ede3838760a76b165c80053b3834e085c1a882a6a76303340bb53afa0d64eb644693aba0824ea61cc934ca74f0e141e753a5869a4d329d1c1f704354e8633f85910e914e7e33d9398a73b16cc3b385cca2a716448a9539b8e4614ea240c46709014e661ca86950b5e219a9cbc747238f471c4465395876a1fec8e3d041269907460e891c6a7271b5482c5391872a1d429c7c32122d94d362d7934ca3fb0d048fe538d86f21b6c3a2538b86420ed29c4c285059d4e1e30e8e88a70b1fd444b5383a0f21d129c0c28326dd4dfe1da937d8f0e1d1a9bdc69510cd4de63a393778ff211f29bac2eb26e7467c3a8537188ce11f29b7c6db21494db60798510a6d7166c86c817b007e025c06e8028a14b0de48528744a6d3188420653658c96075a9b1c88d104612f29abd0410ea54d562d985caa6a713b4065534f83c23d6a9a6c6950ea54d168218744a67f0d041e5533986fe16543388746a66303ac167532f90d61afa80fc38304e6407a996c4e90a6d4ca636a82ce85d3070c174531388ce12f2987d22709494bf606682d0a5f303cc16752f18d2e219a79cc5e31e714b9e1a083d2a5b31db4961c4dd0ba140f681e87528fcb1f4c3f252bf8db642943a352bb8ed20f42433c8670ea54ae632392baa5570e7419b83caa54b16d482a529da3be085a3f8c28303861fc4945c7d3049149861ce8337079d48d63268420904f209c25b522f8eda0f42915c5af242b119c89b517b8d3e1d4a8adc0d102dd429685282a8a26f1d4c41384bca1bb13a428650b386be08da83bc08d02e5412e07c817aa0471fd4452501f873e0f4280cc6f30ea1402e3b68fe6a00316c42e64fe986ea162c04880d702e53f9e2cb85cc9f97424c3a84fb3a13a4a12414c64503ad1f563ea88288ff31fe444b4f83912a207c2404f4f87ce11f279cc5f10d093ba602281b69cf718640dc4e51837206dc2ef800d226938862cd817c9c27019c8774df980a610e431d807722e6105a698c14d09fa00ec85983f49a5f4c8c14f911690a3185430b8fe68fa3052499087b58f6a01e2299c03d264642dc29e44ab80be) (q (ReplayFast.packedGroup 6 0x187ca955517aa2e0da2171c39b0f9e0b8ab00c395077157fe3b494d6abfb0e5c3ac55fb87461da49e755f98f0e0ee2afbc27b0ede3ac2afac78720b157ce23a9306abe30e840c555ef8b3a127aae9c5b9025e06323b9c77300ed56fe0f68f5a9b431ebcae94d99ab7e0c2a6bfcd991afe07b46d055bb8af615c42874eb7ab7635b474a81e91d6d579e2dd9072ab8318fcae0534fabce3c449a78db2abcf579c0f481ef1ded44de2d79136abdb0a141d28368abd7163c1b880d302dd57a626f8ea6824304840e850b3a1660f327aecdbb1eba078478d55e79b02078c6cb55a5870e06ccad255e58bda17cc35255e387420f3aaf0c64b0d4d577e2dc812d031957762ba80970115576e1bf903a8da713bc37f86e10da557660ea94ecabaf02b439194ecabab0a1418355b5811a56d2ae9c8990e9157460c4805f0315573e1c380f5013a05daae6c88d2b97410480c55c98ae60622ae3d1bd0309571660c8ccb03e2334aae1cccb196a079460c55c18c82443aacdd59b1b5156fe3278061226956f6ade81eb03ca39faadecd6903be359aaddd5bb03ce07946ba55bb9d3607c46b455b985660da2adbcf6b1b5207ac78355b58f06525aad9c2850e0e0c22ad8c7e305d956be032908aab5b0044098554f8b76553aad5c42b0cb5548e1d69522ab5313ec7de55a78756419aad2c09d0469568e386812f061553ae2cf94eaab430ee43fd904122f5567e2c884790e8d56769f090c9221a019429d559b9b2a078c6fa5589850a55a4787873d2b1156661b89032aa3f0334a8f5597848e0d441735595a30a1b72ac9c25d111122462dd83af1121564614380c10595563e1b98744ab1b1c5c887558b8b5a52faac4c2851e1e0e9439f81d2ab0f047c0ae55858dce03cc16855838c8e1c62a91c6a30d42548aac0c64f29d955fe046823caafb0d7c11e517b8b5e45eaabdc0430a1d55661d785bb2ab155e602f815aaaef537445355758246106c29d55738ada15e4253557181e60a1c9a9556f834654a2831c38707564f1c8318097013a15ac2b888432ac600a2ab6c88f292d55ae1b99032aa6f1cfca9b5569870e06d437282cc85c70b8c1244f3f82363cfaa90c0a32a41559e3389060a9b30ebca6c5353822a4d4aab2c4e923e1558e1439066aabb16541bf955d02dd54c605b9530aac306cc07782d0a81703d4a05555f83863a52aaec88f20b1556e3e687aaaab355549e355578366465aaaac18b010253faaa9c1b5047955462dd9054aa9f0da40c5954d810e53faaa5c0e301ea00a2aa4c7fd077546fe1c491beaa8f1de41385545a8420622aa1c08d2801550623594fe912322440309298a4d3177c934553f80ca0632a9ec08d292d54ee325953980ca44d2a9bc1ff06d154d61b1835925ad54ce1b18359059954c605a8028aa5f1184248845eaa5b062483a81308da70a2436955278cbe549a214c429220954ae16682cf008a06ea5d1c67b174522263828888aa530a1c014532fa65e1ffaa93c6e50e6954963728730aa470e1c8339089051217eaa68c59d07f2534428655218b4205faa8fc6d505a5538e07994ca8e2b1c54a71504b8b420e24825884b02f6210c2eb951d81c600a2a8dd2530a215466134950d04d9545e234846b040d54561008270aa27010c231550b82f6542c0be52d7a1124b5c1b4551180824c5aa82c3932a09543e031845eaa1b01843bc550b807e02a2a84c17d02f600fc8dd5507a0f60eeaa82c3911765540e1448368a98f531c169550186d242240ff85faa9e30e1ca7854ff8312062c02f80b8a9fb16ac25e54fb870e0ab499a54f980861042a7bc01f026153d624b84dea9e7526ca2380aca9e308dca77c2ad06d153b62dd83af221d53ae07c817ea9d3410ca73c3732785539635185faa9c71c442fd54af8b3e52baa70c1ff22fd537e1c8907ca9bb1e141db54dba0b2033436a8512a9b302bc94c54d78e0e526aa6ac7cd28014bde02092f6a9a70e2482554d18af2127a9e1c6792785533e0798512a99b03e4a65c3f90a25532619383ba83a717ec38081d30611531e1b1823ca98b08e411e81fb04f91c06380870b0bf54b7e14292dea9870e240bd54c187364bc2a48c42f29212c262228b08a87b014ca1e543b887250ea06cc44301b14c563089314900b110c402527f888649fa2ebc00f0bad514e3739452a97f0e6c8bd54a78b3e529aa5ec601288552163079484a84b13a49f9541b898a506a999c19128494cc61c49330a2b70ddc8ad44a9889e12a2986c6172665483e01a920e85eb00ec9864167818e0bd205fc167017d1e660b38798a9770deca18501987324062a4bc37f292d4c1e01e930684cb017413254338c4650ca428c61310a14e362c6938ca48f1114923510580764412865c64921954e861be93a0a097167c8255213807e484aa5cc3a12399458683c9160a96f0e141de42338c3e08caa45c2b729154b4e31092d2a5f7012497d442780d2109a8afc04922bd218e1d1914110c61d82a5ac3a1282152ce26985c2a863164ca1854b18b6a17329bdc5a9099a4deaa57c17b02fa020486a54ad81ee05faa29c28501f2514a994c37f0b2a1ea4821816f26524162a55c58d01a60dfc0b750198b5a4062a54c5b307521d82a53c0f9294b1b9c288536b87164daaa51c3a7050a047419885658e0e0c2a171d0410ea61d3c2b282e30eb1) (ReplayFast.packedGroup 6 0x5c4e0c888b4ae2335ac75481e91d252a5e54b8a0aae1f0554564570daa9605eab85c1a1046d58061b99600ae13187c34657078aa61534507570594125c0e2a78a8ca6e7151c508531989e24c625f5c6150c320b32581c6171d110bc61cc937305e12c065818b010a922faa581c54f0a822c0aafcc3952bf1531e02494c6ae030e24ab782cf059a0674aa556ff8b42127ab04c67f03ee5822938c28724e14c661439318adfb4bec28a55019512064c51154f9946e53be0c98a16a58353b41d78f63a2320622790c3872a013c0630e84089df31874a7c471187521c441464b9988f62e626e1c2b929dd360e39d8285258135fe6e18ef91b06078c0f78d7e9df3370c0f881e71afd360e6c181e91df1370e7808dc303be07ac6bf4dc39ec607846e14f019e423c040f28d8aa847508c51081911411531e1c38043008e531a7add6fd1eaa3d6c0f88d96adfb5bf46d981e71b555bf60f481e51f115bee08f8536abab017c03095d4adf3077c74056b5ad6a143aa94d0892a520da2b7bc787077557e61b995f92b1d5bd6193831d1469595e6d5814b1c7d2a5e2a78a96a9ef005ca7b54058cfe0df4a0253a38dbe595a3e5d3a30f9652faa18c0910cfa50c2b6dd6db03195bce0d38e36ade3434c0b156ef8cfa024410c47e58fca4b32b76d4bf2dd7424c9e156e9a1261d1ab73c2830f355b968f38ee902ed5b8e30990a6a84b167ca1252038066480ab70c59f02f95b7e30f81beadbb457c0df861f093d5b6e1808368adb3167c2875629813a03a40bb5229875e535c137813086030c04b1447e5a9360e14af183af0b76062417e95d1254202b439d962906d20cac914817704de444a176c1c304961f941764d558db6035c6aa5617801e585ab6bc45f09c1511ea989446adab574c13d5299875e543494c5629818e1b3e3678290a33f574c97342e987321bccb14919f05d15b4e1b79394ada30dcc9ca56cf8c361baab5fc5a101d25afa401c803203148561cc85af0d2a4852b66c373062a4e34b65c78722d95b261c195e2a09b413412556c78dce4be2aa2c5b92a8954861c59520acfb59f414854ad8b3e0e2c04e94acad8b0d04af156c383c63792b60c3992c51557e18b955ea7bb4f741e747dd8fba07d43e68216a933526412b941485530db415456bf813e05e2b5ec11d02b95aee3fd96b9a0825942b5bc3730e8d5ad602191baad671bfc27785348d9b193436655418aea55023cdc1f706ea1e6a966c38525991d261bc8748ad63410c9e14297a17e1e6c14b8216a01f137c33c900f2d5f4034928d09d24a12e8e33c8ba2aa0f0c8ca83915aad5b4a1c2bc96a2ad570224b5156679d0640eeb33903aad47167425396a30949584e30f8684848f0d441409613048d5aa600f801901715a9e3829210ad4b1c1c88756a387f21382b50c31905d512362ce857f091a145238bc71724215a7e01f80fc8da31b442788290851b0a341845081872a42029dfc399277e0bc2b4ec50f0a221b8c206569b89c23b8ab17c3ab0bde17d4352962e851f0a3c1b45699803e00440535697803e029ab4ac6db0b1a0354852569386320a92b14c5ad2c5159de81d9059019a59dab48c37927855a3eb31888f27195a362dc9210ad170c8c95b915aad1359aca6e5687a2521cda99fc3a1267d5a1634a869917915a0e08591a0ad030a2c1854299911a1e9c1bb903b05324162107c20f0eb159fe21c863b20a159f684f8270aba702b412e92a0ab1b0ea4ac6555b8c8617ea62bcc570f35492e1d395d29e3f00fc78f924aa8634e8caad9430acf70ea438396798ed21d82b3bc6d5209159ae1bf966aaceb097413d567386d20cae130832aa3430e6437991a120313666a0a811d1b325262b38c619037959be1288f42849f1a5c7e7424b849e0d34125566d8e1a049489591310a7559ae3d4904320760a8482c53df81ae4f7ab34c6e30dbe5392b33c2a320b159963718738acc70ddc2c780d702dd4dbe2ca80d726dd1df61bf85950f52410c3be56619e124ee47c5477da92e1df43a347038e061982b2fc115052159763208718acb701249805659873e09cc1e656578dc617ea6d0c59506fe3684a4b56558042004c053565387ca0f7c2865651872a4d32b27c36f042d539635094e4ab5b5924ad680a884370dbc10d564da2b258b2b25c2cf008a0b32b24c017001a02a2b23c023002a0292b21d2a10756590c1e856458b3a129c2bc8514ac870974056447f88fe1fe48a953978b1a4e5ab20c5ed0c8e5454014563f83ce36a2b1ec41908c158ee100809924390ece1c883b2a5fb1b5497e56398c321854168563789d258d61fc90d0ac6704ac0e856318c361a1ab17c1a1033e09a2b16c2cb2c2206eab15c61f0d0d58a6379875483a70a1437286e103a5493639f924cac4f13a4b12c59d07f21432b11c5e90d0d588609581270051587e883806504cd58762ce9048aa071cf4a81561b807e0104168510784da099c6bac64b0ef135a62ce91069acf35d46b481e31acd58661d79554ac2f003405c432b810e0caaa05c5a10712502ab0ac36f0771584e0e08306aa3b534c1c485a125ca212c2eb951d2985568e1d395a2ac0b1b9c2cf9604a76f0ea49db56118596188c167560f8d163aaab06c3a70611582e1c480f505a201040bb560986fa086cb03d1df0e914bae14292eaac0b03e48245603859a))))) (q (q (q (ReplayFast.packedGroup 6 0x19e43399307100e1dc434986a51f9d071e4dd8b65179a26e45eb83171f7a3f447e68f29216e1b5c33c867317ca2f8c983859d100e14343b884e9038e1c6494c8f6a95732a2414985fd0dda2c9c59a8b4116320c9c57d870d0e0e0a145858b0d2ad20b341ca85ad15ba0e243a8867b1572227c821946296331bb45648b5d0e1a1c1c1428b6b16de0b348b78389031e2c625a0c31b063a2b2259acfbd1f9a3ca433c867b007a50d2593c2d1019a5c8c2f085e70bca178c06f940301de561459382d728221c64950944701592c9e5ec8b9d168219ec5fc8b27166a0a14ab44bf98b0e40a40c98bdf8f522f6e424902c9683161c1b9874716ea225c5a0878320512e765ef8bf9050a2dd4ab4867b17392f66376928d0e1a1c145ed8be116ea19e45ec92232587130c84d528d8bc2179c2f2928d0b661d8ca2394a0a51b178cbb3516f872a16b48a0d3e52c0143ce2cc939ca1bb16642e650b7ab523f42859c4451b91371e2ce84a69b7b36f427d8dc6a023165c2864fe183be367a78fcf1f1bad3f167e28d9503be37227e2d5b71bae109c2168de29e770e14b704e7d8af215bc2864da9abc60f4c1c1827896eb4f448104b1d963a36346e281df1b452c7658e81eb03ca3c0a58ecf2303c23d9254ac1531aed1eae0f58f12849f1eac30986190e4a1c845ba87210e4a197c320871d0bfa178c30c86130c2e1eac54a86550bc2093cb648b1c96974a342ab4b1d8cf62c745a58a4c96a316a48794b4b8cf629542a3854d14a25d6c52943ef8b3a1432127c67b049e0fbc5a58a0087df19ec526424f8cf61bb473e8da9049e2a6c54b975b26e5093e73e827308e2488c5a886a909863cec1f7815514be093c54e4f3ba1362c326d4c2731b52111478fcf3103d63ef254ac6170c32197c2fe87250e3a1c8454a8f1e87df375c6ca8dc91bfa00f427d83ef064a45ba6d4cdd71b2a372421681df1bc644c46d44a958cf619e496184e315462a540898fe120223cec01e84fb22de0fda54ac4d515293cee0899011053e3f1278fc7210e4a186430987ab16eb37ec7a881eb1f992d3e213870d24e51ede27d8f3a8f570ec430b86130c32197c2f085e30e4a1c743208721169e1eac5ba87b7163b16648fe82792eba4f3c80085cd073e2c742ba93a7094e3c7c0b147b78f6e19ec5a28b4b157d2dd65a7859907062d445ba83ce9cfb0e0c8594b75873a5d7a5a8c3830746452c1e682730d512d2e5a58155088a3ef25a5cdd71b9210b40a08de32232359258ed39d24c21c623d5c6550e42190438e87250bc6178432f86190c26185c5a78a410f56153c27a854d159252d4b9447ab87621edc33d8a4116960e0c859858704e6502404680a316ea1674289850d019a15cc2bc84e92bde130c3d5854714711eae58e8b5106fe05cc3d5886b0d7e1a4434b914117012dd65b49727296a5cda5a5cb451692151c2ce90dd16952dce85b83f6969f2d3c5b9867907621ede8108fcd1ea23fac14f803d0a6610b499190030f6e44643f58e7d02820cb25b9cb6716ea154c2a38acb296a2dca9e8c4fb1fd52d3ebb2975d27a24f3cbb18b5716e21b6c810867b168e0e0c80f93d5169e0e8c5bb86a70d2e4092bb1d75d279e5d8c5ac86791f9a3d4414f9020a7a32d9c5b494b527a25d9e9528718a7a30e8c9f193d1079e2d5458c83831fd22d12bb2d76516ce19e47f58fcd1ea214cc8105765aeba28ecbb18acd0cf23bac0a98fccaec70fa433c8feaa79f5c8c9e757618b2e4372baec5972eb95d7e8008718a447166491185c8aebb14342b985ccaeb7167486e5545874255128b0c36d0cf64582b78c597209150b6007800d2de1199ea1686850e7e199ab41c2832d055d662d48373072a170c4238849109e4104821878527221d141db86ed0daa0c4c39a52f9850a0cc497c5757875616ec9508189022a54c2baac3730cf64df4b0a5753872a4e52ba8c31507695d3e3218420ae9b506450f574b8cba11628d2c1f7234a52faba4c37702dd5d1e0309128ae8b06dc0dc800d0bbe1de2ba1c785077556ce19995b2a7e7167c9f9548d83de5232a66c6e7299950ee018943aa6a703849a9517b873645eaa29c38928a55d062cb94b0a90b00e4a42533386ee4cca865c067219502ee0f480ba81b707a406d47bd80ba1ef2067c3d7019d1fc61cb87f0a4eb017c93a53f586e64fd29d9c375276543362c390ccae7f0e24aa5956f05a55cf61cc8bacae5f0dc4b97573b8e1a14d2163c6e72ca64c2c96582c70a255ce61ca839307222ed2b9bd7370aa6153c5b45737959a15345645735a6b60b2ab99c12524d95cc6b9889d50a82273aac2c33f2b095cc62a3854d13d907660cf81d8ae5f4adc0b8531981be4c62b96cdad1eae07947c25329911e454a81fd329292e0d8c81f57079092170a77cc6510bf5127624e8ef8a6e74dcc505854915312a5eb838a96ae5728f42a789fe9eef075429a466f83de07847bb4205840a19bab94d72716d215045b557278a9a151c5bc54c7a98e102ab92c5790ade1442879d0f30b855c8e1ae835505995c862d4839522a15c7e00f801101515c7606280feae170674b85571b915a06544695557870e08dcaab823aae334d3c6e18cd3183207a465a5717872a1e82b0dd61b232d4dce2a99372a31b0e048c65715810e0da2143c011050e039cb1654eb871253aa938c4ed24e1) (ReplayFast.packedGroup 6 0x1cec8938269169a570c3968ce0969b2dbc34b8b4caebf18649428cd92e475d7426e4d319a62500e84d8c189a63309460e86091a62500c6148c1d0c32104c004873f0e7a15dc2b8857b033a1bb4286853509f6147c5fb89ed294b19742fd4d31983a00248998c0f0e561c7460d8c2b0a3e34c257ec73f0d090026b91975f1ee21904322965b052610ac9a880090aee0d841b2857b294a4cdc07983090a6a5d8c57e843918552bf621c8c131836305c28f815305be2bf2bb1cc1f1a1e321c65d8ce502a21e8abafc0091fd95d762be857121362cd4253575b8afa15c4250946d093d52962b8857b29495c8eb9180092eb3308c21c8d06ae4700242278437183d42cea118a131522063c515487190ea4302004d0b32e4659e41f0842b0e7e15f42bb8571033a113c67c86252cb6430477c86cd197e349cb9b87ef10ea3484004860710e23492b9bd67919a521d62be85710fde2e742524009889e59e4b918cf91ee21924691857707c206742b8873f0afa18943668d271df232fc31392fb041210ac9a890c12cb651d44438d211872198c43880091a4921c614991330582318c674879582961e8a004c02d033613d423882930d861b7443888750ee21e540048094ae4f426c66650b3ae4630747b88649184e10acb3c8c230d6a30847b88649184e4bec312967918460d9c1ad9475110e42cc11d5723888659e42228c22acf3067430c93e4ac571cfc39d86b10d4a3362af2c6a51a553be639f873d07c23be2af1c73b0d4956de2c39758ab53349c38d8d289ccb1cfc39d8e64aab71ad466c4233859208caa91c73d0e76193c1828718a943054463f547b8892308291cc603088e48e2a34d0ab10fd511e3918d28a21312d4624805f018244240988081026630e401686992cfd50d625a8c4900a6318c94f878902c649d2a04c14f1919500e615872118594f9639f873d07c2556a9f0c5ff1e594f4612e86aaa79f017c3de450b8092142a94cd0b3184d46167b8862507be1cfc2be85770ae206743668649230a34dc358802aa30b3dc432491851a56330c2ff8053089e1bda8c2c62507ce1ac435a91851a2e496456087c318760c3c016844f2879311621d80530e76216c43086ad22d20c3c0e58417048214643558ced096a311493a813300f11e7e313873b213633ac3588ced2442216c356879e977f1a545df528d8e765792911c6b119d9461e23d916aa30b32f465c8cbb28ea33028b7c0530ded426e39f909aa16f1cfc39d9486a1671cfc3588c25213708acb15501b888e406a812cd03086230b27f6cfed183a10e467a4fed885a111460f4feb8e1214d27e8c437088633d27e7c57706c206227e2cce500ba32da7e0ccbd00ba34127deccd90d6a3342357c6470d5d3dc639f873d033a0f7c31285fa9e6318b43178cba9e4f341c67c843118453c7e301860119fd3c769a884d708493a5631096f09cff53dca7f4e7389a619e48664e478c0610bc8ee4e4389f6183436e4e1d856608426fec619045606e26cac3c904ed2fe66b381ef03d239fa5fac6970f412f961be867b21992c9e39d9522838f071c5934be38ffa2f663d4904320da4162585c3a32cf121ce2da83a103112196019860907e906c601c860f0361176e97985210bb6155c36e887310611fa61c390672a6e1aa23f3c2dd06521f9c3f486ad10c91fa63f487e710e61ab4585452f8a5e48d25eac7211e352f4e2158bcd93a22c9a5e5d5b703ca077c6ca4b9f806251a25cec22925f52dce0168072968304fc2908556966b08a4a88482d905a14a2593c6410cc12c661cf93c0961b18ec8c34b0b8dba176c98f4ab9848209924e8c9d1038e185c30986190cbe17f4392871d0e422ae257dd185035d2ae655c8dfb088a3faa55ccab9087211147de81551fb63fb47989119006239cc69782d705ba49cc7b84ab98cf619e46ca8dfd1bae13eca3e803d16e527460e386170c32197c39286410e42274478f8445085a3f146ca870d03be56dc6f180690ef127460e386170e4a1c848598fbc93730a8c721474f9d063a540f08d6c8d2700f40d8424f875e0622110cf2709f63c720e3c24f0c2e184c30c865f0bfa1c9438e86410e42195455c81c704421a4c5aa8b3506362f2a349c2210e42190438e87250cbe18643098617049e195455c81c70d262d7418a8fbd1f9a3ca433c867b28f51a4e11087210c821c74392865f0c32184c30b824f0caa2ae40e383211f1a3ca4349822d1ed51a4ea86927327c238747e08259096a3f3a116c1e11b91088639086410e3a1c9432f86190c26185c12786551572071c2f385e50bfa1bb438383a713721a4c5b783211f1a3f447e68cf31e5242dc33c867b05462fec5fa8b9f1c8e39f42ce84a70a1a00fc110822d04fa15cc06295312db51a4e32a86ed0e421c7439285fd0cbe186430986170c82093c55c81c70e1a1c1c4dc8373072a2bec5b589d113a60c849c58fbd1fa23f3479487fb0dae19e43399041260e1d3c40386930ee12bee39086410e3a1c9432f86190c26185c12786551572071c1ca86ed0bfa1c1c4dc83730b5a4e4444f88a720861e149c693c327162da45b3975d0b3a2db428685490ae6415456449b997aa2d5459a832715e64a945e984cd2135071e2f185fd179a071c38385e10bfa26e45f3909d0d2a3d4c14f902493732f9c4dd89b91f7a3f447e68f290dae)) (q (ReplayFast.packedGroup 6 0xca60af8cf7000a12bc2588cfd188e175465c81e918390b1e3428cfa800b057c002975b0e7e0b1cb098cfa858f057c0028cf7058e1adc67c42c78c32057c0028cf70e7e1cf40ce86b319fa18fc94685fa800b057cbad80090e7e1cf40ce82c712ae1864002847518762d9a002c9570c320b1c19480cd02be5d6c004819d12b256ec39e86eb0e3a1cac1498d1d19ce13f40024959819a1cfc39e85710af6145468d8c2f0cf230ea4abc2c7065203340af975b0ae215ec4ab86230a2a256435b8d1b0a022fea4accd131a4a11d42808b7092af0b1c30483290076057cbad83d900121cfc39e873b033a255c689847512b625645bb916b0ce617ec40386b30c4e1ab469187712302191c65f8d270dde47124abc2c70d6e0b1c304815f00122c2497b8c3712ae2732584c15f19a10b1e0af975b0e7e0b1c22ed6131a2d0b1e19480cd02be104c004873f0e7a0674add845d0c4613f45b4895d058d117619480cd2b76057c209800908ba195422c84fd16d1117619480cd2b76057cbad841300122c2422e850116d211641f68b80961303341ad8571011a11dc0bf8b711636140406b80d31a4a2d5c565833f1611255e861885d1c8d0ca62b8857b12ae44cc286832888bb34b4a368c3e8653255c022815f2eb6104c0048329168a30dc62a845d16ce11ec68b93c519a131568998d1b00121cfc39e819d0c32315468b847b187630ba62ac61915f930ee4ad94a4968b057ca368d17168a3342617c4fb16d12d160af975b0826002497b82290c3211745b3867f16892fee33c8b70939b00dc8c343ed8e7e584a194c95702be5d6c4e6847508ee0fb41944b818c321cfc39e819d1a5a51342fd863f16bf12bc69543ed8c320fb4a3692f719a90fb630c873f0d0a30ea194c47708ea00241948b5f16d20fac1f68b8118720bbc6054b81a8da33ac6908c251a6232425afc15f08261162194d13302be104c004934b057e187c1948d2c961333bc4ad873f0e7a0d841b2819d0c3217ec32286410612331469d82df16bd27360af975b12b600245b384130e7e1cf40ce84590c3252924abc15f2eb6104c0048c6112ae116c5b3495788ea11dc632946d185d0ca622c976e858f5d2c2fd415f80121cf40af89cd0c5a0b1c31191332b761bac16083290c061e9462d895718d61c6c636495788261cfc39e85770e7615ec376851f2ed614d44b08b8118aa460434a8c6686530b1c311873d226656ec37582c106b600240af8c5d19c6053414989cd0c5a15c4642817b2e4e33ec910885f0fd643c419694ef1a06156438d851f1a010b1e4e6862d02be0b1c20980090e7a15c439d857b033a143478f8bfb19fe196c42d885f22d21fac58484ff18ba117c60e976f0df6512414982bf1a0214642a28ce312ae0ca42ef919a961315ec2b8850d16112fee4e6815f29222fec27d8c2897f715ec2b8850d02be0b1c2098b0980122c224e6c15f058e104c00485710af633e44e6850d1a4a13ec584c45f16d1273616380090e7a188c89995bb0dd60a4c16095a882bf0b1c20980090e7a117c4e68cf9184601545fd8623226656ec63186eb1612052c27e82c102be1ddc6748d2703ca075465f4bfb858e273467c8c230066002469284fb248e201c405880f22d243c43c886fb1682349c63b81d5197e50f4a238ce8939b273460e81e919723334bb3909b19fa1ac467d49cdaeea0b1c39e9777139a2e6e3119133058256ec37549cd858e104c22f97752eee15c42bd850d139a19c430f909b2696500c39d8c591612052c1a088051e7a33824e6c57b0ae21434163841308be18b4bba977707b200245cd8cdb19aa13ec4e68c190c06491c6708673100e1c8c3b886c319b92e6e2bd85710a1a0b1c209845f00121cec5cd8d2d184a13ec0f48bfb19825d9c639c6951a552e6e2bd85710a1a0b1c209845f2eea5ddcbaf8b9b18e630a25cdc0090afa15c427d867b0cf22e6cbb48bf2aebf5d9c94c86b12ece34e4391975eaeef571460d909b03d25c8c65b86b12ece33b2bbac62d058e104c22f80090afa15c418981f103ce571460e8c172806426cbba862322664bdcadd8c0f094e302c27e847b17e55dd660e8313185213ec9798c1103aa1cd2bb9c71b199156a667c8c6319d213f4ad48005829a147c0028776800f147c0038776a5e7050497957718c9e079465f49578d5a1cfc39e873b12ae2dbc2fd864f0c8e32e467e869f04c95dbe5b486db16a95db618481e522cd5dae02e86f6aed308a425357678e7e1cecaf0c2592bc1500ea018c24a69701149a5572399d607c461255e59a42426c6694d3183e200cc0a78f2c98e707a466245db89f619e44f042c7ae4657942ed8577082615ec37685350c321cfc39e8571033a19742fd918900460054b3882c7199a147c4f684fd09f631648998cda8bb75794b918d310c32002439f873d0ae2067432e85fb2312008c00a9671058e33341498cdd0e3a1c942ed81d519b6570ca2645dbaece336c63981550c1a13ec2ed576799de31d430684fb027e176a92cc1e524b15d7e0048cfd1a5634dc01986090df6204c861853d05ea34d48998c66abcb5d7484d97230c321cfc39e8571033a19742fd918900460054b3882c72ebe1a54af297658cf2237aaf2c73f0e765792bafc73b13d227d433c8cfb09fa13ec63291331a595c8ebaf97230c324a14004836706c2) (q (ReplayFast.packedGroup 6 0x305c6158c1f05be147c5ee4afd8c8a19043db81e500aa331c0aa877695730d6c1b282cf01e633a4611815515925dc48904875884a21d466849579a321ac468b87ef19a121c61bf907d28c51bde684851f0055188e2e5876e88bb342c28f8d368853333c28f8cdc858f1b0c91991950db9057e214800502be0b1c22e96792e6e1fbc69042c7800a057c21482c71a121fbc66742c7858e130c002862310ea255c21242c7858e057c37b9737199d1bde163815f199e188e0028f710c92556a163c15f08520014312819d0fde34246128ceb2cf23be469081f12309057e21484c3000a3dc4209815f10e21fbc5af863f08c1057e39f800507be1cf4312815f23023dc4322955b058d057e60c8055085200147b8965b00121cec66a8cb528da30c4016815f19a6556c31180750f121ab455c86aa82bf18fc0af442988521bdc00284291ee259e431f8c1f095e309a4add1212cb510a60028f710d6e10a43598cd30c7e3362214c4c3000a596c1498f7110e221d421289570d66256423086490851256631f86410c8a34dc6768cc302aa1e8a4abc0050c4a01242b8857b28c9188e1b383612e325712214c6b70d66348a1f6cd07058f12bc691415f895e336201bc6b11a15001600280372cf2333c01b80052cf2057c261975b0e7e1cec4ab8d090d6610a201bc15f000a00dc68383ed0d6e342201bc2c7006d0fb60af84c32eb60fb2163c3e102be130cbad873f0e7a15c42bd819d058e256467c8d2308ea19242fd86231a4a143427d84c30aee15c464685cb0b822ffa4acc6b702bd1bde35b8c22858f1acc0afc0050dee057c6119679183d057e37b800502be341c163872d1a210b1e00289590cba0b1c0ce873d0e7e18642fd800519ea333cbae92f7186a11ec46f4959801244e43dbcce506c20d9432086451a1e5db465d415f8dee59e467c87b702be256467481e5197e59e489882571892013c0ce8ef90c46349467480330012055492f49598f6e59e437b8cf900122564692924709f6202c8788d290e760f243b78c8d0b7a05442ad415f8f6e1bdcb3c8cf902be0b1c004895b12b2349467c85710e7615ec28684fb16d234a41e4876f0cf2135c5b8495b80661824b3c800919d2256c65f8053287a08943c58d252186188c89989cd05ea4bdc6ff495bacf233a4004819d22623be412b86231892349402782248f6f59e466986f7800a256c37b8cf5216e33f237bc95b0dee1edc0028c1e8f6f42dc61346f792b600143db8d0b00660b1c2ff800500121cfc39d8ccf2ece32ec79881e900a62bf467286f71a1e191c353824102aa414257ec005001225641948d0c8f6f00cc4ad80090e762bf44ac90b71a6a34e466c83c919261dbc0a885bd0f6d2bf61f0895b058e17fc004873f0e7a15c42bd819d15fa42dc6768b090bf6188c28681f1001233b40aa8033033a1cf439f83e10bfe2c242fd86231a6a1edc2de84fb0e7634e4194862f0cf6330c3b78b4904e644c2584c6510c9a330c8b78d3695fb256c1638afd0c4e58aa57ec6552b8a0b1c0048afd218621749104afd87c21cfc39e819d19b2192492385fb0c46336a4adc6b1058d256639e8b9a858f0014163845d9a12426c6674429a89e342a163d679006f579439f873b290e00dc84d8cfb1a5618a46128033058e33ec00483291a5a44cc3d28c64865349f429e42c7a1363094b9181e9198219448978fce806f067401b82c71df2187c66a42c7996a07a4a014037999a00dc3018009264e336201bc00910ba430c66a946d186200dca3b847107d9057e39f975b08ba001468296791a262c6c0af8ce7000a3414b3c8d13058e33dc30180090e7e1cec32489590d4e33441148259186e32f4a3489cc82bf001468296791a26057c65e80690d6234648458cd082bf001468283291a3633dc21496791a261cec358815e885359e4689862f0336180c1eb83e100121cfc2be873d0aee15c40ce86cd269617ec68e8c610c921b0c88290351a310ca60028d052cf2344c1f0873f0e7a067431185fb0c922c6a163ccf7000a3414b3c8d132eb60b1c61b84291a2e11ec1948d1b15fa19ec5a344298e7e5c22194ccf708f61b542b8857b0a1a13ec5a242c799ee002402091e703760a4c3118d1b058e0afc63084290d8634743918d1e858f001468296791a2601040dd862328da345cbad895b1a3633dc2b8857b0a1a13ec5b8867f1691057e84e8d18800b057cbad800506520b1c5848d12968b19ec5d04b1b8d623462584c73f0e7633444ab8d170d623464af08cbd03d2308257ed43312b7339c4acc1f118410b1e0af975b0c322bf430c8329058e057c20980090e7e1cf40ce8d1712b217ec32086451a3a3f044ad8c372a2208a4668495b8c122734403916924652566194815f1a2e256468c82c70c325d6c39d895b25ee30dc23d869513d1256e1948b0892b31cfc31f95e286531cfc39d8329289e0ca44ad8cd30e764f444ac495b8652256cbb3815f2eb60fb400286b7198207a4612495b82be5d6c1f686b719a925662588c48865312bc0af82c7000a5d6c1948d2319b218641f68d2b0c12002497b8c3d006e27344078791184e015403984b1189a437c66181e519da4cdc633814319250ca6257815f2eb60fb435b8d2a858f057cbad873f065233e430c82c7065233e40af8cf70e7e1cec359944f19f9255e39f861f2215) (ReplayFast.packedGroup 6 0x275c21b8ec693cb11ec216847b07c2275c2218ed293af10ac2f689cd8bca1982447c88f2bb5272699494ba92b7446c4e448858b2a4ddca31447b910a27344728b4508f5255e1d5818888f711ec479450187c20f94a2f447b93ae1654815847b12ae22141ef88490f52410c28095db292e4164a3180cd011a1b54338964511c911ee442895b10921ea4821949708f6518a4adc9d70b2a40aa4abc9d70b2a255c2e185a312b5255e44283df109214044ab89e092b70f841f285c30b4a16a44f2945f13d122164eb895b0b2a0f7c4428957109240ac4794885910a2c244eb895b15fa27ba442cb0913ae256c442859507ca2d5c82c88970f062084aed80cd2c6a40ac4f74b5796121b54472859d2ca52c264eb895b0b2a23cc2d385c310921ea482195db09fe416257ec9e106fe165473993c30cf2158c9bb495b95fa256c1ef85c50b8e32148394afd87be3b12559c38107a1276e1ca83b693af130c26689d715fa166447949d782d217cc2f2801500461a1405388df15660f7c4eb84791d91275e1ef8e0092af1ea482194db2bb522164ed89d70b2a2c244e788851092169c2e184c312ae13144e54ab388ee11d4559488f911e518a280c7a92086576c28090589613276c4eb84cd1611276e4ed859913962d144e785f30bca0f7c3428679139a3b224edc5f30bda4e744ed86a50d2a324c2da9072968b0f7c1f28597168a143c5a6c6d5019a55725a2c3df07ca404258dc73b0b6641ca584c4f50b0e22142a797311092244c2e185a3023e50ba57ec3e307be5074250867115f70234559d56d28c5273627d84fd2ab9256e1ef8ece92af0f8c1ef83e50b3a1434af784a10daa19c40468da0910b410c3d483df20b2576c36a80cd09fe144c4e7487585ee329a3f6c64525011fae307803d15f6390a03ac04f089a01d23cac0510f291e7e02a803122f11e56018813d03d601da385c37d0cf6161c3a34507870a52ba281c6091399136626c8e590a463b5226cc5210a3e39721fac3f51c5213ec71843f589fe13f4765432d865a3b6421b8ed0865b11242198ed2858f3aa40f68ea282bf124430d84090a0e140c33385c509b1002601e83f4800b00140af832d001213d443a4009865a057c3858ce7000a3dc400482c71a2659e432086451a0a34747e0877702aa3082163c32d02be1c2c67380051ee20024163913318c205343ca8d190c92192c3238d051f821ddc68e479582be0cb4668815f065a00143f786b11a2d0b1e196815f000a3dc4b2d82930012346c30082c712ad1c2e0af832d000a596c31285710af60b049a5851110e90b1e324864b0c8e34147e082c71a390cb600287eb065a1144385432d800a596c19684910dce1092385c7950f3e1c2c002965b065a0b048998f7125f618941ef873f06ce1cf41ad85770af61b9c212849304763fac3f681f103ce305c8c092988fdb28f451f85450a82058c56847eb865a00143f5965a8f2b1e7c002965b065a0b0489982931ee218941ef80090e7e15f42bb8571033a1fb444296791df21b346318c23197e1e546934885983e341c22b87b68fdb1e7c002965b065a0b0489982931ee200243f69351084a115c2498c63184630e40a68055110a32fc3278d270df6206c3c88b72910b318c611802f029a20540f287a318ee37e469385190c8e50d469147ed800a596c373832c8f3f0014b2d832d058244cc7b8800918b6306c3cf814b19d259e4320864508ae1edc6788fc526a213d43bb479f800a596c19682c10f3e339422887eb8dce4d423cfc32d22660014b2d82c118b6306c017814b0c4a0f7c004873f0e7a01543cf8cf10df61ddc40d84f50f2210942548077092232dcb91918124451e7e02a832d000a596c1608f710012193c65b81e90f3e332a385c0052cb60cb43738f1c865b0014b2d92fb065a18949a585710af6144478e84252a420cf439d876f067e42cc64d432d800a3dc4313965b05264bec004836706b61c2c9a8842508ae124c248823b065a33a46118c3902aa00b44ac8cbf03ca50f4828878d04821fac442827c865b0014385935108ae3dc419687ed2805256632787348fdb1cd43238b44865b00240028f710e163c749a88457084a12444ac81f12cb60a4c39d81550e721dbc1d8832d25621fb24accceb15fa1cd2385c0051ee2189cb2d8293001213d44ac845708a21c2c60d8ce919de33943008055058e33c43278cb703d2220442d9169188a4a6c63a470b800a25641fc845108ae0d6cb2d8365059e039c07991bf09ea3dc4313800912b6191c3278b090e1630a460f8c27182e180497981e7096a30449e78c0c8e1707c439d815515962b4c559870b0e120dfc5628acf2dd64062584c0051ee2193c323835b2cb60d9416786270012308c6838d23197e4bcc63b870b0e1244224adc00512b2115c4ad4ab99856147c60f4959800a596c1ad8365059e03cc7b8800928e6256455c8b092242002458d80051ee2191c97d947306ce0d6c3128887253208ea5a2c6b1184d2c6e0f8970e96132ae4675912115fb191c9114959800a596c1ad8365059e03cc97d947306ce1894443823b09ea3dc43138293001259e431f86410c8a256460d8ce519d633b46788cb707b2198c37d819b102633bc30386c3101925661b283610c821914184873b1612256457e8b5d15922d3418e827316c92c262bb857b0a6a)))) (q (q (ReplayFast.packedGroup 6 0x25fa61ec4c50992272a617c3990f412fee1c1933e96eb0f8c1ef8dc6969740bc26f4afd87260ee24fdc19311a527be0028236887f10fca0349ed9fa23c9a4f0c37b28612756002836706b609cc11b48b98be617b445c86a4938b09cc5fd499f8be617941ef96470d0e128a46fc59f2ca523361c283ca9173029c4798501804e007445c85bb075e14043b4899e8a03234c46f850113d227342dd88b90e7616f44c184df119a26c61f083df08b5237e45c819511592336489854913a922e62ed85bb20aa1cec4d8876911a6064c45c88cd116a0e4418d837313060ed446f96b10ff926c62ed85011382234c0c989b1116927061a083d32ba636a245fc8bf015926f62d28e72935f0e8c3b493a6933f48a40c4424fa452093a27bc4f71071264e2b5851493170ebc13749838b4241ca4b5c4c708ce3e0a4b4c3a7023a10d24b2c6e7299d256e39d95e6927703b449d480787c20f94403494fa14a22641a594dc929b0a44b394481898e12024a4c4df1db50fa61f48ec4928b5ae43d34941831e541a49dc3df07ca5b62167c381059d24e61d794108acb0a141d48564926f0ebca7f491d86e64e0a405c37920f24e32403c5b92df517de83d816e859f0a1419782ce8aaf0a14197839d060d14f61d093bc800f41cc1ef8d03000a32cc01e860d07c234442f6801d07ca2734053850d0a7a13ec403880b13de45a48788007123a15244f68b0d16121de46644007939a0f8468883df1a06001439d85ed0bee04cc003855712ba34fc28c85210e3231ec19c8305179633ca49ac3e307ca34f42bf492d9afa078475045db926a029c49689c50b0e176c1ef83e508f624e49f989c1271a225c410902d138924b62ed8293014e17b42f2801d002a17dc1ef83e5068206f4496896508f625249f989ef0dd61b6c75e8e8d03be069c7568e9d130609cc89a492d8bb60d0449b83a30ed24e9c1e783830bca005414981bd08f63a4449681a7126124de4f485e50bb60a4c1a083e10bee0f7c1f293f30dd624dc4b489f50db6150475e89f9062e5ccc4db49378bb60d042f28015052606f41f283df27e60de42d4893b0db624dc4ae8e83034e39cc4bc902f13c124ee2ed858706f21d146178896926f179400a8293037a0de409989cd07c20f7c14f86d90db63a144ae83171ce626bc5a5811d1cad176e4e685db1276273449a85db137a264ca5b80eb25ca273c4e689cb0be617941ef86850cf22bf476445db93ae169c266847b128222d41ef83e108b217cc2f283e527e624dc77186850e4e176a4a0c47b014e22d426f8937a5ca40bc5f2896a8e9f56f43a749359282029c1ef83e5126e267c23d894f131624d249bc95b06e611ec4a2892d06420ecc1db8937072a25324d9d0432719256e1b98941128a256c4a789b187be0f944c5d3f311d9261e19083ba92b7029c4cf896506420ecc1db89b3072a55444fd49459282029c1ef83e50ffa410c4a2895b133e4fcc9c689ee92b725143fe9043129e0f942c3958f0daa47c44764945900220844a7847b014e25244a285870b4a2d124a0c94f08f6029c1ef8987129225142c3895b0ffa410cac786d50a82533c4a0495b930e11ec496837312b60c6c1d94987929e0f94a5388ed13ad256e19f898b2c020ec423d895b129b55444a6495b850a17b42f2801d002a0e24075962d059600149818f0f134a256c4c349a5875256ca4c5c94f08f6029c1ef83e5136624dc4d893f30a8226ba4a7c37308f60f842809733129e26dc1ca83b907c25ccc1f283df126e4fcc4d787fd16ea410c9c6898a929f14041b9847b07be0f944eb894f129a4fcc4b489f506360ecc3fe9043271a269458dc33f1635275e05388f2929f275c61e83150636253a61ec5a90b0e0dcc1d98801185f20845a2c4cd0b85275e2d485870a020dcc1d8847b014e0cfc4eb958f0daa2d141d987fb20824e44376876f0e652d1623d831b067e2c6c49649d787c25ccc280888d11321e144eb8b75063625a482083e50b522d149c84b7587c25ccc19f8937163703acac349d787660edc1ca89b691cb16a49c848bf8e4253b2053cc2f23f630bc8798c2f0e76275c0538c3f2541029e61785f30bca1a14bb28b1b0b2e005461e8023014e1cec4eb88e511be22d4950801d004602e45ba88bf0122382a5bac5e50bee0f7c84286eb16e930fe00e80232ba602e261ec59b163530d613990b4985f17cc2f28c2f0d0a30f42f686a5186a171c47c86952eca407261ac5b50be617946178685187a27341f183e5186a15fa617cc3d0bda30bc2f284d70cc130f68cc8599235e234c46f88f92eca4fb249dc47b127530d661a85f30bda1a9447c976518e530ee2638679273125ce33c867b12e530de6258d09096a34aa61ac4d711ad30be1f083df08be30ba618c5b10a6d30be4e688d6981b0e849774bff867646325fdc39f22e12e862da8b9b8b3617325c0c71b01592dde1d5941096e715ac0bd49cd885617b42f283e107be27343308b718872113c2228fd496d316dc2bf4b65885a10dc6e749cd8bca17b421583e1139a10b422186611bb514062db8500939b0f7c1f085ed0856372c21b89cd1b9d2d7e2218dda96af19ec45f4b458dda47ca584c3e107ca5cea57ec4fd1c5d176e1ef8ec51db6176c76f49e988f622d24f2c7272ca5275e1f183e50b8a171c2bf447b93ca0f7c1f08ec308f6) (q (ReplayFast.packedGroup 6 0x1360028cb319e630b40f585271a52181402682e11a22446463d844f00a252045a78cc885c300143578cb2809b001465985271a521814170804d19e630b40f58d3f0c561b348708d11087652348ee8133027a052442d8c7b18da45a40608d8928911b362938d3f0e6234a46798005196630b40f58cc924b222d43df844721f6340c8a4935b18d9149e2938733000e149c69f8c2d19e605540028cb303d600c439f873d0c2a1b342fd93e50c8a3444a1b8cc88d9b149c69f8c2d19e6055417080051966067c66482df0f4626a414e844518da4d6c6814527800e33cc0028cb30e7e1cf41ad83650c82274438e8bd30bf634f4166829f131d0b86366852705c23444213836106ca515c88c87368d9b149c0cf82e11a223be46798005196630b40f580310c2a185c69e8d0326461ee487f924685c3001c293819f0e7e1cf43668d290c8a0b842fd46cd800a32cc6168cf30d5f52340a78c9a8a4f0b5c6798005196630b40f5836106ca3324184830722321aba026ccf3000a32cc61681eb06c20d9402682d70a4e332418380670d5f34448e288df0f85149e2bb836100c254fa170ccf3000a32cc61681eb06b60d9430a861717d634f4812829f16a901366798005196630b40f585770af6013403480651a2231ec09e86af1a7e14fc170852716c11abe0348d11185a0014659873f0e7a193c8c489d1291a34a2026c007009a006c679873f0afa15dc2b88cc9103234fc3578d1100ce1b3463d89d10e72188416e8d2924fe340a357c8191a7e33246798005196630b40f5873f0e7618ec47687c304ca4c7c1208c7b00be313c12286af1a7123b66798005196630b446fc30f28752066664804d19e600146598c2d03d6463c3e1881911be019c4768d1091bf33cc0028cb3185a07ac664804d231e1f0c40c88ed11be3442476c6fb1859237e2bb836100c60632461c6470e7a1cec38c8519082e10dc5e98d289173217443f48b586c20d94376830922cd22b60028cb3115a33cc0f58c2c915b001c0028cb30e7e1cf42bb85710af630b40f781e11a5233240cf91010c8a31ec2fd872b0c2e34f4681850d179a13ec2228d3f0a72148c5fb48079a0634cc0028cb306ce15f41ad8571188208f4253821317311c4606290750be70d540bd45db80924bec84293008a032744330447b834e08621f2c3e508f62dec2a48b7888f7153c2a28b7e87cb2b345688541159d0f7e58083de87c3001c38894e487bf2fb45f885451609029e1b6938a800f001c2ed83de800f029c479800707c20f7c40388ec800f001c05388f313f622d21f0c93b07bf275c23d88b51186237c45685010be60e542d483e511720f841ef858706e6116c261915091a7225c410902c91871b5445688b90a02230c49485872bf1230e28088ad1172161cac78897113220843c290271186168c2d48973161226da461cb451173001cb8d48ad800e234a37bd04122f517ce494854f13e911ee00389fb08f517b61b68323076d17962d9875c83b3169c2c38b4480470dc44ed401583d6480a003c015074217cc2f280230d0a001c0ec856b29fd076600a85f30bca1a1400388c32eca1bdc05388b912b623e434b84df2011001e003838303b1005600380a711e622e481788b50bda22b42808015296a23e44988973118652fc44f904311da16749c996528bdb001c81789e883b309cc4e7908e804f16a4a5f401d87362fd200ac007117217b400a839f04e607ec4cd9518802b009c00e801500460762498c39f04e642821f1ce9f1dda091470b4007800e25841f184c3014e23cc456847b1262244e2d38be4915b5c4c4564345868a4d321f2c9cd1225001e00e896112fe00544d883e5004e0e142d0817b02060cf48c685e503760e7c1e785f30d0e001c4c180a711e617b42dc89e50ef225745ab8b1c93cb4bacb37871b2a6526c64bf896107ca001c4c185a1070a17cc013801d002a008c10380b902f6040c2dc927725d604c23d5cf8b0f5636d24bfc0a709be0f8a1f2c97f0b3e27941f180a707c925fe1f1859f070a029c1f083df12fe13844d8845e9397566c0f081ef1efd26c63959652925b24b4748499fa12e30fc0ef95be92c30f8c05385f30bca258449d96470d0e2dd426f4961814e23cca5a88ec92bb25842a0895c92ff4f741e94979873646924b9c5a90b4a27e24b8c67b298114f61c0853c8d131a547d843e38d1217cc2f283e307be267c34396fe8d13029c47989b1187a26c42f685e50cc21a2246bc385234d1a262f985e50d1225c44d883e107be3fc47ef9005085e235a4b8c9b1139a25c433e89ca8def029c26688f2800f029c47980070ae217cc2f28687283a25ca003c0a7000e0f96a2284e0800f22e400385f30bca0f843438b57186d0f36002897e800f0d6c2bb83610ae217cc2f28687079a437c37b83e5000e1cac1e743e58bca00141ad857106ca029c47983df07921c9c39096532a5625e41f2897f994613ec65743e587ca0f842bb85350a8225fa4bcc67b12f11bde002857707c20f946558d33184a330439081e10a6a1bdc4b043cd86b60d841e6872d07950f361ad857706c215c4003872b079925ce2f985e50d1a13344b98d1693df0d9c4f74935872a4d5a003c007126930fe7aa81e31f11273e1d085e5002a27540fd823729e206f2489c9cf0a9e244a4cdc335211d25fe4b0899b034e) (ReplayFast.packedGroup 6 0x308c0f588b51a4e1cec5b792c30e7e1cec85183ec839715dc1b08189033e308c03281cb22323be431184450c65188e67486230c6733e431087348c47001c0aa8005195207ac2bb8361262214cc6318d250182186c69087b50c45072e0028ca9184600c467481eb1a0e0154bac81cb026601dc3c5878921f645a49918d250e3648cc69341cb99d25d6461181cb000a32a4674835b06ca18cc9ad82cd1a4a0a7ca048af28c6700146548ce906b60d94165945518c5072e61189ed0395188e61c803f005202040c541cb991a053c50540bba41e45dc9924071809a18cc05d8c23000a32a439d803119a60f243b787290e4616f46468d251a4e054430785271a0e42dc69186310d2632fc02981e100e21e2c3c490fb0d5a459431181ca8d2715dc2bd86cc8a4f015421c8e8685f7014c5cf42eb88ce22120fcc62b0f4902ee02680bb05f632d460c872305d607e40f78cdd089e510c42d91690df6438466742fb85d606640fc873b0c5e078c60c87290e46336c66e86c3089e25545b7865b10ba216c40686ad05f64b8434d8cd885f745a439f90b7199e462c5868647085102ee02680bb05d607e41e4872905f6149c227873f086e110c60f8c1d216e309c3588c250c3a51fa293c00703c618bc2bb83610e76196c42e885b21f61ab4349818b0312017c6149485181e03040ab87bd183e42dc16a8c270bde149c02e8c1d008e54c2349c1e300624b8442a86238482445217dc04d07921cec3b785bd0e460bac0fc82fb0aee15ec21b844f182e1b3460f42fb8aee0d840c581890c46017c6638c1705f6237ca4694431976217c87890ef0a321562175c0050e76327c1e4876f0e521c8c2de8c7d05d61bbc31186928ddf00142278c148d270d6c2bb83610316062402f8c15100e09048d4827a85d7001431182eb1939188e2bb836103160624030825728cd0bae60a81c1000a32c439d844f02a2014c4038e8704823294a3086928177013443d80bb03f31ca440940bb915a013439886331032188c43d88df118623b40298313000a02ec43f885d10b6218487d86ad061e4b841cb87231962302401881af10aa01dc141879b0fc204fc17540bb90f6013439886331032188c45688df11da22e437781f910f601343988633103223b4317819b21f602ec40646ef8e62188c43d88ad11be25520fcc7310c4621ec45688df11861cec3778b6e8177013439886331032188c43d88ad11be23b439d8b6f0c5e001432d885b10c21ab418792e10d3607e468c8cad180e00c40d7885500ea02ea476ccbd0d6a330a46fc00503d207bc64e48c3915a21ec311804d0c661cc440c8005118632b4661860500a60732461c8ad10f6188c026800511da014c46f88c30e4632c2476c87b0e621ad465e48df8c52001402992a90d5a216ca5e88c30e5232ba461c605039922b643d804d0c661cc440c8c210d6a309a43dc633184618cc3988005195232fc0f086231a2615dc2b88c8d0b9617045b64623809a18cc43d862319a521ee02686230892334240cc62319a63344224862319a2334c0028c9f0c0a32d40f1862f0d22196c430830f10b61ab442e90fb19a6001464f8605196a078c6028c1900624b8403a8855035e07dc05dc37d0175204e00286050c0232ba403c005193a32bc65881e925c245d4a5e477b889e51ea398ce650c661cc47de8cd28e630134311c5770ae21cec31146cda52e1b32311c3c90c451b3629c842687db0fb4689469380ba32b2319c72d009914fe0028cb5193e078460c42fba942305a170c6990d2a2f1a02ec699177d0136456804c80b70784616404d85c2344402684391859013617d8d2905c23444026805b0e4a147c69f405b85f634a41708d11009a2dac29f8d390c66016c40d87c50d26332402e81cb0d5f1cec34f8b6e8d2715dc2bd91010a6d016e58684171992016c8808c7a8a7f001c5b582fb1a520b84688804d000a32cc39f873d0aee15ec31f89530e5617ec69e85fd0c2e340c2938813161a332488089d10a7d149e01e90c321f6002436d81ae85f70b8468885770e7615ec21b82fb1a72149c69f85350a3e1a545fe4527800a32cc29381ef1859149e17d8d3905c2344402684370c5a001465986050e3e196c69e885d10b643ec8b49485253612d46368c7b189e055c06082fd00be04c428c944918590bee1708d11086e18b4026800519661cf439d85271992192c34982fb0e3e1c646168d3d0a3207bca24921b11011a4e1708d11086e15dc2bd8d3f0a6a147c4568b6a8a4f10dc0028cb30c0a078c02e85271a7e510c90d92328a4f01740028cb303c610dc316860510fe073442d82d722d2230a170c8ad05c110ee361860f1c8621ec3bd867b0d250b861708d3f0aee0d841b2857b0876340c2938c7b0a72148c2138cc906220b945ee84451859149e21d82e11a7e149c9958d288a4f00146598d030c2200f4026873d0c56110c19487a522ba34f4636885d058603040ab90c31c72002401f84f52d9e201a21dc43b0c8634a429382e1087619443218cc90d9a30b221dc2e11a7e001465985770af610ec69486050d5e510c42d86ad0e6231ec29c9201084e3322398c2e108761abc0268c2d0d9a44bc66446cd800a32cc69f8d290c0a510c0188861061e014c03b815119351abe21d8d290a4f113c616443b8e7e1cf430b918921d90b862bb83611ec5))) (q (ReplayFast.packedGroup 6 0x46021f6c0070bf500a60038028865b1104af943078c5e014c30281eb00620c1c954832d00ee0c64976887e865b181408743078c5e18140f583f2845f08bc8dd42dfa1da17a423740db80a6036c17d42c18af243049a8965b05be415c07982c1250d0b7e312830705be35c419690c1090e3b442258a0a865b052c0aa8e2b26963aca183d0c1090e15d402493512cb618941f6934b01e610a46b8832d060e5c3c75944298aea4d44860848723c6001492a8eb713fe28e42a98a4087db4d4486085792cb61b9c9434307800a35c476981f103d23a947598e9726760184032818685bf001c86084692cb618940ce86430bf61b4c21041cb808a4c120afd05f151101c631586291a6d000600081cb00e200140af86cd1941057e00281ed03e23052000c15f21c20002026c03100a201da004c00518f900060038009060e057c0cf81cb00e2001439f857d0e7a15dc2b8857b0002485c3168037009a0b7c32785fb0d8e17f41f691dd008e216c8b4929b082e31c402b91b1018254c462142df8af615f400285770ae2485c01b853516d501360af80010af615f400285770ae2485c01b807103960024183865506b60d9402686ed0a6a2f44b9a8734809b057c000800500e20024183819f0e7e0d6c1b28cb10c9e1b1c1668b54806f001428c851f0a4232c4a918c70800301c40048307000a0d6c1b2800126b60b2c5aa800700e2057c183873d0e7e067c00480010c4217ec9ad857b0aee193c29a8037254601320d6c6f711190136672829d18bd00de16f8cf08003001c0e5807102be00240cf86550e7e1cf4000861d12b217ea000c071039618140af83070caa00dc6758d091a5a18b48ee829f10ba216c87d91690e6a06bc94d800118f2105c28c9522806f001c03881cb0c0a057c0048307033e15dc1b0803708760fb431691dd008e217442d886121f645a418781ad253601346198c7500ca46da026c29f287630a201bc00506ca0d6c03882cd039618140af83070cf606ac5c590fb13de2174bb391dd006d002618381cb00e20134214845d0c0a00246718cf503da4774430830f28763072004c00919ca1abc366c1ef18351abea488c1a801318140f685330d9a524468686af007a181439e90c321f60024983947d035e13d414986eb0c3619f468446cd8c0a1cf460f8c29262a4774149885d218643ec004930728fa13d4375861b0cfe3092357c85d28861c6c687445d800a15f42bb85710af6328c90b8603000a328463e8d31182910a6870815e860f072c0af844f086e438460f415f839601c4026800506ce0d6c1b2845d0d5e1dec21486cd060e113c60a8c2908863074310935b02be221c1658c0f184a302c11e829d04262d0a366c44f183510a62278c16860f00141b2835b0daa0b3422e8361089e305414f84370852307c88c830718220b745a946af839601c451c845d800a1abc22e8ca08d5f00140f681e719391a6e18a83b28c67474cb51445d83da078c65b443b9a1a0a7c67243cd8cf619e45c641cb83960134038800506b60d941e68c1b182a2f343938c2b059a30a414f84290c8a516c3308c250c2e10ec60e44299856001460a8c1b06c20d9460b830903be50e21e6c1cb085201340388bcd0e4e117426183cd089600141b2835b059a15f42b8857b0c66493ca35850d093e1a6c0f581e121c232da34dd76f16ce19e469646338af615dc29a800506ca0d6c166863303d62d545b5829f1a76147c68646338af615dc29a86330ae233c4672851f16d62fdc0f0850d0fda32da319c00506ca0d6c16684f50c6633bc27f84fb18b6338c0238b028c6707ac0aa976f2e5234ec2938d0c879b00141b2835b059a15f42bb85710af632846578cb102aa112c1e68535242e015428f87770db62f421e6c4c3000a15f42b8857b249e51ac2868ca3079a127c655847517e511765e6800508ba32840898cb10c66111421c8ca3249e3292319c0050afa15dc1b085710af6062c86f8495193a485c0f2924288bb1c9c5e680310c66185c92792850cc2191434d845d03d6078465b469b8d3610e4672469b8872343414f976288bb0d941b08645061215ec2bb85350e762dbc3db8b6b16ba1bcc22e8cf1198e1abc349c1552cfd18ce319857706c207ac0f08cb721be062a319c57b0e4e15c4286800506ca0d6c1668bcd0aee0d84349863319fe34ec222818b21be22d4662463380620d841b2829f26465dbc5ac87b91fda43fc0aa92470a862b0c6808b5b10de51649398cb88853072c02680710c661c9c2b8857b0852185c2868cdb0c46306466684fb088a2f3a349c57b0ae2143467786932edd10a621485ef0cc110a6003873d0e7e1c8431987270aee15ec9f285fb0a6a191431184292b862d6a349cce3088a306a319c00506b60d9439382cc8c4700146658c9f053e336a1f6c00507da328465782a118a50fb6634829f0546316a16fc00519620a7463541cb800e0014654807119d2013439f873d06c21cec1b28c2303d600c40e58cbf00a60fb4bac86231a4e0c2416f918f12a22d8c3df90fb2646349431985fb0c921a546914633800a32a401885fd0c36459433d8d208c4732fc0028ca9006233a40f5911918ee04f416e871b1a5e34921f6c04d00e2072c65f800519d232a461181eb06c20d9445a8d2707da446463b830725290fb60388ce9009a072c65f80051952) (q (ReplayFast.packedGroup 6 0xb2a186c30d254a22c41d880d5061a0cfc47a839512da16540d1819d070e0b3436a891c92db0e541b883b50ff61ff4820904328c625b480c906b12f5240e1c38984861b0ec406a88b10bde17e41868719066623a447a83b101aa22c40ce839506e216545bf48e9831e22a2186c3b101aa22c41b8801b004a0c3409888e9031e2de44928909123e0eac80c8bf512052e361ca8b8c93e3068c0ce80cd01a60b4c37389f091d30ec406a830d116223a447a839506e20edc3fd9041203223225c6c371034606742ca89472a3e17da5bfc94725fa17da5bcc5b503110c360cf833317e60c325b1d14f07752d3e0f18c1693430c54405492f91fe063c497496d8cf625b24cec72d1d612606141969492c7161cac74947abea0eda49fc371256e57aa499c5b10b9124ae06696f0924716a43a949158e760ebc84443c587420f121e8d3ad0e150f161e2835b07a2248c1e2872d122a22da491c3c506b60f2a48ac19f033a334c64f81e31969241619e83ca878b0f1445d48fd8ea61acc2e143c58cf642241c08385122a24fc1e2890511fa24bc12792e71302064447f48fd802600940ce824f25ce03f447e89631246251c0d380d11c6d23f647e8191126624aa47ec8fd1267069c0ce8f1a920b0f141c283811266093c973899d0322241249fc19f034606741e988c5116e24fc4cf83171192265e3908308927f17d42f386871f1524667848dab03c23d5248ac5f50bce1a1c75548fb8342068c1c18368892f0a0c8d0424f971a03542f385f9127e1bac00980250206093c482891911fa1b6c0cf819d092e166492b88fb1aaa035c71d81e11c79125e2fa85e7033e067434289150cf23e047a681e11bed093e5c680d5092e24fc009802502061db401085b50742093ca7f85cd2c5e15c484483c3132b051c0a881531a9924fe06a868d8b6a402a2e7c14702a204ec6a14497804a2e3400980d50b9e0e1407e84970eda17d42f385f90b6a27e480585cd0b32174c346893f120a23ec48c80d7132924fe1fa8997127e03444ca45cf81aa06840d185cf0ae22d3a2e7c0d50eda52c224bc0d50eda173c06a876d070649842f781a10bf2068c0ce85d1134216645a19001273a173438c857706d22d8cb85849704692d8e2f785e7077e198439b49a18bea179c0d0819d2caa1a1411e40d581aa233a4cace2f1c621b6c4ca867f12e9035606a8b8d16fe22a206acbf1171a179c00980250bf203f45fb86eb16c6035449989972bd61ea412787fd2c02268206acb7901aa034449f4b799c621b6c1278b7897ef2e342cb939d118a22a4458899b11e92fce0cf801b004a068cb06813097e32fc45f98b7f119d086e44a88990f9a1e1410d834d07692dfe462859b273a0c8c5bf4bf5a06245b25bfc8f5072a2dfa5f9cbf317e1093e3b3824e97e7233c0c788b097e32e344544bed89864e7a5b6c35b02f5173e2da859b20022e3400980250bf23f9c2e7810320ba13cc0bd835b0716450c2bf4b63971a2d8c48c475d8bea17bc3ae424f803600942da824e8ebb1d845b6875c97bb0e54b5d938a97a316649874bcf97f2359c74d81e11d152f1e3d490432cd6599a5dfc19f034648225cfc76727b52e3645b8b8d119e46bc2618341118a0de42f785e7033e06740b18d7f173e19849ce84d711ea474446d4b9f802600942cb859b02092e6637b916c971b4a944648391118a0c542da8b7f0ece202c7f388e096ff0dcc9ca88f496f7165c9ce4b79927e266c4f84b758ece262a5b7c19f03460e9c097870d06212db61d686a896cf165c2e44b63920a5a3c47d4b6189ae17225aec3170642269a5adc12522552d66452934c96af14d429b86ed02124dd25aac7fb22d92d4e2db96a6969f0e841b44b45802600940d1819d059a0b2c37380fe9687135c2e84b2789ae472a054c0130042029497180a896130a748a4814d222d2c165828ea293bb161c8a84995932a1b6c4ee4b05833e0674b7c8e9296030a0cb504af3898e4c4a568c7b725412b3e3219290958719ec33c8a4e93f72d946e541d1850a07424fcd00b0dd527d61d591cc926f16ec49b49ef8756260a4f6c76712e506b60d6915293d306b49c649d7870a166c71089d702f527960c595d10df5276e27881290a711c4e00f801911711c3e389870f07d9275e439895b29711d2614b8748939f0dcc9be83b8939b0cfc0ae49b78b661dac1d187608bef0dc42fb802293631ea4821967693531444a25850c8def1bdc3fd499b872a263e0c7836d0b2a5a2a4c1c5b5239a001c0c4497f8f52410caed906f0e8925ce2cd93ca92c3131c8a6495d8c06014c0f48e1b2035256e040803f000d25660c5835502f9255638394a892a7018c87749518cca19241f646c98d9244b4375493b8b623d02494d0e31fcd12ae325825910ea075a003c0070955141e003850691f3001cbab48f3800e5512476c0072859230e003970c9173001cb8048b5800e5cfa456c0071e41221e003956e90f7001ca94486f800e552a431c0072745217e00396209033001c79f41d3800e074a403c00729c91fb600396688fc3001ca8e47bd800e412a3dbc0072a611e6e0038b268ef7001c96b4777800e54d2398c00720c51c5600395888e03001c38a46fb800e52ba377c00726d51b3600387008d5f001c43145fd800e50822fdc00721a5117600390d48877001c8c84429800e) (ReplayFast.packedGroup 6 0x7c46bd48798d6a3bb2255c4ab187d01ae757806b1dca38cc6bd844f189a3b5443c8ebf0c522c24747804926ce309c7788e9f0c0207a48d94b0980d63b947578c4d1daa18a46bd844f1c6618140f78b0923663a7a584c06b1dca35ec0f78eaf189a3b5443c8ebf1c66052c227929700d2056c8458ac91dda114435a8ee08c5318bc3148e9f1dda01a48454879989a3b540358ee51af6113c7578e3303e2313c747830710f22c2474f862905ae3bb412c90c8989f01ac7728d7b03e2313476a844f1d5e38cc6138e9f0c5e12a41878861244200ac11594751dc21ad46274c4d9c6635ec0a5806b1dca113c0178eaf0c5a313475f81f110f23cb474785ff0fde00aa627d1c31dd931360358ee50c5a38cc6bd814b089e00bc7578c4d1d1e01249b38ef10c0213fc79692f503d2397474f806512f531360a5948c9893438474f4c4181720604b8a47c588a20b5223cd0e11da901ae7578d7b08f201ac70b86170f8a115c942924f1dda12d476a47c59c2e3b8425887c480d711e470b806b1cba019c76a8c1f983e185c22b9285187f12d4776406b9c66052c23c810902b60b047478c3f1d3e01ac0f0864308a62b24986844b1dc130fe70b864500d24c3476a8c1f89623b82160c00d058214ec26c8a1085832cd49e284130c86114c99e930d26a20b0489144799c6611e4006806300c235ec76a8e9f005e30fc7478eaf262e59c46208439189a45cc58644799932312474791031daa307c74f80491c6635ec017814b08723abc9e28b35262e59c40158e050412089c10f8c4d0f161e243c6879322d243c458684d9189e3b8423c809500fa060443d4c4f88ae13849a885bd215d3136a1e8ebf26122612624ce3318923a7c625d0df1d5d31266248ed508a6032424a8eed1dc21acca35802a989335ec01c80db1dc24d84702814b0872078402980770f6a1e240159219001e50fa61fcd7b03c200c402f80631cba517476a47c5a2063b5206dc0db1dca35ec0f08053089631242298ed5187e1464586881b0f8a1e441329325048246f47024c3f9d5e036c7728d7b03c200c462484531daa517472e844b189638cc0608053193231343c4932500ee38140998c3f242604c41d39088989b036c7728d7b03c200c462484531daa517472e844b0d5a486493a8265010204cc12084af1c0a3bb43da92c90055312e06d8ee51af60784018945d1cba014c066929f02961e2c3c48df921f61464a4292751de21cac0b14c499af60784623c44b1471036e0578c971af6113435a80da988b1ac47764c438d6e00aa620c05f00c6136261fc14b027e38cc4ad8e5c987b2744b32447f8cfe11fa24dc5b709d2126ca124c398e662f4c39c4225888a089261bc011001a04c2619c37d2dee1d1a4b5c5910cf225ac3a34bdf97be598a38bc5b70e2d30b636a888d2b1d074e19981d2984f001492a41cb800a072a5b2c43916c9308618c96828e2f049438b4c1f800a4d7a60cc005269124ce2cb893296b70ce45ad49db8b72276a60ac3832cb11c4e00887129813063caf54565866615920d8c2a303611dde1af877692ab1d9c4aa4c078d025382602c00519552ff60028ca497f300146514bf7800a314a5fac00519592fce0028c1497e300146544b8d800a32c25bfc00519412de60028c9e96df0014659429786ea0a5a1a5d5d12a59091e1a5824696bb193cb2047bda5ca1ef2067c03b019d2d162d7903c93e30ddc81d49b5a9ee56b20e9c3a503a5263678094c691870e24461498986fe4f7a4c2c00529f51c5619987148fa307ac3e8497b800a4cea4bac5bb258125b60028dc2925f0cfcb63477786ce1dda137c3a30ed209ba3ead55527f10d1e1a387d49257561497d89649207233c47fc8b1004a064c47748fb874a2322474c3ad06d1125e08484968ebb1ac44e746d991f60f121f4c4d107d10aa618a8283055117762c483712e410c365ae898d06362622165cd9d03c6376a15ec3392cd90aee34b917b0386413206ac6d90dae1772012c8b1061a009449783b101aa2d141aa82bb031e0af41d880d5033a1d9c4b682cb07222dbc4da42bd876203540ce826f12da23d215dc92f1151009649788a911d21bb4497830d1162063c1d880d506660c4c0098025125603fc15d86d5057a1ca4aae8b8d0eba27c2474c92f116223a447f892f061a240c458475d8b621d72481c3b101aa0ccc18983710026009449580ff05761b5415e8729128e34fc1c7908885770ec406a81a3033a0b4c1aa89030762035419982ba92570ec406a859506e2165c3739049136203343fe85f716ea0ecc4da49258daa24aa47fc92f061a22c41d880d506661c1438f8b790577165418981a1033a23fc15d89b512f60e444c289cf2e5e0e1c338957e85770c4c1ca8b8d004624fc1c382bb0ffa5bc4821906b12e923fe2ca8909124a0e445c6838711fd2de649788e9116125eeb7b906a859706744b682ca925f0ec406a833f061a247e08f816092071d9c13748ffaeaa23fa186c30d075e17e41d880d50e76179c2f781a3115a1d9c2fa8687076222ec33d96d51f690c3647a839507620354186831312f62d141c38355116206744b6818f16f224bc33d891f17e6518c2d686ed1f950b2e2ca975512060b2a4bdc30d254a232418d88b692db25b436a82d1019a576c3d487fd2c0125b62ca95f88597068c0ce82cd169a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3812058c04d1d9a45ac17a847508ee38cc01582331c09025600a8e8f00763a7c0f28053009a3b3416e931f039218d41208eed259200ac2818e05166a3aba035c03b1d3e0134766803300d6206c049c791287901f602f8c4080d700ec74f81e5238a0b64132824110b200547478b0d00d600ac96486991dd901ae029804d1d9a00cc0cd860910ca45ac035878b287901ee6fe8eae80d716ac72e819d009a3b341eb8c9707d60bd471980bf008a002c03e80b1000e385a00ac03b1d3e0794029804d1d9a00cc64b861100d6005471980930f161e2486190fb0d5a45a4983948928fa06bc991858b04120a5414d80951dc201ec24a8ed504ca471458681f705b613942d584671dfd01ee778861504120134766930708e252248b486ad00763a7c308819b07ae325c70b80bb00f600ac281820d0cee3814b2490f91daa18ec1328b0d0ee2090c27287f70d8902fe27380bf0ad102ee74f8eed07c64d7204ac04d1d9a4c1c238803b1d3e3abc029803301760cb4702802b007e49ec1178eed22fa385a049c03b1d3e0134766806b006650f2035c04d088a3b3201dc093012a35ec0268ecd00d638cc01d86451d5e437c70b804f019e1e2c3c690c321f643c41a98ebf01b63a3c89c842b08aa3b5427e8b41096a3974ad78eec81b707ac99040cf809a3b34222807281273abc0358e33009a3b346bd8ee10882036c75f87d11d1e025401d90df166a385c702804f00fe11dc039878b21861e4c8b580930bb2033a06dcd7b22023974028804d1d9a110404a806b1c6600ec039878b2186441418340959af601ac7198149026a3afc8808e5c80d735ec04a8ee1009a3b34019844101b63974028806b1d1e4cdc8998ebf1de204f430680730f16430c8b5847508ee00aca368e0480d7036c72e80951dc201ac0e5c2fb1d7d01ae0268ecd0c22110401981eb0f2a1e2c86190fb065a45ac8b2802b08e2082493d8eed096601aa06dc1cd0a32191403280db219e3b5206dd1011d7e1914a9c80db009a0254209845b058102560e68645009a3b346bd809508aa3b5426c8055220254e475f80db044a095204acd7b009a3b340e68519084e3b542188645241a00ac0cf84d922020194a9c8ebf0396025406d81551d1e385c3da8c4286a70134766872b248e3bc2183c72b1de107360e682fb8e5a3bd2160cc471dc107366258e17039a35ec75f8645012a44c4a9c81d71daa397409e82c103d644e474742c1809a3b342188b6b057a2b2204ac09508f107366bd8ebf0856073476a80692262072c06d8e8f009a3b3429982559de21c9c77a41cd8c8a0734ba39129281a075a0e6cc4b012a385a06dcc9903d63a3c7578045262e59c412a82b320cd025625a8eed04b23aba035cc4b1c2d01366bd804d1dca073472e806b1daa019c881406b80d6013477280db1d1e4cdc75f8047039a397460c8e9f03ca014c0cd8155033a033464b8c9907b210e41608e1712b6001c702807d011200b403c87730d2637e43c587890a361e4c35691c505b60b643cc81830a1210942388093012a0dec0fb83528583013460f8ee4839b01ac0268ee501b63a3c99b8ebf02aa04240b081cd1daa205474f81cb05823aba0e6c06b009a3b9406d8e8f266e04240b08ebf02aa185c023845322064d0c99e935b1d12006474f8ef109ea07943f3829322be40bc07e40db809a3b9406d924f1da9036e0268ee501b607840e640db809a3b9406d81cd9d3e312c60f8e1681b701ac0268ee50872011c06d8ee126c250fc702802b0c16084c3cf40db8062517472e84b11c2e017c06d404d80d6073421582fb1d3e1cbc76a862d060e4b4c778804d1d1e07bca46888102aa04fc42d8ebf1cba45a403282f928a2444a026c06b060e073417d8e9f0e5e3b54316842b0c4a01349a5842500ca3afc27a92f31cb90c1e1838ee105f63a7c3978ed50962385c030804c860f0734215806b09261244702802b060e3a3c0f787b5026604fc4088e5c860f123c24981cd07f60fe417d8e9f00d6011c026934b003201940b0905d01fd0bee0e6850b07f60c1c03582fb26963a3a17dc2fb0f121ab497082410f1643ec18381e90062215475782091b2a3bd2285c2fb061e21840f481cd085601ac9698ef10c0221fa17dc1cd0856142c17d8e8e9023030402383f90926123c408450b860e309c035430783d207342158ebf060e3a3c285842b02aa01e2285c62f039a10ac0358789061e1ab443092b524de397477880c125a6507c817850a809b3abc0358047009a07c40f78ebf12f63a3a026c04d21163bb2026c72f1daa18b40e6842b00d6011c6268ebf12f63a3c6278e5d027e4a6c8b9804c989f067c035804701820be488687b7096a385a626c06b02aa5234747862525ee51c4702802b005a4f82397c1cd08a23b8439788789887256c7024b09a1163aba397c1cd08a23b84757946f188507360e683130caa01ac9ad8734839b01ac75f81cd184e3a3a0e6cebf039a3a7c6bd872f161201ac0238c4d1cba4a5c897806505f2177c8898e890b7214147f5472f8266523419c92731da907366bd8031161201ac9ad8ef10c02014c0e68133089e481443f41cd9d5e35ec0298031161201ac9ad8ef10c021954227887f039a217416b872f21f60f2496281ae989b113c09f8ac8961301ac5848ebf184e30fe74781ef1af5309e312934a9613) (ReplayFast.packedGroup 6 0x146e3fa8b588a17130c2e845078b724cb2281c3812305139e8218962896b090c0c644b39f9237d40f28f7e8957121c8ea911c88f30f6c1ee87f288ef0dfc86644758b3a557482c80cd112e56d491b445d86e6537cac740ff807e5a5c07f444d8b6a0b240c4444186de0ed221fc7110afd03f601480fd0206025cb704431808a59c2213c1fb04e1108e1ae908c812b200441087fb20820e542d4858711fa02521f9c7670bc90fb641a888287d7113403c43e185460f821f1c6c325a90f86aca81ae8027004c4ad43c5802625421e0c0130e1d0efe00989ee86a7004c4c1432d80262b42194c01313c90c3600989d68613004c1f040078026001a183c0130a0d0c0e00988f885f7004c47942f7802623b217ac01327c90bce00988c285df004c45a42db802621ba16cc01310c50b26009885e8583004c40c42b980262d720e9c01303a50a6e0098806852b004c3f6425580261f82127c0130f79090e00987b6847f004c398423380261c52117c0130e0108b600986fa841b004c36641a380261aba0cfc0130bf9067600985fa8177004c22e40a980261bba049c0130d8d016600983ec8053004c014402580b2491200dc04926cd004e0ce819f002622dc106822d004a006c45b8013033e068c0548309012602ecae186d88153006c04983a1074e02ea049c013012622da012c013033e22dc0ce899f0e42083200dc013116e08bc012809300360d5411983b10026067c45b819d045e267c10681a3047d009600d8233045e22dc009838701522c1200dc20d046600941d8801a847f265c1864233802608cc5fd88ce8467004c1e288ce815302a447f422f841a22dc009819f033a08b6396934e844b15ac0c4420d802622dc0cf819d1eb902ee45b80bb134e0c7c48642078e563c5a0edc70529d907361cd905283974ffc0e58f7903c237ba0e5c1ef03c6368a0e4c67b027906862669150827b13342c39046804b093c9f38024826b0c6c1da410fa80e10fc80384471bd902fe5e580be81b719fc8f0915281b30df48a9867f2539033e4e5959b1e0e07a47a540bb86360c9c48440b1870e360a02dc4d7235d006e48a876e8027004c00d88cf077e0f0c1e488b7033e4224664805b16dd006e009831300360e441c983951192230447a92a1245a16ec12e82fd2279006e1b983b1076a1ff440090431042006c4588903004a165481688ee80370dcc9e188db205e22ec33d870b2d6e23bc2c688e129a6093a009c8b70026233c1b9819d04fe006c1c583871162240c4628321178e552200dc01304fa233c00d80bb0756422439d800916fe1dbc4818327016102ee2f785e70bf2068c0ce8b6f1e521dec18d88fa8037004c13e88cf04fe006c05d81e10756306c84440b18162093a05dc5ef0bce067c2fc81a3196e0eac3bd401b833e068c0ce83210636077c46288c9059a2efcbb98f0e802702ec1e383c10026231445b801b04e62304067876911e9033e2fa85ef033e1d2c3538697211200865fa8ced03be330a00dc5f50bce1a1c45d867b034e3014844401387820f1c2fa85e7033e004c0d0801b0042033c34388bb0cf621ec6028ceb1982077c45b40cf87820f1c2fa85ef0026068400d802104e623043b488f50d4e1a5c0678ced10f5033e46088b7033a17d42f7874b0d2e1a9c06781df03ca363a067c19f0026068400d8021198621ea05dc8b7033e067405d80bf9ed608b479440bb833e06745e540a9871203ac05493c681634f9c45440958b0e273a049c19f033a246203dc99d2e2101ae9398f7680c306cc443404d86060bfc1b4403b88a64d6a00ac0151dca013476684430076013400a845f00d500ee75780151dca18a40268ecd00c20054772860307e600547728061009a3b346bd803306523bc403d8e1700c6024c03c813302aa04fc0a58ebf1cba38cc01d82c3252e030474f92e12552090416b80b92226003c0c1852d0206509c8f24093809a3b340308015251e3b9203dc0151dca01840268ecd1af600cc1948ef10c0601ec91c84f5021e35ec03080151dca0134766804f01b238cc211901b1c0a04cc0aa813f007e3afc11f8e5c80f7018400a8ee5009a3b3430190ac80eb2dcc0c4406180c200ac6bd807b1d3e00547728c9903e207bc7578ebf00ea3a3a03dc01500f63b92030ceaf002a3b940308e9f00f707a46bd4061802a3b9461f80151dca01848458c4480c300547728c99002e003403080691c2e35ec76a81f11d7e4d0403d821f095501ee9a081b703760ab42ef85e121ea075c103887480d735ec0358c99002a3b9475781f11d7e07a474f81ef1d1e01d401586b11dea3bb4584825926ca00346ca82f305ee4d0499a40758c3e08ac9e281b9001e003415c82ad03b643d42f4820710ea4432035c06b00f63b540268ecd1af600cc00a8ee510c20c3c04980751dc1024e00a8ee5009a3b346bd803310ba430c974947680f701347668d7b006600541778ee480eb01d470b80c910f101ae0268ecd002a3b9430191dd0cb63b5400a8ee50c5e312201dc05300a23a7c94b8e5c802b35ec0e5803b1d3e01347668033002a01ac3e1830f2879005600a8e8f009a3b3421584311daa190c89c406b80763a7c0268ecd006601ac049880e80d70054747804d1d9a00cc0358ed5012a397403390f9248e3b8477880b10c1200ac03d82c91c663abc9638b3508ee)) (q (ReplayFast.packedGroup 6 0x23440c888ab296a23ac2d2883b0f0223dc36288cb282a02bc266879887b31bb41ec47f7a19e44fc031921e8feb1c2437f80588f87047c5a943d9869216540b283dd07b20f6c41644c1874216e43e18c0c869313041a488f08e2b5afc04c83d705821c523f2c5ad21011e4e0ba80f70fe6004c11680630a0d18a62dc819f031917f6121818a86930d24459447988f2126e266970687af026404f8028869f48b4950811b27f25afc19691bc86930d241eb834f093617f42a7854913e609bc4f545fd924e246c13785411241126e1a7849b124e243c48d8541124216dc1d794192ba2242c1c88629122e09544d089068937161c2a78549137e27ac0ca9419135a0e44314975513be40bc4bb434fa9a60d3c24d89270ed21f9224dc5530a9217f424d434f869e22ac2a98549032a26ec04289c2869f161c1ee83db0fea249c48785bb075e1e4c19489210716169448097550cf60d3c9fa47f5a9a6161c2a98549093616ec1d7832907161e4c4e1899912fa0c8c3f6c67b18651e4e2dd80850e0a13a4287c7930a69126e4ec808513ed120e1b98587129e258a1ebc34907ae238c2a088eb127223da1ebc3d70692120c09983bd27f223dc46e835b093623ac2a387ec890717042df87f687af0d2428787f5102a1b54408858707ae0f6c86b94b727f2023440c8895103e120c33f880e9033258c9d0896e902b1fd440894b7077a55941b58629137a270a408c9f3135e18a44df450f869213d4408850f127252d44e34811869218a43fac7f5102220544f389f325ca268c9c688990f0a261c4b348158fea20442c383dd07b620544ef902f12ee24e44f585a50e16223441c834f2ea920563fa88110a8224e44f192e513324e3444c8785130e257a408c50f1272143c4f389c70b425afc85d9257013203741a08807a7e200a2287c50f135e27dc2a089f28feb52dc46883bd06aa50442d380ed0b0e1fd446e83f911d6151c46a47f587ae0f741ed8c830a2620e461643498692201c46e85870b5213143fa480fa1ae22f2403c8eb0a8e15243f6c7ed115623541fc83bd2d7e4fe49f98355013215cc27695d100511fde2c387f58cf20f5c1ee83db08fa207c44a948f0e8d1fb6475854111c5143e4e18541137d0d261a4850f0f3f0ef41aa94108a1f0d242d488e3023e5044a098355071e0eac58d879f00c602e4040817d0ada143c8f9445d862a11723cfc5a90a76143e3768751113e410c9c688c6869322ac2a983490a9e238a1a4c3490732506404289aa86931e7c274859f0b52161c1ee83db0a1e1fec3fe90411072410c3a883490e8a1bb436a851101ee13a42dc968d0fe6509c0cf450fa9a602144c887ed137502162dc94d309d2167c3fa904902f6143c0bc86e306aa0d6c20086c9031202140cf47f58b7213a407280f70fe6509c0cf80290836141a3f9c5b909d2167c0c3818b12b2067c1b092928fdb06542f647e783ee07323f0c37317311f460cf968c8f87004c0c447bda84e17ea3dbd555217515a63b485688c53134c31447b5ad96454a3cfc5b90b1d13c6278812901c648fa3ccc3d907b6169c25c479581da0ef4b5f93f906ae02649a982c100520d5438ad57903091abe1d5824303091826160922c8bfb16ec2c745fb817649aa2c7c38507420ca2112c3a1044a495a2b4c53d0fc9142e47884c18b1e15a42858799098227dc4b989428ad3142c3cc85fd0c1213d426085690b1e274c4fb85b307461c542e693e327aa16644cc838313c63fa44be458f8a161e642b4858f27b627622c7c5430c11142e304850b0d5e05942c785430b5a11e441585fd0c1215a443981090bf615144d592a512211abe459830d0bf9142e2fe84c10d5e142c30483d907b605942c785af08f220943ca47998eda17f2285c5fd0eda142a3cac695096d1abe18689428c1317f42da900b11c517f630488d08bb31db45cd451b85ca3cca260c7950b6213042cd85cb0ad21372260c6090982146c5ba89c68a371e54260826f13ce252c2b486af13b113062d887950bb213040b2834f0bfa24f2260c6950b5e0f641ed84790a3620941c7908309811e562d8860911a216649e94793a54203244ba478ba0861ea4aed892520b11dee0ce8029080a143a3b9c0010afd18262b488d509962e7c47b85af07b20f6c3044771884243bc2ef800d08191cc620697608e5f019c87647158e2a15442a589ea8e2b246c2a189208e23193416a470f8716436404b817b013a0efa380c40b08121bee006931a8ddf13748e546d9a3e614dc38482d48d9b48b41a594f7228918a61eb83db0c5117f61ec83db098e16bc2fe934c8d8f1d9c05646c587ba0f6c2d690232031146e1ee83db0b5e146a357c67907ae0f6c26888848d4f4f0cb5c888c8d270dcc26391ac8beb063c49f45698bea135c261856907ae0f6c46e862986e6164431446778b360e2c86c801302f5196e3d4953c8c6b0a14ad146298cf24de2305d1c7271911d61fc84750daa534473e867115f6455a2fad1cb116605948fd88f70b6a15a42f785af0be915a630583d707b618a426184d70ad22372314d1af11a1183626391368c17234418688b28c1359442fec695104d17ee1ee83d90de614a22fac3dd07b617d22fcc59916c117d646e85910cf24fd22f7c59921b5179e34888888bb316542c8893c8b1719e4a3145698cf22212299c7852c01) (q (ReplayFast.packedGroup 6 0x93e11f8a8f155e08541a28a11031e28a42cd85b5049e29d419183d114a640bc1c590d9154205ec01f8097054e0efc54182832d2a2a9c8f184c305c21e621e8c23f151e0c8c1a7c3952da5093e11f8a8f042a0d14508818f1452166c1b983892986388407a82a715060c74127902f012e2a841df8a652d964f0a127c3891c4202342da8a53069e093c53285af0cf61f2a1a7c3891c42166ca6180f5054e54244da9224854f0e9c2268081239908fe10a830d042a47f411f82a71452284453a80d114a6085443985b50eda402c1e98101066e28fc61b81b72de50a9e1d08215070248ba11fc21507420e0c9174215955a085411f8a8f01b70d140ca8a110b76415454186d714ca48b408a81931452161c1b982a714a607dc06d8a752d9a0c54553916d27f20d3c3fe808d154242fc33f9400854f16ec82a8a830dae48b495083af0716435c55382a714ea0c2e36d8283062a4294066955502ed0a9eae793c701020b0211fc215074608fc5148385257508fe1a28215155a0644508876925cd08565568aaf042a29941e88a8f047e294c2d48345032628a40ca8a1108fe29d41d58395054e2a0c18a830b154e1b6c8b0430b877a4fe40768357011a4d4c38a8aa10cfe454c3fc941a854f0eac08e8339054e2a9c07696bc854f0dcc9c686db111a224c82087db27221bb41858a3f0502069c19082a688ff534c9e392e5154e023455084c508ce11fc27d9404847f0d140ca8a11032628a41ca90d7047e2a9c3058a7487a308545328aaf155a1df452984f7070a4aac1e88a828f430e649bd477d955e13dc8178aa10b0a0e7c466902f15420e1419e92ab14ea2a0c33c83792dd24ea227bca2909ee294c1a2839f0322284481c8a7506ee1d6e2c3867b0d2a133482344f7868a06445fd8a10842b2ab455785a9068a0e6c27b8a8f032606545148a110b0e0dcc3ad8a5303ee036c53a877d15065b341418315154e45b448e93f901da1ff404690bf18ae0a8c10a477da82a1d86057940e81b74f1c972808d01b62a823adc345032a28440c98a2921ae2a9c3ad89e914e91d6e8178aa10736573c83293c70ad6025c16081870d1f02bc2aec69f098a48aa27bcaaf07362ab42d484f71452009c44f90430e16294c8178aa10cf2134c97844f78b520d140b2819114220e8481c8a7506ee13dc5fd8a5289ef1a5c0fb8979039a0a0c057941515050d161a2855d151e1f4427b4345868a16bc557455d89ee52e418680af14521d84557914b0d221a3c52989c9154216642ae875a8d1f13dc3b08aaf0ed60d142d183830d1d1d862d7834489ef0d142d38aac868b0d1455684f714520c3454787d1068a2ab427b8a29061a2a3cab58aae89ef0d1455684f7151e56643a0c7d1155d13de1a28aad0b6a13dc1c187410ed61a3e80f868f14c91d063a08a650eda407a3a0caaf0d2a0904355876d1ddd13de1a28aad297202bc52989c91542166427b8aaf22961d6c348855d8986157227bc345155a2724550906b112e1e0c44690410b6a1a549d48a8320aa2844a559095154e132c8f78a9888fb031c3be4477872a0dbcad0434588ee0d145478373103239cc3b08a52868b0d1455785bb0b0e11dc2de858f154e206481684cd14a6211c424902f103a410c55084df08ce19e4644847d09ee1d021a2c81914a6161c23b902f154252cc4239041068a39ca3cdc39322a11df6032813088ef11dc2c3881914a61df439d8811205a29d44278785147e1da4547911b293e2054532477d9032294c514837f08ee16f4557876f1ce60e0c55087a114ca09cc99f880f0fbe29d223bc8270b0e28a44158aaf015a1df453281fb205a133442484770f5219c4a4b808d102229d41c395530f3520465148587205a212482190590daa1ea4a4b808d2bb6033426684770ce20dfc7398aa10b7a5a3cb568aa68efb1df4547883b1022131455048118efa2a3c41d84c314520dfc88d84d517c6204241dc39314520dfc4ee477d904e161c514838310762994139877d17b520ee413838310562abc2dd868e905728a41bf882b1ce62a82415c5870f4229944158a8f105b133434a97169057407c41347a194520dfc3d048279032294a407ca292d1e2a9c2c38a1126661ea442485c3098611d49b947a18b0e28a41cd917b0d3e227c3d087a92086130c2649059153241b44074761a05e2a82347c3a30ec228fc12083cf0d1e3a840e193b71505206e2c39754903319ec1be84cd219920567878a82812b0254b0048119532203e23a8aa68fef09cc3efc33d23191f463b3939d015a17442cc869109862a843ccc37322991b5e91683730b764154541839106061e641d795d10dae0c4c889833f14ea28fc405938b123a2a9c3fe86d50a26410c20293c315411b5e2dd905515060e4418187990dae24742dd90550dea2a0a36bc5bb20aa2a0c36b86f5863628fa36bd22d06e616ec82a8a8307220c0c3cc81090e960ed41a486d50722239c3fd87fd0fbe410c3a386070ce619ec529956114ea0a0c42286d705ce18e437a47998b2a164451496bf15411b163ef87cf0722070cacb450b8c9a1fda1e0c3c10fa111e6057941287b3169c73943498692142c2c481650b4e0f6423c43dd8c4210221edc6e72c4d0f661a4850b0322064c46888ab296a23ac2d283db0ed248b4a4d810907b10f6e1a4816507b60f7428585890326) (ReplayFast.packedGroup 6 0x274ae781770f5a01142b8823d06d23ce410842b385760c2c1598c0d015e40bca0c826f154a2a1c534839709a619e42d384670d320d1c09e42b38d1e16e41d081892ba23034817858f071650643a59555217249942b8807d056646a433887a107364dea3d0c7a114b51d2e2a78a63153e29cc1bc96eb004d1a3e60680af205e52d45018a0d0abb0e6c2ae430b91c20aec817838b283216e43a5819514062834503858511c602bc3478a150e760ebc91695d10616281403e95550b4e13142338177056646a433896b7111a208c25e869103b50c2e1d783290616283a471d419140e0e2c2dc818b030e238c1af8129025a283c4758029013a573c0bb8a050db60334141831521491a3e1c9902f0d1e2832466c38b0b3e1eb43c9c79302f51d2e1c585b914121d2c54983af06525c0a3a5ca0911da02bc52e941914f60e5c817874b119923b6a0c8a7b0b72062c0c388e306be2a34475819f2b9e239c53648eb812e022c2b787ac91cf0c644c048e3a95a1fca470c2bb0f3e40bc44e86ed2826506458d80af28220e3c49c88dd919a235646a8a8714d22aac46dd6cd14f123562d487511146229c3e9878511aa29645358a3303861a7c12548d586da0ed419088cf862a28d2466ca5d15261574545489d90de504c08f853b13b647cc031856d005202043d642bb8b7216f415d83ab2822062c85980af211e0c4c13787f7283216e44668a1f13fa28b450e85a70732227414184132d2a2d5c2748a26919b50642dc8191140e285450285a707322274141841326de2d5c2748a0e8577233ca119419282602bc49c94f9119a286c50f82bb145923364679423282602bc49c94f92832064c53d8a5d119a2a4a468c69f209a45ea467d419296a3034057826f119e064450a8a0713fe233450148cf9436285c50f8a2d119b070c465c5a9297e1a5c82648c98032003408142319626153c60140c3803e030c11848c78d2a44da462c47d04cd230e04e802891831bf414d48bd816a02ea45dc69923b122de2c2801c916b1a6457948b3a13e0a42458c3ab03f60e2c43780750d5e090c16095dd031501d608a80dd00e922aead888a082e30ddc0b848a98bc6476a445c5990b8a135c3b941c78e6630e40e38738910b09cc0fd8383186a08d430f934b2cb6144a441c6712ae50b8e34b81f705c6223243fc3552aa921e6078815c90ef1a540e448758d5e15cc06e923c90df0e2cb144867a3be222a432c3d72175218e849938c90bf09cc5ff485b87062166139933e907f161c2e190bd22a520ee3d4903e905707c4b1f42278ce25a8a10fc21f044e0da2354c6a929d9209e074809d24c920562c696b6902304c44da80c123251f462d790808dbb1b7443b87d0901f1cf4892480d875a1cec0fd952101460e2c405823d0bc6540c02281bc90170e2c051952106d2387411e470f8b361c3a1a4d5d31d6103561a480d48ff30d2440647d1869220fa005c34900151f2e0fe82c88f330e2c170474d8b32135c9aa474387120b822b0c59522b50a5e82196b70e86158414b469d872e2c0231bc69d0e9a18dc25b4713a8160e241428333271258cc38982db0efb090cb1d47419092213cb3597428e2b558c787813083930df40e4422d816e08b237ad0bb1096467404c82c90d5d1b5e04696a288ff54dcb6d96a905210bf63b4853c85db0de473942e78ed2407a10ac2852931036e10a8a8f01b62ab43a080db155a08545478373072a0b9c50892a515060bb437a83b485db0854b5d8a8e85cf0854547839501b62ab41b9847f068a063c514838b205e0b845508a8327860c7483c40db842a2a3c23f8345032628a48178aa10cf2036a10ac2150eda11fc10a838307420b9c9ea8a1085cf0e841e783130b6a14f47f3926114ea2a9c4c08a82842b2ab417682150ed22aba10ac215155a0bb41e4847f04e6299451f8345004e1a5c1cd889f1142228c27b90430fc61f4c550902f1452064482c8a110daa0bf453a848d1506070c18b828304960b9c057860b821249da246c11d02c10bf610a827314ca009c451886b0fa60e6c34b85a9147e0e842468a830386133412582490d7e02bc1a8865524ee1cd408486ed277d0bb623f821504e6299451f838307420f3c189860b155e48b495080ad2936042405786910dda0bf41768a828c170e8423f8383068a0f3c10a827314ca1a5c1cd84f7154240bc51481910682284227bc5a910cd11fe10a8a5308fe2a3c13d867b01b62ab427b860b0ece2aba305ca5308fe2a3c33d80db155a16d49cf93ed09962a842f78a9889ef19ec06d8aad0b6a0854ae98aaf273e4fb426191471541036e06d84cd27322aba246c2851b3111fe529847f155a16d4186876d201628a429e8aa714ea3fa486e8aa088ff294c1be8215068a123451481650322284433d870b111a11fc55795510ed257ec54195d314ea0a0c53281f72bf91236529837d0cf611fc2b48aae88ff1a5409e444da79a4434032927687a3069c18b8f28849f0eac4fa8189022a090a11fd06b0f0e110210ac24f042a08fc54792a515061bd410a823f151e1f445578373047e5d4c547424f847e2a3c10a83451422063c51485b50b36093c39d83af245a4a84ae8867714a60f44541834b186e53dc1c8831d0af20d4c179919314ea458440591bb0daa123455343d1842a255412742e18b3638840bd803f054d)))) (q (q (ReplayFast.packedGroup 6 0x8d429986811236097412b89070832194a096c8f701ff3cf401186d3056a222414d81b505661c1400a81fb070e02142de8939254212e412e8263046e08d4341861d0c2653d407f84cd179e04b23d0c4291e851d762de84cd2d350ad647080230b7a0ad43ae88070f421fd23aec2b511c2008c2de876f0566161c3558eef180e1b4ca0c84c92e722a5c483875d1dcd0ad601187050b6e1cec03ec38725420ebc91694ed00fa555413e8363070e08d411d82ad056a4b2439a48f987220e4c52d48e1856616f426f84cd11c114ce15986ed0e0a248429988e491ef0acc469c5bd09be133477147f5867e233c3fa86e513a21ce2403d1f309de047c29d833f0ede1ccc39b86e50c86201a374c4090c422632287c6e911f1136e274853500ce4842264c5b90dce13a4b1392870b3a0fbc42680010a1223f447b44b9875616e4274873b2542558c121850f08024c2a011c085056613242c3802314da28845ef8a8d205a21243d49749019a58dc5458a6d0b4e0ddc739445d8b4e119c26284b88047117446984db09d2161c159942b11f6212442787a90f0a4ccc34d802288bb234c2d384c909b613a40428587056650ac50f845d0d361b544009627104252cc51248d3810a28741b885a70992136c159854d1ce629c226dc4db0566021446989091092213c3d487852cc61a6ca0c8a8092130acc0ec48d38566289c2c388d32719136e0428a1d0566169c2c388fb108e212441187a920521eb4266882d09b629e247dc2b320591536b138b4d2c6d136e95080af023e1c14a76853b0d22104c25f44c9810a0acc2de85870a9a2a245368a210992169c2e188490f52598c5469749019a410c1bb89f10e8a26c436a859d0a26136c86081128a9b133404282b30a9a23ec2c385a70b86212442787a90f0a40a4999869b0f52598c48484e92856008e50387c32cd6008c54349098f5a133c540454d856629bc2dc854d0aa629cc50287c3023e484453c8bd32b6d23ee2c38a1d0b4e170c42787850d365d3247bc46b033e23d6b46870911f523a6b3588488db3047c2dc86d891bb04043d68e3491ab235455548db833a1442287c7050a1d2356516968f14f1233e382876e919b23dc04d80288f5b51e45138a0f01a229ca31ac73b03f623a20fcc1f9119e28ca0fcc321063629aa0bfc6792d6d03262d38af2810b02141c580c90b3e52b45a981f901da1a3c04b817e83f32d4c38285b709d214d4033859f2c0a52b41c581f901ca03f20fcc38b02f503260648939010904b67628e2d03f23b62064c0850e0a16dca768635019223d409688330f590326064853a8c6b02141c5922d11ea05dc042870529da16dc1d785bd245a23343248b4b11ea276c39d838b205e18d4969911d008e4cf439a82af0fd118d638294ed08c6197c31a85f10da61a1421894c4919b23d43d6c9250a6918d6231865f120e0f1414d81ff20c10326a7680c9243d0aee2ea891c856f0a442f58778810b40bc04282bb15262a7415b94ad124e154c50a42b795560adc49044cfae6643845ad42bb919a16e404282bb20aa2a5a15dc2bb099e0e540428a971162504c44e80af0dda23522f6c3151409133e2d482bb010a40bc2c382b3151229b45458379099e170c424904308361d1436a95650aa6282215dc0852c0a0aec54b408b866618d2042c38b010a0ef404542b78b72415445882bb150e236c534408b810a40bc2dc941120aa22c4a098b1b113a0e3c05786ed11b90216042808b124106062628a0c811750640459705072a0acc2de81810ede0dcc15b87fd2086258c36a83430e650ade1db85ed2dea0c845024181ae0a0e542d482b31211022eb82902f056616f40c0890b0115060627885b92e0a0e2c15985bd1216573c4768943048623d40c087ad02ee15c43b7807d24a60ada485c3950b52242637691408a6714cc453441b951a4e34536408b8116106c1af88eb2b9e067a20dc08b11ea276c2dc838b121205fc2b6856f0a6a242c488890c8117276c2dc838b031a14ec10e893d06be106c461817f01160b6a4a1c53b127a018c46187ac856f0adc3994927924e509249ec56d2639249e9b49564924b15b43d64921942a153c555491d850a0c4248dc6830d02016247bc8f7005117b65218a33146e27fc1ca85ec922f59c4b2d845e905720ac25944a189c212849c384a4922b0014adc490f872a243a488c4f111ea15bc48581b30ada04bc2dc838b03f608f4035925104e1243e1cd973c921b1b4c20c890f0dca01640ff890c921f06cc1c582d306c6243613e95a4921704b40cf843b0115242636984f1025a23d4097838b01ea0b6c21d808b0afa11b49298369291624243fa89d10ede1ce2484d2670e6a241c87b48f5812e23d2483c65d0cbe016225ac3ab0969240e737813f1b912406277853891ff0b7c2bf48fda852301a47dc4e905b21fd447cc40307dd23de21d921c91eb02740cf48f38ade022a478d0e1019242820eec8c903ba040a477c0970d1d1a6e1b6869a8d1f048c34748c3812e230a271c37926890fa627183e891db0d7cae8843a91c716e41d5818b031204a412148e184fa3a9a403c0590f431aac603474b805255d439188068d1f04640144347898a2a9215dd5cf05750c2e21d8368857703ac98c93c7012e00a409189cc856716e4a0c82bb071640bc15983ab03f6062c0c480b5033e) (q (ReplayFast.packedGroup 6 0x11ee33d870b23be11ea3f4c4cd2bd1192e38394ed134a192c14283a90e761fa2498c545153d24a68bd8bb6924f0b14492c20100511f2e1c383a706660a149c4964b059a54dcab482c5041a1f2a34ec2c909690aee2dd83af2a9a4a820dac38b0369042e085869c845f02bc45a41b5875e16ec19441b38e760e1c97581fd07520a14a9b81b5036608bc16494ed0576487a490c2012bd910ee21d92ea8f971f2c96f491d86da069cb278351054923de2a480da8767152406d801d803a0ecc50648018ff658521d9c01d11ee06541b984cd283229fc18e83b3100220842c3902a923713349cf48f780ba0074545405d803a283400e805d0b72163c2a78a9e80bb23dc00e805c91ef09bc011801d11ee140c5d248f7803a13342d48be511ed22de0d3821680bb0644512401d80ba06042dc805d123600741d5818b116e16f426f80230cfa1a2cac98fa2923701742dc801d0756062c057941908ce281c50a8695073244da45bc02314010176262805d004616f426f868b158605446f3405d899a017241fd3a91721155e1ce825f0aad132626f900c80bb008c34585bd1586252200ec05d04de0072064c6990391007600e84c901922982264c01d1549032600e805d181a02bc2d488f703ee13240e6401d819229a4064801d00ba134ca0c8c0d015e20fc90a8ae4907f303405794190b72134c0c8883f0b1e16a434a8af30f02228c9d4854f176120fe90a8b2c8193017406488b70b72246a064c01d00ba20fc60680af116e2af42c5888d1046032248ac37f2dd922de60680af0ab920fe0c89419143e28b41cb869709ed20660c88a1a8abf0e6cb73401d9032157c02e801d107d157e02e85bd099a137c1378914803b206400e8587099a1a5461788b6803b16a402e839b0d3e1d4c4518781003a157c60680af099a12f245bd419175d20fe1378bc29033131440c802300ba09bc41f481980ba22dc011826f14ae20645f285a31237163c49049158d561a6476e4911945a024452b4819945a278452b46c586361b123fac9950fe90b1616289148a07169c40c439d873a140a486c02301b51b2631086c884370dbc10d490b86e2251a484c597125123ee1c9839514d123de0118a4e91a70c74469483f948a298453485a9107d23ce1c9961491bb594459848d386e20eca36ec6c30db922160cf81888f6b0dbc8b6470986e61ed2341c19f030d1a061c480f502ed0176011805c89932a9434b8a6088db1314545444783160d7c479895888331b4c3728058840b11b4102405d8b7a137c13d84cd00b90bee1bc91ec8567111c4ae405d8d162b0c7d140238046017480f802300ba216c011805d0fee008c02e827307064aac159802300ba0e7c13983830b7a423c4718c0d0e461ca4396800f0d06221417d84df2a250ace011805d0fee5064011805d073e07ec1c180ff211e16e4011805d073e09cc159872d031201acb88972a85b3410c384405d804652d4264868100460acc13788f70d560174469841905b113263408023070609bc93086ab2b3a0acc3ae88d3083240bc46e86d31236132247bd1312b3a49b4386833700ca5a1a41dc1ef1e351c2699c883a8d0323ec159802304de23dc02e89090d56106416c8681079201ea20cc4190cba1c2202ec6ab0b7a13342708edd1ae6017421c844f088a3b4476c924f1d8924265188a4311fb161c00ec4cd003923de011838305665cac47b92ab2b3a01ec8d348f791ee23eea0c959c91ef008c13786ab05665cac54b83c90d02301c8178eb7120e1b4c3d681011c4e38940f28d448d030acc2de84df099a506434048f19d6e44e43a7430b8d9e0c2a384c7090ca5032634c80c8901f0e7440748eb853e26e2470c73b16d1233e2db958c8473124c11c48b3803e0044b54862889931324775482b82c64b4c22f4807900e37040f08f60900f07ac7f042218442201c41581df1b3613ec6d2482b9b2213ec6c2480783d6079478284fb1df50886110880703c236f2403cf6909f63d7a280c7090a0112ce259882b1b9207a47b542d9ac4e301c16c43d9a65614d217dc5b9073e09cc3fb81fb04de0e0c19b872301fe14d40c482fb00d602844988c3507b2427c1e247f5a3d635140a68d6c8dd3595c0aa814d1a951b462b58575094d1ac62ef92d08d0707ec2dc80ff11e214d2340d59d0cb73ad46b981e51d3114ce9a3853a890b55cc29a4429873e0e0c24289c50a66427c84e924d085114ce1cf81fb220e121400c88b289731c8422f43e988be245c24e823687b308ec30f823481ff15ec3688368810b07f4475407d889e110c6e6402380fa008c07f8085056628841ec854d0eb90f66510837f07b22a2a011c07d07d24fec07f80230566161c54984cd0d2a30bc0458a7a825b0dfc09643e981fe02141598a2114ba2a341bf83e9152604b401343e9931601f61f4807d004616f425c876e87d303fc0428a210b0e01f40fd8023070e0acc2de86d307d21dbc44486a3053640b448d81b51092196c11e43e980fa16f41f485330edd184e9d58a7a8a67008c36980ff11121c1414d9527067e5c121f4c0ff15162a3401182b30b7a2a2437483e8825b2f6444f407d8b7a008c3b785b70e76233c03e40ff81fe04b2264ceef180e241c3588ee6856b0e1c83840ff80461b4c07f82b503f60e1c15985b90756238ca08818b09921d740d980a1047a) (ReplayFast.packedGroup 6 0x27aa305d49728c60234441407b80f60bf401044d58392286221ac4d517c9092e057862880f700840d685bb075e09f421a8891254248b4ae896a92c2e04c4011801d04aa508c51b971100f64c5c3a7424984960d44057860b277d008601089ef049252d406d89e905e31504555424993ce25a4a5a80db0a8227a401388a30fa61a5c1cd85a5147a2a040e186f311960924057835124ee042417849ef804206b44f5802301b60cfc2a09057151927ae0648a4a93d30cec82b49e7874209e481c49cb867626c60758162804300840d689b1141226c44e58a210766009c44f9043205e1c2c52549cb952626c64d88a15073627f434b802709ee227c5069043205e1c2c50049b187020ecc4d884c111ed26c64d888f700460b624d8c3b3145a40bc0648a5680bb130402e432f87420cbc48ad5d528190b6616c8a18914b1c2c50c44c18b42495c260817c904315f4a8b4021835a169c01083b3141a245450a40218b121aac4e5869f22f6227c45290431042279c504837f0e8a0e8438586d51402008c06d937313fe150419e87cb141e11342ce83f900424b2c73e89b093cf16240c8902c939728540c88503139e295a4e3c5490a822c421e0c40508060f024b1c38713c924de2818ad4836706cc96d48f9824e49c245dc1fd24391c2637384e789da039c94342d98d3e07220d6c2d9032622ec0d68a5914362c6ca6980db0577150453141ad85b2064c45d81ad05762874817869314e10aee0c983b1067e0e1c4f0837309ce28b41d785bb0576555434c95670279139e0c9837312d2287c01180db076253e40fcc31b100506b616c81931176139c5238a1d035a29e4aa8879b14e207e4384479ba45a045495089390b761cec2d08795126e1aa6044857f09e617ac2f886fd0d5106b60fb879b035a29c23cdc5a90d3e0734057941301b615043ca8a7289cf0b6445d833f09ce1e6c9e390650b0e15acaaa93c7011a4b941ae83af2662295c55286d52c111e6e0c9876181922862273c8bb05b21d843cd90650ad64f1c19f955506ba4cc48bd86d509ce227a3cdc193143206b451247618b52064c1d892e5143207dc3b080db22f6227c82189630daa150451394e30f0f151ca8047618ec2504a1dccb2b20322c8a16cc8bb05b20ee448685a514b2161c1b98e730f3629c42a38541098640bc5378a7308ea28721dcc8bb05b2291c52c870b0f0e23ca16cc33f138e25a44f088f91396286c1b983b905b21ff24e5c373121a16942c389ca85b30e1c1d8827d05b1272e266879a938f271c4e585872946291447c975492d30e1c19f83a7050a25a4ab495370419279619f86e7125e4be439c8733051259724f1c4751539278607593c7013a025c1608158939b2aac80c8a80917727340ca8801140606541d8942329a6283c45d8a0113bf008c4eec54101b522ee1c9870b111a41043e78027142a22ec95049d9a0662bb24e6c9cd1396280a4ebc39526f527364e58a59139a274e52289cf8a9224324e6c5872eaa23e404588f69397161c8a7911a886b0ccc383843493931b9cb0e49c78b7a0ec4afb46f78dee1ed2400c1951409083e2ca880110e2083cb97477b8b3a1dea4e2d607042d0ea692485df214d045e1d487070672045cb40474986f2410c3a449c38b2a5d520f6c1ed1b223d1c0f48f04852f0a5c3fe49bf86ae496a065c357019526f66e28eb9028639124adc38d06d107b60f681e303de36920f6cf7b03c237c20f3c1e703da077c7bc41e79e8a079c781443d937a10f40f381f11b4510f67bc81e51bdd01f621e807d12b510f621e84490896373a4decfc71b8a07a47b249bb9c4604fc6a249b99bca10dc6ec49b5808e10324d8c573069526b661b91e48d0716e4341455f8abe227c9d449ab89d226a24d3d28b114522ee05788ba80e710ac03949a3863a200a36cc6d9282525ee233897a93430dccb764803872a200a4cec31b2ea52666057860c916b22d487296908d8b1b1418d8b54932f119c2638f4e932b0ea4b52498d898e4dc24c5c98102c510d61d4911f086a54ec887498181be03bc014417f8ebe1c1c19c82950e65035e509817f141a52e405780d728320c344c089fd140e131c33c837f12ed26061378a1481af2834346876d01b6262c2d6830d074214f42c8867913022634b768383203e2ad493083cf141e2b8c572831301ae4e024c5c679142a16d41d095d110e60c343b692292d3225fc80f868b131526462d5905a931b1a2c055898b929638524c1c0cd20ed26061bc837f156d11ceacf8473270925f627485970b6a210c4fa80b511c602ecabd85fa929f19fc8a994d5112905fe5068a0914261a4c0bf897d0756253a0bfc4c725421d9c5ba939d015e02b406d85810d2205fc23385ab26c525f64be8a1492ff16d491683af12aa2dd473f497d872a131c34a91cd015e48aa306c4670d2a18324bdc5ab27ed25ae1b9896a92f32114503494f8cf2253a366c9550d9922162dc888492ef0e645a244818902207c44a94628bdb17b4562832115dd25d62cb851092df0dfc4bf496786b20804a85426b84d610824afd41915c92576abb939092b73f742228de484d7254c135495196e227ea135c64921c209aa4a7cae727da2bb24a5c9fd012228024a4c38b06511b363b380ad16ea166c3664947871618d2366c5bb075e1cec36649439cfe48b21f0c60f07c1))) (q (ReplayFast.packedGroup 6 0x16f4950818b07ea15ccb12875c859f0a4c01080e700c20eac373823304da07ec16884e704850a1e1c381fb0756099405a80b7048621ec93880052b2109b62ce840501f6431428a8c372b91099e2c485851575080e4a88b7116ca2d7a073c0e7003a0ecc0c080db0b4a0d24a69806081cf0184a6980e704fe0184149802107020cf414383fb04864a84149802100c216f419e83fb07b61b9c1c0828704860b3c1d595f10d5e15d4a7b8131014a0194b51960306c627c2073c0610dce0a4c01083ab0b7a0f94073833309ce2134357824307b653dc0c582d1014a15cc2ba82030a1e1a1cb5140e780c21b9c1498021075616f41fd80e7050a23e4b1986af04860cb4014876f0402099c0ea873281cf01841fd859d0dce0a4c010826d06b20b4412184ed01ce1ba2136c293004201842de83fb07b61b9c1d582870d5e090c19688c504da1dbca9588672a4913663858b2a87b71b9c1d585b907b6139c00082430c5235a21fdc6e710990b3e1c083ab050a58cc16782cd2c96249a1f2c2930fbe0082158c6e505610d261d985870b86212440e8a0d129619e4a0d42b187f60a6c056426583f60b42118d0eb2521018603083b3003a272406d406187ca0184149834900410186149802100c208cc04582650aae08c2132c28507560e2438981d3a49a074a030c06107ca1d74441842b19360a4c01083ab048208240fd90672ac6008c4b6925305623a4471a8ef303621ecc3dc86ad21fe441476783fd04861abc466806708fa24b476b82651d4101861f2853d10760184817827e80c320ec1f28ec119360a4c01083ab110607ec83380230f4602d405b825709b201847508e5f1d220b740ef8a348f470eac0c28c3722b211f46be8e351d4209c40a487a325720052441c3e5107614f413f483b87ca3ac2168c3ab2c3e0612118c5bd07be0b4404a82308d833ebc41d8dba85a316f41ef89c70a8215241ca86c084db0b44a9583630512560c136486797d654aa1f2c293004216f41f28285066658cc12a85570ede16ec95089a504c626522abc333050a0eac1c0924d03a60b3cb2582cd22b200142ab818487cb0a4c01083e50e7616ec17e92a1245a210c26c88670e5a220c13f971113d5219e1f2829300421cec91685bb1086136495082fd0756220c13f89eb1eb622fcae086a10e9e23c498b89070da630da26cc3ab00461c521fdc6e50dc21c6c44843e5852600842de89d307ea09fc19e83e487eb09cc3b743e587f61c84393829300420eac4e9827f070216f41fa80db07ca061456784d887cb30dca7b931711ee01943a783e487eb0a4c010827f11c6303412b886707fa27ac3a780450fea0fd4507486784fe16f427084cd12ca196c43343fb852600841d589d313de036c1fd818504ae3adc2a489fe93e342a413843fb93a609fc1c08293004227c44f78c3729ee27cc47b80b700ce0fea47bc25511ed27ce2de84e1099a3b6475a8d7303e25ca21fdc9f307f6117a4f9c29300420eac1c0952b06c60a2423e82712b061cd24f8c5bd0dca27bc61b81bb23d20f924f7c293004209fc60682571d6e27ae43389fe93a716f44e9833d0edd274e14980210b7a46343b749c98a82283a433c54f10cd2496492910692cb0f24497c65b13fd23de443964c91c328d480c8a429193140c58a48c586c623121e0c4e90b3a238423483c091230a6ca76488384c65604a86462988d618a2433c503169101ee033807a9037080490e44f1875613c4a0582432c7618a240cc2db02ed0b462f185df0e3103e6a7580f904520b42374d6fd05a119a633486868d83206c56f42d985b228b2197c6c10e150b1e0fb88670e150aee561960e835b2fac39a40c389a62982010c0c3004206b452c8a5d296a036c4f482ba82df2cc443b8b208187008452c832f00421ba406183b31405030e50189d30b0e29a4385837d111a225c8208783058e206450d816f0a92030c06689c901b50b1e1c0805d058e036c80c8a5a8dd30bf419744f78a062912197c021035a2972163c32f04a9030e2a78a62804300840d680c3058e29b41c1830b0042030c16381ad14da29e41cd869726f619c41a084f714e2008c06d81ad14da16f42a086e914e5209e1c1830b8ed25b12108c86f071601d482a95d12c3223b4185817706d253b493c82108dd30e84aa084b3ad46028404d847f858205821dec827010a0b0493b42c78042032452341ff870616ecb3d91550ed22c2c2dd83af0e7653cc0ff847e837f09bc47b41b3a3822324ae340c38042030c48685491409030e01081b3035a29b4061823b058e0cdc13c8a33037e1134b8841bf940a1cac2a9854f0a9229bc2598a72818700840d981ad14da030c1638337089a09e4966872d269e28ca061d15f000a0e141d090bb0b42212caaa9257037e4ff42b985e10186143408142c7835a0084536827911ae08ec1de8a331eb639441638e80877b00840d68a6d04f2235c1de8727140a06cc37485530a92040453784b3ac4e036a1dec0211cf609e45198f1b1f1a07ac6dd423b940a064450e41b38766281205fc0bf1cf612ca03dc50b256653b2010c07b004257ec44181ad004201ec34c84cd070e27ac1de8a2101e606cc53d8891125e25941b1837f04fa28dc0e1813d229a3d643388a8b092608ea0d9c387066206ca4f5c93901b6279e2a08a8c9107008403d95fb035a) (q (ReplayFast.packedGroup 6 0x19744838779040a02fc34881c9145d05be15c871882430d041d080e70082162416b80df250e0fbc06683f902424cfc1b581730f4e1ebc82088990e160cc2090c1c7078e0482087c0410b7a1dbc087827b02dd043e07383ab021e061405b80b5033a056a087c0df01ce09941c685bd0ede01042c482d70b4a033c20282f728661cac13f86c1021e53e411a4265808216f4136827b0ede05be3558eb11f6e064c26a869f14b9057628c85bd09c213347098ff70a3e404a090c369056e59f2020c0410ec205ba078d6a30cd24872020c3ab01ce01041a082f701c20454121818b0ae60b0440d850f05ae146413280f10242161c36a84e3113d038635780e102b90996073804106820bdc1d5850f05ae037c0b081150582090c100881b031615cc07893fd019e0b4450b83c707a1097eb1890a70bd2551a078c1090506146406f83ef22be0fe424984cd1c26044c078829f234228b2078cdeb1fea10e4511404181ce0b5c06f85bd04da1dbc1c680410aae033e1d581150582090c36582648083037c073838d0dc61b7c1d5859d0b7a003c008800d01e210143bd86cb2b7615cc2bc924d06d2062c343825f093e55cc2708041120e033ca7c88c884db039c28a826d0aaf1abc070815a84db039c28a83ab05ae046c08a82c104860804136451581e21014289450f81be2872276c31526fd11e618a8b6285d30c5c17443f589d21b621a2c36d07e9039e27680e7068a11dc23c95510b0e15a454f8a81151a0de41c8831514a219fc9bf44ed88f2037c539447988f20d1223bc0750f350d1623b834514a203245314477868a039c03a8b7701b6294454f9153111a410419589cc868b0d1423b84ed0a82036c073941328220d54a84856d283252d448780210b5247cc37688630ea10cae08e8339065603a40ac447781ce037c2d0807513ba504ca0896a906aa05f41eb806328220d5408f94b50266247c29d939b0e4a09d4b728faf1e3636eca468f9e81971aac13d876f237101d6b5f8075022a1df4160407587561abc0c480dd00ea15cc06543458a1e150406d8b772832008453496cd150d0cae82a811d10e908561b68bc507ea2ec207fc769233d039e0738477068a085495080df296a0ebc38281db071a47cc195955101fd0d160738344842b085407384778a06294210ac0e70b06085423b8bdf068a037ca5a8a6c868b15041a2450f93ba52d45494477842a160c073851501be11dc28787a90ffa261c52145158b521454b31849b8f52126a28ac0df2222291a287c0df14f111deb318a78842b11dc10a8a2088ef13b40738a2d143211dc50d44ed96ee27721fac3151005039e06f80e702ca064c1fa955109da29445398a8d15020dec141955115024a84057876925ce02b4ae98691095a298a276c47907eb039c0c985c10b7e13b45288a8d296a036c555906b07ea2234a0a86952082208c05784bf0a3e4242276c19302ca037c2a080db283252d45bb8a7b09aa292c536855f14b9039e51380e708f324e44ee40e781ce289a13bc6950691039e0738215a96a2772073c54101b62ddca0c80e6839b49e44a640e78b4e039c5928b3f165e07dc34a8541039a11e459e40e780420db4b9c827701ce08544538785076a0c8418a8b16842b45ec46e40e78d562cac58f8b3716621a640fb8cd70fe1037e10a80e701be0f7c00e80db0766139ea1194d313910f7ea1194d3052600842de84f101b60f7c0ca89c887cb4ea45eb43b9907e2e5a090c3b91651039e19f8293004224ac09080e681df03bc0b140e7852600841d5941101ce0f9226cd2972202117a26aca2d03262a4a23ec8ab2031085617e8215070211f402e80db29a615244e4447d842a037c19d80df08fa1334500909913f911f60c8869509a90fee1cc869512450cee50a819114590856149833b07420084a089039042a0bf449583e581b60f941fac0db0e162234820854113990f962a08a5087b713341a4c37d23910cc652493a914ad0bce00e89dc81bf0a4c06f802085df0e6430642cf867e1b4c38288890d461a8414d84192c721cd2158d2730ef21914230410f8986043c2318a38850f25bc424412182424a82136c27f220d099e37082b0824302d405b898a81bf005406f80e7850a04741988121282a02d44c0815c81bf00541d580e7067e058c0b080df01de046c121827f124909960c58201236908d62e1884701f7410447040f9aae24db42fe40e78756005419d9039042a0054afd8015067626c400a94b50b0e03e4073801513d252d406d85410a062e4a07cc0150b0e52d406d85a5099a170c424904309b21ea400a833b2bb603340b140e781b61bcc1cc84cd16a101862d085d705e500562de829300420eac03080e704da00741d980fb030203e405b825709be24bc4868c8b1dc61c543918e5b0a46005207cc0e70526008403081fb01f21b9c1d5818b0ae615ac2bb951a81f30a4c010806101ce09b407d86e701f2039c149802104da24342d283b30302007411983ab0b7a099c95081850316170c26f8577108e419c820847d0cb6238207dc01d04660e1c0fd86e70756099405a80b7050e25b411a80fb295a0bba07dd19701f630dc02181890ae6264a143c0b7016a0a1ca5688b8850f0e1c0fd961b28820a1a132c23304c909b6149802101ce08cc03086e7075609b416783490e12090a1a4c6e70756) (ReplayFast.packedGroup 6 0x212433887a912de05c42bc86d68147120c2dd83af0422028c0ca858703fe283c194838b14021c2c44c878502ba281c198869107b507fe9c688990f0a150406d941902ba281a051c0a3042216ec241873b085208d4191828b0642036c2748d6908d607fa190c0a304221524214428b8b0e1fb424740a3894252b448685a5042216ec241836d0b7a161c2a48321014613342e18849109e410c3c287450e8e2bf436a86712d460f4423583f90776251c145880c8777151c5744321921a15242c385a50302170c427878505da0eec1908aca8943084448685a50a8240bc11a82ed161d127e86b8040891f0104500854f14a1120e0df84830b6e008c00e83af245a4a84ae8941902520f5c24784e90f79123e0208a09151a239c53d4483837e036c108847d8a922822108c3af0b760a4c39d8041116208421e0c2ed15150b9e8178040803b0074011804083ff16dc39d8d69078239f486880cd0daa120a0dfc1ff05ce010406f81bf0ad208ec06f81bf08db13344898a46837f07fc17381bf008248b42dd829303fe1da413794d71616574c1e98c370e4a27fc0db86c085170a2c34e445d8a062862214c503140107fe0df842900420a4c0ff44298082280c02080c9819228021ffc041126d0fbeab0830287c3005450243df8a46356473381e91cc10f4673e96a282f3479c7748178876743bc709806303090ea61608186871b159c25b436b8e8240b219ac7410b8509de56a827715d90cc62dd8994865f0ddc4249689109d0c0608f815a85f724a45f442e986da4e3a168c67909d90ae614182e8856f0f7c00a429f8de611f214cc5cf13750a562c6938080c3534c030405d870a017210fc005043d0a3e2da894884f3063c46941818302035a136c385098109960108ba884c304cc00a409b813622ea12fc293004108d609983b2841f09cc2144205891e12aa100c5af0c6d00e601c83e082bb0db40ae41cd8986170c42487a92086182c4b741c9a09e00a20e3d273269d068e190891c82bb0e44ba840e7a3aa0412020c04101ce05742de84df099a1a2c3b48ac32019039e02083af0b76039c0d187d5034601041d785bb0e76039c06f81c72542047c38b84e90a6e22ccb4680630d9e02e4043895a838f133406d80df071a05740d18041075e1cec2de84df0d1609ec7d492a12d52071c3ab81cd1f4e04742918e6c838f22fc7d241a38082039c0d180ed06064fe402181c88347039c02087c302ba13342de84df0346039c06f838d0082036c0e380b7016a06741d7873b02c6505caeb840107fe0984014828f05350726289818383060a54a7641c782ba1a2c56185472a023b6a0d1d2a100810576020815d01ce16f439d85bb075e57449168115019613ac2bc83410ed22c2c07f8c3d03465554b51415d81ce01042dd83af038e1f0c0ae41c7a7f201d4aaa4183852a2e020b6c503149505760b6804102ba037c1c6922d075e1cec180954e82db01040ae850b01be0e3402083af0b761cec07385bd245a167408d81150602032c92683690af208040ce82c1080a144c38e96312dae127a0aec04101ce037c2de815d29da0e341d7873b075249e40b6816f243e5aa4aa8829082df0474b2f416d86d2208496796a282bb0104a7680e7052a043e28a8302819716742bf846b0ef501060208121021e039c02080db0f3e037c17d85b9023e484437680cb02ba11b41ca88e5113e41042628a4f14e228940b281932cd60a64107415d821e039c02080db0b72047c90886ed09d214dc20980cb0b52504c057941116ee0e3c3a888a30f0212fc34f845d14c10486a5a80da821f039c02080db0b3a16e408f84e90a6e484447a873f08d214aa065c0e70082036c3cf94b509aa032a07dc315234103c62e185470986278a020c0f101ce52dc2de876f008203ec0738ac30d1652dc2de810f09a61322087c9d7151503ee0738ac3296e16f43b7868b068e1322078c041099a16f426f868b01562b0c70680fb1db603c40b6909923a2293a07dc911154903c602085870d1613342de84df0b4a28b45128ac3114a119c68a888d1072410428e90908083039c3ca80408197140c52b40418082032c05fc3350919010605f8041099a2a1c34a90951491033e0c98a7a819702fc02080cb01f61624543882d14f5032e02080bf032629ec08e84d501ce16f419c82f701c2032a05fc0cf017e010407880fb823a039c2de833905ee0384afb40f1966e2c8c8888b32817f02fc067c3410082123459b8877164502fe02080e709aa16f45108a1f099a4154a0a8339273215d417b86710c65010602082d701ce037c087834105ee02fc06786d527fa09e42268da90e4e267c82c80fb1119033e087834102c202fc010810f074255042de80e706820bdc020859d0a32037c084811b0582048499f92e706b6033c1fc850d0ae6505caaa84c32d465b7c078913f097103c614187350caa03c437991a11e320a7c7dc40f1865e295a067c3770b12167406f85bd09c21334b6e8113019e03c40c18081094223ac7268edf02d6383a090c0bf04f103c60c58573250e0fbc066840302e6023407840cf85ae1e9c3d79041113241ac19840bf81ce043c1a082f707420b5c28c80df01c2046c08a82c10486080440d818b011a15cc2bb81210dbe1b8c067825f02de2494073834105ee0384160811b05ae037c1e3873702ba))))) (q (q (q (ReplayFast.packedGroup 6 0x68623d8acc833b0e14425902f15be2afc19a919d15b206cc357419781462b8423d8ad282cf059c0cb80df1409065e3fb82f3032d059e2de84df099a017406d8385073e0a4c1bc8541032e5b940898a0f0b3e3cec2c789672a165424b24857724ee0da4a7b816705fe201c13893c91595065e1c280a304e64aac10780b7060e283a0b8c171046a40bc04a82e7149611f438580db111a50643094171812a028c5838695099a161c0b8902f06922b6a0b8c095099a16f4051876f160e2bfc26f86792d5e0f52096c095025a017406d854900420de402e83a104be161c0518197205e42ec2d081710f6e02342668573033a09dc2c3917b113e410c3a286d50a1a0fe49b9419d81462bb41638ae0832f097c1338a0300ba036c2d2816d941a5bb41bc8a04825b2974173839b0b5200841bc8587014616f43b7812d205e09ec66f8a4b297e19ec0fb8749113d04b62d48095046a2bfcb768ae681ab2e544b88bb8812b010404a885b025a00841bc80410046036c0998587002a028c4578a2d1436285c0cb87b102da227c45088a3208621ac3a287470d2e19cc06a86f1038a195c31e88cb09621afa0b6c0a322f628b2096c0950082008c06d90d7205e06fc1de80af0a82028c5558a630aba2a7a078c3ab030a062405a80b70ae615ac46d40959442010486b8210802b025400a82870b4a067407883950b0e0dcc0d040f1833a025406f801501e2217c05185bd0ede05b404a80df002a03c40118969050e217c1c380a314f6406409689e5151905b604a80df002a03c442f816d1441067604a801501be03c442f80a30b7a1dbc04a80df002a008c14380a30a82258c5554095833a02541f089cf08d9067613084cd039a067404a85dd14d9073604a816d1439067604a80a314f102560ec8095033a0734b4785a90516243406d968f0b120bac5078a010a9a10d4505428b8b1214642a4937307b6283a0ecc09502da27f42a4890d08b9073604a819d046a16a41768a0c833b02541b581d902da028c46a8a150a92154c06d854d153902561dd819d07820a1c2a3804101e2216c04a828b039a2a221e0c04101e2216c1dd819d0b120a1c2d2882d078107362ce8589050e16940e6419d833a0eec2c482870a8e16940b680a311aa2a741edc59d039b0fe40e68474833b0a1c2d2819c8777010407881d910b6161c0b6882d1441038619c80e086d708d4133426180820e0c42c80f083b305b40ec40e1823a21e407041d9814628b20b6c16d03b2098411a902f08d9089e05a963a82db0764113816d03b20cbe2a4832e82db05b40ec4335870a1bd2197c05d01b507660ec8429065e03c42de8273205e1fa2197c1d91412028c04a8a1483b303c40dfc8b1008103c60df85a903b20084078858905d7126c99940f185d603c450d42eb83b208d481780f109ed076607881d9050e2bac175805d156a16240518aed0d2a1334617895e85d7008407881d9050e2b9c1b680a313b10a1e486804083b303c450182eb050e06fc05186ab01e2008450d869503b20d044748eba85d703c405185bd0d560bac34a84cd1dba137c81783fe85d70a1c07880a315da52dc2a08bc4850f06fc04a80f114b906fe07880a314d106ce18b849681e323f4078405da96a0172078c0f10a92028c281890d14ad05c61d085a1070a42ec92b884b036503c60518a1501e200841758587037e0a4c05188d5145a16741a0817120aa15cc14381d882e3290c543844d2abd03c61758021037e05c41c98041121a16942c3829301462354516832f01e105c60df80a3004205c459f42eb8042007406d85a505260672173c0a3152506fe0df849f04cf028c50a41bf8042028c0df82e7162215049c68b13113201743c28b0711e640bc57041bf8042028c00e80db0b4a15041768c00833b028c55282ed14f1028e051873b033a06fc06f85bb075e008491692a11086558c7878243004604c419f81ff84ce55820dfc0a3037e0bac19a8041100207fa19ac0a300420ebc2dd902f00460e2c458823501b60ca42a08af485d728740c98a6c833b067417580df002a0cfc13383ee85d7028c23680a30b0e07fc48685a5099a170c427878505d60c86a648a3285d7028c50281ff0b0e13341b9890d0b4a028caa88a6b072245420ffc0a3037e29b20cec0210147028c0df819d026607fca1182278646161c5b141ff814606fc0ce8133284605b62a4890d02d9067605181bf03fe508c0ff8939037e036caa885bb075e574495080a306f206740c98a1f07220c542a08a270642161c2de94ff2aaa286c044869326fe089c512419d837e24e406d85bb075e574495083350a822a34266836b016a0c0c0c1819d0a2a144c54583e70cf20baa1b5c1bf1272036c2a08a8d06f2169495080af0b760ebc2de94ff2aaa29740448699116a2a2cb51867102790cd605181bf14410c8605a83030306067428984010f0d07fe0ff858706d60c820ffc1ff014627f2190c1ff037e28220ffc1ff06421624020890d0b4a133419a4321aaa2161c0518479143d07fe0df817103fd043e0c1810e82e30de42c3828b008224342d285bd0642167426681708643010448685a507810a2e020821193ce24320ffc1bf008224342a080a306f2161c2d285bd099a2cec17690cd0b862ce433888490136410c3a286d50a2a182204dc09b01025aaa0b8d02d219a) (ReplayFast.packedGroup 6 0x7403a802701861cb42cd801d017e259c13f801d0a3216d41d589f503120324377823102ae117c0219192819316d412740c3803a009c0b180e901ba090c4fa40bf804e1c3c00e40278046009ca5b80bf003a216c01340bf802a0e145548a4114aa069c1ba86db0b1a4e3433d89c5112622541a887db0f9a0aac9d88218804f009c0208015150a0c541bc801d017e01d455140bf8722164433c937e80830054548402786560076020830d00824f9c00e80bf174e27b45d5802723962fb45c140bf80820c3402093e7003a02fc2d680272396130c06180c90f2a2c9c2d6949d0cf62e3c2a18b8a81930e6c1e692f081870e6c5c4867b25e102fe02089ed27ce007453c4041802a00740208265067e4b948328bc10ad6160482a89cb13c255645d98bbb170e2f24379950506e619fc2d696e90ea1010600a801d0082272c53b404180820cfc97293c713c2023403b40a3ab9a1d1203bc01515222a8c4a78a548083005400e8a768047005453b401d803a4a941868023008227b403b80ed042a2ee2020c023003a0c3495286db008227b48e5938d0986223444990410fb601dc06680a305522ed49cf8b8481472eb480c8bbc8047007495285190046010405180bf2396130c03b80ed15560d149cf8b92817f028c28c801d00464a949c696cd111a4104ac58a868147010428c801d00460c348e584c3014601dc0768bef0b5a0352051c01d00821464011830d254a16d49c6888d20820ee42a180a30bde0f945f340a38d5609ec34582fb0cfe1a24549409ba44a062404ac3552a1101de2cd85b5232621fc0bd4041803a0a4c013401d802a299c00a804100ee2ac4ac5801d113e2a8c8218795010b4e34554407788ee554402ec01507260de45518a850b220b42020c041002a2a44558958b296e227c4d98aa8808300544d78a90804f472c2cd94b1061a16d41c580a921b2435c4378097004e006408d83a911da018c0b0872d04fa0fa2013d02f09b9008e9168115075e4a8439d859b0b6a5554a7f93f90d5100862158076803b00542d6958b068a228c5428781045e505200ac027002a01740ca83b12846008406d801d283216e415b8a07140a0c540118a0311c6089c421809f247617ec0668295141d008e00a805d032a009c1d8802101b6007415b8a052832281c18a80231402028c37b8a148043017400a8195004e008450080a312362852010c027002a01740ca8041140a00841d580a3142a0ec4a11838b03f6150450794ad045a0ca40c280850aee04241648369140e0a0407d4041804e005402e81950762139a010c05d002a009c0ca8a030192009c00a805d032a280c010825f014628542d483b128460e2c8178a0d03021a7c8bd855d08ce150445088a3015e283c3f187810b3e52b48ce84b702f603f4290851f281a25e2013c01500ba064c05180410046036c01380950b0e28b41d5809b143a25a450f9019113e410cac786d5067e55842a080f9144d026e04a801500ba064c0518a2d0b0e009c020802301b6026c51380e1143e40641418315113e468482181092b1e1b54078409b93be010204ac0411162009e010801500ba064c1d8809b012a286c01388a70f0a0ba4a7c409580ba028c1d885bd0ede025204dc01500ba010401180db0326028c51690d705e1025602080a30b7a40bc26686ab09be041a02ec095002a01740b494230136036c60680af0322008c50080a3067602fc503839906fe133433d8b448137017404a8015014605a419d8191017e281c80c889f2086416436a94630ce2026c2a08a0f0a32508c1d0906b0b1628049b98a0d070607ec84789d5186a532c1b480a110ad02fe02e8169002a064404a809b28460cdc8478a0101460cec1bf875a813701740b48095002a028c19d819102ca0084501809b01b6008ca0c8a010abe281a04dc01500ba02540c881690a82283c501825f28460e84051833b0b5216f40b680270a8e55042ce889f1416410c1fc906b28c6416450086710daa5a8ca65850d014206a204ac041012a216c00a809500ba010401180db02d2028c2de84d5017e030c06783fb0a82227c546904328c6416433886d50136145416080f081870254020802301b603844f340bf802a0174051816909aa1a5426685bd0ede403c545409580ba010401180db06fe16f42a0809507420d0406f80c32a8202fc5318695025a04f205fc0950186037c020834100ba008c06d80210a8216f434b8027113e410ca3190590ce21b5405f81670a2a026c23f416795020ae451e40bf817e0252061c0df00ba0dfc0b38a61018647420b3c0df012a010402e802301b600842d2837f0d2e5bb451d82b9017e29fa06fc09500820d041d0805d0046036c2a0837f0b12028c2de8a691556037caa084cd0d32411c096c6710965037e02e80a314d20dfc55283472359025600a805d0082008c06d85410b4a0dfc2c48169014616f426a8a5d151a009cb768547113e2a2ca8087a920860fe4a3190590ce21b541e889832995017604a805d025a059c00a817104761fdc06f4171802a028c19d89fd06f213342a480db004650646068a19143e02bc33d897682cf27f450d80a3139e0b62096c05d012a508c00a405d812a04b40b8832f0146059c81780df00ba2b5c43b8af680bb059c85d808d205e017406d8541032e06740d083350e1611ec44695cb1589)) (q (ReplayFast.packedGroup 6 0x1140bf87690046049c09e81a702ce0764446889520821f349d2821683b3010c83594b702e106ce0b681a1062e0c7c011816705fa561409e818507324e5a0bbc16d009a09cc0228011073e05dc9e0813d0302008c0d38f510d2a04c48738f5282ff0e7c1c0828503a60b320bbc15902da01340228011073e09cc0c0817702fe4f04011417f834e0c9418b8167034205fc3af818504b21b6c0f383090c2a3d320bbcb19004609cc18b81a103661d7a0acc273030205b4022801102ee008c0d38159078e3ca20d9c8a905365b8c30d873882b30134022801104e606040b681770046069c791813102b21da409e90e70d2a3c920bbc27300220114026838102ee0d9439f8ceb2c620b320bbc381008a00440bb8769027a06cc0d08285073a0b3438d966e836709cc0c08007275e05c20bbc38102b30114404404d84e60132022c273030205b419e8023066e0d040d0800702ce0dd40d3817103b21f6c449906a802309cc02283c3009a0e7c19e818106fa00140d281b703725b9401180110bc605c419b8341052206840b383690fba0762022c273008a013633d8180808b05dc011816d04e6458c7748e7b2772001421e974504a201147e68e5305424082022c3c7008a01340ac816682ef0694139839f030219ec1be817702e2534c0c2858d0e8e22543e68219042e02340fa82c524c905de139818102ee4bec00281a50cf60df4a31888d112a41043e68219042e5bbc04681f5032e0e7425186d10342130c84a8691275204f43b493e882ef0e7c1c083cf28e251b40bb82730c3e19c400288a902621ddc1ce81710342518c446904127521da409e4149a08a518a05fc01d017e036a09cc599296104c62ef9622824f008c192816c821705540c840c786320a0c95f4007800e3034057826d28320c340cb80c704de04f2063c2ef0341011606383c9002b390475581431b69001e18680db003a059c003801501b60c3402281a1033a1bcc34f96c10a8a22840c287e329a6042c0114045861a0e8400380db003a005402294f729fe16ec09e4045a45a0112003c127008a005406d801d254248b402f80b504a630dc0038130808b005418680db003a059c02294d30271049e46b833d024d04e62a28184824f005406d801d061a15a4022c1670342008c610813c802b0e840228189245a0c3409c8015024e40bc2d19277015e04f40c087e7033904e60229277074206242b590b90102089401f83850486001c12992aa824f011493b83a1031215ac85c8081044a00fc06d801d070a035ca848127048607ec0034127861a137c91686ab002a065c2638edd1bd204e473b404582560114af8856b2172049c46188650d16049c0958865061a0114af8856b2172230c0d9812b024e219418680db003a035c0a4815109be086c76d414989be086c6f3404581b60074093812b10ca035c186804524ca230c19b81b30d16031e4de80c71aee05146a940c78292053c7174045866e0e141d083cb002605f42b8812b060e036c00e8127061a031c0b682272382447402282110446203c02696cf04420612108c30d024e04ac43282150421089e0be85710256049c340843a842b19e40cb421181b60074095812710ca035c1088eb902aa35da108c0db003a04ac093886501ae05440a98dc4818f0c3406d8127025621941838013070a05f42c080c70ad2084434581b3003a035c10a821b898e065a10ac1531f85084634581b31c06323c76d813d0302065c0c285ad06fa139423940c78256049c432830d09bd001e1d08385042257c40c480c7000e0da42b8925684230e841c2856b0aee1eec92b420fa05e42ca0ecc28301a25a4a0e6c047082107261b9937e836313fc0d890fd032907162d985d30b95005600a968481af005406b41bf802a149a0d9c015174506a600a880483430054542419d802a299a0cbc0151545065600a8554832700542ac4191802a156a0c2c0151551060600a8a5482e30054515416d802a29020b3c015142504f600a8ab0825b005454d412186fe0de450e4117816a0b2207ec5b5239a509c1a940fb8e7a1cfc02c40f18cbe03c407d80fd146103ee07e80fa820f5bd418f8a7a81fb1d9c32f80f129361c946d4827d015a4b24a79866d075e2e843a685b31fce4a844bf96172d52058c08282c52aae2b0c3d540fb8ece197c078949b0e4a36a43a68a3b0d2628da078c76701e203e61d6879c81e323049f540ed802a2a44542831514ed03a61aa92fe81c3166ca6140df8ed6174206ec7251e31024644b8783112a1f341b780912dde05cc14e821a81ab018c95940c3802a007406d80d51546030c554858d2d7e02a452a8a770cf65adc446889920821e14b28815d15622a1419c8b5b022e233c0e485d52c760af206ac0150152295400e80db002a16449f78693098e0d2455885e714cd033e00e80db0b6216842e69413023e50445bb96a906aa033c71040c381da030a04ac01d01b6504c04a9410819f0f5c031939b27e1030eb5f815b2476026434740bf8b621762054c05d003a048202ec8b100b90216437838b02f605dc477893c80bb007406d80850e1a21bc817805d0b3647d40548017003216c42e6874b09b9021600e889d01b501d600a8a77150a0a54554405d802a29dc533805d1521010e00a808514ed007600e8027867e26c200ec027003a4f5c013859b2962) (q (ReplayFast.packedGroup 6 0x56402181b30ff9010e0c1804100460114061816706460db4021916d0339010e0c18159030a0114021838b0082008c0618167064618d4140969482b3010c0c1804100460114061816706460db40ac813d2ca21a5444f87d12086083cb48819682b301140da804280f71a444b08196808706040c18041008604f41ca8023008a030c0ac8166808705b40c1827f0302008c0d38041008a030c0b383230cf6010c1a196608087008c0c0867b030609fc0d385bb03820eb402080450186059c191836d06621a444b081970b42010c3e3886903e61aec35e80610caa130ca0c817903123c4c03d91c308b1010e011867b034e060c02080450186059c19190bf0fb2410cb2793b30346010c1a686d5019a1104a6587ff00c21f240f941c1830206740c18041004601140618167064619ec12c4183800e01120b9c045022f007406d406180c2045c544417189ca26420afc12f2496141c388968c825b5a64b4f4117825a46bc08b93d92961045e3b6812c821f04c4454871880c304b40308b9f153903b613e870f04fd01861b99033025a03b45ba941914fa01845bb9413015e2a7452f88d1038628e2030c12d01da2dd454e812d01da0ec40af91cb09862dd4a0c806114fa043c18e96d0821f035c817939f15b903b608783b102be04b40768a9d072a036c5058373134629f41708743071629bc0ac8a4c821f04b40768a9d01b64a9453e837303f228e2076cb9f025903466d385231ab502c633687a080bb4f9c02e40ad881a3a542054075a25e01d4880963d0ca2193c11385b90a6a15b42dc85cb025901861c8839517c1007e00f838900c25c7c40c4075a48201d48808461015a0be40e08109062629f454e829f01b502b617c80651aea576203ad101044d01160568045034201d40588383296a0c2c99f80db02da04f400886f32032070c2d78697114608b43e98248816301d402281a1015a05c4058804106e204f40b6899d008102c60d0804107220dc4058819d06061654068831303fe03b2068c1fb26fe0ed433882150ffa0ad408781b2816301040d092a1015e48b408483710d8a05b203ac045034202b40b8816700ea0104859837107220c74068873b0b760ebc95080b102e624fc0c281172a82167413041738e7601040fd80b5022e263c43880230ce2569c15a888681a30104843813c80eb059c02281a1015a01d401187f7067a067417e813d0d2e11340b6831f03861aac7b34075815a0e0c1d0804500ea16ec13787692c86250a03ac171008a06840b380d106320a0c14983a1027a0e642ca8c2100ea429406d86d50b7230342748189015e26a4306859d032d01160b8817300820dc40568045030604f4020896900462f740b641b3a086010a0c1d551008b05cc02080ad02e2059c8598183027a4a843258045004606741c9898e8307266c01187cb0daa1b9caae80d3030905ce056817107064aacaff813d06fe16542d78337074e004413996ed297e065c44f87a920861d14a3186d50ce21f2c011804302e612340b3417381a205ccaa086d6815b02b40c08171030606740d995ff027a16bc8ff94be836707dc33d81710b2a0e9c1bd81650082098cb5b8393015e2234baa937f0eb21f3c8598313023a091a0c1c1810cf605c42ca80ad0366008c0c180412d6e22348208263008a594409e4263808205c42ca92a1027a0e54baa94152165060e1998241030506ce05681810366098c9508695027906ce0c080ad04c619ec0b885950366010495096b7027a22342d78934836719ec1bd95ff027a16bc835888d112a41043e681b30ea5098e33d817106f6011409e906b111a225482087cd269a06ce1a688b702d902b60b8818106f605940d081b300460a0c1318297275e04f4137922d254202b40578691095a067400880ff02ce30dc4d680d1036e5bcc0b642978ed24ebc09e4263836606840c08171008203b41c8823e836706840b8818103660104133837b0b2a19ec9bf831b02d906ce1bd83a105fa06cc131813c84cf0e3c1c8839707320104008813d0ed22aca131c59504ce0042116c39b134e1d520c1c0112319045e020821510e102c6916805f25410116aff941901b616ec057804102e216ac2ca95512166059c4ca94d70d22098c11680450046065c19180b10fda0602058c1fb016205c40119551041e059cb47922d01a2061408b888f03060284202867107a10a2e14580d6852b43ac8764291a5ba3c42145c1010fe90a1e7d586b31f5909de33d8679168d09c63989761008e5bc20a6c14d1d6509b670485cc84cf19ec171874684cb534c85942619ad20d2a12fc595031e5d5212cc39303ee0a5c3da425182a236d210bc591042d093e18e83b484770c74ba9423583aa175488741f380de19640f941e983d23dcc0f08f3483d307bc0f48efc845f044c33796c31b3d089e113844b089210cc6ed422d934a1dba113c9b9089e10e47f7422581e21c0c1f9421984322f3a111c5ed15f22bc210dc3552af9073621282d30c3a073210cc14702a235246a881e31a8d04de2e78299029604dc6ab42178cf21202108c33f0209079e2b7922683b30e544ae41b3870224120bfc56d233105de33d837d07220c749bf4045808a2bca0acc3232da5049e9f385b3075e1b34ae88060809b1db429e4045a9d22092008c19d002201340ac827303020df40bb81b302da) (ReplayFast.packedGroup 6 0x1d66c0865500ea4d3c0f881d5050a3c2478c9297037e3c3203ac12500ea03ac430830f050e0a02075c125051636040d3807507f219545bc95ab0c0217fc78b8f132a5e1244075848b0932044c83490cb05210a2e317862b1dee075478c42879b0200b4703849302263a040a883ea850320d41878d81034e0a0477b82850326008428c924100aa3c32142c2631b010a066c081a700a6098c010412580ea11c46c081a71e160a0414380330c06457485581fc80eb36040d3865500ea3c2c22f8281050e1e9471b81251dee098c15941259b020a14784815524e6035c0929240850b0a146c042879b02069c32a934f03e2136478442818caa36040d3845f0c5644fc78c40759b02069c32a828725a638dc0a580d704963c34228811300ea3bdc9a7828b051901d66c081a7050e4b4c71b814b01ae092c78684510226195403a8f0903e2075478c862b050256ac145c5ff05224a0c78942819b0207c414081a6850f36040d38f170c020a1c786845100ce044c1458f0902aa07c406b828d1dee0ac43288125219d0a366c081a70c5e56ac430830f07d50a2e1438f0d1b02069c228865500ea3bdc9a7862f2b56218418784a91c6e0a160ab8284850f3604125828584c6035a139d0f1032509be2d88d6884cf20f49a7426382a23a02125c1c304c6092c13385211cc6075477b934f03ca1c9478442618e4a3c42125c24b1cc61484133424b84de098c1308f0b082604cc089804304e6185c0238079038b1e243c686ad21e2092c0c98519095e3c5495c81c5003909ce02a81331c6e00bc010878d21e209cc78b84ff032109ce13184130e3a010a125c2d7060a092a137c2611e16115c13181331e2209bc78481f104e60a06430830f00f109ce44092a71e2d09be13385211cc6098c0ab8e371e22075477b934f09520c3c430888104db1c7c78b426784c6098478580550266099c22b826484cf3c6c209872100850996788862d03264af40fb426382660932130c133049a104c1f3845f02661c7478b825989f6491c8588190849b06fc78c424ba38a3bda049c6650125092601282e510a5091e0d380611e22068478540a38db6028a119c74f105247a2116c4d722ad089e2da801c8127191c0494223870e531210ac5972d39083e7c881ad1f35080e0e08f8e832710ac0c941ff88560fc20fec42b22d50646215819083ef10ac20b4079885601e2030c44500c107d632c806083e7110c030406d80da01820edc4cb00c1074e225806083a3150c03041c3887201820e0c43700c106d62198060836710bc03041ad885a01820d3c44f00c106962248060803f006400f40fd81ee03f2085c44f021503ee07d88ac834717b41118ac68343185c4da419d897e158c25d41978dca06b20c2d21109d20f620c0cb75003905ce997911a802b4d3c13b801482db1544030411989d2136c90881190195056619c877882931bfc480410f89ae007205fca3b148628bc9f78a3680b7016c05f810f08be010c26b92d2821f1db489f873706820cf4003868d020102fe3b6873906820cdc19e816c80b703c402d815902e602fc3b691af09861c940ea8655023a14f46d494b5086230540878ac3163a052450b41738e4a016c3b680070a7a1a34145415982b20d0419b833d0e5605b60038101135a165c4d5415980b603c432f876d0e6644cc0b6839f182a16d429e94b90ba20f4c4fc868b0eca1254146816702b2036a0b6c76d1b51059e2d8826c82b32b0c58e802b14861bcc51a413d8d2a2df2095c695155503667d280d9050d03ae2968531292503667d286b50d6e3ec2061c6950d3229a2058c1630fea035a052c5790a5614b4188407d80fa118c030408789a20182042c00521824d442438d6881071054030407b875643ac14a826b05aa577a03bc18b03120d2c03b801316d901dea7b8c37014901be037806080871184113806080831b0c01c40238406018200ec01d008a008c1c480411b0615944d2806500860b6c2dd80870106111a021c023008a007419980410e0e0e246c182852712584437080b129d9010609e8023008a0074a2981850306010414283890b1a010c36a958f111a41048bd819d074a074a021c13d00860604011801d06660a1402283892c160b340d2807b033a07dc03b80d9011a52540cb407783060074011804500ee09541d3891480f7008c00e8333008a0e2414282cd000a248445c812b03a1010e0118045003a40bc0cb8233033a16bc0c189a100810076021801d01b5010e0118043008a09bc382804100f6059c07582cf033a030c0cb821529ce22543e68085278e550c0c040c3804601ec0b392e5008901ee02280232c0a06142c6804304de01041b986d30342099c39d831d075e076c3488177030201ec0ce869322da4dfc0cb87fb0ce2502c40587cf03ea07f4125824c80f7010c0ed826f00820dcc011804509e201ea00ec1a10046099c022801d02ce060c02080c306e60c740c28265076e1ff482194e7032e533409ac54b00c1030e022801d0a8a059a021c045000e04f402096bb00820dcc0d080430186059c813820f0d4e065a061c37303420e64011804501d654840cb93c311321e1409a816c808706840c0804302ce01140118b1b02e5010e020831d07325b4a011c1830082008c02280c302ce0c8c1b68043027a0e541da8043027a060cb5d80408087)))) (q (q (ReplayFast.packedGroup 6 0x742cd85b50152001c0e2827f028504a6054801d01ae001c8e789f505c209d41a1814e8137166c2da809a813f02a40ff814e80ef166c2da809f07ae122415380c1025217cc03b40bb803a464c060814501762e8400e40bb803a464c710835503e20d6c1ac85b50b362564054817903fe080c0cc80bb03b9080e00e80a903fe07c42da8243033207f605481ff03fa0a5401141ff800e09fa0fec01d0152001c22f84d72c2e09fc06b8231029e50641a140bb803a38841aa85b50b3625648c980a9000e03f405d857909d202d413a805508be08b406a92410d16030c9a782771f6101561d9805483e3447428280fc83331254396814f01ae285426b80f90332075e24380470a122c0a0ccc6950331053e0a981f0828b472c00e41438286053c0a28d4a828736ac0a18e3e8153075c00e4027804e02a20ebc1e50e1e075c2ef870f000e09f41c582e1205e017406b810721b2025c04e859b02f60d4c1af86b1046e4d2c89981bd1b5622e4a69806f083a104432e845e83cb40bc003805d01ae0e2c1708a3521b2025c04e859b02f60d4c1d78a4314760e3c0f280db033e266491241e59842151451994d31479075e1c582e103ae001c02e902f04fa0794003805d0716166c0bd902f01ae0b840e381f182a236aa0f2c10701ad071e2cd85b5000e0d0c15f934f038b1cb42e640f98c7e19847d9920713a203e201dc03b00c2070c76141999f3a06b47c94081811202042534195832a070c0308fda832b378c0d68dd683273e140d68f86832318e41244183830637340e18fd2830701840d68dd882b314ac91a414d8b8e1dca07cc5e501f249a203cc9b50a12005e2ef8079002e43b2092cbcd030904760a68e2a8227076c9cc411189fe392a086ce671ac20784734410b9fb2070c6e940eb81d607040d38ddc80d716c4939806b186103ae6f781c31ff1037606e8dd103e637ba06ec061034e3f8a049c0931bba06b46e8409380c2070c7eb40798bc2100c2374011803a21cc06d8011008b1db400e40118022035c5a181828023035c0418011000e04e402240118eda384c0ed84e100e61da434a8ff30d5609040088f9880eb121c2844073942a007487980d680d3070c0d68dac80ab083c0f9820280a30a243708866809f37d40f98dd6807735c40d68d6e8067020c0ce402f81063aca016c02d2e9e00b40178003006600ec32190ed001a2c0c6d68611007a43846cb932b1aba36d40cc87251b72013c3958db6809f13ec17286390d860f8c43e90c30ff219d41fb403b8c8643b40068b0321c24cac03087251cd63d5c7cb81e105ca18e401287c110820f8c3958f94806700b499587252d1900bea35802d805a070c3968dba805b1cb47cf40138eae521a001cd810026398c09f8051005e3c2401d8f11034e000c16b82dd1dee49cc786852104c9000e6c0802f1e1200ec78881f1034e004c7318051027e000c01087890f1a1ab487892b503263bdc28c852124823c32001cd81005e3c2401d8f11034e004c7318051027e000c01680331c0e3c2c02785211e1a11440898055021613d424e86b71e25015609f8051021a20ba027c78f032500ee6c080131cc6014409f8bd51e3249740df8f0d0076064c22988371e161e440198072807736040098e63027e2f5478c81bf1e1a01849278f0a805f360401781a71e220184785804f249e3c32017c0131cc636040278f0d027e01546c0803b1c6e00bc0278f0d0026398c028813f1e2206a47858451022601a492e826700421e34878819109fe1adc1488f1701263c4a034cd81007638dc017804f1e1a004c7318051027e064c417883724c61e449188079004100ee0278f0d1b02004c731813f00763c440d3807508a23c2c019860305663bdc034865101ba49740c98831218607f4238815901ad037601d8f111b02004c731813f009e3c340d3807508a23c2c12c826c80eb044c9568d8100763c440d3804f1e1a004c731813f24ba064c417883724c61e4403a407985ae071a03acd811e22069c028813f07d601cc9a7800300d249cc20782d724ba044201dc04f1e1a36040098e63027e2de403a81d300c2091c0898f0b0c2e00ec02384871e2e4d0c7448ef709ea14242978f1924ba1b0c31c82e5032a0fb437c4075809e3c346c080131cc604fc02ac4531e160964103404f9b02004c7318051027e070c29081bf03263c64417916903ee18b413040139b02004c0aa804f1e11004e6c080131e1a092c03c8f0b00c2116c08780d6809f36040098f0d00aa01e4785806100ea3c448808ef70c76013c0fb8817050a09ca027c0131e1a01d4788851f01b9004e6c082631b0201e4785806100ea3c4422a80670066004c07580728027360403c8f0b00c201d478884550026190c02780531c323bdca86801d03ce431c08e80d68027360403c8f0b00c201d47888033024a07140c88831218607fc2388d8100660184039804f00a6386477b8013220202c20e2cd810066018427e8e37002638640278072824b360403c8f0b00c201d4788845500ce03ae3c690f103261464a0b407980ea3c446c081251b0201d478884531e1a092c22b811301d6185c14280d7037e01e41fe81c51e3103ae03a8f111b0203ac092c1c326563c32075c0751e2236042298f0d01d63bdc0f28f0901ba360413181be81d701d478884531e1a360414281d50499) (q (ReplayFast.packedGroup 6 0x15f42bd814d00ca0be43919113185614d436184510fd6307204ec01d0afa15ec2bb85710b9a222c06b80c702a20022035c06505f201ac8894009803a034c06782930aee15f42bd85710b9a05346098009013a04fc1618c6f192a03540f781e1191a440463f40d58012183c01881af0f7243ec87f885d248e321422b8451191a220464340d3828e052c60940c7803a15f42bd85770ae2173444580d7018e1fd439480cf0a221eb2067cc5102a2303a063c0d7000a0d9c2bb85710af604b40808667047a2b0c6128151192102fe28f80da8177240c0aa81411ac9021e04380068047117c011403d807a4d62059cbf3169e308a034c0b300d23e3a058cf5d0e5a000e00180b1123102e6396972d016701a40308dae8163077c0f58d968153069c7cd40a39826054c60d409d82aa320204cc1a7034a36c2047cdb303a63e82031c1a700c23f9202bc37f27862254435881f111a208c82086790b26059423384c70d2a16bc10b9091040245ec579937110721ae425b808f0366149402b80b30f2e07da026c01d0d1a018c026809914d60ddc540801d0eda001c04e80d70a8a3fa406d8a490302407c54385d114b6130c8d5409d80c6013404c8a6b150200743b6800706823fa4b648a488133026404dd2a500390266026816902021eb400e876d24c20e0c040cac30d16394a026c04d0039018e0408063003a001ca5c868d015e0bbc5554081803a21cc04c80d70682020402d816281330074026806302d2034c00e94b9015e001c2c981210cf2031c1778a7881034b6400e406380c6060406d801d0102151406b40818eda2702031c2fd003a452c34883a302ca00ec53994b9015e018c06b93d501fe0e0c53184f914a1018e17e801d00760b5c8a594b9041621cc0c081690266040461b8a3d0302452c06a89b701be02c439284dd122e086201dcb7b0039001e00e85b500762a2c00380d700c629fca0c80db201624c2031c06314e2001c06b803b151600742da900b11ce2a7a031c01d007601345454007803a00ec5458007009a29c2003c01d254a29fc01d8a8b01322a94a5a80db000e28942ca837f0b6a402c0518a9e8077026c06d806314e200ec552801d0b6a027406b80811336151453f8a25153e1e645278bed23c5027601d8aa50136036c0318a71003a4a941a28a7e8137018c538941914fe0c5404080d700762ddc0764063803a018c06b93e7144a00ec5528371254a29fc04d80db03f228ea04dc06301ae007401d92a514fe2ddc076831b1475018e01d801d00c628943a194d30712038453f8a9f1c4200fc18e854501b6238c0764063831e00ec552809b064e28ea01dc01d0076018a04dc59513360e541b888d9003a21c42fb85f51216181c0668a9f0daa5bc406d85ad0fca076433186310db9020601d8aa5003a266c4738a2518422a7c2cd80db09d202041aa87931c4102062cd828f239a03f4b5a91928077007404080d70ece00ea040c01d072202040c7831d04f217d43fe8a9f0f16026c06d4081803a28949168127254219dc5388081149d026e00e854516f62a7a044c955003900ee04c8a8b003a022452783af2822045c51292a514fe48b4084879d2e821bb454f91fb013629c426e83af067e1e7437e85b50ec6191c01d8363070e4734ba0922d022a504408b80ef01e2465c19692490e7243a411e409b862a0a0c42287d7131102660448827149d022600e83af2822045c512816506fe4a9453f91cd015e0224545914b27c61a44538828301fe12b45304089841200741d791cd076219ec34586c70ece59d47da40818102007402e8a2504be08fc06b8315254a29fa040c01d0722018e4aa8a7e80bb27b400e40558c0a06aa028c0b52a2900eeab480fa805b594434a889a803f365c001934f03be00b46d54015803a005406780150b42466400a902f0076007ca6982550b4201540bd884b1c4202641a9809f2286135c249835d0b6a1734028922500c6008c396872710cd01462da85cd0afe067c03384f300461cb4028403b802a40bc00385a100aa05ec4258e2101320efc13a8353075e027c17085b50686472c8a184d7092610fc2bf83d7020613a406d85cd007648940338193026a068a01dc0630046066401d4055802a40bc2da85a106aa57440c4805500ee466202ac5b506aa06241c491cf06b6005481785a1247603040f891cb09ae027402e85d7011202046b48131241a015202ec01506aa0d648e78389247616d40c480c103e2472c26b95d1017201741a980bb046a09a407c81fc80bb16d4ae88295007500560038015003a01742cd8094802b007404d8015013a035c75181551ad5026e00a809d029e035a00ac09d002a03843a183890b36035c05f80a9013654244fa93bb0d16071c13b8250817f005400391cb013a02fc07082bf055e0b0c07a80e329a60e24710859b0b6a230c4769037039a13742e6872d08be543c033922481db2a943f08a60813b001c0764015825200540038107013a02fa083c01d0b3604a400a80d7000e0a9c1a181072c92026c8dd8811239e1fcc8e0817a820f007400381e50e1e041c11982291d4504a600e90d9002a001c05fc27f0575027e2cd836106b60d4c0bd4015803a27b400a405f8d162b0c3d580be802b02a400e809b0b3605e406b80070252017ca8480bb02ea050c04f834305f209fc34580148287) (ReplayFast.packedGroup 6 0x17c801404189ea392c03680411ffd01b66848053844e44b2018c1c30c2e2c0c02380311ffe00e6393900280630444942815502563ff2012c00b01d600943968dfa804b371454a800b01d6024c612802502c6006c02f8dfa804b002c0758093184a377404180db0156051403b801b141e37dc27f8d528037075c0d0400f808e031482e971c8017003c00583e701b9003e32182d52656038a005c00f0072021401890e100f202b47bc819b00a6009403681cb087a3eac9a8801b184e2e740838e4f1c221084709895323ae48d43138e791c3e059c01582e5017a01fc0054025a1c23de401f81d3200a121c0ac802b004a384c06d85231cf1009631c8519015615fc2968e7905ca00943e091f9108248c41f18e4f26b6405a056c079001e00e4042974f21ee00345818185090e037a03cc0391fc6190c9958e712e9e146401890e11ede003c01f808500f214ac01586610c32214479786c303c2064203cc0ab029211a410e89d100b1003e01c80850062003c26e81d31fbd003e3b880ab00f202b4007800d21da0b7c2ef8409225a05e2042cd2119f6185c17a4031807237446f786170c8600c4a41840c8063185c612974f21ee00347448185090e00c201cc655034e374461281a51bce00e46fb935b1aa6060c01f848702b243840158da3038e146405580850afe072c296851b1ac5060e31083dd081a003c006877105be066201cc1a51bce309401c802b0a5e0564326923500f243b400680ac82b300fc2438158807306946f38c250caa1b0c01c803f090e43846d181c70a3202ac042857f039614b40c18d62838f036c70985231ac500e661286552182363438084f521c2072c01c8d530ee202ac03cc0790ee907160e28de1038237ca0e2c1c3034e3fea0d9c1a503a637ca0cbc1971bc606d46f6419783a6070c7fb41838d860642054c2270e5a025a031c063038602a2031cdaf038236ca027c063009d042e0d981ad021500de01b8f9100c236ca0b7cdcb0a3e375209dc1a71af1005e09d8771000213a405580a30afe005c20689b5001a065a09dd13b0812102c2ef94830085021e04384dd007e04ec3968727010e017c0df827f04fa18fc32094ed09ba19142f583ab01922ddc0c485152ac2036c0e2816f043e020c09ec0c90a2a06cc09e80c7844204aa043c09d0e5a089c06780c7007e07140438182838b2c0c0238162837f01140d480c08367042c0308dde835f00440d5c13501b506a609c84dc827b047c09e81d101b504f609e85150191051606f80f109d21374243814482cf3de470f8245202901de38e872702cd01ae28080770a65002e00587bf039d004e05585790ade08743358537002601aa0cbc0a3032e003c47f41a3807e41fa0cfc4c7000d064e2748192833302ac89640778c2a2744399401d80ee007207cc0f9003905360a6801c832f085400e4193a55e00720c2c26f003904e609c801c80b7016c00e417fa51200720bec975003905ee2fc801c82cf059c00e40ad815a00720bcc271003905d68fd801c82d32d9c00e41578d1a00720aac2250039054e363801c82a305fc00e414b83ce0072064c0c90039051e4be801c828b222c00e4143973600720a0c5ef003904fe5e8801c827752c400e413192e60072096c93b003904a6484801c824f27d400e4121964e007208bd7610039041eb78801c82073c7400e40ffa972007207ed1f5003903ee710801c81eb400400e40f1a76a0072076d39d0039038e912801c81c3464c00e40dfa3ee007206ad1ef0039034e8e7801c819f466400e40c7a3c60072060d1af003902ae2d8801c8147165c00e409f8ece007204ec5d10039025e2e6801c80e3172c00e406b8b920072032c5c70039017e2e2801c80ab166c00e403f8b32007201bc1a703e636b201ac3710fa100c600e85b112661c840c240218d2a01ca004c01d0aee15c42e6857d0af6222c01080092a120d848e64021803a15c4004817b02fa00fc04b809e8013002402a801d0aee15f42bd85710b9a053419c81330e7e1cf41a089070e521c8c19f8fcf02ae00dc51980210a6a036c01a8ab9006200142be85770ae215ec90b8c5f05463432018d48d037e2e32010c1330e7e1cec228948724e600846118c1d0352303a010c13300be204c03895ab10ba218487d830f00422fdc3d28bf8804300c442a80210412014c13f8cb480bf33e412c8d24806f00742bb857d0af60534002803708a249cc0f680b304b2237c67c40378aee15ec29a80db006a2ae40f788df006e2ff202ac01d001215dc2be857b0ae217340a6888b00aa007417b873d0e7e241c2bb85710b9a1db42bd8667000a0d8439d816100ca20ac033805e80cb00740b082f70e7a1cfc48385770ae217343b680052b0a1cd40ea8d7f1466032413e862280ab007400485770afa15ec2b885cd029a222c002873f0e7a0d8439d83650eda241c0b0805500ce44fc39a806501de065c342805f8192473413e91a900bd019639e83610dd6177ca0890ce80ab058c0b080c1004620ac02382cd020900d6683851f1a4d002600e80c7052615f42bd85770ae2173444580d701a6033c004809d014604ec1618c11185200d43968c22806b00745f9857b006a078c0358c16806b00745f9860f0aee15f42bd814d1116019460b862f2b56217487d8055035e082401a80ab1815019600e8bf30aee))) (q (ReplayFast.packedGroup 6 0x640118487092200fc0008063044e025c391803f04ae096c12e82530ca645fc05b80b520ea00a4202840700b25acc06d81d11479009609c8342800b089c002401b801e006426e812500350086007801901e6006a00fc4910471006e13e8062801f003c00bc9531c26038a007c01b0e46005c007833f0986000402281810156137400f8119004202ac180811f00ee276c0824021804e28dc521939f145d003e00d801700021ca439180450302006400f90e109ba003c08b804b006d003e26e80650926121c4ff8021015614e4b46800f026d0086055852d0299007e055807f0006137200bc0ab0252006400b401b8156006405084dd002d006639681a90139004606b800313fd003605080d6800b124c07d80e1071201d41024003818e0034001800500221954010801f0986006400d80f9179a53b434a816d155600ac0d5401b800600340088655000a008400f84c3003203e40858491026a006c06d401980322822010c06f141201cc0ed802c803f03e45e694ed015a065c3968021003e0c9c34a8a92803f36fc0da8dc0803700140088bcd234615ec29d812d0156003400180250c2e006c0818b030cc2191400f827d04fe07ec15a812f06861fd2012c005009e01a2008c0050006003402184c3002228240fa8019805a01ca008c00d0002001400180150086008c24884930026004424381850355004e13f80628023008c0218103298a0e1c08087ad03ea01b40e18e48801b004401f800d008a03d2006c1af000700fc0a48003000a00340118619224e198400980b90329004e0438022801b596c07593508007024c0068005021e000c009801901b6133c0918517021e065402780b8803300340878bcd000a000c009801902de03e4a7680f3032a1cb4393809b0236145c05c827d035a04f200cc08300c23cac0f581e11f7644047b64013807e02a40b04003807e02a408786170cc219140438002801b001400680430926008a006c0050017002c021810f00c603cc03c827c8017010c08780230922002c0798085038607046c58d410426018c13f94c5070e020c0798043021e02140e181c11b16018c13f8027001a008c2438133007e036c05581850d9207b40d8806d008e039a008c10f0181003605988df17e2078465f4005818e0014012895301fd00160188013002200148708f5b00fa010413f822b04521b4402790ef1c26006400684b4800b00c4009801100fa0104028800500be013c02081fb00f5017e0dc86fb036d00160208005055a569c13f803680a3001487090ef12a6475c210826b001a108c2ef827f2b4e06f2018c0130022438401292351c26036c02f810d0a4607cc0d38dd4804b004c008806b0026004401b401380224384ba786430cc2186400980b10c2a02ac01f8051012d004e008946b01b90046927801101320094018803f094a20cc033801323ad00c6000920b23ae02ac01f81510afd009685b8487106600348eb81851d12060484e4011806243840478011004a48d470980db021a069c06881e307be364a012d0e11afe124c2488487007e02ac074821b01b20094a6283570f8a177c1ad81850afe3a240528d7f008e02f4180834281d309fc06cc3c9012d02f66bf8387067a5312008c08f090e00c40028103030a036c05e80f3026a004205ec95321c209f41d58024811f00c404780bd0c4a4bdc09f40bda1c208bc05e803f01f9023e87087ef03b608ba018c0310922023a018c03101d2036205ed2351c2602f406d40e9829643847ad8ac102aa040c02481bb26ce309c074817d020e15cc4a98e1303190556870934e82974384312934e806300c42f091d70c92060435240319066003400c91d70156438429f8e89006235a204cc61d0789023e04c808e8293043c0674139844609fa086c10d0a4637cc7be81e11e9104a601f807081e70d040798125808a04e2088c451234503ce06084dd02c6016c0b040eb81e60cfc0b140c7844e0502004c35b00110316995849501c5005e03e80170085028601f809680ff17ac3978148809f00fc027806b01ea014628080f9022e060405580450e5a09f413f807f02160eac03c8051110a0284242822b018d01fe24a932b030d01ae02781170302000401f80f500460114870827d00d62ddc025c27f205e09f40fd80ab12ae0eac03f8051110a04bc06280a1068625b4025406b8e6a446438880e2809f01ac011804f21c20114394827d04fe35fc899819321d20eac10f406b8e561c9c035932b032903760a5817e80ff01fc35540c5a4a6040202fc05f034e0432042c1e9010902f60e981b3034a148c6b040ad9bbe06d46f44093807e033a042c2cb1b0d01fe12e812680f3095c0934077830e06241d5961680db35440e08d4e80bf357c0f98d6080a7049c020c27d006d00e613d8036806311a42358059083e00a2015c0ab0249009613f842704f9002e01581c30056002c01281d31fe100ae00580251bba06d46f34025801603ac012800b01250096005802500561c840e190028057009400581c31a1200e4015935b266e006c02f8732805700940e1800b007201240158031025a036c2918e7518323dd4860848700821cb439581288083392c6848fbf10da014c7ff4039804a070c005802b006204b406d85231cea3cdc0368077008200e4b92407783c207ac7ba91011f7d01b60e18d090036) (q (ReplayFast.packedGroup 6 0x34510818102a61a4406d8003151a0004003859302ca067c23394d902e1000e000800301ae026c00394e7111a410441180090146001406d800b139a054c0ba92a10d22130c057846729f90016000800516ee504c08f891f2d52585c108815a8017036c000800729ce22340cf800b254202bc4118001000e119c2d584bd0d22054a005c001000e539c44690410b22000c06b80052ca225ec0b28a2c8013000400394e7111a410400180d7001203b419f80ef01921a4cb288a688013000400180d7000e539c002809b001203b4005800f143e004c535400f8002001ca7388990f0a223482085910cf2000c06b839102ba072453c83132032247c06d400b8002001ca7388990f0a291c0ae8a488013089c04b809f044e0824038800109ba000400394e711321e1444a881f11261f6c44690410b220dcc33c800301ae001404d896b131a59445168a79150e0e4418a869b0506029c0b58989007a0a92002c055004e0252001c001000e539c4469041001600140048a2700ba000a004c001000e539c44c87850016063ca648a3c800b000400394e7112a207c2c88679001200140c7888f019a000400386e7132e144a002c00929a6000400394e7111a410401d800480130024000800729ce2234820800f143a5944008400f8002001ca7388990f0a063c19040098002001ca7388970f0600240078011007628b2008c22701460004003805d12d61a4c0468a6912b2038442188bc801f063c2b0400b8002001c0058c090f5e2264a73400b8002001c00a837329ce223444c90410f0a002c50f8391049d002e04480048013000461d8006800b59445164003aca22aaa000c031000a003c0018001024200645164001800200140ed8003004229a406186ab027605ca000c227001600840008003000a003c1d58127108602d44ab8009205e07ec5168595002229e44a08a1501360fd454380db1c260c540174011870e1b9c426887a8013089c4ab8021000600140078a570cf6002451689c3111e0e440668a870136057c50a80db1c26020c08e4009844e255c09380b5108600fc0388795003a17ea001c227000a003c01083b10282002c0018a2d205e1e5450a87f5029e039407b827b0486049a001c2270282002c01f8071001200140078021031e28540b081150236032c27580031485001600780290056001400882270042000400d80af024e007c0c39651113e410c34a803f00e2130c01681f5002e281c50f81150236416484a86d5149214544664017aca2228c3c088a10efe00944ff4011844e00840008395031e594400d88a7015e0dcc3c2818b074e093c50f4005844e00fc038809700420ec4000902f0f2a0014008801700461c8409681aa802f089c817803f00e2031400b8147007100aeab580208053089c06a800e8037076c1ca80370052036c23281848023089c0108a01028219ec00d400f802200840208035283200ac81796510066227c18e90431502003c5244033844e004401a9419005640bc0a0802100820d3c0b68a5080570084020802b031e287c1b9823a80570084099804100660c740154033844e0504010804102da00ca008c041006a089c01081410016247c5079651113e410c9c68a050da60042020c035007e010450a80cf023e043c005816080832aac2c68021006a0104010902f2832295c0bb8a8680832aac516818f181223543d4808b0ffa09e4543403581b60084063804111f6030c01a85ad0ea62284451877f0f02089c06d802103b600dc057813503a2283c0c3801f004a2a02020c0c7008200d601a80da8083089c06d8021007e01c409384c3015e00de04196510d2a228c3c0819c806b0744555402b928a00aa019ca27025600d2010c0c700660084006809b03562822019d419004300340108a93006300fc076402b943e281ca558a8080430034010402983b6231a010c22714f6031c01493a91142228c3bf8781004a255c0108160804b1a542d78109023e009406d4029941200a406d802b09de000c51b402b844e29ec0638a0900564ea400588a30f02227c82181db0d2a16bc01480db00020e6401f857f034611942349137096e02bc209818b01a61a0c1ae841b1fd61064b25402b844e29ec504802901b6031c000839901be03c46b481450986119408b8695226e1c9c05780528053031c09a40258de6076c041838d0a51007e04d808911f6280c50a8697044e4d344518141074e50643c081db0316036c05780328037044c03940138cfa004a00cc10f08e9004e2c98090801b089c022800d001605ec07980130286035c0ab80db009a15145134013844e03cc0228143001a0cf40098101001605ec00c801b203e020200dc22701e601140a1800d067a004c3d64019844e03cc0228143001a0cf400987ad044e03cc00681810d5601140a1833d002604040618e548027089c006800b008a05a400992110a0e1c7c22881168027089c274804502d2028c006833d0016050c079805b1352064c38f8110801b01140df800d0026016c05d40138fea0036113804501e60032007c67b1029002e00c800f0086006c26e800b008a03cc01f80f5035d002e09384dd001e006401184930922002c024965b0c4a06ec2ed825b1309002e00780190046124c24880290016000c00985e30be2007ca628257004a021410689bf038a04bc05f4029801e) (ReplayFast.packedGroup 1 0xd0006000400a8a20800300140008057000d0016001800d1526027c098803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38485 : (runProg 6 (evenMask 217) (s38485,get4 s38485 0) p38485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7789,(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z4736 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5801,Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R Z6936 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4842 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1948,(R Z6308 u80 80),Z1948,Z1948⟩,⟨Z2770,(R (R Z7399 u24 24) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z508,Z4063,Z508,Z508⟩,⟨Z1402,Z5005,Z1402,Z1402⟩,⟨Z2156,Z6564,Z2156,Z2156⟩,⟨(R u124 Z3029 124),Z7495,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4350,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1527 93),(R Z5407 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z6794 u24 24) u68 68),Z2329,Z2329⟩,⟨Z3335,Z7624,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7847 u64 64),(R u65 Z29 65)⟩,⟨Z1124,(R (R Z4757 u8 8) u72 72),Z1124,Z1124⟩,⟨(R Z1812 u103 103),(R Z6000 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z7165,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨Z1323,(R (R Z4870 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1972,Z6360,Z1972,Z1972⟩,⟨Z2828,(R (R Z7422 u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,⟨Z1424,Z5088,Z1424,Z1424⟩,⟨(R u44 Z2198 44),Z6656,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3083 124),Z7516,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4466,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5474,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2364 109),(R Z6812 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3422,(R Z7661 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨Z1831,(R Z6100 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R Z7233 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3994 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z4938 u84 84),Z1348,Z1348⟩,⟨(R u39 Z2003 39),Z6432,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7443 u64 64) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4164,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1458 124),Z5150,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2243 44),(R Z6725 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7544,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z936,Z4528,Z936,Z936⟩,⟨Z1641,Z5554,Z1641,Z1641⟩,⟨(R u44 Z2453 44),(R Z6831 u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3503,(R Z7704 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R (R Z4817 u8 8) u72 72),Z1190,Z1190⟩,⟨(R (R Z1869 u68 68) u108 108),Z6204,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7307,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z489,(R (R Z4022 u8 8) u72 72),Z489,Z489⟩,⟨Z1370,Z4965,Z1370,Z1370⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6492 u24 24) u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z7466 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4292 u84 84),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R Z5357 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),(R Z6773 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,Z7580,Z3260,Z3260⟩⟩,⟨⟨Z992,Z4596,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6854 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,(R Z7747 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7808,(R u1 Z14 1)⟩,⟨Z1095,(R (R Z4740 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1759,Z5946,Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6951,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,(R Z6317 u80 80),Z1954,Z1954⟩,⟨(R Z2783 u120 120),(R Z7403 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨Z1408,Z5014,Z1408,Z1408⟩,⟨Z2180,Z6584,Z2180,Z2180⟩,⟨(R u124 Z3033 124),(R Z7501 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4422,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6798 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z7637 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R (R Z4762 u8 8) u72 72),Z1133,Z1133⟩,⟨(R Z1817 u103 103),(R Z6020 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R Z7192 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3974 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z4884 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1976,Z6380,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7428 u24 24) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4120,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1437 u60 60),Z5096,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2215,(R Z6672 u64 64),Z2215,Z2215⟩,⟨(R u124 Z3091 124),(R Z7521 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z904,Z4474,Z904,Z904⟩,⟨(R u93 Z1592 93),Z5516,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),(R (R Z6817 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R (R Z7666 u24 24) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),(R (R Z4801 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z1835 44),Z6148,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2613 113),Z7259,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4002 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z4942 u84 84),Z1353,Z1353⟩,⟨(R u39 Z2035 39),(R Z6448 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),(R Z7448 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z579,Z4172,Z579,Z579⟩,⟨(R u29 Z1471 29),(R Z5320 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2249 44),(R Z6751 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7555,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z957,Z4552,Z957,Z957⟩,⟨Z1650,Z5580,Z1650,Z1650⟩,⟨(R Z2482 u108 108),(R (R Z6838 u64 64) u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3512,(R Z7722 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,(R (R Z4825 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z6224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7326,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,(R (R Z4026 u8 8) u72 72),Z496,Z496⟩,⟨Z1382,Z4969,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,(R Z7481 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z671,(R Z4312 u84 84),Z671,Z671⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5375 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6780 u68 68) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3297 124),Z7585,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z999,Z4620,Z999,Z999⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z6859 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,Z7761,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7816 u64 64),(R u65 Z21 65)⟩,⟨Z1112,(R (R Z4745 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1763,(R Z5968 u68 68),Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1304,(R (R Z4854 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1962,(R Z6332 u80 80),Z1962,Z1962⟩,⟨Z2787,(R (R Z7410 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4083,Z536,Z536⟩,⟨Z1412,Z5041,Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R Z6600 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3038,(R Z7506 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z790,Z4431,Z790,Z790⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6803 u68 68),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3359,(R Z7646 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1138,Z1138⟩,⟨Z1822,(R Z6056 u24 24),Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z7199 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z3978 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1337,(R (R Z4897 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u39 Z1984 39),Z6396,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2841 56),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z562,Z4132,Z562,Z562⟩,⟨Z1442,Z5114,Z1442,Z1442⟩,⟨Z2233,Z6684,Z2233,Z2233⟩,⟨(R u124 Z3100 124),(R Z7530 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z908,Z4492,Z908,Z908⟩,⟨Z1606,Z5525,Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R (R Z6821 u24 24) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3475,(R Z7678 u24 24),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1175,(R (R Z4806 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1845,(R Z6176 u80 80),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7285,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,(R (R Z4007 u8 8) u72 72),Z471,Z471⟩,⟨Z1357,(R Z4947 u84 84),Z1357,Z1357⟩,⟨(R u56 Z2042 56),(R Z6464 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2939 113),(R Z7453 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4266 u84 84),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1477 29),(R Z5334 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2257 44),(R Z6758 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7560 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z979,Z4565,Z979,Z979⟩,⟨(R Z1656 u80 80),Z5611,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6843 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3538,(R Z7731 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3842,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1200,(R (R Z4829 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1924,Z6240,Z1924,Z1924⟩,⟨Z2734,Z7357,Z2734,Z2734⟩⟩,⟨⟨Z500,(R (R Z4031 u8 8) u72 72),Z500,Z500⟩,⟨Z1386,Z4980,Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z6528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,(R Z7486 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z695,Z4332,Z695,Z695⟩,⟨(R u29 Z1503 29),(R Z5383 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),(R (R Z6784 u68 68) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7596 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1009,Z4670,Z1009,Z1009⟩,⟨Z1734,Z5738,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z6871 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7835,(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R (R Z4753 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1799,(R (R Z5984 u24 24) u68 68),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z7083 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1317,(R (R Z4862 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1967,(R Z6344 u80 80),Z1967,Z1967⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7415 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,⟨Z1416,(R Z5078 u84 84),Z1416,Z1416⟩,⟨Z2189,Z6616,Z2189,Z2189⟩,⟨Z3051,(R Z7510 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R Z6807 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3408,(R Z7652 u24 24),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1144,Z1144⟩,⟨(R u44 Z1827 44),Z6080,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),Z7207,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z3988 u8 8) u72 72) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,Z4911,Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z6412,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7439 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,⟨(R u124 Z1449 124),Z5139,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2238 u108 108),(R Z6700 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7540,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4513,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5535,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6827 u24 24) u68 68),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3495,(R Z7685 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3787,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R (R Z4813 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z1865 u108 108),(R Z6188 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2647 56),(R Z7298 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z480,(R (R Z4013 u8 8) u72 72),Z480,Z480⟩,⟨Z1362,Z4954,Z1362,Z1362⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6480 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u62 Z2964 62),(R Z7462 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4277 u84 84),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5345 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6765 u68 68),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3254,(R Z7570 u24 24),Z3254,Z3254⟩⟩,⟨⟨(R Z985 u84 84),Z4587,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5663,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6848 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3564,Z7737,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3848,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4837 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1940,Z6276,Z1940,Z1940⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7383,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z504,(R (R Z4048 u8 8) u72 72),Z504,Z504⟩,⟨Z1394,Z4991,Z1394,Z1394⟩,⟨(R u44 Z2147 44),Z6548,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3023 u60 60),Z7490,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4344,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5397 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2322 109),(R (R Z6789 u68 68) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,Z7618,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1057 29),Z4692,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R Z6876 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z7782,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7790 u64 64),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R Z4737 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6941 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,(R Z6309 u80 80),Z1949,Z1949⟩,⟨Z2779,(R Z7400 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z509,Z4066,Z509,Z509⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨Z2170,(R Z6568 u64 64),Z2170,Z2170⟩,⟨(R u124 Z3030 124),Z7496,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4352,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1528 93),Z5418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R Z6795 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7625,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7848 u64 64),(R u65 Z30 65)⟩,⟨Z1125,(R (R Z4758 u8 8) u72 72),Z1125,Z1125⟩,⟨(R Z1813 u103 103),(R Z6008 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7173 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨Z1327,(R (R Z4871 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1973,Z6364,Z1973,Z1973⟩,⟨Z2831,(R (R Z7423 u24 24) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z547,Z4102,Z547,Z547⟩,⟨Z1425,Z5090,Z1425,Z1425⟩,⟨(R u44 Z2199 44),Z6660,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3085 124),Z7517,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4467,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,(R Z6813 u68 68),Z2382,Z2382⟩,⟨Z3427,(R Z7662 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1165,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1165,Z1165⟩,⟨(R u44 Z1832 44),Z6116,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2604 113),Z7240,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3996 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z4939 u84 84),Z1349,Z1349⟩,⟨Z2030,Z6436,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z7444 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z576,Z4167,Z576,Z576⟩,⟨(R Z1460 u84 84),(R Z5314 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2244 44),(R Z6748 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7545 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z941,Z4531,Z941,Z941⟩,⟨Z1643,Z5558,Z1643,Z1643⟩,⟨(R Z2459 u64 64),(R Z6833 u68 68),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z4819 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z1870 u68 68) u108 108),Z6212,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z7308 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R (R Z4023 u8 8) u72 72),Z491,Z491⟩,⟨Z1375,Z4966,Z1375,Z1375⟩,⟨(R (R Z2082 u72 72) u120 120),Z6496,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2986 124),(R (R Z7467 u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4294 u84 84),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R Z5362 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),(R Z6774 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3261,Z7582,Z3261,Z3261⟩⟩,⟨⟨Z993,Z4599,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,Z7754,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7810,(R u1 Z18 1)⟩,⟨Z1101,(R (R Z4741 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1760,(R Z5956 u68 68),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R Z6977 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3868,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1292 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,(R Z6320 u80 80),Z1956,Z1956⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7405 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨Z2182,Z6588,Z2182,Z2182⟩,⟨(R u124 Z3034 124),(R Z7502 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4424,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R Z6800 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,(R Z7638 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z1134,(R (R Z4763 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1818,(R Z6024 u68 68),Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z7193 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3975 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1332,(R (R Z4888 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u39 Z1978 39),Z6384,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7429 u24 24) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4126 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1438 u60 60),Z5101,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2229,Z6676,Z2229,Z2229⟩,⟨(R u124 Z3093 124),Z7522,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z905,Z4475,Z905,Z905⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5520,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6818 u24 24) u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3455,(R Z7673 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3762,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1171 u24 24),(R (R Z4802 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1836 44),Z6152,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2614 113),Z7260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4003 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1354,(R Z4943 u84 84),Z1354,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6452 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2928 113),(R Z7450 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4187,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1473 29),(R Z5321 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2251 44),(R (R Z6752 u24 24) u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3211,(R Z7556 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z959,Z4556,Z959,Z959⟩,⟨(R Z1653 u80 80),Z5588,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6839 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3528,Z7725,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3829,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1197,(R (R Z4826 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z6228,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z7333 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z497,(R (R Z4027 u8 8) u72 72),Z497,Z497⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6516,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R (R Z7482 u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z682,Z4320,Z682,Z682⟩,⟨Z1500,(R Z5376 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R (R (R Z6781 u24 24) u68 68) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,(R Z7587 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z1003,Z4651,Z1003,Z1003⟩,⟨Z1729,Z5732,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z6860 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R Z7762 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7817 u64 64),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z4746 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1765,(R (R Z5972 u68 68) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z7029,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1307,(R (R Z4858 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1963,(R Z6336 u80 80),Z1963,Z1963⟩,⟨(R u56 Z2792 56),(R (R Z7411 u24 24) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z537 u15 15),Z4084,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6608,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3042,(R Z7507 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z793,Z4432,Z793,Z793⟩,⟨(R u29 Z1555 29),Z5447,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R Z6804 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,(R Z7648 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1140,Z1140⟩,⟨(R u44 Z1823 44),Z6060,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),(R Z7200 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z3979 u8 8) u72 72),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1341,(R Z4905 u84 84),Z1341,Z1341⟩,⟨(R u39 Z1987 39),(R Z6400 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2843 56),(R Z7435 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨(R u124 Z1443 124),Z5127,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,(R Z6688 u64 64),Z2235,Z2235⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7531,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨(R Z1627 u24 24),Z5527,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2411 109),(R (R Z6823 u24 24) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R Z7680 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1177,(R (R Z4807 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨Z2626,(R Z7286 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z472,(R (R Z4008 u8 8) u72 72),Z472,Z472⟩,⟨Z1358,(R Z4951 u84 84),Z1358,Z1358⟩,⟨(R u56 Z2044 56),(R Z6472 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2942,(R Z7455 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u44 Z584 44),(R Z4274 u84 84),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5340 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2260 44),(R Z6759 u68 68),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7563 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z980,Z4567,Z980,Z980⟩,⟨(R Z1657 u80 80),Z5612,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6844 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3540,Z7733,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3843,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1229,(R (R Z4831 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1928,(R Z6248 u24 24),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7361 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z501,(R (R Z4032 u8 8) u72 72),Z501,Z501⟩,⟨Z1388,Z4981,Z1388,Z1388⟩,⟨Z2133,(R Z6532 u64 64),Z2133,Z2133⟩,⟨Z3018,(R (R Z7487 u64 64) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z696,Z4336,Z696,Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5384 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2318 109),(R (R Z6785 u68 68) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨(R Z1015 u24 24),Z4671,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1735,Z5754,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z6872 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,Z7772,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7844,(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),(R (R Z4754 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1800,(R Z5988 u68 68),Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z7087,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1318,(R (R Z4863 u8 8) u72 72),Z1318,Z1318⟩,⟨Z1968,(R (R Z6348 u64 64) u80 80),Z1968,Z1968⟩,⟨Z2802,(R Z7417 u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u79 Z543 79),Z4095,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1418,(R Z5079 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2191 44),Z6620,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3079 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4448,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5466,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R Z6808 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3410,(R Z7654 u24 24),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1145,Z1145⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z7212,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,(R (R Z3990 u8 8) u72 72),Z406,Z406⟩,⟨Z1345,Z4912,Z1345,Z1345⟩,⟨(R u39 Z2000 39),Z6416,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7440 u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u44 Z572 44),Z4152,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1451,Z5141,Z1451,Z1451⟩,⟨(R Z2239 u108 108),Z6704,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7541,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4515,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5537,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1182,(R (R Z4814 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z1866 u68 68) u108 108),Z6192,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),(R Z7299 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z483,(R (R Z4014 u8 8) u72 72),Z483,Z483⟩,⟨Z1365,Z4955,Z1365,Z1365⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6484 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 Z2965 62),(R Z7463 u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4280 u84 84),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R Z5346 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6766 u68 68),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3255,(R Z7572 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R Z986 u84 84),Z4588,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5665,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6850 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,(R Z7740 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3849,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4838 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1943,(R Z6292 u64 64),Z1943,Z1943⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7390,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,⟨Z1395,Z4992,Z1395,Z1395⟩,⟨(R u44 Z2150 44),Z6552,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3024 u60 60),Z7491,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4346,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R Z5398 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),(R (R Z6791 u68 68) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7620,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1070 93),Z4708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z5773,Z1750,Z1750⟩,⟨(R u113 Z2521 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7785,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7803,(R u1 Z9 1)⟩,⟨(R u93 Z1088 93),(R (R Z4738 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,(R Z5906 u24 24),Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6944 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R Z6312 u80 80),Z1950,Z1950⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7401 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,⟨Z1406,Z5007,Z1406,Z1406⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨(R u124 Z3031 124),Z7498,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4366,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1529 93),Z5419,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z6796 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z7633 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7850 u64 64),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z4759 u8 8) u72 72),Z1127,Z1127⟩,⟨(R Z1814 u103 103),(R Z6012 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7189 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1328,(R (R Z4875 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1974,Z6368,Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7425 u24 24) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,⟨Z1427,Z5091,Z1427,Z1427⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨(R u124 Z3087 124),Z7518,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z883,Z4468,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5480,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z6815 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,(R Z7663 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z4799 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 Z1833 44),Z6128,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2605 113),Z7243,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3998 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z4940 u84 84),Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z6440,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2916 u61 61),(R Z7445 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z577,Z4168,Z577,Z577⟩,⟨(R u29 Z1468 29),(R Z5317 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2246 44),(R (R Z6749 u68 68) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7552,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z943,Z4536,Z943,Z943⟩,⟨Z1645,Z5571,Z1645,Z1645⟩,⟨Z2469,(R Z6834 u68 68),Z2469,Z2469⟩,⟨Z3506,(R Z7711 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R (R Z4820 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7312,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,(R (R Z4024 u8 8) u72 72),Z492,Z492⟩,⟨Z1380,Z4967,Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z6500,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R Z7477 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4296 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5363 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),(R (R Z6778 u64 64) u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3263,Z7583,Z3263,Z3263⟩⟩,⟨⟨Z997,Z4600,Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5710,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6857 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3577,(R Z7758 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7811 u64 64),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z4742 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1761,(R Z5960 u68 68),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z7011,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R Z6328 u80 80),Z1957,Z1957⟩,⟨(R Z2785 u126 126),(R Z7408 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z533 u15 15),Z4078,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1410,Z5020,Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6592,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7503 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4426,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1552 u126 126),Z5434,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6801 u68 68),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3355,(R (R Z7642 u24 24) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z4767 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u44 Z1820 44),(R (R Z6028 u64 64) u68 68),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2578 49),(R Z7194 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3976 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,(R (R Z4889 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u39 Z1982 39),Z6388,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7431 u24 24) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4128 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1439 u60 60),Z5103,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2230,Z6680,Z2230,Z2230⟩,⟨(R u124 Z3096 124),Z7523,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z906,Z4487,Z906,Z906⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R (R Z6819 u24 24) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,(R Z7674 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R Z1172 u24 24),(R (R Z4803 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z6156,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z7269,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R (R Z4004 u8 8) u72 72),Z459,Z459⟩,⟨Z1355,(R Z4945 u84 84),Z1355,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6456 u24 24),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),(R Z7451 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4188,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1474 29),(R Z5330 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2253 44),(R Z6753 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7558,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z960,Z4561,Z960,Z960⟩,⟨Z1654,Z5598,Z1654,Z1654⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6840 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3531,(R Z7726 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,⟨Z1198,(R (R Z4827 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u109 Z1917 109),(R Z6232 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z7335 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z498,(R (R Z4028 u8 8) u72 72),Z498,Z498⟩,⟨Z1384,Z4978,Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z6520,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R Z7484 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z685,Z4322,Z685,Z685⟩,⟨(R u29 Z1501 29),(R Z5377 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R (R Z6782 u68 68) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),Z7588,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1004,Z4652,Z1004,Z1004⟩,⟨Z1730,Z5733,Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3586,(R Z7767 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7833,(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R (R Z4750 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1770 39),(R Z5976 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2550 113),(R Z7030 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1309,(R (R Z4859 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1965,(R Z6340 u80 80),Z1965,Z1965⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7412 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u79 Z539 79),Z4086,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1414,(R Z5073 u84 84),Z1414,Z1414⟩,⟨Z2187,Z6609,Z2187,Z2187⟩,⟨Z3043,(R Z7508 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z796,Z4434,Z796,Z796⟩,⟨(R u29 Z1557 29),Z5457,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6805 u64 64) u68 68),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3375,(R Z7649 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3980 u8 8) u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1342,Z4907,Z1342,Z1342⟩,⟨(R u39 Z1996 39),(R Z6404 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2846 56),(R Z7436 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z567,Z4140,Z567,Z567⟩,⟨Z1445,Z5128,Z1445,Z1445⟩,⟨(R Z2236 u108 108),Z6692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7533,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z5531,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6824 u24 24) u68 68),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3489,(R (R Z7681 u24 24) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,(R (R Z4808 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1850,Z6184,Z1850,Z1850⟩,⟨Z2628,(R Z7289 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z475,(R (R Z4011 u8 8) u72 72),Z475,Z475⟩,⟨Z1359,Z4952,Z1359,Z1359⟩,⟨(R u56 Z2047 56),(R Z6476 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,(R Z7459 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u44 Z585 44),(R Z4275 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1484 93),(R Z5342 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6761 u68 68),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3237 u61 61),(R Z7567 u24 24),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z983 u84 84),Z4568,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1658 u80 80),Z5616,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2490 49),(R Z6846 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3543,Z7735,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3845,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4832 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1936,Z6252,Z1936,Z1936⟩,⟨(R u62 Z2742 62),Z7365,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z502,(R (R Z4046 u8 8) u72 72),Z502,Z502⟩,⟨Z1389,Z4984,Z1389,Z1389⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨(R Z3020 u60 60),(R (R Z7488 u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z714,Z4342,Z714,Z714⟩,⟨(R u29 Z1505 29),(R Z5385 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R (R Z6787 u68 68) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z7600,Z3320,Z3320⟩⟩,⟨⟨Z1042,Z4672,Z1042,Z1042⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7773,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7845 u64 64),(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),(R (R Z4755 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1801,(R Z5992 u68 68),Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R Z7127 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1321,(R (R Z4867 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨(R u39 Z2804 39),(R Z7420 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u79 Z544 79),Z4096,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1419,(R Z5082 u84 84),Z1419,Z1419⟩,⟨(R u44 Z2192 44),Z6624,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3080 124),Z7512,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5468,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z6809 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R Z7656 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1146,Z1146⟩,⟨(R u44 Z1829 44),Z6088,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2600,Z7224,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3991 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,Z4920,Z1346,Z1346⟩,⟨(R u39 Z2001 39),Z6420,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7441 u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,⟨(R u124 Z1452 124),Z5142,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2240 u108 108),(R Z6708 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7542,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4516,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5541,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2435,(R Z6829 u68 68),Z2435,Z2435⟩,⟨Z3498,(R Z7696 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,(R (R Z4815 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z1867 u68 68),Z6196,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u124 Z2662 124),(R Z7305 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z486,(R (R Z4015 u8 8) u72 72),Z486,Z486⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6488 u24 24),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R Z7464 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4288 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5353 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),(R (R Z6767 u24 24) u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3258,(R (R Z7577 u24 24) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z988,Z4594,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6851 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3568,Z7742,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z194,Z3852,Z194,Z194⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4839 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1945,(R Z6296 u80 80),Z1945,Z1945⟩,⟨(R u56 Z2750 56),(R Z7391 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z506,(R Z4058 u84 84),Z506,Z506⟩,⟨Z1396,Z4996,Z1396,Z1396⟩,⟨(R u44 Z2151 44),Z6556,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3026 124),Z7492,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4347,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5402 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2325 109),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,Z7621,Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4733 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z5778,Z1751,Z1751⟩,⟨Z2522,(R (R Z6882 u64 64) u68 68),Z2522,Z2522⟩,⟨Z3615,Z7787,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z7807 u64 64),(R u1 Z11 1)⟩,⟨Z1091,(R (R Z4739 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1757,Z5938,Z1757,Z1757⟩,⟨(R u49 Z2527 49),(R Z6947 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R Z6316 u80 80),Z1951,Z1951⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7402 u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z511,Z4071,Z511,Z511⟩,⟨Z1407,Z5011,Z1407,Z1407⟩,⟨Z2179,Z6580,Z2179,Z2179⟩,⟨(R u124 Z3032 124),(R Z7500 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4420,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6797 u68 68),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3341,(R Z7634 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z4761 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1815,(R Z6016 u68 68),Z1815,Z1815⟩,⟨Z2575,(R Z7191 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1329,(R (R Z4883 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1975,Z6372,Z1975,Z1975⟩,⟨(R Z2835 u120 120),(R (R Z7426 u24 24) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4119,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,Z5092,Z1430,Z1430⟩,⟨Z2209,Z6668,Z2209,Z2209⟩,⟨(R u124 Z3089 124),Z7519,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5510,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6816 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3451,(R Z7665 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),(R (R Z4800 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z6132,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R Z7247 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3999 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z4941 u84 84),Z1351,Z1351⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6444,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2921 113),(R Z7447 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z578 44),Z4170,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1470 29),(R Z5318 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2247 44),(R Z6750 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7554,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z945,Z4551,Z945,Z945⟩,⟨Z1647,Z5576,Z1647,Z1647⟩,⟨Z2475,(R Z6836 u68 68),Z2475,Z2475⟩,⟨Z3509,Z7718,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,(R (R Z4821 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6220,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),Z7314,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,(R (R Z4025 u8 8) u72 72),Z495,Z495⟩,⟨Z1381,Z4968,Z1381,Z1381⟩,⟨(R u45 Z2090 45),Z6504,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2988 124),(R (R Z7478 u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4311 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5373 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R (R Z6779 u68 68) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3296 124),Z7584,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z998,Z4619,Z998,Z998⟩,⟨Z1712,Z5716,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R Z6858 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,Z7760,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7814 u64 64),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z4744 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1762,(R Z5964 u68 68),Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z7013,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3874,Z256,Z256⟩,⟨(R u93 Z1299 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1961,(R Z6329 u80 80),Z1961,Z1961⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7409 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z534 u15 15),Z4079,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1411,Z5022,Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z6596,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3037,(R Z7504 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z789,Z4430,Z789,Z789⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u45 Z2336 45),(R Z6802 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,(R Z7643 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1137,Z1137⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z7197 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,(R (R Z3977 u8 8) u72 72),Z300,Z300⟩,⟨Z1336,(R (R Z4893 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u39 Z1983 39),Z6392,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2839 u103 103),(R (R Z7432 u24 24) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z557 79),Z4130,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1440,Z5104,Z1440,Z1440⟩,⟨Z2232,Z6681,Z2232,Z2232⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7526,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z907,Z4488,Z907,Z907⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5523,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6820 u24 24) u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3458,(R (R Z7677 u24 24) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),(R (R Z4804 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z1838 44),(R Z6168 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2616 113),Z7278,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,(R (R Z4006 u8 8) u72 72),Z466,Z466⟩,⟨Z1356,(R Z4946 u84 84),Z1356,Z1356⟩,⟨Z2041,(R Z6460 u24 24),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z582,(R Z4264 u84 84),Z582,Z582⟩,⟨(R u29 Z1475 29),(R Z5331 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2255 44),(R Z6755 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7559,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z962,Z4564,Z962,Z962⟩,⟨(R Z1655 u80 80),Z5610,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),(R Z6842 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3536,(R Z7729 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,⟨Z1199,(R (R Z4828 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z1920 u103 103),(R Z6236 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z7352 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z499,(R (R Z4030 u8 8) u72 72),Z499,Z499⟩,⟨Z1385,Z4979,Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,(R (R Z7485 u64 64) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z694,Z4327,Z694,Z694⟩,⟨(R u29 Z1502 29),(R Z5381 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z6783 u68 68) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7592,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨Z1733,Z5737,Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z6869 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7834,(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1789,(R Z5980 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z7080 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1316,(R (R Z4861 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1966,(R Z6341 u80 80),Z1966,Z1966⟩,⟨(R u56 Z2796 56),(R Z7414 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,⟨Z1415,(R Z5076 u84 84),Z1415,Z1415⟩,⟨(R Z2188 u108 108),Z6612,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,(R Z7509 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z4442,(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u29 Z1564 29),Z5463,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R (R Z6806 u24 24) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3385,(R Z7650 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1143,Z1143⟩,⟨(R u44 Z1826 44),Z6072,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),(R Z7203 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z4908,Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z6408,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2852 56),(R Z7438 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u44 Z569 44),Z4144,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1446 124),Z5137,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7534,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4512,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1629 u64 64),Z5533,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2420 109),(R (R Z6826 u24 24) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3493,(R (R Z7684 u24 24) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R (R Z4812 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1856,(R Z6185 u24 24),Z1856,Z1856⟩,⟨(R u56 Z2635 56),(R Z7293 u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z478,(R (R Z4012 u8 8) u72 72),Z478,Z478⟩,⟨Z1360,Z4953,Z1360,Z1360⟩,⟨Z2067,(R Z6477 u24 24),Z2067,Z2067⟩,⟨(R u62 Z2953 62),(R (R Z7460 u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z594,(R Z4276 u84 84),Z594,Z594⟩,⟨(R u93 Z1485 93),(R Z5343 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6764 u68 68) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3242,(R Z7568 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R Z984 u84 84),Z4572,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5653,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3563,Z7736,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z165,Z3847,Z165,Z165⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4833 u8 8) u72 72),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨Z2744,Z7373,Z2744,Z2744⟩⟩,⟨⟨Z503,(R (R Z4047 u8 8) u72 72),Z503,Z503⟩,⟨Z1391,Z4990,Z1391,Z1391⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,⟨(R Z3022 u60 60),(R Z7489 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4343,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),(R Z5389 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R (R Z6788 u68 68) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3324,Z7606,Z3324,Z3324⟩⟩,⟨⟨(R u29 Z1044 29),Z4691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5768,Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R Z6875 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R Z7775 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7846,(R u65 Z28 65)⟩,⟨Z1122,(R (R Z4756 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1811,(R Z5996 u68 68),Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z7158,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1322,(R (R Z4869 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1971,(R Z6356 u24 24),Z1971,Z1971⟩,⟨(R u39 Z2807 39),(R Z7421 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u79 Z545 79),Z4098,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1421,(R Z5087 u84 84),Z1421,Z1421⟩,⟨(R u44 Z2197 44),(R Z6628 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3082 124),Z7514,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5472,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z6810 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3417,(R (R Z7659 u24 24) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1147,Z1147⟩,⟨Z1830,Z6092,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z7227 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,(R (R Z3992 u8 8) u72 72),Z429,Z429⟩,⟨Z1347,(R Z4937 u84 84),Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z6428,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7442 u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4162,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1455 124),Z5147,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2241,(R Z6712 u64 64),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7543,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z4527,Z934,Z934⟩,⟨Z1637,Z5550,Z1637,Z1637⟩,⟨(R u44 Z2442 44),(R Z6830 u68 68),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3500,Z7700,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R (R Z4816 u8 8) u72 72),Z1186,Z1186⟩,⟨(R (R Z1868 u68 68) u108 108),Z6200,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u124 Z2668 124),(R (R Z7306 u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z488,(R (R Z4016 u8 8) u72 72),Z488,Z488⟩,⟨Z1369,Z4959,Z1369,Z1369⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6489 u24 24) u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7465 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4291 u84 84),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1490 93),(R Z5354 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z6769 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3259,Z7578,Z3259,Z3259⟩⟩,⟨⟨Z991,Z4595,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6852 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,Z7743,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4840 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1947,(R Z6300 u80 80),Z1947,Z1947⟩,⟨(R u62 Z2754 62),(R Z7398 u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z507,Z4062,Z507,Z507⟩,⟨Z1400,Z5003,Z1400,Z1400⟩,⟨(R u44 Z2152 44),Z6560,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3028 124),Z7493,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4348,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5403 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6793 u68 68),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3333,(R Z7622 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5797,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6911,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,Z7788,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38485 ok38485)
