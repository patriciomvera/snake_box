import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 1044943972181000224) (lf 57349)) (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 963864884029014060) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3309929) (lf 1044931881714122790) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 954875276826345518) (lf 59928820162629) (lf 59928820162629)) (node (lf 893029) (lf 134148203479048) (lf 893029) (lf 893029))) (node (node (lf 46732801187861) (lf 116561320018004) (lf 9076680890955053170744) (lf 46732801187861)) (node (lf 65424633159703) (lf 963875883574804544) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933445) (lf 8265105220901695832128) (lf 5704933445) (lf 5704933445)) (node (lf 69826975031351) (lf 1099009158747635720) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 1008898686447255592) (lf 1153056760509939822) (lf 103914386137229)) (node (lf 2056363) (lf 7527172387765978988572) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130533258775068692) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1062946279015677972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7231871364596804927524) (lf 1597575)) (node (lf 128105521160359) (lf 918841539252813888) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 9371765739143089799212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121271134789636) (lf 3277175) (lf 8781541983078813581350) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 963856092365504540) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 7822284277342989189172) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 891803990382395400) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 810737553593761820) (lf 9076897063737167347768) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 1144037460855996512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 9371954907919625748556) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 7305658327697637818380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 158336117121052) (lf 954870334929666092) (lf 158336117121052) (lf 158336117121052)) (node (lf 12685058221) (lf 7379472340983537303592) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 138005219033120) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 738672804677025814) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 7231952429390097743908) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 954873077803057219) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 7896161321232462676012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3441023) (lf 9076897053841562697766) (lf 112711552966797)) (node (lf 64325255864357) (lf 864785696656195628) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 9371954894725486215220) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449944145) (lf 882806686598234120) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893331) (lf 954870333855924252) (lf 1153052359644790852) (lf 10268893331)) (node (lf 106115288719513) (lf 7822194192156302082076) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 138002668584968) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036600) (lf 9076870017950147264524) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 88255274378863047984037892) (lf 109964249595950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 7084369471799921393704) (lf 2089151) (lf 2089151)) (node (lf 6510338081) (lf 138000521805862) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 891802890870751264) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 8781587017975575740452) (lf 4764917767)) (node (lf 97318390292621) (lf 1008918477656555596) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 918834384642424878) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 828743699054886920) (lf 15638241481) (lf 15638241481))) (node (node (lf 13960085644) (lf 13087473710) (lf 1071965574777389126) (lf 13960085644)) (node (lf 134702859460773) (lf 819754098428919860) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 7896161326730020814902) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 936857579513495560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 878300894658461736) (lf 8781713142954398154832) (lf 101165338640532)) (node (lf 516157) (lf 7896017197248293535772) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130534357749841932) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 1062930883167911956) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 30239321546759) (lf 918833290969448500) (lf 30239321546759) (lf 30239321546759)) (node (lf 9445602264933595545776) (lf 8265042157312772997160) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 138004548419692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 130853695766560) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 1107999865461932064) (lf 548871)) (node (lf 57728185999399) (lf 963877534855512118) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 7379508371979579588652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3408241) (lf 1107982276497424422) (lf 13624254603)) (node (lf 61026049777679) (lf 1144037461594194016) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 963886874261880878) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 96768029392904) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645553156100) (lf 123155503644739) (lf 9002902921859335503928) (lf 10182981059645553156100)) (node (lf 93696104730988573316399126) (lf 963880281621315656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852499029) (lf 7896125307828606435400) (lf 7852499029) (lf 7852499029)) (node (lf 13798700558169410289718) (lf 7674512144379207122956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 120958896808084) (lf 1144021519011135528) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575917) (lf 9371846795140289593372) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 140754333892628) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 9076626827968315326484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8707610890496253411364) (lf 1335443)) (node (lf 128105521225897) (lf 963875884313002048) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1130538760359821392) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3187075) (lf 8707800042780114944038) (lf 95118293049483)) (node (lf 12282405043) (lf 92369177657384) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7527172400960118521908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 1098969576328445960) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 878301993364799516) (lf 8707755023276515573828) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 7084306414808068325404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 138004682096667) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 7305739392490930634764) (lf 16577896633) (lf 16577896633))) (node (node (lf 352291) (lf 1008900885470511148) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 138000521789476) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 7674584207470803320854) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 1053936882281627786) (lf 963880284506996808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436416069) (lf 9371909854331165917228) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 140753461166107) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239495) (lf 10939990083) (lf 1062950678941237304) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 963864888458526764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407022094) (lf 7896071254737473241142) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317522370640) (lf 1071957873766367240) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12282175639) (lf 1008895937198424092) (lf 8781587036667273412678) (lf 12282175639)) (node (lf 12416639129) (lf 810733698323693596) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 138004682096648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 7674584203072756809742) (lf 2056427) (lf 2056427))) (node (node (lf 95119098552453) (lf 123151745310766) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568160) (lf 7896026211044618059816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474257) (lf 1130517866820010022) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244321) (lf 140748494503968) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 97318390243469) (lf 1144026463994478659) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 1144014369366392878) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1107966880112607240) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 100065759223862) (lf 1071971072335528016) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1008905282778824756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 7527172407557188288576) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 1098987168514752520) (lf 7852564533) (lf 7852564533))) (node (node (lf 12349284502) (lf 900812289282998307) (lf 1153052360450097232) (lf 12349284502)) (node (lf 516123) (lf 7379517370382741323804) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 1130504671069667342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106302) (lf 6125057704176870785044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811120685952419553314) (lf 963869282075697204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620096901296) (lf 8265060171711282511912) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 135251742343195) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 882806686598234144) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 140753326932000) (lf 1106053)) (node (lf 57727112224777) (lf 1144014371850010678) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1130517868967493702) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3178869) (lf 8707691956389057855526) (lf 1155085)) (node (lf 11142328850567594852366) (lf 774704908015599644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 1144031961552699438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833233580) (lf 936838887815544840) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 139651064201342) (lf 1153035866164822072) (lf 99516339626131)) (node (lf 101717107859607) (lf 963882480644571212) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 882782497342226444) (lf 16577880247) (lf 16577880247))) (node (node (lf 14966513807) (lf 878300894926897196) (lf 14966513807) (lf 14966513807)) (node (lf 4094074909) (lf 9371864809538799108124) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 1130533258909286422) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1153012775078117412) (lf 872488965)) (node (lf 1044936279962468516) (lf 1008911876090257472) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 7822320301741961707564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 1130537662458789992) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 3416479) (lf 1153049059096592422) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 918826693161484328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436432455) (lf 9371846808334429126708) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663206) (lf 107763951239176) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230218758660702340) (lf 900809546141335580) (lf 1153030369411907652) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 8264898035527627112476) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839052823) (lf 137998641561608) (lf 5839052823) (lf 5839052823)) (node (lf 17248985321) (lf 8707754992490189996044) (lf 17248985321) (lf 17248985321))) (node (node (lf 1400995) (lf 1144008871808360492) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1008898681950552104) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 1130517866685792292) (lf 1040479) (lf 1040479)) (node (lf 3522835) (lf 1153029266813255702) (lf 3522835) (lf 3522835)))) (node (node (node (lf 882795696851353733) (lf 3178841) (lf 1153022670682914852) (lf 882795696851353733)) (node (lf 33538124849165) (lf 1144024264971190339) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899512329) (lf 900818886352863278) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879440525) (lf 107212853936156) (lf 140749837828152) (lf 11879440525)) (node (lf 99517816152213) (lf 100065759117358) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 7822320307239519846454) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 891820483057057800) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782161559) (lf 1144000075715338268) (lf 9076861042636729712710) (lf 118209782161559)) (node (lf 101716973658265) (lf 918820090991198236) (lf 101716973658265) (lf 101716973658265)) (node (lf 5839167561) (lf 1130484879725854732) (lf 5839167561) (lf 5839167561)) (node (lf 208914994659388) (lf 8781713106670514438158) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6641602578041397330052) (lf 139651063988270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047669792) (lf 7527136365566029725736) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1153045214564942032) (lf 1130537658029604902) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309861) (lf 936839987327189024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 1153051257985663012) (lf 891803995751956615)) (node (lf 103915460010125) (lf 1008922875703066708) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 963875879145439278) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 91262015504392) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 109962102767688) (lf 1099008063262589036) (lf 12013707411)) (node (lf 1499191) (lf 918834389742878774) (lf 1499191) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 9371846814931498893376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 1071971067906097160) (lf 16443662517) (lf 16443662517))) (node (node (lf 221195) (lf 918826688060915747) (lf 9003083094431732973676) (lf 221195)) (node (lf 1548467) (lf 8264961085922410414108) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 17249067233) (lf 9002749779680795328532) (lf 17249067233) (lf 17249067233))) (node (node (lf 127005875314855) (lf 1008913530995081268) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 9371909852132142661672) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130512370469748792) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 1107986671322202144) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 140753863868448) (lf 1597573)) (node (lf 101716168335525) (lf 900825483422752832) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 7527091331768779194412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1130537660177088582) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 3309941) (lf 1153022670817132582) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 864776900563173404) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 7527091336166825705524) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 140748494503944) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516339658901) (lf 878296495806578716) (lf 1153051259327840312) (lf 99516339658901)) (node (lf 135801968418967) (lf 1008922874964869204) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 7896161338824648720460) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 1107962482066194444) (lf 16577781975) (lf 16577781975))) (node (node (lf 14899724430) (lf 900827139401121836) (lf 14899724430) (lf 14899724430)) (node (lf 499741) (lf 9371909845535072895004) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 138001863180320) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 9003083046053221351444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1062946280089419812) (lf 1409392645)) (node (lf 3154485291) (lf 1144021520621748288) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 7822338316140471222316) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758734477) (lf 3539325) (lf 1153051258119880742) (lf 13758734477)) (node (lf 29140480991253) (lf 1144006674530418728) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376005647) (lf 8265096207105371308084) (lf 6376005647) (lf 6376005647)) (node (lf 17047609574) (lf 130853695766536) (lf 17047609574) (lf 17047609574))) (node (node (lf 1252030384766599174) (lf 918820090991370268) (lf 8707908145663846449220) (lf 1252030384766599174)) (node (lf 1405158271937314856) (lf 6715389547731715719196) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 135804116164807) (lf 16845766664) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134952) (lf 8707908114877520871436) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 29139809902597) (lf 105564055535662) (lf 29139809902597) (lf 29139809902597)) (node (lf 1581247) (lf 7527082322370501181480) (lf 1581247) (lf 1581247)) (node (lf 17114587351) (lf 1130537657895387172) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 747687700647411744) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3342681) (lf 7674737337554715590692) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 954875284275494988) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 1008905279020367918) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 891790796242665480) (lf 7047028777) (lf 7047028777))) (node (node (lf 11812323468) (lf 107213927677996) (lf 140750643134532) (lf 11812323468)) (node (lf 101716973625493) (lf 116558433779758) (lf 101716973625493) (lf 101716973625493)) (node (lf 794705) (lf 7822338321638029361206) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 1071964470836232200) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 92369915854888) (lf 1153052359779008582) (lf 14429642887)) (node (lf 12953526441) (lf 1144000075715166236) (lf 12953526441) (lf 12953526441)) (node (lf 189121772027976) (lf 1130512367516958732) (lf 189121772027976) (lf 189121772027976)) (node (lf 1720444884563640414) (lf 738671705165398036) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8412526040113556504708) (lf 864790095440904244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 9371810772940340330536) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 138001864065092) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 140748628738080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 1153055656032239652) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 1144030862041055299) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 954873077803057198) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 108856349032456) (lf 1941613) (lf 1941613))) (node (node (lf 945853788350218387) (lf 112160387203139) (lf 1108016362028974190) (lf 945853788350218387)) (node (lf 65424767508519) (lf 1144014371111813174) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 9371864829330008408128) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 1071986461069115400) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85835946946058649289785356) (lf 954870334661230632) (lf 1153055660864077932) (lf 85835946946058649289785356)) (node (lf 1564843) (lf 7822284264148849655836) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130511268542185492) (lf 1728715) (lf 1728715)) (node (lf 141304291655872) (lf 7305658332095684329492) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1035920284480454790) (lf 864791194952532022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728707) (lf 864785690750468140) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130537659237564472) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1062957271447273504) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 1107994367903711264) (lf 90117)) (node (lf 22542605918217) (lf 918834390481076278) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 1008900880973807660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130517868833275972) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3342697) (lf 1062946280223637542) (lf 2885787659)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 963882476215304238) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 135247849324552) (lf 893005) (lf 893005))) (node (node (lf 10182836931262867980292) (lf 117658684162134) (lf 1153029269094957112) (lf 10182836931262867980292)) (node (lf 93694038668630720082395158) (lf 1008911879848591424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433491) (lf 9371909865326282195008) (lf 7852433491) (lf 7852433491)) (node (lf 13798732086116386390102) (lf 140753461166088) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 121506572181645) (lf 1008913530189774888) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004373065187498) (lf 7822320292945868685340) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1130534358286712852) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7305658340891777351716) (lf 1204363)) (node (lf 101716705222821) (lf 954868685058244672) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1071971067906097179) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246859) (lf 3309943) (lf 9002902911963730853926) (lf 10537246859)) (node (lf 3691405331) (lf 1008892088639291420) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040495) (lf 1044926379994693640) (lf 1040495) (lf 1040495))) (node (node (lf 99516339626117) (lf 878300893853155356) (lf 1153055657374416952) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 6346436651858344083484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 9371909876321398472788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 9076545758776975998988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1335331) (lf 963864889196724268) (lf 1335331) (lf 1335331)) (node (lf 12685058205) (lf 7527046293573482151976) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 17180131355) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178765) (lf 891795194289324054) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 11611234443) (lf 954873085252239432) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 8265096202707324796972) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 882806693846089784) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 900814493675225132) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 7379562420672666271798) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7315726417) (lf 891813885987192840) (lf 7315726417) (lf 7315726417))) (node (node (lf 100615582834835) (lf 963859940924637212) (lf 1153055658179723332) (lf 100615582834835)) (node (lf 12953526455) (lf 7895981168451274506268) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 138004279394312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753864818872) (lf 1153052355886694412) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 88255274414891845003001860) (lf 116559171977262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 7379517376979811090472) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1130504672680280102) (lf 6510223393) (lf 6510223393)) (node (lf 3522845) (lf 1044925280483049504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 9002947946860493013028) (lf 4765048839)) (node (lf 95119232770189) (lf 1008918473160097859) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 954863182198259758) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 882786895388639240) (lf 15638241449) (lf 15638241449))) (node (node (lf 1204243) (lf 98966986489908) (lf 140750777352262) (lf 1204243)) (node (lf 134702322458773) (lf 864790094702706740) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 8265096208204882935862) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1044943972181000200) (lf 2007157) (lf 2007157))) (node (node (lf 10268885140) (lf 819747502097350696) (lf 9076861048134287851600) (lf 10268885140)) (node (lf 499755) (lf 8264952078723155656732) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1130537656284774412) (lf 761883) (lf 761883)) (node (lf 140204310388959) (lf 1098959680723746836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 56628540153895) (lf 918841538447507508) (lf 56628540153895) (lf 56628540153895)) (node (lf 1153027620231151800) (lf 9371846801737359360040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 130853695766555) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 134152230699040) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1108013059601661984) (lf 155659)) (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1130537660042870852) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3457393) (lf 140749300875302) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1144037459110920259) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 1008922871206674478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 828752495148040200) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657363) (lf 123158389784672) (lf 9076689898154307928120) (lf 86321931657363)) (node (lf 101717107957927) (lf 1008916277895102536) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433477) (lf 8265060189303468556360) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086115580952630) (lf 8559955859918876213260) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 120958896808076) (lf 94568939110444) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1130493676490096662) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 1153022669609173012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8781397866791225835556) (lf 1597587)) (node (lf 828759099802173604) (lf 963875879145463872) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118210990497927) (lf 8265006130714777223212) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 140754334384208) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 3219847) (lf 8781587019075087368230) (lf 112710479093899)) (node (lf 12148170899) (lf 810740302104395816) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 7822320306140008218676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 1107976775717404680) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6641530511650192507012) (lf 864780749122306076) (lf 8781541999571487998020) (lf 6641530511650192507012)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 138005084799003) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 8781478918390379118604) (lf 17249001705) (lf 17249001705))) (node (node (lf 417827) (lf 1008900880973979692) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 900812289283047464) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1130504672546062372) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 8781397859094644441110) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8781478931584518651940) (lf 11074183301)) (node (lf 1417261) (lf 1008916278633300040) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9371954890327439704108) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 140754334629998) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215997189164187654) (lf 116559171977283) (lf 1071957878195994680) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 1008900884732313644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 8265006136212335362102) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 202317522337872) (lf 1098979471933243400) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14429659287) (lf 1008892084880957468) (lf 1153035867104346182) (lf 14429659287)) (node (lf 106115288703145) (lf 819740897712652316) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553853078) (lf 138005084798984) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852630109) (lf 828759097989333006) (lf 7852630109) (lf 7852630109))) (node (node (lf 99517413499013) (lf 123158389325870) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 8264961092519480180776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 1130531060959739942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 96768163627040) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1153049058962374692) (lf 11208417415)) (node (lf 130304007577765) (lf 1144026468625399884) (lf 130304007577765) (lf 130304007577765)) (node (lf 127556839325892) (lf 900825483422728238) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 140747420631048) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570453523) (lf 105564056256576) (lf 1071984266475061352) (lf 5570453523)) (node (lf 9002839869819446395028) (lf 1144013271600185396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 1107994367903711240) (lf 7852433461) (lf 7852433461))) (node (node (lf 12349284500) (lf 900812295390167080) (lf 1153055658985029712) (lf 12349284500)) (node (lf 417835) (lf 7527091322972686172188) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 6789140490831622602772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811084653856798556166) (lf 963877534721294388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 9371864816135868874792) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 138005219508342) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 891813885987192864) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1108016358136594464) (lf 1138821)) (node (lf 57728185999369) (lf 1144021519950659638) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 9371756731943835041836) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3195253) (lf 8781478932684030279718) (lf 24740957888523)) (node (lf 11142328850567594819598) (lf 85772107890716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114897932) (lf 1144037459110920238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 1044925280483049480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670547) (lf 756694358065217564) (lf 8707908139066776682552) (lf 117108525670547)) (node (lf 135802102669479) (lf 1008918476918358092) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 9371900862525073948744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 936825693675978764) (lf 17114783975) (lf 17114783975))) (node (node (lf 12751913102) (lf 819749701120606252) (lf 12751913102) (lf 12751913102)) (node (lf 499765) (lf 7896161312436369653788) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 140754333909014) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1153035863748902932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 828759099465728036) (lf 1409359877)) (node (lf 1044936280432255142) (lf 1008913531800387648) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758472325) (lf 3441021) (lf 8781713119864653971494) (lf 13758472325)) (node (lf 1482805) (lf 954855490180513832) (lf 1482805) (lf 1482805)) (node (lf 6376005703) (lf 7896125296833490157620) (lf 6376005703) (lf 6376005703)) (node (lf 139654017663206) (lf 108863462883336) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230220957683957892) (lf 900805692213452828) (lf 8560226106682844512324) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 9371702679952213475356) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986667543) (lf 137998775795720) (lf 7986667543) (lf 7986667543)) (node (lf 17248985273) (lf 1153030365653811212) (lf 17248985273) (lf 17248985273))) (node (node (lf 1466531) (lf 1144021519279570988) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 6715425583125804515368) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130531060825522212) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 1153035863883120662) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7305793448880598712356) (lf 1105927)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 918833285130780718) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1062926485121237000) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026924173) (lf 92369916723240) (lf 891820490170613828) (lf 14026924173)) (node (lf 134702322573477) (lf 105563317338158) (lf 134702322573477) (lf 134702322573477)) (node (lf 663629) (lf 7896107283534492270646) (lf 663629) (lf 663629)) (node (lf 7986896979) (lf 936856480001851400) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 1144021518205829148) (lf 1153051260267364422) (lf 12282159251)) (node (lf 12416622761) (lf 954848888547033116) (lf 12416622761) (lf 12416622761)) (node (lf 6510272585) (lf 1130494775330652172) (lf 6510272585) (lf 6510272585)) (node (lf 208914457788476) (lf 9076861011850404134926) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 8412526040113757855906) (lf 819754099167117364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187618913452064) (lf 7822284270745919422504) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 140752589668560) (lf 1130538757541249062) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326245) (lf 1044926379994693664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188972292462395396) (lf 3162467) (lf 9003083054849314373668) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 1008922871206674499) (lf 130304812884133) (lf 130304812884133)) (node (lf 630859) (lf 1008911876090232878) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 11811422216) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 109961363914819) (lf 1108015262517346412) (lf 14161191059)) (node (lf 31339772796967) (lf 954863186761908278) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 7822338327135587500096) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 140751447654408) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 918826693899681832) (lf 9076870070726705397868) (lf 1286173)) (node (lf 1548459) (lf 9371765730346996776988) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 792724803814735892) (lf 17249067201) (lf 17249067201))) (node (node (lf 127004935774343) (lf 1144013272338382900) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 140749836845088) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 140753998102560) (lf 1138823)) (node (lf 128104447402149) (lf 900827140743299136) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 7822239236948668891180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130538759688732742) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474035109892) (lf 3342709) (lf 7305793449980110340134) (lf 9887797112474035109892)) (node (lf 12953460905) (lf 900805697582202908) (lf 12953460905) (lf 12953460905)) (node (lf 121510062301381) (lf 8264961099116549947444) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 96768163627016) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 89620667023388) (lf 9003083065844430651448) (lf 117108525703317)) (node (lf 105015642742935) (lf 1144030863786229844) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674584201973245181964) (lf 16577781943) (lf 16577781943))) (node (node (lf 122058542596238) (lf 918828892922937388) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953559221) (lf 9371954881531346681884) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 138004279394336) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 1153052356423565332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 1071953479344177188) (lf 2483134469)) (node (lf 7181017131) (lf 918844280247222339) (lf 7181017131) (lf 7181017131)) (node (lf 57729259987013) (lf 7896125292435443646508) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1108015258624950299) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3359103) (lf 9003083055948826001446) (lf 95118293049477)) (node (lf 64324987412517) (lf 94568200912940) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747471) (lf 9371900851529957670964) (lf 7449747471) (lf 7449747471)) (node (lf 139654017663206) (lf 134152230699016) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1252047976952643590) (lf 918841536836894748) (lf 9076861041537218084932) (lf 1252047976952643590)) (node (lf 106115288719541) (lf 7084324429206577840156) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 138001057775624) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913526968) (lf 8781713105571002810380) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 29140078338053) (lf 105557613084718) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 7822230227550390878248) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 1130538757407031332) (lf 1827031) (lf 1827031)) (node (lf 3326231) (lf 96768029392928) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 1153030367264423972) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 963882481382768716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 1144013269854748718) (lf 7047028745) (lf 7047028745)) (node (lf 13282128667113555558440) (lf 140747017928712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13959807116) (lf 10200924195) (lf 936857585956028486) (lf 13959807116)) (node (lf 134702591025317) (lf 117657945423918) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 7896125297933001785398) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1098986069003108360) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 107213658374184) (lf 1153055658313941062) (lf 14429905047)) (node (lf 12953526425) (lf 7084360458003596869660) (lf 12953526425) (lf 12953526425)) (node (lf 189122443133000) (lf 1130517865075179532) (lf 189122443133000) (lf 189122443133000)) (node (lf 1720444884563640382) (lf 747678904554356756) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 7527172394363048755240) (lf 141300197728433) (lf 141300197728433)) (node (lf 827459) (lf 138001998282822) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 108863462883360) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989886728839174) (lf 3178857) (lf 828759099599945766) (lf 1188989886728839174)) (node (lf 8707655931444491223180) (lf 1144030866671910996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 963880277192015918) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893035) (lf 114354578259976) (lf 893035) (lf 893035))) (node (node (lf 1220629) (lf 112163273506892) (lf 140753461706862) (lf 1220629)) (node (lf 65424767508503) (lf 900825488791502912) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 7896161332227578953792) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1099008059235991560) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 963862690173468712) (lf 1153056760375722092) (lf 85837127663781805736280084)) (node (lf 2056383) (lf 7896071240443822080028) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130512368053829652) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 9002758786880050085908) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 900814488306303020) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130538758749208632) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 1107993268392067104) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 1044949469739221024) (lf 155653)) (node (lf 57727112241189) (lf 954863187500105782) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 1144008871808188460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3285391) (lf 1071953479478394918) (lf 9597722763)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132727140365) (lf 1008918473160097838) (lf 51132727140365) (lf 51132727140365)) (node (lf 892973) (lf 17180131336) (lf 892973) (lf 892973))) (node (node (lf 10182981059645553156114) (lf 117657945423939) (lf 8707755016679445807160) (lf 10182981059645553156114)) (node (lf 93696104730989123407855654) (lf 1144019868669952064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 9371954901322555981888) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798732086116386390070) (lf 1108019656671526920) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 103364630315148) (lf 1144006675268616232) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130537656821645332) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7674593222366639472676) (lf 1335435)) (node (lf 128104984289445) (lf 954868679756505152) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839069255) (lf 7527136367765052981292) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 1130534362313244752) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3342711) (lf 9076689888258703278118) (lf 11610988683)) (node (lf 7717969971) (lf 1144000077460652060) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1062940778772611080) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 7674737355146901635140) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 756690502392545308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 9371954912317672259668) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 1153012773467504652) (lf 17249001717) (lf 17249001717))) (node (node (lf 303139) (lf 963864884029186092) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 7822194198753371848744) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1071939182068498454) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 15772000427) (lf 963880277192015907) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 9371900847131911159852) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1108016358136594459) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3506559) (lf 891813893100847160) (lf 1171471)) (node (lf 64325524299813) (lf 918828892184739884) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920481182422974478) (lf 7527136373262611120182) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1657385143260479568) (lf 1044936275599491080) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118207768879251) (lf 963856087936163868) (lf 8560226107782356140102) (lf 118207768879251)) (node (lf 101717107875993) (lf 8264916049926136627228) (lf 101717107875993) (lf 101717107875993)) (node (lf 999917328870719638) (lf 138004547862536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 1153055654421626892) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044026257412) (lf 117653516083246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356228129) (lf 7527091329569755938856) (lf 35738356228129) (lf 35738356228129)) (node (lf 12986944728738600452128) (lf 1130511269750145062) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 1098968476816801824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 9076734923155465437220) (lf 10134610055)) (node (lf 130303739125925) (lf 1008918479804039244) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 963870381587218478) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638012073) (lf 936830091722391560) (lf 15638012073) (lf 15638012073))) (node (node (lf 1543675923) (lf 98966247596084) (lf 1044949474571255888) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 900818891721736244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 9371900852629469298742) (lf 15101206733) (lf 15101206733)) (node (lf 7852679253) (lf 1062958370958917640) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338640532) (lf 864783498371137576) (lf 1153051260938453072) (lf 101165338640532)) (node (lf 499739) (lf 9371756723147742019612) (lf 499739) (lf 499739)) (node (lf 778315) (lf 140754333827084) (lf 778315) (lf 778315)) (node (lf 140204310388927) (lf 1107966880112705556) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 30239724199943) (lf 954862087988478004) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151792) (lf 7822338313941447966760) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 138004682637422) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 135251742343200) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 1071986461069115424) (lf 548875)) (node (lf 31338833158153) (lf 1008906378532118582) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 7822230229749414133804) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3482023) (lf 7305739406784581795878) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 1144037463741677664) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 1144030862041055278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 882795691481792520) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 139648916717694) (lf 1153030368606601272) (lf 99516071190675)) (node (lf 101717107957911) (lf 1144024266716463176) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704818709) (lf 9371864833728054919240) (lf 5704818709) (lf 5704818709)) (node (lf 17114783987) (lf 1153003977374351372) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651824268) (lf 94562496659500) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 532541) (lf 7896125283639350624284) (lf 532541) (lf 532541)) (node (lf 761941) (lf 1130504671606538262) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 963877535526600768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575462789314) (lf 9371810775139363586092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 1130533264412213352) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3375485) (lf 1153035864956862502) (lf 112711552835723)) (node (lf 16308936883) (lf 819747501359153192) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 7896107282434980642868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 140748628738056) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822122132367603810436) (lf 864776894858919964) (lf 9002902928456405270596) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 7527028272577902870556) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151175) (lf 137998104625160) (lf 5839151175) (lf 5839151175)) (node (lf 17249001657) (lf 9076626823570268815372) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 918826688060964904) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 1130511269615927332) (lf 778327) (lf 778327)) (node (lf 3424531) (lf 8781478923887937257494) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 9002839860469435924516) (lf 13221666949)) (node (lf 24741897609229) (lf 1008916280780783688) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 819754091852234798) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171595) (lf 89620667891740) (lf 1098979475960266808) (lf 1171595)) (node (lf 93091568025198314593222676) (lf 1144008873553674284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 9371810780636921724982) (lf 1712209) (lf 1712209)) (node (lf 202317388120144) (lf 1107986671322202120) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 100615582834823) (lf 1008913529384468508) (lf 8707908146763358076998) (lf 100615582834823)) (node (lf 106115288703129) (lf 864776894657445916) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 138005219033096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 1107982274886811662) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 125906229502117) (lf 139648916504622) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568160) (lf 9371765736944066543656) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709958095056) (lf 1130533259983028262) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 828753594659684384) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 9003074047650059616292) (lf 13355901063)) (node (lf 103915728511117) (lf 963886874261880899) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112518) (lf 918839882200645678) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315742763) (lf 140747554865160) (lf 7315742763) (lf 7315742763))) (node (node (lf 82814444134824463330082835) (lf 105563317362752) (lf 140753059053672) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 864791194214334518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 140750776483848) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 900812289283219496) (lf 8781713156148537688168) (lf 237595)) (node (lf 11584834534455200006170) (lf 7822239228152575868956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 7674584206371291693076) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120682653817520134) (lf 1008905283517022260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7896161319033439420456) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 17181925552) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1044936275599491104) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 140753461166112) (lf 1204357)) (node (lf 10920724715757726105608) (lf 900825483422728227) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377247941) (lf 7084369473998944649260) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 3228021) (lf 9002839861568947552294) (lf 24740957888517)) (node (lf 106114751766697) (lf 810733705034629148) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724082885) (lf 7084369478396991160372) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833036972) (lf 1062939679260966920) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136283283) (lf 878294296783290396) (lf 8781713129760258621496) (lf 117110136283283)) (node (lf 135802102669463) (lf 1144026465739718732) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 9371909869724328706120) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 1062926485121400844) (lf 17114783959) (lf 17114783959))) (node (node (lf 14899396750) (lf 864785697394393132) (lf 14899396750) (lf 14899396750)) (node (lf 4094009373) (lf 8265096193911231774748) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 11811422235) (lf 761885) (lf 761885)) (node (lf 3383707) (lf 9003074038853966594068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 936845490522816548) (lf 2483101701)) (node (lf 1044936280432255140) (lf 1144019869408149568) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1035945575395639430) (lf 8265042159511796252716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 140754334580840) (lf 7449927751) (lf 7449927751))) (node (node (lf 11611119757) (lf 3473789) (lf 9003074048749571244070) (lf 11611119757)) (node (lf 31339638579237) (lf 963862689435271208) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 8265060178308352278580) (lf 7449747527) (lf 7449747527)) (node (lf 16040935654) (lf 127555160834056) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 8707800059272789360708) (lf 7822230220957885309060)) (node (lf 1405154423445291048) (lf 774704900902060060) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 65426780905495) (lf 137999715434504) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 9002947933666353479692) (lf 16443580601) (lf 16443580601))) (node (node (lf 1351717) (lf 98966985670702) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7084360464600666636328) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130533259848810532) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 9076861016248450646038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 7674728330355460833316) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 954875282128011340) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047094345) (lf 954862082686615598) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1107962482066030600) (lf 1908841) (lf 1908841))) (node (node (lf 14027202703) (lf 94568939978796) (lf 936856486444400708) (lf 14027202703)) (node (lf 134702322573461) (lf 109961363914798) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 1044942872669356040) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 9003083073541012045894) (lf 14429642899)) (node (lf 12416622745) (lf 963856087935991836) (lf 12416622745) (lf 12416622745)) (node (lf 6510256201) (lf 138000521592844) (lf 6510256201) (lf 6510256201)) (node (lf 1711431637323710524) (lf 1153051256509267982) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8412490009117514285188) (lf 878301994975412276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 7896071247040891846696) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652176) (lf 140754334040102) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162407) (lf 1098969576328445984) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989884648439812) (lf 3195235) (lf 9076870031144286797860) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 130303739076749) (lf 130303739076749)) (node (lf 614411) (lf 1144019866924613678) (lf 614411) (lf 614411)) (node (lf 16040943787) (lf 101158828113928) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 109964250251336) (lf 140753327489132) (lf 12013723795)) (node (lf 34638441930791) (lf 963870386016665654) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309199059) (lf 7896125303430559924288) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1062977062656868360) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 918841537642201128) (lf 1153052362329145452) (lf 18143888187405)) (node (lf 2056381) (lf 7379562406379015110684) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 138000521658388) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 6789149498030877360148) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 819747502366670982) (lf 1144013269854871604) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630403) (lf 810742494416715820) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130533261190987832) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 891820483057057824) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 792724804888477732) (lf 1204359)) (node (lf 101716705222823) (lf 918839888039215168) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412634141899923931268) (lf 7896026213243641315372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 140754334302278) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 3162487) (lf 9002893904764476096550) (lf 9887797121270128132100)) (node (lf 105564995944616) (lf 918820096091717660) (lf 105564995944616) (lf 105564995944616)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 828753594659684360) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190661) (lf 85766403637276) (lf 9076870042139403075640) (lf 99516071190661)) (node (lf 135801968320663) (lf 1008923974476496982) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 9371900864724097204300) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 53330676293661) (lf 918841537910636588) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559213) (lf 6641602578033813061672) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 138004682096672) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 9076897043945958047764) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 1098975077108449316) (lf 4630618117)) (node (lf 3154468875) (lf 918844288233209928) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 8265060173910305767468) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130538762238869612) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3383707) (lf 9076870032243798425638) (lf 112710479093893)) (node (lf 33538930286629) (lf 810742501127651372) (lf 33538930286629) (lf 33538930286629)) (node (lf 5033746447) (lf 8265105214304626065460) (lf 5033746447) (lf 5033746447)) (node (lf 7449976937) (lf 135251742343176) (lf 7449976937) (lf 7449976937))) (node (node (lf 10256777044238822162438) (lf 954852741669879836) (lf 1153051260133146692) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 7379472334386467536924) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 138001863180296) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134904) (lf 9076861010750892507148) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 88253503491431971867082756) (lf 107215269134382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564855) (lf 7896017203845363302440) (lf 1564855) (lf 1564855)) (node (lf 2089183) (lf 140754334023716) (lf 2089183) (lf 2089183)) (node (lf 3375389) (lf 828752495148040224) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 8560226089090658467876) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 963882476215304259) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 864791188308672558) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 81366008102920) (lf 15638257865) (lf 15638257865))) (node (node (lf 114361021612172) (lf 10939990062) (lf 1044943977013116998) (lf 114361021612172)) (node (lf 134702591025301) (lf 123155503644718) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 8265060179407863906358) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1107993268392067080) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 810740295393411107) (lf 8707908152260916215888) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 7379508363183486566428) (lf 12416524441) (lf 12416524441)) (node (lf 189122443116616) (lf 1130531059214909452) (lf 189122443116616) (lf 189122443116616)) (node (lf 1720444884563509310) (lf 96766955618324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30239724216359) (lf 900818892459933748) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 7822320299542938452008) (lf 141300197695665) (lf 141300197695665)) (node (lf 827427) (lf 138002669371472) (lf 827427) (lf 827427)) (node (lf 3326247) (lf 127555160834080) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989886728839172) (lf 3211625) (lf 882802295128490022) (lf 1188989886728839172)) (node (lf 8707709976289488486540) (lf 1008923975214694486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1008916274136809518) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 127550328406024) (lf 7315742765) (lf 7315742765))) (node (node (lf 29139004465171) (lf 116559172534356) (lf 7305793459875714990136) (lf 29139004465171)) (node (lf 65424633258023) (lf 918839887301017664) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 8265096213702441074752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 1108015258624950280) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 85837127663781805736280076) (lf 963862685005930536) (lf 9076897093423981297774) (lf 85837127663781805736280076)) (node (lf 1466539) (lf 8265006121918684200988) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130517865612050452) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 9076545763175022510100) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981061849222) (lf 900819991971561526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 918828887084220460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 140749836845083) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 140750642249760) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 1062963868517138464) (lf 155655)) (node (lf 31338833174537) (lf 954870335600754742) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3375473) (lf 1098975077242667046) (lf 11476770955)) (node (lf 34637770711055) (lf 1144037459110920227) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1144026463994478638) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 747687700647411720) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645083369476) (lf 123156242301024) (lf 8781541992974418231352) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 954873082366558280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820741) (lf 7822338331533634011208) (lf 6241820741) (lf 6241820741)) (node (lf 13798732086116386258998) (lf 140753863868424) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 120956816359564) (lf 1144006672785104936) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575925) (lf 8265042150715703230492) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 1130538756333289492) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 9002839851673342902292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3260741) (lf 8560036937906308562980) (lf 1597579)) (node (lf 128105521160357) (lf 954870336271843392) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 7822284272944942678060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130537660848177232) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3449251) (lf 1153030367398641702) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 774711505085366312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 9371810779537410097204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 1071947978161569800) (lf 909359) (lf 909359))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 8560181070686570725444) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 6715371533333206204444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 16845766683) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 140749300662284) (lf 16577896681) (lf 16577896681))) (node (node (lf 319523) (lf 1008900880973791267) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 7895981175048344272936) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 96768029392923) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 1107967979624333334) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 15771984011) (lf 963880277192015939) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154239499) (lf 3539327) (lf 1044936280431722552) (lf 3154239499)) (node (lf 64324987297813) (lf 954857689203769388) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 7822284278442500816950) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 202317522370664) (lf 1062950674377408520) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 8707800060372300988486) (lf 10268893319)) (node (lf 12416639145) (lf 9371720694350722990108) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951382) (lf 130849265901576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 1107963581577822222) (lf 2056435) (lf 2056435))) (node (node (lf 99517413531813) (lf 123156241842222) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222010401) (lf 7822239234749645635624) (lf 35738222010401) (lf 35738222010401)) (node (lf 141302345490641) (lf 1130512369261789222) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 1107975676205760544) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 1153035864822644772) (lf 11208351879)) (node (lf 103915728511141) (lf 1144026466477916236) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362699792580) (lf 1008906378532012078) (lf 114362699792580) (lf 114362699792580)) (node (lf 1049465172316979368) (lf 1098959680723648520) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5570207763) (lf 100066498117686) (lf 1062963873080770640) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 918833290231250996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 9371954895824997842998) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 1071965570347876360) (lf 7852679221) (lf 7852679221))) (node (node (lf 101165338640532) (lf 878307491728326696) (lf 9076870055333542608976) (lf 101165338640532)) (node (lf 516139) (lf 7084369465202851627036) (lf 516139) (lf 516139)) (node (lf 778267) (lf 1130493675953225742) (lf 778267) (lf 778267)) (node (lf 9445881521099734106334) (lf 140747420729364) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628540203047) (lf 963869287243235380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 7896125290236420390952) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 138005085290612) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 17181311008) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1108015258624950304) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1008913531129298998) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 7896017206044386557996) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 140754334285892) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820592747806859) (lf 3506545) (lf 8560118003799113007142) (lf 909820592747806859)) (node (lf 11142328842320922066958) (lf 756690509506084892) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 1008923970718318638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 891802890870751240) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108257235091) (lf 139648178307139) (lf 8781587028970692018232) (lf 117108257235091)) (node (lf 105015777091751) (lf 954875281389813836) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852433429) (lf 7896161336625625464904) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 96766418747404) (lf 16577880279) (lf 16577880279))) (node (node (lf 12819030159) (lf 810742501865848876) (lf 12819030159) (lf 12819030159)) (node (lf 4094074925) (lf 8265060165114212745244) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 8707754996888236507156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3211591) (lf 9076545771971115532324) (lf 1089541)) (node (lf 1044931881915957412) (lf 1008911880586788928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 963880284776317062) (lf 7527172396562072010796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246853) (lf 3391869) (lf 8707908129171172032550) (lf 10537246853)) (node (lf 12282388627) (lf 900812294651969576) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 8265042163909842763828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 101166881374216) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309074) (lf 878307490923020316) (lf 9076689904751377694788) (lf 7822230220957885309074)) (node (lf 31339772813353) (lf 7895963154052764991516) (lf 31339772813353) (lf 31339772813353)) (node (lf 7986667591) (lf 137998238859272) (lf 7986667591) (lf 7986667591)) (node (lf 16577798329) (lf 1153022669072302092) (lf 16577798329) (lf 16577798329))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 963862685005758504) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130512369127571492) (lf 8523604055) (lf 8523604055)) (node (lf 3490067) (lf 1153022669743390742) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 9076626836764408348708) (lf 13221798021)) (node (lf 59926403964941) (lf 1144024267454660680) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028805) (lf 864790088797028398) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171591) (lf 85772108062748) (lf 1107986675215024184) (lf 1171591)) (node (lf 101716973740197) (lf 98966247473198) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 7527172402059630149686) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 140749836845064) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 1144003926019784732) (lf 8781713137456840015942) (lf 118207768879239)) (node (lf 12953526453) (lf 900805692213280796) (lf 12953526453) (lf 12953526453)) (node (lf 6510272597) (lf 17181925384) (lf 6510272597) (lf 6510272597)) (node (lf 208914994790460) (lf 1153022669206519822) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 125905692565637) (lf 139646432993326) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702560) (lf 7379562412976084877352) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 140752589668572) (lf 1130534359494672422) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260709) (lf 891803990382395424) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 127557309112516) (lf 954868679756480558) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 90162369658888) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 107215269855296) (lf 1071986465498316908) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 900819991233364022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 8265042170506912530496) (lf 5704933395) (lf 5704933395)) (node (lf 16443662549) (lf 1044949469739221000) (lf 16443662549) (lf 16443662549))) (node (node (lf 221203) (lf 900827139132686376) (lf 9076861061328427384936) (lf 221203)) (node (lf 1564861) (lf 7896026204447548293148) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 140754333843470) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 8781388850795878055956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 1008905279020490804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8265096200508301541416) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 1098979471933243424) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1108019656671526944) (lf 1335429)) (node (lf 97318121824421) (lf 900825489529700416) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 7379517379178834346028) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3277173) (lf 9076626837863919976486) (lf 42334217805837)) (node (lf 11879686313) (lf 819740904289386524) (lf 11879686313) (lf 11879686313)) (node (lf 130305886871749) (lf 7379517383576880857140) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1107975676205760520) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 774708756574732316) (lf 9076861034940148318264) (lf 86321931657349)) (node (lf 100617327796375) (lf 963886878691082324) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 9371954905720602493000) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 1071933684510359564) (lf 17114783927) (lf 17114783927))) (node (node (lf 14899724438) (lf 864785690951942188) (lf 14899724438) (lf 14899724438)) (node (lf 499757) (lf 9371900838335818137628) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 16845766688) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 9076861015148939018260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 1044931881579905060) (lf 4630585349)) (node (lf 1400875) (lf 1144019866924638272) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758603405) (lf 3506557) (lf 9076861025044543668262) (lf 13758603405)) (node (lf 64325255864371) (lf 1008898685709058088) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436399631) (lf 9371864822732938641460) (lf 5436399631) (lf 5436399631)) (node (lf 17047609578) (lf 129754184122376) (lf 17047609578) (lf 17047609578))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1153035866970128452) (lf 1237015)) (node (lf 1405158271937331240) (lf 6641602571436743295004) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 103367511432038389123694614) (lf 137999849668616) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248886969) (lf 1153035863212032012) (lf 17248886969) (lf 17248886969))) (node (node (lf 29140078370853) (lf 100066497314862) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 7379508369780556333096) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 1130534359360454692) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 1153051257046138902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 1153029267752779812) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 954875276826345539) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416009) (lf 963869282075574318) (lf 5436416009) (lf 5436416009)) (node (lf 7047274537) (lf 140746883694600) (lf 7047274537) (lf 7047274537))) (node (node (lf 14027202701) (lf 94568201084972) (lf 1044942877501489220) (lf 14027202701)) (node (lf 103916265447589) (lf 112160387203118) (lf 103916265447589) (lf 103916265447589)) (node (lf 663625) (lf 9371846809433940754486) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 1062957271447273480) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 878296496611885096) (lf 9076870049835984470086) (lf 12282159239)) (node (lf 106115288604825) (lf 1008892084880785436) (lf 106115288604825) (lf 106115288604825)) (node (lf 1549291054145634376) (lf 1130504670935449612) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2089087) (lf 1153052356020912142) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 864790088797028387) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 8265006128515753967656) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 138001058758712) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 1107976775717404704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3309923) (lf 1153052357497307172) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 1144030864524427348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 918844280247222318) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 107756703186952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 112161126023244) (lf 1099009162774216814) (lf 14161207443)) (node (lf 31339772698647) (lf 1008906382290452534) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 8265060184905422045248) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 140753058463752) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537050976269) (lf 954855490918711336) (lf 9076897092324469669996) (lf 33537050976269)) (node (lf 1564851) (lf 7527136358968959959068) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130504671472320532) (lf 2056415) (lf 2056415)) (node (lf 17248821441) (lf 7231871355800711905300) (lf 17248821441) (lf 17248821441))) (node (node (lf 1035927981128999074) (lf 1144021519816441908) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663171) (lf 819749693805674540) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 936856480001851424) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 6789149506826970382372) (lf 1335431)) (node (lf 128104984289447) (lf 918839882200670272) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 8264961094718503436332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130531063778312272) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121271134789642) (lf 3252619) (lf 1153029267886997542) (lf 9887797121271134789642)) (node (lf 1466419) (lf 954848893110747164) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 882796790993436680) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235077) (lf 107212853067804) (lf 1153052358839484472) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 1144031963297857622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 9371909871923351961676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 1153011673955860492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 158333969637404) (lf 954857684640227372) (lf 158333969637404) (lf 158333969637404)) (node (lf 12953559197) (lf 7084324435803647606824) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 135247849324571) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 1153055654958497812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 140749300858916) (lf 2483200005)) (node (lf 7181033515) (lf 954873077803057187) (lf 7181033515) (lf 7181033515)) (node (lf 5436416071) (lf 9371864818334892130348) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 140753326931995) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3408255) (lf 1153052357631524902) (lf 112711552835717)) (node (lf 31339638464533) (lf 819749700382408748) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 9371909858729212428340) (lf 7449665551) (lf 7449665551)) (node (lf 7449976913) (lf 17181310984) (lf 7449976913) (lf 7449976913))) (node (node (lf 1252047979033059334) (lf 954848888547205148) (lf 9003083072441500418116) (lf 1252047979033059334)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 138001997414408) (lf 122609976533143) (lf 122609976533143)) (node (lf 135256306679992) (lf 1153051256375050252) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88255274414894044227608610) (lf 109955995164718) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 8264952085320225423400) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 96768163627035) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 882795691481792544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 8707800041680603316260) (lf 2617434119)) (node (lf 97318390292645) (lf 963882483530252364) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 900819985864507438) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 747678904554258440) (lf 15638257833) (lf 15638257833))) (node (node (lf 13960085646) (lf 10201096238) (lf 1062958375522631750) (lf 13960085646)) (node (lf 103915996881045) (lf 139648178307118) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 9371864823832450269238) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 140750642249736) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 810740302842593320) (lf 8781695128555888640080) (lf 101715094462613)) (node (lf 7084382990303170461848) (lf 7527082315773431414812) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778333) (lf 1130533258238197772) (lf 778333) (lf 778333)) (node (lf 1720444884026638398) (lf 828743699054985236) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 56628003282983) (lf 900827139937992756) (lf 56628003282983) (lf 56628003282983)) (node (lf 869299194305118384) (lf 7896107275837910876200) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 138004279984232) (lf 942183) (lf 942183)) (node (lf 3457321) (lf 129754184122400) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138699) (lf 3260777) (lf 891809494383247398) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1144024264971190318) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 130849265942536) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190509587) (lf 116558433779779) (lf 9002893914660080746552) (lf 46731190509587)) (node (lf 65425170161703) (lf 954868684320047168) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 140753326931976) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663780156267462668) (lf 963877533915988008) (lf 1153055660998295662) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 9371810766343270563868) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 1130531059751780372) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3219847) (lf 828759098391986196) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 900819985864613942) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 954857684640055340) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 140754334187576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 936857579513495584) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p37718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c0f59315a56a01e2989c63300be07b2988c3f508594c3e0d380e505ee07b409e87d9261b22143dc42ef80d210c2175c2ef06e20baa985c5b30b99483e037920ea613052c2dd8546a033046c2cf85229ecf40647e482c71ecd4c1e0d6804703a14c16077812aa607165c2e64699804602ac8e046958d32179434a530184b24bfe45a87e7911a1f9a97ec08f25f715d40cc52f98c62196a97bd0670e4a418a97ac23905214bce31481d8a5e3145c2bf52ef852222be45788b10fd94bb61b792eb8b6e0662974c3bd03f94b9e2cd92c6a5cb1a148d152e38c42128c34c51b1a3620a4296dc81311051f9696d87e4a5c318848fc41c1834a00ec12981c0a5bf03bc09852dd824e0ba2874c19901de021401650e5a1ce43a435e90e4a54b0db495288aca5b722c445f51cfa39e15fa964c11325914b660d792d78c9e07f296ac7770ba54b4e3539282a5a31a9494145d587e61752967c3b907bd17562cb85990841174e2ea856b0ba54b36463881186da208440852cb860e230646087fd914e1ff2964c59f03114b1e2db85cca58b20bc449c8ab11254b0e0d8824300594b0617c81eca57f007c2ff52bd87da018c21348978f9e221444b52bb85520e0a95cc1af0c9617fa95bc1ed256b1ae43cb52b380ee1f2e3e592b191561e62957c6b910f54ab641688a90f2d36166fc82bf1b094aae459884b914e212a36dc5ff0e8e1b6c2bf52a9809a107a953c36d102a4a9645e8806a547069490181c4a5430eb41e5529f871a1d3a3a6c5870e994a761f58406a53722a4416529985f22f0a94bc1a503814a561c9874e8daf1d1c36b529387d6181c22584068daf1b5c2bf5291857e182401f81c2a51f181c227865aa51b0cd43ea88a90ffd4a2e0cb83c10d6d4a262de83c10ed946de1de91b6a50f167420684a68e1b0eec3a2870d0ee61daa92ec3ad24b94a161cb868b0ea54a062e283cf0ac321b4437881c892716d4940448d891a158424952838b221a0c8d152818e8a1dd493fc3bb0ed90fa60b6850f02f504d626c86a322d104be097801502690f9e1f4836f07cd49f6026841a8eff1e643bec00f0efe1df293dc67308f510d60368434a47717143af919f10d100260048001247510d61fa85410c9a10d293cc61b083149de30e821b0ccd08860d78311044207ea93ac07d24e7156491c879c8edf0c6c3b74aa98c1207023b7c19102921dbc55486af157149b60d7926ca4e3485c328926f87ea056c21a526d843a0c440fd526b8a2a14642bf5269835e191410f81f8a4cf13fc20f52658e12176432d52638b3a12aa930c6f70e7d497e1548320a4bb0e341e7525b809a14740985259a486200242ac8a910f51e0e3c188550ab1495e077815ca4ab0e248c852538e8a1dba401c885100549461358692a49f0fcc0d6804f00594936279857ea4970b4c1708382a493117c91e51fd8c4212842104899a492196a003c007000247f23d9c8ab0f651e1e3c38898a493490c43e52478c52013c20e524590ce20a28fec10723fa1562921c8ab0f9549062958558a47f118491ec64324691f4e2868b068f131e243e9523b8ab247fc2045239910a215291bc3f5085d48d61fa8430a45f0fd491751af8b561a8c264875f108746bc4215233907a22b2918c74503fa192c327876ea45f1944218522d8c9e07ea915c1af03f948a627085cca44f166c3e05225874a0f4a911c125022600b2910c10f023e00b21e9c59f07a5487e2ce8520a43b0fd421a521ba416171290cc3f50ca210d290bc1af0ca207f23d3c89f0f4d48561ac835b1571484e3f1883d917a20f23dac8850f6947f68fe87b2a42322ac412520f8ca207ea3c7c78f1085483645887e4a4174684435478d8f1a213a904c7fd114e2102903c5a1240b0e7c0c552039052219c3e852018ab247fe41291fd9156214a8c5c5a123151da63a28768a3f72094455887ca3f319bc34851f791761b228fac7f9114e22ca8f9c6470d6147c62f185e50d6147be3c888b6a3db1a8c8f091eb8d9622ee45d88bd110d47a635191e4a3cf04a420b8528a3cb471434288b50d92222e3c7888aa38b0e548e251e3a33e22b28f0c5b10d461d628efc34d2329477605e818aa3b706c40d98382a3af475c1e651d9818a06628ebd18d0ebd46463519190a37f0eac8df51d58f2a0f328e9c8170f7f22c43df51d18f2a0f2a8e7c0f7032d47361fb83f90afd472e07d86e30a4547260368430a38f1a1412c51c58b2a1a143a9519982da16540bd4795a342205a3c5c3970d0a1b2444388890f2a1e2c41e88af0ea6157c8cc51c3874604640c451c18316061c1d18130a37f0a8418351bd868a05a28ddc5950ea146e6090816aa36f05240cb51b58c4a107a35cc8a90fa91ade35b85ed0d7146ce40a83ca90e7231c40fc3cb0f271e4c40f47f38f261fca3bdc77b10e617828d8d1ab0ebd46be44688c2a35b0a448d5c8c30fdf22343f751a98d4e08e43648291110e1fae45e87eaa34f03bc01651a589e6148a8d1c6c90ea622248d0c8b1115d467e45e88baa33b0dc4190519b9176230c3ca878f115a210c3a991998ac2131a8cbc34b232b0e6c1ef5193874209e28c8c3af0b621d7c8c7c3cf231b22ec45e8814a31703043e0c3a503151e463c887c0a31313648c3c5a90b890f4e08d818887a30f4c1b083d0a30b05b42c4838b033a05ea8c1c6a70d95) (ReplayFast.packedGroup 6 0x4cbc82f86a720c2191c958526580d606bc18e92d6914b220c4529264a41f021c22d81af241e4df417893831f521eee40987a10f764c7a9c2c8830cb618148335383914a220c04382f1062641943179264a4b74a3c32d90550c0a418c16e925aa6fb06bc9be5347835e483c18990650a664d1a9c0c03300f1419e831873320cd4dfe2988426a5ef181497b485f80b24dfc0d79024909f15a442788a710bd4dfe02c8057204a3ea49bec311241d4b6e044857ea39301a490e505d8c0a4be23ecc6710afd1eae337868e88634b6c3d0441f880e01e2043c7ab010e10dc82e864307ea4724748841f20ba1cbc8328431060218ec0d3805f0e6a418c36785330e12228444287d903da07fc3d58643010e10dc228905526f7186c33353798fba17844098878a61f10dc91a51c9a3923ea229cc3f500da15042194431a0ba1eac32183f5010e10dc2189024885b1674291441fa6f2409482287ab07ea021c21b905d1d220164103937b002201b47d482f7085a419431d853308a22094987905520c63db430d851d083d10b69bd801f00223a4482e87ab0c860fd404384371b62114482a861b083e10742ce842d0a7214f4387857f08ee17fa216c7ab07ea417404384370859209610380590c7620929bdc7ab010e10dc91e905ca6f341743d5864307ea021c21b8430a6ef0fd4218c06f0861201e31f8666900b0b0c3b147aba0b2021c2228e908ecb184428886ec8ec7081c17c928d258104fe45487aa827b22f4403836c810f41740438053027a01bc03690251f521d8c397873520ca418c180863b0a661b3c38488a510261eec09f476380da01bc8128e91208a014c0348fa9100a18ec832863720c21adc3b18765033510b6321842ca693198c2ff4805840e4d2209ed05d010e201409e53758a1e15629b1c6750d6904f6822905900a63a4409e9025040e4d047d4806520b218f474883ed00a601ec3d0879f1026219c41a87db084e4d2c29582f126623d229a0c53126c504f6822806b1f524164748813d26814dce3678828a6e3185c03e536f8bea1ad29b1c3ed26c54db61dc8192a6c7081c9b1413d85f604f29b1c63d26c64dae17b934a8bb30fac2ec4087810e3a429a2c1af241d209696086cf0e124d143ee45298e3a0c92292c5250ada14a22ecc50d0082156442988571156219c41288a308121764384533580c64cd29b4c39d04ed4d9e38e8548a6cb0fcc20f53639e36109a9b0c59f030d4d7e2f286b4a6bb15e42ba8542a6b70e7c0c2534391521eda2eec5dd0bae4cf617b81ec8e170fcc024870a905320cc4148708a66b4cfc78d92c1834e4b0293ac2f905ee49d483252b7904a143445588530ab93c6e99a88328e17128c20e4087a0ba021c38585dd0bae4cf48329343204a3c6c02c82f9256d4d463ea88a90f2e01ea9a1d34320b2191430093510cce117c83390550e6218448315359892e15fa9abc05b267d021e82e870b010d4d5622f8666827b18e409e5353835e19140fc53459026229243ac8ab10ea1782414c867114507ee0d781fa8f0f1e1c414489d915222723dcc40700e91c2e3858645204a081c78d470b9e3607fc10390250a9706bc0fc413d80b60fb42988427105a20c445488850f2e1ee403a80050279021e82e8087268a3c6c30b807b0f321e843cf88ab1026219c41288590fb64d4c81281a700b2152c8318727258241922a5c6430e16117c82a83eb006e152a385c3f50866490427f870aa6a701ec3cc88ab104a190c30b93510cce117c82a803720ce0fac204850b0e62418a9a8c21f20694d3e0d38059258318ec960407d8cde1a4a03dc07b000201f2958c66f0d69495e0af9256a55302440704087a0ba4d1404390251e36016432183f500f61e643cf88ab10ce20943ed92a905ee0be47d490650a824d3a954c1a703da18ec9a052758a823ea2043c0871e374114402c73720cd021e0d7905f0c860fd4043920f0cc61994219852b100a0004017803700f641543d0841f102613fc42c8558900b49d427f90670e62418c385c50b0a1e41549548f6c810f06bc32183f505e21c2c7d483170636021c82a845f0861021e01b808700fa101e9588824810f36c41f580370812101c286807d09fe12247b6879f1e3603bc4338045100a00b419a808705660e0c0c081328e170bc402b807b0f321e5c45588a9104a1edc9a890650a6604fa383c70b0bbe1c1a9a8c64307ea1c749a7c7270866418c22f9055269b00dc9935345a68a41729a5c1a70c7a07b2110c64504414d260d382f7256f4adc03d534786922ad29a2d0592687016c03d87a1102620d499f9341a67a419299fc3ed0c7214bc213533d8e56419a99dc3c1267316f40cb426d9102196a130c26d04c20e0a99bd211105d4cd643387daa66715d4252532f8c06196a7a4c63d088a0fb47a481990b7a4cba998c06b204a01b482c863d1d2211141f680651e92056402983c1265f01ec3d08813106a109c25f852f20c24194996c6470e4617d435d532ba53621ea994c18f07054c9e1f586110a97142c20445498a9215cc2a55325809a0582917c06f245d4c8e2798546a643143420451b587e646d298fc057027a001403c531386024c4a98ec03500623c6a986c3ed084e04ec9868830a6374be402d9319910201e4193c8670f3d0c961928377064d4a460d29290a627069c9895317834e)) (q (ReplayFast.packedGroup 6 0x471a433c3f31ed92196221905c904b0be4412480580b220122eec05f0bb9218e031936a90c30694554485d8b3a479a0bdc16d02f5216e2d091dc837f06940df41c5834a07120dec1a50379070e0d281c282fb05b40be417f82da05fa0bcc16d02f1100e1f58402880b0fac202440b87d6102a410c32d237d07be0d381ee884f0fb421341eb834e07aa0f4c1a703d11eee22787ba81db208407647c390421f0a404c86f10111eb643787ac908b21bc436483b90de2112409c86f10751e8640987a089e3219c278478590ce1e1242bc86710ad20ce43388329073223441c47df911a1f7a3c0c8a70f011fe645387f88feb22c43fa47af91621eba405c8bd10151fee45e87fa909322144504241913e09023e4c89f0f911e9645587a4854f22a415345e190f21782407c8770bc115a64328568901b21842b4480b90b615a2404c8630ad11fd642e856889e32124278436d901e0db23f0c80b06d91ec6406836c8f5f20241b642a78fea0a9a120c7e1048103b63d880ec8f5b1ebc07647818f5a03b2007c781001d1e163c2800ea42f018c9a5520f888a4d5a177c3f505dd47f60d792e8a3f706b497941c18c1e07028ddc3f724f5419e1079290a0cb0fcc93e50638e8a49fa830c3f324f1417e035926ca0b3191493b46e18e8e1b82124c1b104911d9e3a287668ed71d143b5476d8e8a1db20fbc1af03ed11ee1fb847a83b306b40ec41d7835a075a0e9c1ad03a507560d681d483eb06bc0fa441b87e6106a210c3f3084119de3a4867688670fd421942b183660ac227ec3f909f907460d681d0a0ab0e648dd441d87e6107220cc3f3083104ee035813a8a73193429c422180d60882822c06724d140d63a29288a04b01bc90b4fa987e6491a7b6c49f08393d261be8379064107e601685f103f13a460a0802c9b6305d454d426f81de09ba29fc5bf0ef10a06227853e84df033401641ed8c66069c13781ec84f709ec1b98280914b4c9c8ff855c910715a41b6888310c510be1fa852b085d1eee02087ba90ab192491a47b78c621edc42a92f88e171884385488390de203a42fc64b0d6120b615981308fbb204c3ee47d584124cf23dbc1a707da1f5441681ed084e0bc4295815c8f3f0c2c1c1469982ea040a29fc041251e47ec3dd453b8b5648ea188c209258209be957865a827706bc18e922c810f021c748813b03fe084c822826f00b6217c82c426f810e3a4409d820b204a06bc0ff826f00de19440fc426f810e3a4409d820b204a06bc109904503fe0c440438e9120b2111c31883ed1f5214c4213882d11521e5c986800500e907f62d0869882773a44043845b1d2222948128059010e229481286331e920fd44418e9120ca3db409d8fa90a7614fc6d892e3010d04ee74881fd114a40940438633206a4b8c82a813b0cb64cbc302905f20c609bc98e906100f104ee74888830a5621ec44088a910ce1edc3cf8079000a04ea832ce91110607f429593810f42204c42c937520cd41863cf88670fb64c4c3949064914b3d240fe88830a5640d4748821d241d1eee1f58607264107f64418e911e921eec029805900ae40947d481af0ca2056c0fe47bb9e920fd47488087110622943dd853b0a8214fc832862f25c636c682a931f009a021c6d8865b265e1804302905f20c6147421091fd26b11eee8228f49010e220c74886551f521eec8329061085601bc812823124ea1c745e150619106021c8228f491d223ea43dd90652432193492d92d70c5a18cc830902503fa1c8435b525ba63e3a4290cd045010e19540d79025046249d438e8962914b41147a48e91010e220c2958f6d27021e843cf881310ce1f6c90c854100da419496088a5204a0bc490b5219910614ac7488f6d27021e5c45487b71f52039409d4f499d22021c441852b0caa416423683ed0c62016c21392e3106620b482a8867115222043cb865b265e01e4300905f0e164c72441d0351d22021c90c93471e924194317933102be03bc933806d26fa495c81282f1034e01640f687dd1026220c92d53319e9241949a39219206a3a447b6933120b24df481280591d223d248328f6d010e18bc90c93810f42204c9c2537d843a4df2998c05b267e4ab49c04f49a68e4864748831526fe3db492b805300da01ac032933120b23d24812537fa4324d1c81a8e91010e4dfc82c864d00da1ca49369063204a1814319843180b2196c2189380a6ff00cc043931b0c0a4dfa9a3cfa91d2248649a39025271201ea9c5d1d307914e2604386330f421e7c409886711061f6c32d93130c0a41949bfc72920c54d1e90c9035010e195410e934720b211b42988bdea6a30fb49bf52199d22021c8229219204a18cc9a8938920c94d46748805926a24b029c4d2d7263f220497bc8670f3e01ea971c03726324a3a137c26f25c51eee29987baa433499c0379218a5e303cc2bf451b8a364bc296bc08725ee196a933ce91010e195482c846d00b64c7c7d4926720ca499481292d700f5499e02d80870c624cfc2978833105a292443388a911021e5c428865b251e01e42ac860120aa00bc933531fa0b214c498f47bb85f61eec452c62f11494e1e288840987d610229c1c1a703d94cf60d3863326794c7e043863107da3a4402d8427105a22a43cb8079000a4c32188c31100d607d296bc1a7010e18c43d0879f1026219c44187db03d6) (q (ReplayFast.packedGroup 6 0x4fd4837860927ee45cc31682711dfa4ff603c826d864e09b29fad173271e45bc9fa8f5301a64e129fad0f31dfa01549fb827100ee3bf402a8047271e45bc8b98797064e1ae444093f5216e4fee1449320a7ef45cc9c7916f27ee454477e8037227600d48378629270a4fe622e8866a7ef45cc25f84b51ea6034c8b153f5a2e64e3c8b7862d04e209a410b81d50c02196a9c7d38f21e54fce30d846310cd4fc602691b490cf012443353efa49244ea9f6c4571df94fae8f3913aa7d3086c9a953bf8c364efa9f3cefd005e00d4019906f1f2e4f76113861d27b30b640eb53cd80de49229e1c2c127b14e66398917aa71f09c48b98efd27ba4e3c79e80312732087c85b863727864f347a9828903d61f6c1938072a7c701b491e53cd9dfa4f148a893b108ae458a9e1d399043e42dc77e938f1e7a00c49ee93c2a797185494e53c3a2e618dc1388efd00ee1e5c35c93e6a763190c9e144bb8c6e00c425d539984e24e3c9e6916327324ec430d9173096a4f2a9ecc61303854ec68b18f3d1dfa44ec254844d27614f3677e93d9279a44ec30d93e927c14f3677e938f1e7a00c49ee8271083e4e6477e938f1e7a00c499391770c324fa43335399a73241bc9f193cd22c54f8e21b8efd271e3cf401893dd04e245cc03b87992422479c9f1913aa3cf18548f353cd886e4faa9ccd3cd27324fa632193e8a7331874333939922c64f349f5c46127d345448b986351dfa4e3c79e803127ba09c403b8797097e1ae47a99045216e4f9e35381eaa7334e6489d93cd1dfa4e3c79e803127ba09c424180770f32484494e861127cb45ec3989176a73318748b9939927c2458c33393e388be12d48a853e188c6199a9ccd1730c864e629e6c61d279919de23b8676a7bf0aa41915259a4b20cd29eecefd00b2015485b90451ea54f6e39a8524a7b34f3422893d0a71f035c9c753d78c6e07aa9abcefd26ae10f4024913aa71f458c8b980d1271d4f5617b8bc2a7a70f748bd53cf8c264f3a9e8c61b22754f1e0688f52a77318dc02c84bb851201dc95a81ea84e345cc13893b922de4f1c87993b922de00bc0088efd097642dc101820720de445c027913b097642dc77e805900ea1e649089327279f1cd48bb53c388c20bba25dd0451ea612fc25d9150a773004487993b92733454425a84bf22c603547a95387a70e45da138d1731dfa09c479e9399278e45bc1058213088e42dc88b90f3278645429e3d3c720de18740ff93cd886e3bf422293cba2a24f263218666a78f3bf421b8211040645bc85b93c522a201bc91e53c5888a3bf29ddc06b26a54e869e088a10bc6075c0ea82cf04be0e0c18781f4a7333bf4018939922a24eec7a9805500ea1e643d293a122de082c10990b7222e43cc9e1c06f0ca222829e0c26705ae07429d0cefd01024f048378203216e01bc25dc4bb27414f063218efd006207fc30e81d50496027423e93bf2276120c8b184610ccd4efe22f841ca7773bf49dd916f21e6411485b8207222e4ef639b917aa77701a49dcc1ff1dfa082c85b86510a954e6625a9163097e4e647a953b783ae075416b93b584be0e0a9ccc0d521e54d5e77e8437088210f49cc42719dfa09c48378203216e43cc108916f22e641149348f5300de4d5a138c1ff1dfa4edc88b8271216e082c9da53b783fe3bf410993b5a1e645bc13493a884e307fc71e827121e54ece8a884bf1ea509c6138826903aa4c1c2f185e5059e228400d81f704920c3c1c1427185ae09c29d8c48317b54ebe02f82f727054e9e021843b274e070a9d6c56b0a8d4eae05c84a8a75318740ea53a7a48621f497c53a58b86403a9d1c0430c2a4e7c15f882b0f12070a9d0d23f22c54e7e2868408a73b1bdc292539ba3c61d7a138c27103a14e668b1913b0c36219a9cbc531087e109a9cac62903ad4e4e1ce83df06f209f29c8d2cd0eb54e3e25d8f52a71b18a40ea53898b8615729c2c6c122c54dfe13481d4a6eb4c6c29887838f0620c29b5d35122a14d66125826920de08144304899a0ce182444c40e585ee03929abc4bf22a14d4625b9162a69712dc8a85347877a0e0a9a0c119074616840c4533da0de182432d533181a243ca416c0430812070c27f882ca64318cc10581ea895f01641059380895312a42b784ae880b0104202531d8c9648aa09cc3bd064503960728138a63701849a853178a3a1082986c5ed0d1d4bce1dc83e4a5d31bdc28f52d78c7e4ac2202c50d08094ade1df8382a55f4cfc2978fc0a5270dcc0c5430d861a05723eac05f0fa91eee95b87baa523192490e5289878249fe2de8198a4fb181c32d51ff85e207b2201d1ff080549ee30381eca4f3484443e928ea4ef181432d51c7807a471a93ac611081149b61cf81889f8320c491c855a9f433e847e05267855603e2458c8b12065496e2d08186a48f14842bc84a6a47715d42e64fa18a623e828dac51d236948c62de819aa45b11e404752199b5e15fa8f3c4832539477630b86669e373c6c90b51c789064a4a36ac7430daa1d028dfc0a3005946be26b80869edb1ddc1f34aa98ee2174a45ec2f10e4522c681b8209203922ae325854a91531cc41f344338ca210ca453c64308650fa62c483e8914308742a5489f80c24c32446c059262d2216223931a862318cc188476380b21d8a43cc063268121de26c91ae90df06bc918486d872e) (ReplayFast.packedGroup 6 0x22042f7916f0c66116c151938321e6506423f91168bdf1e7491c82871e7a05dc0268f5304e218fc30d93f322c64fb425b915108be4d9427f924126210a8e1938881066e42dc77e863308b6196a143c177009a0cdc85b8f531dfa0a1c8b7820b0c660a8c8da91770c0a116c9d942a3866e42dc77e828722de18cc7a9820b086e4e143cb86b900aa4e0c193888108fe0a8c88b45db8bde4dba23fc337216e18cc77e820b02ee013417b8fb50cb603bc30086090c0a41bc8bb82e30a3a0764a03918b02650a8e19b90b71dfa3d4c143916f0c66082c9c290f3064e2204a0d42879ea64dac0bb8efd08fe45442228337216e18f41f6861b04e218fc7a980810062013407d81a700aa38ec20e847d0cce07fc9c287990f2e1e943be86b92536027404d81eb242e4c6c213839505060a1c151852d0f021f8223fc61b02ee09c431f804d08be4d9428b847f0aea48f4988806d0a8d11fe0bb861b009a117c9b282710c7e38f428d93110b721ada0bbc337216e3bf47a980551f2e00cc8bd9117040e01cc3cc80e524223ed40bb85d70c7a18cc8a8916f00da4fbc1e3c03308a24e7a0bbcf531dfa015419b90b71f2e00cc8bd9117040e01cc3cb86b90f321ecc90881eb270643cc141828705e60f1c8b7847f22760fac2ed9163089a4e8c9cf840520de1804241822502ee3cf402381d48bb73bf401980d7201e3cf40ba93e50a220b0c084447f866e42dc77e917b222e081c7cb80331ea6015403987970d7243cc1e3916f27061e64921847f269641ba23fc61b04e218fc112847f0cce25748b143c7866e42dc8bd91171dfa3d4c02a8f970066081c03987970d724e0c17981eb050e0a0c879832711021e7440187992486419c83788112276013c314847f22c611641e383390cb60acc2ed817703b10f1e77e8f531f2e45ec88b8337216e081c02a803300e61e5c35c938321e61e64921906720de204489d847f22c6116417981eb050e0a0c19388811c76196c302900f078e121609e88ad0e9d11fe314804f1dfa00cc02a80730f3a200c3cc87b30f4a035c8078f3d02ea020404c809b049611f423f8421065a1212408c337216e3bf48bd9117040e3e5c0198f5300aa01cc1938881097103963cb934301c912e6229927c88ff013c23f91fa890b13fc084447f85660ce20bbcefd1f2e00cc19b90b722f6445c1038f5300aa01cc3cc87a5034e38ec12582691e7a020404e80990efa11fc242817701ce204425c8568a67b0afc0de517ba1e645ec1ee93d3066e42dc77e8f97277a45bc319820b08b612bc19388810f32490c879803301b64d6499e53d39dfa3e5c01993bd22de43cc19b90b708b612bc3cc8f530c66082c19388810f4a403c9e980d71e7a02040ba809904964cf614e822326794f4e9e990f2a837196ca0cc6010c1218148379177009e500aa00c62928010cde19b90f2a82f1f2c0e1541580964f72416c6151059504e2dd8198a6a345449a88fb4a6d7117c231936aa82300440eb540f87061b6636c82b0a81b1e64921934ba7864f924aec45f269503fe9088efd00624e1c3d281d303ae092c027809922760fac3038409020203fc4ae877ca70f18043148627270e44eaa05c04b0c4e0b8c0eb54098092106aa03c629009e10829fbc08923754f4640b83cc885f09241c14337885e0cda9dbc675049110be138864b26be09c432581ff0a9600440fb8efd1c7a10bc8b782130422445c837830f06164eda217c1ff1dfa09c471e93bd222e083483781d503ae099c12f82a907060efc35b433784e2192c7a9842f22de49a410f801100de01ac0fb91511f6a4ddc9fb879d10064f4435a86b70cea0efc19b911706924d462a4853115690cde178832b06460cdc1b882a90786075c14e827f01ae4d429e8d35f04e14dde77e8437087a4f44333442f84e2192c7a98efd085e4fdc21b844726ee45429fbcefd00aa4e1479e93f720de501601a8076a7ef3bf410b8269008e0754314913b257700dc03c442f84e2192c71e842f20de085c2a581f700221adc35a83bf0bca19d40ea81d704ce4aea217c2710c9618248b9915100de4c3c1388efd0c96182401a87992486070c159842f222e4f0c8bb917322a201bc3ce938fa47217d6138921d0d6a14ac2fa85e50ab213fc37c5173864e220477e844725f110be3cc92431dfa00d4430824b04e2192c71e821d03ee0c3c18586b5053a19d41eb838284e310bc9fb8271263e3bf2217d17304e24fdc9c7916f085e41bc30493fb8c5a196a9fac03100ed4ece13693858062015403b476f81de0b64098442f9dfa45cc21790b700b24fd43cb86b9271e45bc3539320885f4fd49c28fb5271e45bc8b9806b0d82458c3b7842f27651dbe9c28fb500d609c48b98e3d21e6085c3b781f4a7eb4fdc13893c780f63bf29c2d3f71dfa4f1c79e803104e2015c03c9173271e45bc9c2879725361ae49fd906f1dfa015c9fb9173271e45bc316931b22a24fd4217d405227611742175405864e22048b9938f22de18b4138928e885f1e7491c8629009e10bc9b2540384460b6c0eb442f89fe4fdc2178558a803013c9b253ff8f2e4a6c98d53fba71e45bc3048efd00ae4fdc9e38f3d006245cc316827127f94fde77e938f08b645ba9fad38f22de45cc77e806f00d242dc9fd8f52a78f4e3c8b78efd08b643cc77e93f500aa4f1a9fad38f22de)))) (q (q (ReplayFast.packedGroup 6 0x41bc17182710c9205dc034930f0be903fe77e828704e205dc0348649261e01ec3ce923905a611748b1921d0a5603fa04cc1771dfa026401893311e79038e033931c8133094483780f7013246d485b4099a2de3bf4223825120de3d4c3cb80990d7203dc143886301c6445a04cd16f1dfa111c128906f1ea61e5c7da86b9248242dc99087990f4a1ecc3cd87c9064e220404c911701ee038e11190f281330a1c35c90b7242e0bc40bb8efd22de111c318825120de03dc0628e3d065649dc119917701a2189c79e80e3031e403c04c8f9700960b8c0ec825f04ce503a04cc3b102ea067c0d0832d0206002c26c91a90131038e07b801501c603bc7cb829703b2403c1598698a483094483780f7236b085c87951738c1200d43cc879724861ae443081c326420e3c11c826284a345bc12891511dfa0a1c223807b0c120a1c8b94251836a03dc0bb82710c9201a490e82511e7a034411a822f263a46d418791c78b76065a4aec17700d209c4324921d1dfa25747da8f5300b242dc8dac15b26393d4e14380791df925761438efd00ae01e2128c2710c9205dc034930f1dfa0a1c1288811a5ee1f4219bc05900ed0946138817721e645bc3248069261e182477e803501ee0a1c0e182b304a242dc10e9117278645dc19b879d00f50cde0bb827100d21924987938e84a345bc77e8035050e218412682510c12070c1388177018a1a6c71d8059262a098e3198059264220449c140f7850e05dc06282710d363bf471d82a3216e016407b906f006a098c03b87990f2e490c35c90f301a23cf419b916f0c66182443093212706070c128824d10230a841d88474866f09c40bb833721e6034479e82631dfa0a8c85b8059050e03dc837803500ee1e6490882d308c2117c9f591628fc308e423ac7af0fda0a4219bd151066e09c40bb82a3216e18f41318efd01ee41bc01a8059050e38ec03b87990f2e0c9c92186b92536220494b81c3242e07ac98d838f05420ec411c87e10ffa0c1c9e1865b22ee4e648b7433781ee41bc304916f0c264f92131c17704e23bf421b82d322a2111c131916e85a701a442a426384e218fc9bb40f784e23bf419b80f7086e21548a8844722de18fc30e866681ef098c7cb940b22ee3bf41388177054642dc02c80f722a20cdc42a82d322de1814319804b050e196c43e9211269a44ec31481d705b21cfa169c2871dfa117c89d82cf806e107c9934263866e03dc8a882710c9205dc90e852b1dfa0a8c85b8059050e00cc131913b00f214349394263866e03dc8a882710c9205dc90e852b10aa3bf415190b700b20a1c22e916327021e7491c80ffa74a156a07bc33704e205dc15190b71dfa38f407f916f0c3a0b4c7cb803304c603dc23a8fb512ba0b3c16d82d722ee20440ea8f5305c244ec1f992c326513d4e77e803300b20a1c20f48119dfa00cc02c8287009e204489d495d84c63bf41698f97006603fc8b7861d04e205dc15190b700b20a1c0eb804f22761cd48bb8811883e0b8223acefd05a63e5c019827102ee0a8c7a990b681ef098c77e82d31f2e00cc07f916f0c3a09c431f8177054642dc31e81ad00b20a1c71e801503ae0b3c16d82d701ee25747da40f7805603dc37085ff0cea4ca2131cefd05a63e5c01980ff22de18741388177054642dc02c82871c7a204403c87990f6611d400a80e301ea075c0ea818f05660e84131447584e205dc15190b70c7a3bf402c82d31f2e00cc14380790f2e4a6c213852b0d72485c1788811066e05ac0ae42e18a2249d2169c0ff22de1874138863f00964f740eb881105a20b7c13881771c7a063c9b1838281ff3bf414382d301fe3e5c025940b05b245dc0eb8605236903fe169827102ee0a8c85b863d07da3bf402c8287006601e43cc87972536109c07f82db22ee181444240ff8b5a3bf40199211270e09c40bb82a3216e016414380c50d3638ec0eb804f008e44ec79e86070812471c07f84ed001611d2169c27102ee0a8c85b863d066e3bf402c82871c7a20449208f97006601e43cc832724221ecc440938724ee45dc93e86072276013c0eb81d505660b4c1709343031e492a9a1cefd006605dc71e924f031e038c131d00f0706040c13181751e7949f61438efd102249047cb80331109492e009808b2496075a920c337050e05dc77e940b01de45dc3028885006e00c489d8f3d010a493a8dac629227645ee01b888488eb484402c81a7006e181c3be8409253a11d42c584c7113f1e3c406433784e205dc15190b700d2454431e8efd00ca3ed419b916f088e45ec0028531113d45ee77e84471ea718f402c828712bb4ffc03c481184e205dc15190b71f6a3bf443c9116866f09c40bb82a3216e01a48a880651f6a0044143861d03ae0acc19b911710c60bdc9464337802218740eb817700ca01a4143835526a10a1e0bb827103fe0a8c14390b68547019c45542879dfa081c1059117277a45ba0bbcefd066e42dc0bb828704060a8c025906e8bdf18cc32d4287866e42dc143913b0bde3bf47a98055006e01dc19388810f0245bc3cc9211264e4f923c0c633251d17be77e828708a244ea143c177009a0a8c143447f827a1f8c12c42a382ee0cdc85b8efd0406081c105906f222e4f748b74287850e3cf423f916f27e6458c9f682a288ff3bf422d82a3a78e0cdc85b8efd1ea601543cb83270d72) (ReplayFast.packedGroup 6 0x541632486b4a9ff011ca7f5503809651aa3c3c04f28d51d963c38764aa03192c95854ff8c4609d40ea53c98c2e4f22a7ec6470d6951ae135946aa807189ca0154d78a3a535a081c643020553ee30e82250ccd53e63d3879aa5674acc94b54f7840601daa7ad40303ae0b6429154f3840a021aa78c59507321d4aa77c649256153b638a854290f3111443c54eb8a620942a74c5e90bee1a4a8eec64523b9539e0a894e58e3a0c8aa71c351045515862b09188a963012ca5854e18c7e1ac2a6fc79900e5536e31094daa9bb013498254db893a01f2a6cc05b084d535e1718132a9ab0fcc1fa846aa9a31884a6854d38c5e196aa68c49d0839533e02d820d00f153361038078a99717b434b54c985f22ecaa63c52f04a153163e58072902320440e052a3a5464a72a61c05700e553062978783267d52fe328806f0a9552f616d81d2a9770fe41fa8544a973188430f851ea96f16ec38e815b0a8d20661d58303079a1ff63fe8818a73b167c04680850afe0dd40c5412982524e72a5ac15502b200b2a59c5ab02da16243fa54b185c65272a57c585091d52b61de85bb02b6065aa55c5a70b56340aa54c46f08ce190c90e54a7877a05240c954a58b76052c0ca54a38b76052c0cb425d877a055c0c9425784ba0d8c12b54a1a2663bbc21e9144a93f046417551f587125112166d1f50599527631381d8a9371c542dc876aa933046c9b0546f874651baa4bc09101b55076a0e8752a92b046c290414f829e05a2a49c68728755246343948f89a650eaa46c59b2385522e3578290a91302dc0c3548787761dd4a3f54858c9e07daa41c35b0eee0f8aa25c35b289552062cd877528e951fe1cd834d07c551f603381f4a8f708e4343809704b151e611c947783ba0a32a3ac5b50b9d51ce15f906ca8e31a6c941519b8d46466aa37c119030951b634191f789ba47daa35c62303a951a62ca868528921d4aa33c291201e131aa21c395222e1bac3e188b9288551962c8875288ff08e423f5463812e123aa30c8c10ec1517e09e87e304a951761a783e2a8b701ac0fa506f86b241baa2cd03f21ea515e31181d2a8ab06dc11c92f6a8a71c5c3b542b9857205faa28c0fb0309513e456919f289b0ecc9b7544b873e0f8aa24c239115a22d43f587e711160a3412a82050d8d511e05b9206a88b08e412c42c9854206dc16454438d1616443aa54418d0a50eaa1fc5b50ee2173a942c5912509123e239848ea87b134c366543b875e1a8ca1cc5b123ed50d6a1a88aca86f0f2c40a9435a33e4dba3c2c785101d50ce3719054a8630ebc3ae536f8b624dba7b6c35b1ed950be1c986eb0ea150b627285990b99509e0589426a8570ccc1e5542985460c92a13c0a50059509614b81c70455508e15482e8a84315d4255541f8c424d92a0ec809116d506e8e88750a8330a849e3540f879650363ca8752a7ff1a8c8fb53ef8d061d3a9f6c68308e64fae3a993e79f6a122a9f2c30727bb23043ae53d3817203829e7c47309154f1e3759240a78b22ec36252278b36489a9dec6830915489e9138189008a02a4085802ca7670a84920c39324821d429d2c64b03ed4e6643a882ea6d70e949b5538f8b6a17329c3c4f701f14dde1019080a6df1a8c3af536b8b363d4a9b1c35b07bd4d660e382e6a6af13cc2a2535583ba0c129a8c0b503094d2e23984c6a68748ec255533182420ba2994c6a523ed4c761ad83e6a337466c3af51f7a3ee1d7a1dbc3b706860f7a987c5b7236d4bde34291c524fb4bfc12a47b1854207743d887ef051945be38082a122dd49d63269310a4e7210c26052718b6249be2399200a4971abc3af5241a3ea0b2a900c75f1086131a8dac37d04f146a6279851ea34f0de413c5195824e06228bbc809118945be9668760a2c71c043ae51518eee42da89dc2a10279445e1c7858b012e43ce080817ea16f165c2e7506f85360f9a807c7f3108d3ed640988b69f2f0fec2454f53816a062a79ec277048a1a3a19dc3b70676465277ec04b03a138f630e81d29c77074c0e885e30022152a3d9c59b03150a1e036923684e30edc1a083e284a30164222863d00f24ab421341778a1a010490084088207186c9aa40ffa7860b0492c40f780864f0c9019326813309c40bb80f701320944169915101fe18f485b821f21e503fe77e8e3d0f6609c40bb825105a6454407f809901ee0a1c062869b1c76040c3cc879724861ae494b81c3071e43cc822822901a242dc88b8f3d242e07ac15a824d05ea11d2081cf530f66040a77ecefd222e38f49e780989dfb3d4c71e87b301fe02641438efd281a01e27a9c27102ee094416993c522a138f604c80f720de0894879495d8322146a3d9c27102ee09441699151013203dc77e802f006a00dc019803127ce41bc89d8f971e7a445c0d6821b07e602149ab90b710f23ed434cc065234d03ce079802c8beb18f40f542518132199407b41039ea603fe13880990c7e3bf4029805700b2016c7da90b701fe454204ccefd0132014c02b805900b63ed485b927122a103fe9379024813343cc128906f013245448b782710c9205dc034930f1dfa03fc7cb803312ba0c9c440879d2472487429582d301ee0a1c10b90b70c66196c303913b08ba156c9d2916281ff02648a882710c9205dc034930f050e3bf407f913b006e01e43cc879d242248e4993917704a2)) (q (ReplayFast.packedGroup 6 0x59062d784cd2a9d58aeb1587528acf0ed43f58566ac7f0ebc1e741e583ce07943c2563d8ee6558ab1dc645245558e61dd877328fd58de3ca83ceac6b1e5482a563389024f2aa45c3b5291558c6353878aac5f0ee40cc562d8b3a1292b15c55f0ebd58a62dd815b0335589e1d883b519cd5896179813c8eff1dfc03c5621841e4202b09c7c32c25580eb0083229d473a74743820f1d4557ee2bd85710a413fb6afd8e751f9a082c7f654398d4a50e2ae6c5bd23994dde31f9602a6b30d4c9ac5201ab9a2fba81bd201206e4ddc75a5201ac42082c108901ca34f16c490043e1a34e0f82b11cebf2116080c81f56219d12081474d561f8be217dc358561d87720f8ab0dc01b03e91b861cc9198835313e438786f10dc1003e0d4800eac3340d43969572ac2f1a8c80a561588763b82afbc0912bed584e45c8754ac23065c0328198ac1f0e8409180bb03095836456960ba33e458ab04c0f90ae6065ab03cd391bae084c6ef56059bae37041038d38ac071904929539185e64e4277bcef71d59580632780670a9557fe27e857eabfb57f410682071f7157f673882011cdd57eeafd8209040e39f2afdcfd3042639c2168c2d107054e461d882f905064e42afcd0991d5a083481855f78f2254aaafac2a92be71c5c19055f18cca08c2af7c731046157b603588aa839b07348da4295852a465aaf5c50b220557a638e815b0645049e2cf8126abcf0f3c40a919f021157962c884870ea5578e00881f4abc3521481281f500d6152277bce99040a3bdaaefd4ad16395776145836b0605576e57b8331156d576644b86ecab3f16f41e0959eabaf205c92e55d5871a1d42ae9c38b07122d12ae8c5af2a6d05960a58164ab9f1bdc09082eaab9b322c0ee8ce2a497031414541098b62492a082c06502c5001608480050209572e2b68579095957260d9958aab8f0cc450555c5a3de54aaa10c56b2841570e1c69190ab331d24acc55c18742073437a82e68acf159c1464e91828e3a42adfc68504720952ab2c3c12ac956f60a09386ab7716543a955b58b2a0e64ada817aab73072c08e82eaab6f07748424f4b9e9651f483d55b5a3de4152ad9c0c5246156c641d881cab5f01ac2a555ad8b7a46daad5c5a30afd56a63c9925cab4f0444091802cab4b474c1e7557d8b3a55f296ec3a325b9568e0ae8196ab4349940b4559f90de019c93f559d8cca4ea29afc5e326bd566e035819aab3309141c1559786fa0dcc1735595832e473c0ae46e1855a1b823b2c76505c1564e17382e92b23012c0ea558f87560f3aac6c6851879562e155802cab13283c1988982aabf1674206955f0a3d561e088802cab0b01242374047808e4ea2aaac3ad2aa9560e03381faaaab0eac63342edaaaa0bb2a79c38323b609142ff50a9a9e642a2ac0c02302b955fe3419010aafb1034252557baa6655e6a7e9034aaef072c13d55758d3655ce2de83c124a5049e093818caae30b6413d556fa34255b61c69464aa87167caa14677848a19daab5c3ab23a955a63c983ccaacf415407d86e30a495596062927eaac71c5ca9955618fce47d29bfc04726fd46561d19194aabf15e425254658d065192aaec1210a49556e2068524aab319943a155578d0a4042aaac37d04fd1b963728874aaa71a1487a47118e221c6c2ff4139855204e2aa8c3a3031103960e3823480bf017c072554f876a4ca297bc39925ed4e8610c93a0820f00fc08347d388a21f4aa66c0592999533e22294cea74f18549d353bb84364eea25dc05d09751eee22787baa4f7113c93d41fd802607f2a9bc3b5249554761dc9536a9871814a6954af8c2654729f0c4d1295d4e7e01994c28f0308243c0535987424d62257c45b095d4cf601f933ca72f186c9f051e780c24e5a3d6c03b23cd13c6020939e861b03d418640ed82de03b2153c16f0f5909061f884f0835706ac15341a9835209028b1c3b322c554ae1cc952aa797010c9e551dd843e47722fac0630be952f631394bca85f1634a17534d88a24d32170c04105c13d4e1d28f52a32b167c8ca53c184464f02aa6c3b925d54a568e892948db30e7c1e942758c4609d216ac2d50db14c5e3129316a71b013c9c6443380de10ca8fdc04f23f5552e1dc94a2aa931614aa3c4dd0b8955162db85cea7ff16ac26c93feaa8706240c580852445458e2d7916282f3129425485790122149c07d8178aa8316d41df876aaa7f1bdc2915227874a489aa9ec0b528dd54ee05b94988acf467c3af875b0ace0bf409e553987820662a14c5bd0782494c1a48149285248c2a9bc29907c954d61d79328aa6716f41e0876aaa6311cc2c58568aa5f05241de831ea36b0e848da82e6aa5b0e841a981c7236a4d62a95c59502f9507e026851b283d54a62d0818aa4630f0491844a18d5e31ea13ac04704ea076224bc497094215faa93c0372a4b181c44251fda3fa065a1b2c3651019548e01a86091109041e28782c7020d1b6607886d8a6430164990482da422490c4165317809a4c5aa90c0430c2a102293dc20924f5547e32486b0aa3b0b1c0e1551b802248d234ec69d0e055466358871524e9545e17b81ecaa2b1274347550f8c2a543aa89c0b90d1d543e021950eaa23010c30a9296a57f008495f550fa53a480c94b54d188c65342a86c6072539542e22e94d0aa131174a83521ba4361d4aa83c49d1f51) (q (ReplayFast.packedGroup 6 0x5252a91c2112a45533e01a94ceab7b043cade4109876a0422aa2c5972a8952be01f94aeaa3b0e74a8e42638416098a8b9c20b22e51ede03187b68f630ec43d8541d871a5072137c06504dd486e2c3921aae772bec2aa8afea7170ecc62e52e987164e2a0e6c619039904a638e854281e71bdcb34812925d203cc2925739979e154c5ea5737875e0eb41d58c68a6cf0e5c3a8417d872a05f20a8c15126cd5cd667885531a055cceb988a490a9e290aae7c3552b9d5cc62a9855514dd07e60d781f8a7174e2c0be507d9d6241f410390c2ae5f1894210572d90d61712b95c54f19d95ca632885feae4f153c6385725a1ae10f486e4bed97da2f742a78bde97db15542a98becae47205c1e5572187164a02b8fceb51d6210ec759571d8af215bc291571bae022312b25c37706de0b9a7eec11902d53c4e2448f1284f306b413c4fcb875e14ea155c01505560454b2541278746049a739ce731fba082c7e54049817e01242544279836209e2b1fc38d2c7d41967d4841920ca189417557198c32187417353dd8c364d92184c3b327ba0c22b8bcaff0a9e2c02b8ac5890b0a160c5c54049809e0122b89c35502d55c461d195c905d20b9c0d695a6ae1f06b40d78230a3fb193c93291fca11f06b4847570d883a005c2ff40b3816600b2b85c5eb0bf21a5aa65c5e329955c26ab983c129e714e40cb52b7874253ca847c1af0455411e31084189d8b04740284ea3891230ba749c74505524ada176c2ed1d8a3a4c10282111d453b16176821304123a8a749ce8b0416407a176c2ed1d2608041068ea29d27423c1018ec485db411c81382071d2501261d08049009a0bb2840d70920f642041098e9aae135c2475a82091d5d5c261058207218d5c1e1958168ae0b052c2a257038746562e8ed958b07055c0642285c4adff1e541e85637871a58dcaea54e3838e538aa94c0b72a5103e62b680f8ab03006cac056fd8b3e3d4ab7dc01d002204cab35c6ef2cd55be6a2287e52a6d51e63529478adef08e414654698d4a0e54a3456f5a71a515cb79d30709515a8e910816a84af1a1c04b8256ab770e643df91a12a5656ec04896a284c3098497956f1aa6e5bbe8f19464addb0a84b5d56eba60e3bf40c256e98c2e47e2b73c59f03150c6618c8382acdb59b45e58bbf065a2f5ab72c59f0a41587605d9355822e061292bc3c12ac6526c0ae431986324d52130d533073e58741e085bd032e0c54b089289206a1d149aa8383011609840c2949b24ad5b8e37581011ccd560e0ec804b02d549fe1e0958324fd4d5607a86dd8dba0ac2460c6a721f51d861d987010ec223049aa50f3872243cab70c35d02d143ce2c790f2adbf0ebc1c69436adbb187c37c56c98b42045cb645459836e5162b6dc87322c549be1d985b10d4649bab6cc38d065a50bcb6bc795254146ae8d5828eadab1bdc9984293865e077414993a521315b4e11c916eada30ecc3b04485871e093416082b509095b3e1c382caad9b18cc31b86c6ad97012c13b56c9817a061a0f4c1a726f207a2b63cc59065a319ab62c8152d87467cb3356c1871a1d4ab5fc70f09f2150ab5eceb508863aca36dc64d0db55aee11c838f0f5d4bce1cf92f28eab0e4c3aa56b98d6e194ab5bd1a128c95ad68d096b38e9e5ac690687af05760952ac6c685072e4684ac696af8ac61d4aac6c239072e48343d782b52b7d1ff6341958c860b0a841d596570ffa0c12b3acfbd233359d48cc56ad82be065ab55c6230d1d5aa620b8050ad4f1c5499156a58e2e494ab51c67904f544ee1d8913a8dbf1b7c27d82b0a3af0ebc8eb546187665184184481985420cb440c56a18be617e435847618b5e1d82b3fd19920aa03ecb3f569f872651928f7d67323de50bab4ec5bb26455a6e3719558ad33072411a5569acee55a2116c1ad035e08b2b4bc6a52d2b1adc87d55d7acee575a9b1c3b926c55a4e35186a719255a460e480bf04f55a3e2f186b2ad1b0d1c190568b849e04f2b44c4450c7a2232b43c6430bfd58a61de9628ad0b46446495683877e1c5cb40c7730ed559fe37191a4851708e41d6828b0f5e076c14f952eacef0e64b3b44f589ee13d4158567d81160e0a8b7c3b10d4a16bc8b752cb87661c049659162a8531c5ca145603a94e0524b01952eacf718740eb42938d4a447a147c29306ce0a3a294c71d02a214a4a5f8548acf319e413e82370f5d594eb298579250d59de3df91a123320b0c82a5675858e4152b39c3910b1e04040bd53c78b2a04049e356718f7e205cb2b566f8c821c8a9cac04f272959b6b368c9b0666332ab36c32f06623292b35c6f30bfd584e2ca83992c2654aab34c3f907e6147ab33c3af26dd59960ab923084b30e2412c566385d2012c17356618b3a12b42bc8526acbf1a8c546565d8d464032aedd5db1605596e34a9010acb312dc7a7565787560f22b2ac4f32ca7103490f56518c3e1a42b27d2ff0e9d592e172964b03a9096e97f825aac9b188c34847618e021d82ac3c4f30b3a103428f53b78bda1a42926c15702a600b273ec59d234939c62ce924c9cdf39f473882051cdd022e04593b6aaa307747b9485b87120f3a0fed195074616849a0885b03fa561caa855e9877a57a2530ca6114ca00b2a29c3bf28a5592e172862705d159261de8320ac8f01b40ae534785524d1ab22d38d0959590e17386232b25) (ReplayFast.packedGroup 6 0x3fca87ec2251a2141e601a94f6a08309a49c64fcd8aba170c88893f31e5e39d6018807488c31cbc395846121a12916298855888c31cac39791030e4e448c767934d10561e8401b8a4508c23ebc02b80749a2309a402344618e561cbc23091030e4e448c767934d10561e8452283e11a2210d4233484f909e14da688c6410a724434333805b006e07fc03b44618e561cbc881872722463b3c9a6882b0f4200dc52283e10c82118433381ff043e0cdc84c44618e561cbc881872722462914230910d1d9e016c9a6882b0f423b3c01b8074912f18f495e45dfa26e10e48a5440b8dda177c9d743e187c2078c331861b0c2e187433086010e5e1c9c395840a8e3b225c0e1440b88163bfc228913c8817102c2228451220644c48a190570a7200d47d880ff05e20bdc9a2909e88171a143418e991e0e3b7c28595110086102a1f0c1e30cc6186c30e86610e5e19043958d1107c2114421c91791d321c7410095f91dda01bc0fd4d1183c6186c522c72f0e565d248814a159f7a3f341018e748bcf43f42288ec2838b010c0e245cba0ae142c83c4293a09a142c82041e38526198c30d86170c3a1984300872f0e4e190439586550b96078c2f38a15176e34441988c96942b179c39586410e4e1cbc330861d0c2e186c33182930caa172c0f18a1517860cb4881911920a21a0c342950e942b179c39586410e4e1cbc330861d0c2e186c33182930caa172c0f1833320a2521484c86a184063b3a2f3c72b0c821c9c39786610c3a185c30d8663052619542e581e30df61c5c2f386a117c60ccc86891192bd61a0c689974f1a191a8632a86fb0e561c9c39786010cc2187430b861b0cc6190414985cb03c61c7438b85e7071a0ebc50a8bdf148a291c199942b2206448c88c9051102a1b9c341867b233e4f2c3ad88230d421dea50ac72b0c821c9c39786610c3a185c30d8663052619542e581e3075e1bec38b85e7071a16bca1888bf118e46843c9942f28ca50ac5ee8bdb0b3a147c2b991b7155d179e6588ae5261e32bc26c91ec83c7179c3008c9d03c61c5c2f28601142a33c48f886a320ee0b048bf4a1599e2286450a91032246446482886e70d0619ec9e588230ef61a84358911e83c728645e78c9d142a330c19791032246446482895eb0dce1a0c33d8ceb19d24f2c2ce88230a3e1dec27981e30e4649fc84c45cb8b96565c57d95cf19d62acc341868519d2308c1d080b904fd172e15986010df6172c68892a315de1c7438b82a916122c34ae082e7075e16bc56183a30eba1a1454d949f917e4684a7852a386622aba688d10322324144341868500864a8a2e5c2eb01f6592c2f285e7293e573c2e582f1294655e43914cd1a30a0674ad245cb8b96334468886852eaa2cf45b482a92b815d562c39185033a5d363df886b231134462c3838d0ea62acc45b8b830f224612668ccd51a220aa455995c10d0a30d22e5c6fb2e9a1c7438a8cd119ae2acc3418ccf0b965d4e26691ecae9b1794ba685b529fa1db2ba6c5e72e995d462cc943eabd757ac891574988a23b3aba3c59d09595c6eb8d9430a667165c28f51a99d6210e47594edb9db60b047604e8d9d1a10e474743e187c23b7a8bcd1791d3208047675179abf23b7c21984391dd940a61cf96e6974715e42b7851e95672e8c8bc433986723a5476382011d490ce619c820d040e40a219cd04904064242149c72b0e5e187430b833915661cac39786610c821c9c30e86170c36198c19c82930bca5d1c34291a88807100c2ac51a9a40646a41f397492e9e4ccc6218c1118061bac35a86a722fd4cce999954b1862153c619574f8b3a147c2bc962d01ae12b2ba3c685240646a45618acb0aa615545649747158d52062ce851ea667520422883e1a0ae083488142938672198c30b861d0cc21cbc393872b26660a4c1f054819dbe3a64767843904023bb4a5f8eac87c31a143418ac505320f82149d48105255d2e043916b05824442149c6850d060f9cba482990ffa30bc6058bfd0aa630ec38e871518320a4c61f54819eda4b5406a954ca6671cac397861d0c2e0ce4559ceff20e2083488c48a58a16229219cc6630c36185c30e86610bca179c39787270c821cac5598339235313942e543e1873a0f8219cc72b0c821c9c39785e70bca198430e86170c36198c55983c306721a1499991a909fe1554557954b17d946a61e183390d0a4ccc9018ba1174a154c2ce91a9174d4cce5d4920381720a6413d440ba406102a559cab326661a0c1e18339a2f24464838913d0582010c9e187cf10060ce2999cbdb17d2154c558954b17cd2e8e285913c95672acc99994812e925d2c5dc8be50dd645e43428ba3073a520c5d683bb17d61acc352917eae974cccba4974b17761a0c88c9071058245e2a40cbdb17ba552ca40974da61e1c8aa40c3bb290e52041f18bb716560e74a218ba095672acc5ed8683227a446483880f722f12ace9998ab115665d2e1fe868322795d26b25947ea667165cba445cb8b324ccc2e557498a3e15cc2e757478b3a46a294ac3870d0a4a52a5cc01300225a8a3ecd4b90d1e1d243ec533185520cf49985745871a1a14a06885aa86f0ebca1b5743865a0f2aba0c65d08c94b3611c92cd2a6d5cfe0339352ae4b5c94229844721a550460fb81f50bc65042b9ec79307a157d619f95f4aab30d74aac54958b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x19246fb86bd1e4a37d225cc6070c7634ec1f581a703fe1d243a38745035a17fc31186271bea37e425c86cf10fa21d433586bb1bed3ec61fa81ff0e9215f43a385770ae21d1429c85410c9a1b6c21b87230c02198c17881ed1be53ebe35e8df69f27122494e4f8b9b9237146e395091b993d3e02c83109e4b1d247924f458e921d14a8f4f338e921af46a28f2584d6593278fc45325753c36707843d1a9d3c1e7838d3d088a3802783c43908a234fa776c7190a853b7e35d8e2e9d9f15dc1bd81969d7f19342a087229d5b37240318e109d3315dc1bd81989cdb37943608ddc9cd71d243a381ad07e618a42ff4e5b8c6218cc6e34e579c26381421e8d429c57181c3028e0a93171374341921a92bb181c21d92f89127142c30886ec8c7314bc31c870890b31874112826b03a51d96161876490a70f7414e48019cde08441058fb88fff1a9429d47cf872e1a1490d41e383c63b3a3e6c81707d31efc8d083e920a91b961dd96808bbb16dc1dc81968a7b00dc30684088a2f1564376889310a5041e1d095990d69002e395800b020e3d3c29e85dd043e114475645098a12145c77645dd9e9e1cac00581070a7a114475f453da13e087c86c41078e561c9c2308f4f001607fc21b8641020e450c86c94fb0a123b7c82b9131006a14e407f82f71f61041e395843708a210e408385391dd9041e3958f4f08a214f408382251d7d14f6395872708a23c1a083c72b08c23d3c285845103fe041c160840b1cd9041e3958e9880171cac00581070a7a37f422b93cd1d5914f685693cd1bf9041e005872b1bfa1cac393800b020e200437284370a721f3c7a781ff08c20f8432085dd08ae021c0d694011f5213fc20582c31f264c441f9853c8bbb041c39587270016200437284370a721f3c1f98f4f03fe11841f086411d3206b4a008fa909fe102c1618e6b262214f6387853d0f9a17fa205c2f7066a1ffc20586b90bb920068b584571e0d1b96230872b001610dc29c87cf05ee3d3c0ff83e10582184c372936509fe0cd4205c8010ffe224c35c840a8f9f3ecc22b8e6c8f9b11dc28d46e5805e03fa083c00b0e5638ac22b8d4e80170fcc21b83e10c821cac9f9800b27621b9408383750e8e0e043a48d6f2a3217fcb868e4b035a06bc24e827f1b7a375472082530512262a083c4370016041c00584370c82546a372c00b27e61cac37293cd1e491b969f9872b08c210dc00585391e1a1c9c7a28d651e9e07fc17b8107005e013c07f8f1e820f041c1f087270c824d9420e849b092a146c37241078a7a49d2005c00b0e564fcc3e68f4f1f9a041c39587271f163d3c2308059006207fc039803103fe1e6492193c310b208947d747cd888a3cca083c445214d002e39587271f160f842308f4f1f9a4fcc0ff84370c82395c7568eed1d7e53ec42c82c10c2600ec7f981c305ee1f343e78e6d0f4e1ed40059061083a13fc0268e6b000a05d4742400b807611f424e8eff04a6002c040809c8017127477f8253092a11f46a78e5b001639ac026895d26c9002e01d8107001602727f9d28d242d3f3610f8ebf1f5f11148714f8b9e0e11148ad4f4f886e3cbe1f08ecf8c82199a6fecdfd088a115c8a54dfd9de610fc77648599d32111482d4851abf2081c1008e988cd30afc1608f9e8a2f114489845098872111476f44b39302571c517449792c62594196895e88c30f843208497086e199c24b843708c21cbc393872b22460f840ff84b3009a013c7c590511d9e52bc22287d1221a0c9c29c939f1f5d12ce0ff84370c823b3c22b8445222244349fc950b27623cbc88c8f4f0062015403987992486070428b44978e5e1cac767872b0e5e12cc7d780570cd23cbc01880750e561cbc2598faf092e443429884610e4e448c1f087970f3a4a6c91c88972636156484c86350a12447c231866522220a8cb2c46698e561cbc24b910d08c24fcc88896590e561cbc23093f3222212cc7d78497221a14c4393912307c219a42848a4510a2216494d87a1112e479c03d90990c6a07fc151911e8cd31cac397846109663ebc24b910d0a62015c3328669213241148684669912e20d43d0907920a2410486844978e561cbc230872709663ebc22f8669277e11f402b83e10c82125c88893f92a164ec479791191e9e00c404080750f321e9404e82530a2f4144a7d90d0892f1cac32087270e5e0f8423084b308be19a49df84cd1bfa4d946ff849709323fcc28d449788c20f8422f872b0e4e1cbc259866926ca19049df8dfd0a2e16746ff8fcd092e3fce29e93109f9b0f8432084ab24ea48f423b870f257d37f633493650b3a1b968d293108cd3448c026804f05d6059c7c59051058e2b92284c4ff0a1e4d940268f8a89671184397872b0966443422f85388967118439787270e56448c1f086551fe642647e684ff0a1e3e2c026936508c6440c8888f2f0a12140c31e81a700b60fb46fe8e75096a1e6488f84b30962202c44386c70c1653f433486e49f9b1cac397805b08c23f3442c87a11cea3cbc9f99103a22212dc7a780d121a13fce397872b0276087c8684fcd88c21cbc3958fcd0f32490c8818f2f27e644449c48ff2a2071cbc39590d108c21cac3978641226e07fc9cb9111096e440c7a75137a2063d3c25b84bf2222447c23192d729f644640e09050a2073fcc2ae85c301aa44427e6c05b1f9a) (ReplayFast.packedGroup 6 0x3430587a71c61225672b8dde9123089c2be85710f0e4104255400d88b6395c76f8e051cd61924717857707ea06b42b887490afa18a436d8e331ada372c3158227271a092c21b94011f524e54a8488671c5a357433587a7001a38c23d3c2b305b61d8c6f9400d8062069c27f847d05661b3c3768891112a1dec3d3800d01393c6e76f8d3d1cd619246a484371cae350c3608d411cd619246a48227271a18a472b8d4307020dd4a8488671e6609f276fc44f1cae11446a14e57835a18743c043c78d5221d2113c227078e395c10b8dda9caf06b41138d6d0c46194410b821b1bbe37843a487450d7a1ac46f247658d9e1d926b6c7490e8e0fd4b944d538e8a1ac21e3c3c7044e085c69c4a019a061abc63843c7844e085c10d83c71bbd227671987251c691dbe3a4874510bd0f1e113821703fe1d243a38631088e0f1c1f9862925721dbc99788050e923784a8a8ddc900b1b046f2476f844e0f1c735864f042e21ec94d8804878f07fca9383c684eb0b8c13a43c7844e085c6ec431d8e8e1d14327831d0e45089e1e38223044e37022a0c04b0edd12e622a8d40844f0f1c1118d390972116c0ff83c7044612e4113863300b24b8c6ec422789720f1c113822303fe1d242be85770ae206b41f98629263e150436d8deb2986379c3998dec8a834c7c7358ddb20ba379c3948540900b483c6f545418e8a5ae228ed3830e02225a25cc3c7044e088c6ef441f8e5a38d21e3cecf0972147444e8a010466372c1e38e33100a013c6a98541083e35fa6a9c1ff1c664d3c3ed832700b209a46ae803100e520161e38e05006e07fc719934f0fb60c9c02c845100f11506a58873e883f20143b18e31056652721e3c3c71c0a39ac3238e2f0aee15040d685710e9215f41f986db083e384a34bc4bf1ada0194077924f010a357401886a72d11107e25f8d6d096a035470f43c78a820fec01b8e57083e53343cc92110d2e38b43068d53078e52c46bf46978e9209ac34b94b108fa10146bf441f87f6107c72bc4370a72395a20fce31006e07fc9a68059083d354e01b805903fe09a46ae8489083e4a722a0c05903fe1d1c3a285e30c52381401b85411c26395c31e8d5327060bc4391852b04a11506702805903fe1d243a387450a72150421b872305e2354c9c186371dbd354e01b93149403197c0d6861d0f02089444e84b90e921d1c73585ff1bb615dc1bd874506fe15ec6a9843d1e360c846f5866514a62804380854314913c6e6a9843d0ae215ec39587270cca147c521850b1c9d3afe78d88969aa7354c706872b1c1d354e6e281ff269e1f6c419920e913b14746a182251a7122366a6872b1a9d1e063a4874707ea5a1a28ec4b91d9e07fc32a82330a3a223469b8d3d0c0e354c69f87810002017469784351a9a0be444e85ef086e3ccc1698d48913b3534303863303fe1d1c43e887b2422227475f852b0e121b3c22782811a9610246988627213d3afe036905724391e066a98d3f0c6607fc3a387450f0221ec35c92c1270635341788ebe9aa707fc4ae86070876018c1888d4d0c661d1443d86b925364e0c21382f10a564cb46a484bf096a34bc06a8d40911b147432a823303fe2234a9384470c623ecc223931e911b147432a823309723b3c0ff81ad1aa6371402c888d269e1ae443d845b0c663ece9978f251c0d223670087470e8a383444685410c9a14e43008723086e47fa6a9c4b91d9e07fc30384531aa6429c7d9921110fa196c2f78e5b086a374a7d9c1ff0972354c22986071f660c9c44085ef1f713ece01b84b91aa63ecc7dc50a788a6181c317865b10fa21ec90886b9269e3ee69a68dd09aa7114c30381ff1aa618bc98f865a9aa7189c22986070e9215f43a385770ae206b47dc83f50bfe1b6c315865b11020c9c6a9509f89fe0b8c37c4fb988a6181c01b8dc70bde22041938fb29aa7374c02c8f1e911b1d242be85770ae2383470083f50db5147625c865504663ee484f851d03fe354c44686030c0a3c9471c488d8062221228ec88d0a3a438a6a9c6550466354c73586030c0a358c71c82690946532a6a9c1ff097219541198fb9213e22346a98447263e17ba6a9c447214e00c46a982692962374498f8864a14f4364442826b0c0a52c46e8488d83fe22346b980331e4a4362446c4471cd618ac0ff8745214e223422380331afa4cd46c38647096a360a853ce6b0c56440c06b90a6a207111c3a2888d910a223430186a70d6e3c9471b50e3884618a4027865508425004271846ca1b33734868c6031109429e01880331aa11ede03287b6a13f3ee432a8233097234dc73581ff08864cd46a686471f99416e02794d69f7339ac32a82331f7234fc82bc6491f9b3ccc6a44fb983fe12e432a82331cd63c947c58dc71c2a016430186bd1c2e191c7dc8e1a9f1739ac31483f30e9215f42bb8571035a1b6c3248f8b1c8e1af404c4f8b9cd619247c58e371b9e180c02c8fb988b60c427c5c62907f61af43608f8b1c424d3c9fc87db1abe0c9c0188fb388b6533225cc4b91bde39ac7d9865f1be53ece32a8fb3046535a63a286b71bee12fc06a8d689f671d147928df50d7a1adc6fb44b9897237c47d98df31a7607fca934fb3844a375a7d8c6a318fd18ee3a2961e89731d243a381ad07ea12e46f9861d2d0d12e66e181ad1d9e34ec02c8fb11bf60fd432a82330972)) (q (ReplayFast.packedGroup 6 0x1040798f3307da003411387490e8e1d140d683351c3e12044ba897117d64a7433d85ff10461afc31586b91c5e1dec95c86471b9638cc37f9216866b059c36181670c1a03cc00682270fa64dfc6ad8335083d1f4e0798ddc82cf03cc799874902ce0636b558e2082cf05dc07d80f30846003411387490e8e06b4afd818d0c4e14345ee897902cd06360bb80fb2bf603cc211800d044e063432a84650a1a2f720c6c17701f657ec0798f3308460034113818d147e14445ee84650802200a0c6c0fb044e0dd42b88091090606345f28b2d0a2204047188bb915620d543e94335a42221f44ae4177844e15c42bd83352816147c0bb4a3f844e38e4a7f8d6282ef089c19a804b01e63ccc211800d02ee28fc6ad8d1308d22f6c2448e2128d63772689c2272816389c00687490e8e06b430e8d131c4212245f88a449a2718743da4bf192ea3c6a51fc22701e653fc7108a3f1bb929162858bdc947f03cc7998423001a089c9bf82690c3a11a45ed868b174122f63418be4883f00f47c944018e925aaa0bbc33501e63ccc20f8481090610040bb48038c3a089c3a48747035a38e440185ff0c7e227625a8e369007142c4bc4401844e187420094ff26fe3782200c61d0e921a3c6af417789061204113800d02ee200c5ee83ff080222746ae95251a59227611394ff1bea38b474c8d44900703cc211846482ef089ca0580f30846003485382d90c4605dc71c47d39bf2089c4ba87490e8e0dec1bf81ad0c3a17fc32286410642374472682f91789107e11380f31e6625d40068bdb08461d243a381ad08ca187478d433581e63ccc211800d044e35f419a846717b50cd6113848109063604a7f8d5082ef11948864167ae8217fa079c00d044e1d1c0b381770c620cd4313940b2bf61be416d80f30c0e0a046bb841f1b0e1c946c4441f88461d243a385770e8a15ec37d852f21c6150c4bf8bf11ae64ae43518d8281e70cd43138227281606b400680f302ce35e4211846b1a7a016c9c08797253644449078e0c866b05dc318816701e6108c00682270e8e15c43a2857b035a147c71587d31c16196c43d887f2536200c20f850f1af211ac69e910d241e536415982d91c1a14ac6f79111066a178c45e441f8af615c428f841e8fa705dc0b395270fa6142c6a547d38af615c428f816701e6108c20fc00d044e107a0bbc16701e6108c00682270ae215ec70281770a3e38c4285841f88d62f720bbc0f3001a089c3a38627281657ec37c82b31139059e0798423001a089c3a3846b02ee38146a1805b083e189ca0595fb1afe1be43e9850d05b6059ca608df31c66081c09d8dca883f03cc0bb8e051a8600dc00682271c62142c9a68823104e20ac94d92390f42483c5228e331b1e04ec6e594cd083e37ca0bbc1771a7a082c6e28dd90ede3c9470486bd1c0d05de89880f3044e1d1c89b81770f77189ca0582db2bf61be20bbc0f3084611ac8989137044e15c42bd851f02ee19e43118f25214e22343a28d750fa60d6c3dd853f1bd905de2bd85710a3e03cc211846b0c6244c489b83ed001a05dc6f38de10a1628fc69c8607269a37b433d88230e5a1dec3678dea82ef15ec2b8851f01e6108c235800d0e8a05dc71c8d450a16082c6898dcd0ede1a8c71b41778af615c428f80f3084611ac8989137208243640bb8d4aa1b300342be85710a161a143418c3121b2341a820c76f1f9a1af43b78e4b0e5a410289bd6071a763c94105909f1b861af43b78df6a26318c4079842308d60034113857d0ae20cac10982092c0e34f469b888d1e4a44c4313940b26fe57ec69884ad1a5a14342448d06a26334f41958d4b0a164dd4699813b0e7d22767028d7f0a1a2274003c52f000e5302004c52f00125302891c64f040e372a88cc05b2701444635c87490e8e1d144b78be30bfe193c3238dc51c121abc2fa510d97ba1bac5db51038642081c94c50e380c60c4286cc269095922364468d44a14f012c9ec509f9bea084c6a2505d86ea0dec1ef4fb39c5a3c946ef4e99842645ea0bbc20b1ba103ce30e81771d32138c3da865d035a1d1c3a4861d0bfe009c95f8571044e0064b3d80f30e8a1ac482e909f214e1a8c7d950a79c1238dc285868314b1427e84f872b0e4e393a84fce4d0e62394282ec4230aee1d142bd86fb0a5e150c82086a31509415e103934ea08300341138e091c6e391c01b860d241e20bc908932709e2390ca058d829f67089c3a28a6b14f61a0c703850d0a163604a058e389d33089c30e88071d3203546f2800d0e8a3ec63538fb082ef05dc446cf251a7105de6a28d3d0c1a05dc4468d4b1a7a1874211800d0e921d1c2bb85710af606b437d851f0a86142c2978d0f14de3c6e32e85fe82ef34f40068227281634c43938d4d0a5e05da3dac7490d1d00363da8fb31cd619043228227272a0acc21b9401001a15dc1bd837f0af63c6ca0a81210642150c7dc9041088a3532820c4451a7634dc29782f915e93ee669f8e1b1b8e1d8c6f84fb3801a3c1a688c2270afa15c47928d1109593cce113857d0ae2129ca7f84a49e3715c42bd953e8f6b3c6c00687a99a861114709400582ea028400287b50f513c6e006845b088634fa76fc0d503311e9e4488fa8801b3c6c76f8e5707ea10dc11387490afa15dc2b881ad08b6381431493951f5235b436d8dcb1c6622543c388911c5a) (q (ReplayFast.packedGroup 6 0x1c6e27194068d2f193c39f461d807a1e9c22e861d1be235a46eb461d807a1e9c206845d08c60dd4113939506fe0ba408a812125ba13fc735862b001a1874323864f0d2e1c6c6a58d3f1a9234dc3029375041212fc69987b71a5d1c6e109874515622ae4547871b0e320e645568ab52dde458a34bc03d1cd6193c3238375044e4e541bf82e90c5600346a18e131c5e372c9ba86971b1d187601e87a708c618723d3c227007a4e541ba837f05d20484735800d2a0e1ed43d387bb24c2089c00687d3007a39ac3238227271a541c1c083750c52219c7e6827c8fa7084c55747bb8f4e37d493086471f5d1ed6113803d272a0dd41bf82e90242541c27f8e6b0c56003472b863f0c8219143da8d3b1be237d46fb8dfb1b860fb4335920f034e20bc6fc860b0d9e21d23dac37f06f6190432283210f761ed455747bb8aee15ec2a18d371a9a34fc17c852f19a51ed632286410aba081c02d94c11ba51e9e1ba837f05d204846f98d43155e448c930463ba80e22446ee462787324754a7843358b9a1de2188ce170a5e391a0c6cddb0a5e37aa0bbc6cf267e4b14376404782ee00f411380470622063472b88950f0e38b2188c227007a011c0bb83111c2a1e1c6ed43118622133401e862711220cd4a0343118622011c31d88951bb518ee18880471bb6189e01e8e6b0c922012188c04702ee00f43148227035a1e1c70a8d451bea395c6b68e2d04263e2a023c177099a00f473582270846011c3d38787113a18fc2364047807a39ac3a280471bbe1adc40240478c7e011a0bbc177062200f40bb8e6b1cae18fc69f84b51a9118761139261272905de01e8e6b0d8605dc35f8ddf0c7e37920bbc4cd044e00f49ca82b31cd61e9c4489407066a1afc30e846d0c9205da30ec63f0c8219147238df70ec6373a200d0a708590cd601e8629009e089c2b8857b29e905de36186bf1c5d03ce70984b51c5d011e25a8de480831af470b403d808200f472b8ddb007a010472b8047099a3ccc3a48745066a385435f8176807b011c020803d1c2610043618e14807b03cc01e4401808e1334799840081e70fd402384cd1e661d243a385710af606b4079861d1c0a38bc24086490bfe189c718851f0a1613342bb85711b3617342e18d1a8c3b1b0c02343118d86350a079c6bf008f010418880471a86395c69f4047862201040238e1301e61cdc70e40f3808218ec32e80411be2187407987490e8e06b42ff87b51bb618740208e01044e34449bf8975091235623dac227035a1d1c3a4861d0bfe00640158027257e010410381f91b8d18ee00682270aba53ec6ed455d9be20dec1bf86410c8a386c8818dc6808f0c4472b80470aba37cc10387bb1b9515763da8e5706223814006863b1c624d342858827247238d43a283dd0ef216fc2ae40478f6a0c4472b8e05008e03cc00682270fa618ec7188e050ae21d142bd851f0a162f7471a83dd0ef21a0c2708be48fa700dc3068e57001a089c6f987bb1b960164a6682cf0f3238c490886272816107c278937f1e151eee11394be8f6b395c6ef831180821ed41888e011e8a3822188c7b506221eec0208d3e8f773d146a443118f6a01043dd8e17006e03cc3018041001a1d243a2876f1b8e396c10580590fa637c418891f31c351f4e020800d0c76059c70c47bb806e1ed400687450f7618ec7a28e431c9637941ee87790b7e22923ddc7b501e63d146fb8213001a37dc01b81ad0e8e1d241fa86030f7617fc3138e43044e059c31994bf1b9d1eee328864d1b9e3d3c72347b58d7a03ca31dc2270e8e1eea079c04101e6063670a8f251bb505dea708e1681e7395c01ecfb30e921d14a8f803d1e4a381c71b862d1a8a00dc0798e07001a089c0b38e3928160a046c04167a4f24c9a079cf251a8a427c1058dcd0ca2417c767403d835a00f40798d6d0c463782079cdc10416223201ecdd9007a181c00693fb1bc900f6006822710fa48446f094ff1aaa00f4a86847d0801011e3a48f33031a01047088e571c3e18ec0208f451c2101060798f33008205dc02381671c3d18ee35e8e2482cf1d243a28ddd066a388435e8e2510be37241058d40808f03cc799861d0f6a18740bb816701e6108c00682270e921d1c0d68e210c7617fc32086451c523ab43e98d5b008e09a46ee47d38c1a107c411929b267d18ee0bb80f31c42149c71281670c3a3ccc11387450c764dfc6ad84890d4629aa31dc1770fa5149e3a4863f1aa505de0bb87450d6d05de25a80f302ce3ccc0bb8e2f1bca18742008e370c1a0034113937f1ac200f420f882b0f42352402d807482ef12d40798f3308021b0c71b416781e63ccc3a481771c0a18740b381771c0a03cc70187490e8a1afca708e08866b1d24311925082ef03cc7018041044e12d425b8e091ad60a8c6e2820b1a79059e3478e06808303cc0208f330e92059cb558e0682cf03cc0208e0302ce1b0c70241678c3a03cc0208e030e921d1c0d686bf1c1218fc31d85fe808303cc799800d044e1d243a381ad02ce010430e817709022fc45ed4177808218740b3817701f603cc799800d044e06b419a95fb0e8e1be439382b31c521434003433581f61d243a385710af6149c7138a450d062fc2020c16702ee03ec0798f33044e15c42bd80410c4e149c19a86c31c4e144445e43359c3e38c4240851117c901060b3860d02ee) (ReplayFast.packedGroup 6 0x28b44fd85310a5e3edc04c8bf10276259c85c81dd137934be2e38a1b0bee17c41fa83f308d61ad4689c72b2ae52ae62e38a1b07ea0fcc447c4e308cd172669785c8904720ec44745c98bee17a46af868f1a2617c435885c7104617246b086a322ea1a0c2738a3c904716dc2fb85e91abe1a3c68985f10d622ae42e383f707f215fc4118d6189ce294a411c00d099a19542e383f507e61a8c70b8e091c6e36dc34193cb104647b46a4929b241d357e68985f70be21ac455c85c70bd20fdc1f983f90b3213843338a5303fe1a8c2db85cf0afe1cc439b800d1c12390c6fb80f71b6d356e8b0914f096e3d42689c3f507e6119c2e987771a253566244893495732ae41fa83f31a26355627384649a27171c50d838d138234bc52986a51a264b1c2cc8a3d1aa7134c6a8c683287534be2fb85f10ee2346e35a90349a271334272928314792ae655c85e90bf61ddc2db83b90b9e0f8c2cb839b17bb1be43a1499d8d061a144ce4ab9a5aa139c1ad85c711e92a061dc94128e37166c2e745e782361be22e3c3f307ea1c6c55685c7086e17dc2f885e9088a11443338ab90bce14240058731225e44b45ee8d13150234443478a652251344e2fb85f107ea0fcc44e965f0d6244aa5eec6cf03fe114422283f507e6154c2aa88252136086c82980350c264f0c16095d895730fcc1fa871b155a1cdc2844aad888a116c228912694d710e42218ed48e371c6c53583f307ea10e42278ab91dc529963418a648e3729ac2e385f70bd20fd438d852b0872154c5408d1114ca1a3c3418ee492030a5ca96471b94d6171c2fb85e907ea10e438d8a811a221a3c5568ee48e370fd45358439089e3b8c77483f307f21c6c28f856b0016150a38dc5e90be210dc1fa8a6b0872113c77186670a1624041ae81511d86281c38d8bdd144d1c6e0ff83f50872113c77183f3065a002c77586cf05f21c6c750821b1d192f76535850b2a962402540d7311502154453a4ab98e621422556c68314bd29ae1f98a6b1d6122762dc889c94d70fcc1fa85f1086e3b442218ed529f63a342f48667043e3a7c1148ec103fe142400587311dba3b6c17c8ff28f4f113c77145c78f4e0fcc1fa8f070b8e1422522c7732a3928fe37d930882530fd41fc8128912314347b0485f8e4a150a3ddc6831fbd171e1fb83f90b8e17242bf448989120fd43dd885f08a239e242fc4390f770fd41f98ff5088a39da3d3c7a707ea0fcc3dd47d988a658523ddc7bb1da210fc76947bb889210e477047a788a21e9a3dbd25d147115962ca93e729e112262b284890f761edc3ec8a74904f139c96347b78f6e0fd41f984e708cd1eee42f84890f76209c2ce80190056009c0108a61151a17dc2f4961f0d1e1a0cb2e47bb8912209c2b587bb113a2a02413c3f307f222423e9c297038e09ea3ddc3f3104e22242448a450f6e00ac0108019004e1eec2718a610d06535432a86cc8f7712243e984ff148a0e642ca816d0bee17a41fa8a3f0f7611cc34794650d0622b48a3852d10151f4e24485a510be16c454687d3113b0fd41fc94ec8fa716b45404489948a16548c384890fa61edc1f9886b0f7e4684a9594f1012219e427184a88913159444e886b0f7e4684a95848929e122765228595230d1f4e5228595113a17142d287d2913b15941f9886b113a209c52c47d387ea0fe42e285a70b56297ca768a6a8acb2ae452287d30f6e16541f98565104e21ac8c38bdc8acb344c5568a450fa6159453a4d138f6e138c55c4d118b3a59a25f8c3f507e619942354aad948a165455685a90b8a21ac3df91a10dc2143c82a45658aca2962556cab9148a1f4c5ee87b68acb0e642ca898b28ca1a0c2b293e68fa72ab43e983f30b8e17246cc91cc97bb0e642ca802b0042006401384e327da298255cca45155b0fcc7fb4a4592ba1eda51fca750f7629924bac3af079925c6a3288fa92bb133445ec3f307ea119a452c4871ff1225626888fa904f1efc8d095670dc11ede44a8a4d0b2a209c52187b710d616a42e284cd0f76134451e48919122147a44ec7bf23421b842889054904f225452684d9104d225644a8599147a217c52185f70bd20fcc34786830fb23fe244ac5f70be250fc52986b10d4636742db91cc90bf0fcc1fc859710be2246290888d8dc603ecada485f87e60fe4999482789fe161c3db973310d623d42e285a5029652ea402c09110075714a7847d98a161434ada47d387e63ff23ddc3f707e60fe42ce851f2c5a129c37186790122584a3dbd1a10f7e0fcc82a86e10dc603ec287852514851e9e1fa83f308ae1114892479f861e1e7a38ec64526f51c6e30980430e3a224a03bc05508b201da31dc05b006a4aca30ed7252e3d14661cb86850b0e1d4a20fc60d083d145628a8fa30a66400a28ac5310a5e3e9a204c409200a110c7ff440988aa10fc8004227893a187c20c85190a2a1f642e384e8808f19bcb47868e807b010c204400d807a011c30e800d09fe18ea006c61d008e00f4735800d044e387c72b86410c8a1c6a113c61d008e00f4735800d044e3894324864b0c8e1c6e7088ead298238a2113c0470c3a3774023861d044e00f43c386bd1c4118763d38227007a4e5430e86f70e351e9e30e8227007a1e9c9ca47b5a80213fca6047a78dee500230ec227007a187431490a70ae215ec29187a68c3b00f430e87a7a802)))) (q (q (ReplayFast.packedGroup 6 0x242c138922b141e260c98e46d9803200ac013802112c228cc0ec894d073e54a4530892f12c228cc0ec894d12161b6453a953d285e27c24c1c9611466272c0ec894d073e17dc2f885e90d6a1a9ca94829b0d1e29944c181dd2165276e1de814927bd268637b955c92c30fd41f989a108d625824d0c9db12c2138c4d049db94ca006401580270042298432a8591071a1d4c45a888b287927463a295cc92bb046c4ae49ad87ea0fe43dd49a187ea0fcc2e38467149925e60158019074a25e24c8c2b12cf925fe05b84a692f302d4b7e81310309259eab89392891f134c24749158bee17a41fb83f30b4202dc2568f530d210d2e35a957283b305cc48a85f10056008400c834b139607644b3835b06b20d0c09589830a965544507496783b20f741eb89cb069627c41c8817302da24542fb85f10bd200ac00c86b50d4e0a6c14c898303ae26b40db82391ede1ec40958271141d07661a5896712f217a400c81d9135a27c42fb86910d0a40e40db89830b8e2fc45264979873a4b3c4b3c299069617dc2f885e9004200644d681d90536260c2a586910d0a0ce21a5c9cb12ce260c14d834b0be2008419d922b1216538c11589ad036a08e497b496787720e6c1a783e307be1dcc4e58299151a0ed4a3489ac92c3171c526495d87e60fe4b724915922a242a4a3c3c1294525062d09488891b519434188b510721232497d285135924a61ad816a922b03ec1f989150a4a171c52683f507e605ac39a846a922b245453a4923875624661c6941a922b03ec0b5832b06aa0d241ad89f1141e28cc1d5889187264744a1747cf872650ac3ca942e8f7716ecb82417ba3a605ea3a6c8d112160674a8e88ee87c70ee4a2e41519d0a080c7ec40c1818217240a88a330b0e1d341f983f9091224bca4a8a27285e22dc4229189146505463a682b30b9217c42f48021003217ec1f983f906b61eec5f881d702a2260c244894d292a29d437c86eb1fde3f14100854b1fa905463a687bb17e20d6c0a883bb0ee6512c1f1839d0bd2006415981d709123f2448a81b7123105462c387bb0e9a0e4c0a884030b5612244ae85c510d64684a17875112821b8c68894651275100e244895282a317a43a682b30f762fc41ad83f50bf60fcc1fc94950df2100c4c48a7b0dd6153c7f78a85065e054450944038e9a0d6c2f4801905661eec5f881d707f20fcca4a83930b561f3c375840312f23ef40db898b1342462c52c47cf8e9a161c1c98751147e22da201c5e900320acc0eb83930b8e0fd41f982c10dd21bac7df8979065e262c503840302923e823ddc5c90b8e29343dd86d92a965cca3ddc5c71ab11d362e3874d1ab2171c060874d1436277c36c81192682290c2e38a3d0bee17a41f9868f0d0622447fc474d818212243a6848906b61eec2e489f11fba25323ddc5a909b20fd41f9846709120d6c5f885f10bd2008400c87bb1fba152c49147bb8bee17a43e784e312321a3c49d82990f75248e0eb89610f6f57f450a474d8252276c8e1892e81831edc1c685c907ee0fcc1fc892913e2161c244874d124627aca4a85a712ce21ac8d087530cf2262c34289e31322168406084ac925328244bf8a0917e20e342448947122a0cccb2b83cd12520ebc4e84a098b92171c1f983f9149a12243a68935292a5cca4ead1a1285d25fe1c687b7128e27542c3874d07e60fe45f8949513ee25fc4bc85a7285e482c4b349f786660f424eac5c90b8e29344f88bf113060cccb2b83cd141e0ebca148a8c928f1edc2e483f307f2205c8d0894713aa27c4a4a942f14e927564a3881d108a205c8d087b70e9a0fe42c395d50dc640644b385a714de50bc4f54967ae660fd41f985c5099a119a4a3c81d108a1d3424485c9129a251c2c385a714411ede3a684890b920fcc55c894d128e161c3db881723425754371854f2aba25023dbcab90912171c49a8bf1122a0e343db83312cad1ede1aa89672c7e0aa424485c70bee17c401080270f6e24d452983a3023226f474982e50a96071c12447b797e20f0c3db49d1a852254a3dbc5f10042152c4de87b713a126f61df95f492cf1d3424485c907e60fe45078929141252542a78a068e9b0e3424483f5113a05443a68a13075e0f3c1fa815107f20fcc4949495140e205c4de91a1285e27523a6c3f502a222741c684890b8e0fcc1fc8d2f0e9a294c4a98bf1292a262453d83312cae205c8d0942f13ee0d544b34d2f871a12242e485c707e60fe4526894d17e25254ac48a752cae205c8d0942f13e22ae61aa8fdc8e9b171c3a68ab9065a0cc44ef8bf112c12ae62d58587071a595c40e8a3f908a288626c85c48e9b16ac2c3889d071a0f0c24485c906aa1d34aea86e31442595c40a919f28621bec3bc873c944312241aa85c7066228845f88967126928861aa896712291d361fa8151113a171c45688b90f261d344de83311442294c5f889889443467c1fc85ab147e50c24dec3f502a20d544948967823205923a6d657079a0ebc509413b8b5650c2094c5c9146615ac2fb85e907e60fe455c8a210d1e1a0c0948a2d0a9e289c4779495125e53c445691b7233e27ec8b18a391a5e04ea094c5c90ad628cc55c8a210d0617dc2f4868f07ea0fcc1fc889d0a8604a43bc8a390df627ec89e85ab07661d7445f91a10e9a53c4285892f0b3e289a09dc3f522a6171c50d889d28a6) (q (ReplayFast.packedGroup 6 0x19cacd44479bfe00346de8d4f041a0dd41bf86190c365c647278f0d05822eda0f9cdff001a36f46a7820d0e921d1c2bb857b0be201bc0358e1d1b2618f4728854d05f614d45e48cd303e63c3422392bf0c3638d231ec06f1c3a353c0068dbd0e921d1c32792bf07c2548c71a45f18032014c00f8dff0e9215f42bb85711baa17c4728863d1c3a01b436d8d9307c21d0c31282f71c6a49ec707463d8be239446ea8dff001a36f46a7820d0e921d1431e86b10fb617d49d78d9300ca35bc14491f31c951ac66ff800d1b7a353c2fbc327299d17c66ea80531bfe00346de8d4f041a4b043ed88330be201b42fb8e1c8be337fc0068dbd1a9e08346ea805325821f6c41985f70be238722fbd20f1a9d17c62bb837b00d2066a2e4c6470e8e1d14391852b084e110c0058e348b8f21f42f743f986f60dfc37d832125310fd60068dbd07ea37fc1068d4e87eb00640ff800d1b7a1d243a385770ae215ec6a78211040638d46ea81af044219146c985ff0e6a186c7278e0f0a3e3cbc28584511ca2151c2998d0e87e7383c720800d1b7a0e042be83750ae2359413f84ad04a63a8a059c019014e02ca0ecc019015e46fa060d7171605009e1c3942a803300640608026803317240ec8027113a26b41fc85f1122a171c5428a5f09a200641fa83f32e6611ac35196670caa47aa2e3c89d07f217c400c85c70a9e599c53d45c7913a0fe42f888c31116171c1fa83f308d6136432a854f14f61a8c36545c7804e26b41fc85f12e650fe61fc80190b9207640ce85c712690fe600c85c903b2067444e801912a60fd41f99667117e468423384e31275006601380190b9207641fc86d914710fe601385f700320fd41f983f90f7628b4233846b099a19548f6870113f61a4e1a485fb829205a22fbc0190b8e286a2f8c95d004d17a645b884523110fde8cf8108804f171c0138a12825316d43b34027913a009c488889d0b7e006435887792c2d009e00c85c903b2227401388f507ee17a447088bf234225c409445e9804e3d4c00c802707ee17a447743f789c60fda2f4c8d9113a244444a944089130e2c4ba40278032253447740198912171c013801905320e742e485e907720f7c3a683f507e623d439b846a8bd3006414c85f70bd202d4a23897926b61a3c3e99393214e09ea244c01908070e7414c9362804f17240ec84d9004e100c2e481d90b52161c2e28869233e042424440278772006414c839d07be17dc2f49447004e17c2201c9d1080517c634783b900320a641ce83df0bd202d44bc935b04f61f4c85344bb8b5654da0fcc3b50ffd00ae7eb901305123d1a013c3b9016a3d4c9ad856b2d59008605a82768033006425d88d10976172434988d903b2162426691c50d0a22d441c85c711ea138ca3188fa8033511c4ce85f10b92076444e85f70bd21a4445484bb0d26133401580210032009c14d80d703aa17ec0fc935b06720d3c09845f18b921a4c274839f076e26742e481d90d260fd41f9846b113a17dc2f48691099a17c401080190cca56740fd85fb06721cdc87a48a98d26167c90280d7288e0fcc1fc88bd0a3e535439a88a892b73bdc1018211216105460a88fc892af1cc428f48b19162285410096208d9b0ed496644bb89761a4c26685c903b222745f885c714a626642d489c10d0a553a25dc6cd09760f74010802b0032009c0fc86930bd2075426685c903b217dc2f8869113a217ec17683391466199a25dc5c903b2227425d45fb92ae26244ad86850b56553a25dc6cd0d260354a5386930d9a035c010802b0032009c0fc83e306b603542f481d50be217ec25d954b0e461cf225dc6b10bee17a42fd86910df228242e3899d1eaa45d485c8f3f067212ec77f43e387360f8a3b4c3bb0ed11b36349896f09c62674a6a85f70bd21a4434984cd0b9207643588655113a1b344ef89b28d9b1b344448a0fa34214624efc6a321dd25be2fb85e90d2200640ea85c7133225bc3429039036e0ee48ef89de917b1a4c2e484e88d2722f434948e19222042447046938b8e1a4c2e481d90d620fd44e88a530d4604d426c914911ea552c52497330a5e344439291668d2717240ec88bd141e22f42f885e90d26199c1ac8a3d29d21a4c521821f21cd290e521829b0455290e51e94e90d26089487346938bee17a43498a3d117a457487383f5228e0fcc89a843b0bd200ac0108019004e0a6c0fc81d5215225ba51ec8bd0b8e26643438a3c947f3bcc10190ac9467138c4ce4a27801a36b42858db89443478c9424a15a0f608148634a138b920762507c4d109aa28f229dc3b30a7505f63df817c92ff120c2408f1487ef0fdc1f9897e94130fdc1f99746940f3fdc78990068d6317dc2f889d10d6125fe2d0897e93d70e7c1ef49d18b9222740ec4971871a25c244ec89d078216f436c85f70be200ac01086b52ae61c5cad1493baada24ea36cc0c10b8e1d142fb85f10b7a27444f589c10d6a136435390350ee604a40ce838d126a4a0c36c8a3c93e35adc40b49eb8bee17c41fa83f308d61ad44f1cd132069260e2d3898a923f0eec4c144898912247a4e5c4471da5260e3b9944a92c31094260494d833a2342497c3c12935242e10180868db316848e64271877e16f40cb9533062a0f9a0ecc96114661b64456919f03b21dcc54681091395076601085f112c228cc0ec894d073e) (ReplayFast.packedGroup 6 0x2f8cba987490e8a47cc079422f8aee0dec0cb81af1a8601ac13185391ada08bc2288284845f37cc11782859c0a189439f422f803200346d9820d0aee0dec9d180f71afe38c4077861f1c5a20441174263801a36cc6a180351be60834709805b0f5201e43cc879724864a6c9e18e310e4a4cfc719422f9aba01140168085033108863d6840727e907ce110822f03e6098c6ef428180b61114957423f88e61592117c22103e60184142822f1b8234e43968281047e08446f5845b29a621ec94d920f245e376a117c281034a08fc006874503b618cc1028d39045e1ccc3968de71bd61b3c22d896d17c6196c43e887b10ea1ae417f93210d56379217fd29b0e923d146ed86b5112e191c0c642fd80b241e2142c26304410a060068da904c715dc1bd8ede844301841f08221047f1ccc18a422187ea018414081f3066a08841f0845309720164006823f0bde2204193872d280a36ea11fc3e100c20a040f9833504420fd422984b90b8e0a1413183e100c20a040f98335097218cc0d39243047e21d2142c061050207cc19a822107c20fd4229843309720bfc319832b001a1d144b68a51045e0f7432d8a1910f60e341e586b9102a0fdc990426380c20a040f9833504420f841fa8453086612e417e82ff0c660cac3a286cf0dfe196c5f1887b0e660d6435c8d2b1c8633c49908285071a4a9c1e5423f80c20a040f9833504420f841fa8453086612e417e82ff065600343a2826317c608bc1ee8cf1071a0f2c40a8c7f047e1a7c694813c847708ec33f96af0279098e319800d0cb621ec44086b9064e4c84355823f1c4a36dc69480350386218403b8262897337243608dce88a7003410582111b4910ce1fa83e1044201840f98281066a00342198db71b9e182402c81ec88670fd41f0822100c2003425c805908a610cc3968dba89730f8414086c11b91114e316800d00b24e0c35c887b298610cc3998db8886718240f643f587c201840f98281066a35043608d4887c307cc6a181f3050200346d98dcb0406088470f85770ae2366c2e685c316160d745f0422180c207cc1f082211bbd0f86030822107c10fceb5d881687c311546ee43358442377c6ee8455044237746ef800d1b5218246e082050c661a6c32d8881064e21ec35c887d2486377c0068da90c1237041028d271a7200d4990807710c2070c11c8263872e098a18ac00d0c1218146dc431388b612e2140c76f03e60a047368dde85030184110c5770ae21d141ee833481e703cc70f41f38e6e01820b3c6a70d463242030c3f502ce387403084451a9d01861408e3502ce38740f980610e5e14bc7284061850238d40b38e1d03e60c4c18a8e4b0c6a018441a87dd0442375403181eb1bda08a4194c7450d5e2f8a110c5770af608842a24061912e109c6ea80610442364a18ac2810a4e38d2189c2811c6a07cc5ef82291bd90a060b38e1d0aee1d142bd84430502392c1898e510a8614bc3518d14862700346de83130422353a189c2811c96059c70e81f3088618c40068dbd0c121ca432d8e4f10fa21ec921929b295e4c6c25f8d891b2635bc0af80ef062a01940ae852b29b2353a140c1671c3a110c31881f3001a36f43a3874505023754325832906261ca43918d4f1c9e14ac10894d926562192194c0190e8e1d240b38e1d0502375495c864b035e110c32a81f3065615dc2bd8e510a8614bc39c86f50dc659ac3128cad1a1e383c283850d24820a841fa8cd3068e2f7a140c443001a36f4304820500c60a0472894d326564cfa140c063001a36f410284430c6218242f781ed10f60bc494d85c882cf0fd40b341c58d9e184c449889b0f121a140e2416787c239442bb837b06fe15ec2298e0f02ce364c2a3853308663754194830119a611446a7416788a60f84728816727c638d20b3c00d1b7a383c30a804303e61d1c317844f02ce0a049478e4f1b1221f416e80ef02be4844416803d008a13fcb6e83f288a7114c3218e350a6a0f8422986510c8637542f88d4e88a70f84728800d1b7a15dc2bd84531c6a18242a694d310f61ae42fb8d930a8e4c4c2198dd48bef0f84229854d03e6353c2f88dd520be37b22f8c00d1b7a394471a860929a600d44408327066d15362298e350a6b116c6a744538e921d1c30d8447a57e48d21f0c57706f653ca0f9c00d1b7a37fc6a7820d03e6111c1f08e350c12114c29a8e1d0a72364c22d80572a2e4b646ea4535801a548c6de4453801a36f41f08e351a9e114c91795231c39114e1f08e510e7638d46ff800d1b7a353c1068dd50462415c1fc87d708a6490c707906727e236221f0c3e10e7a00641f08e511a9e37fc0068dbd041a00d43a487470c3214d42ff87810c8a3874a638dd48a6b0f847288d4f1bfe111c0068dbd035e375417c876313fa0afc2288d8927e2383a1f0c0191bfe00346de87490e8e0dd41bf864107c21c9c00585ff1c9e0b9c16089dc888f153429a84471c3a10cc1bd837f29ca14e43a0454d8a6a06bc2238e1d1ada37fc0068dbd1a9e083401a86190c36393c70793c30fa249149a64447803214d40d787490e8e153471a86450bfe111c10f8dec8a9b00346de95231a9d14d61788dff001a36f46a7820d06f60dfc6ea8321063e14e42a641f39bfe00346de8d4f041a0dec1bf81f305e214d46ea831f00da153670e92170bee1f6a29ac57706f6))) (q (ReplayFast.packedGroup 6 0x4a6c39f81c3263600046c884270a560c72020c01903e603cc3048227007a08bc0d7857706f601040e282850c624be4026887d10f62204921929b064e070498d80431aae363403590e880870b04a678d4a808303cc3048227045e1a140df924310fa1dbc97c8040807b08bc07981f300c20a041678609007a37bc700820f25f2220419394cf1a7900f601e8df1008603de1088d3a8087549c69d403d8c12083c07b83112a4e386417b80430c121d1c9089243007a4f2ca8881c309fe0acc37c861f0d0e3852188c6090e8e34fc6a593a725f20acc43e9211248600f49e5951109fe1be430f868b1a890bde43e94d30e4a386a167c00d0afa15dc2b8857b1b5a4864303800d1b563a6469a4281a45e089a117c0f3044e116c221922f1a7d089e079865503e60184006838106ea0dfc117823105020c4c17b8311059e116c69a8d4b089e34f431293f1044e219c1728d311a8a34b413f82bf04a62e72188c45b1a750bde22d8d36859f00341bf83750dc60b9c32a8231045e0dec22d8d350582110c1678d3f0a720c7c69982f717650a06079865503e60034118822f06ea0dfc188828101e619540f9800d046208bc1888329179e07cc079822f0caa0034118837f06f60184392832117861b8c3a28be30af60cd4951832d02d62edc08c8b2b20aa22b48cf916326122f7a194c1f320b90c4618880f303e601843a283290ef219540068231045e00645f0896b0aee0dec0cc9611155e552c5f680cd24410cd6117800d1b5634ec6e18609006a18cc02c93fc865315dc1bd8571033203542e6431183e603cc1178655001a08c40b58aae845f0034188822f1b550c46006820f0412369217fc32d2cad0a0617382ff176d08be10782051b85071670c82c11be106363428683181503ce0798061031a07cc006837506fe0a0469d8d35045e3cbc3988d4d05ce352c16082cf0c8a47743338d450c36071469e42cf9a9a003469a8d3b06f60dfc69b832104025322117c21f045e1cc46a5422f9a6e003469a8d3b0e921d1c1ba837b06fe1b8c16082e7045e1cac6a6422f80321bec17c832113a608ba140c0f3031a01840f98281043e07fc0068311066a0ca41678db8866b00346d28dab06f60dfc22b8451088a021c6d68daf27623d1430d872b0f02359c6db83211b760a2417c89b6859f00346d280591b5615f42bb85710af60b3c6d6861b066a486499a872b1b750cd60068da51b560dec1bf872b0f020c846dd82f913f90c46079818d00c207cc140821f03fe00d418883290e56101c19a8dfb07c2374a19ac035066a1cac203800d06fe0dd417383f507f20b043b144079bf2374472694cd256a415a1fccdd1058203dc4ee8dc50c361e021fac0351bf2370c02c83f50f3201e21fac6130e92490c94b824b04c61a146fa4335806a0cd46f88dc304a214bc3958dfa866b00d419a8e191b8e0f869e187cb29990cd601a805b299e1e643cb924325364f0c99f872b1c990ca6079873100c10c46079818d00c207cc140821f03fe0c443988035088a38646f88dc727860164a62431181e6063403081f30502198c3a386430e92111a140cf2f0e620c44266832908ae00341bf837505ce15f42b8857b0502040c9e4851f094a0cd41068203245e370a19ad10d17b61a0c71c42818af615dc2a1800d06fe0dd41738281041a2edc5ef82c11c9a14bc70c42818af615dc2a182810ae237ec6f8852f17be343c101851f0e3a370a140c00d06fe0dd417384ff050237e4287850b1aee37bc02693dc850308348868bed1c9a0a0470c4329801a0dfc1ba82e70afa15dc2b8857b1b7236ec22b83290a86486402d852f29821bac6564329899a00342be85710af6040c9e4851f1b5a289c2528db50902341a188cf2f001a0c446d580871b760ca422884451b5a040c6d74329801a15f42bb837b0ae215ec0cc90452762369490c820726690c463988f2f006a0cd430d8103100e199c3228329062208341018dc286530ca42228df08653111470c82c11f710c461bf837b0c8a0c842bd85770a861d145f1855d17be2f0c38083111bf6374c1949688866b0cd42bb837b041a080c6e1904503310cd62bd87310ae2147c006837f06ea0b9c797857706f60f8419a8e0b1c9a11440cc904507f2374219ac03506f60dfc16093c3221a2eec3e88f07248a4d342a88aab1c1a2ef441294e7268a37120c6c0f300c207cc19a87310ae215ec0c6861b0a3e379c17f8d391bb2142c2288caa87c315ec2b8851f1bf20f84886418d8e8e1d241fa818d0be6199a0c6c0190e8e1d241fa872b066a1cc42bb857b0f0217fc2a1864505fe0634b028bbc87eb0064847822e87c337bc2288d3a866b00341ba837f062b1cc417342ff801a375c6d482c11bcd0a1600682851b5636e41618d70850b361416082c71aed098e30b8690845f197c9a440ff801a36ec15f8d8681e700640068db303e637cc03087490e8e0dec3a2837f1a86083401a822f0462372c02c80f30f5203fc719832105f24b044b18bcd0fae490c9e18e3104c617fc32486a31c5d098e0068db3006a180430f92970d0a38b207fcdcb001a36cc01a8df3041a14e46c782f70e4a03fc71840f380c207cc1178dcb001a08c46f98db31a8608341bd837f07f238cc07985391b1e0c7c9ea40f383e637cc030822f1b9600346d98d43041a08c41fc8e330e8a) (q (ReplayFast.packedGroup 6 0x23ac1c386db0ee2243438d812b119a16dc46e86b30d4a1dac98184cd09ca4a0c47b476b91c617ac2fe86f911fa04043758f988e370ebc2e588e30bf217ac00b80290bfa06b42cd936b11aa1a44342871b0df204c447e86eb112251cc7ca471ba882133426b84d30b9a23c447b85752af91b6e2e586db26d6235438d85b5121a174c26694408db7172c47185eb002e00a42fe812b119a16dc85b86f911fa040436d47678b324d0a3b1c8011cde3f4c1018fc28eab1efc8d096772ce91b662fc85eb23160e9434782788bab1a1448b45cb8b9617543ac816b0db21d54963475986ba0d6c4b24755802e139c2f584e5083a17cc00f9235099a17542e5816b0db250fc3aa908f0536287451a89b90d0616c4aa7475592ca25ac3bb85088bab17cc2f58017003e1d543ac84e70ba61cdc236846f0baa4c2c90e47598b961d541ad89d903fe17cc2f58017003e17f43338a170cb21d643b885b5287e09cc85b85d50db224ac91a86f914462ab4b7147598bf217ac51a875909ca5a8450e868f0d461a0c8b64759942e28d4b5086a309ae457a3aac1ff0be617ac0d781ad02d60bb433384e7258e1b6600b80290db11d361ae816a8e4f3dec2858f768db3165c2cd81328cd306bc0d6903320f6080c75745cba61e172c3b897370b6e0e342fc80250cd2165c98184cd09ca139c23d80010afe13cc39386d90796205440b919f234251945018a6722c6296a393c9f31aa2278236cc3c3065a1b646a88a028cd317e42f986b3261e5cdc1c683c30bd617f437c866907960cac393942b065a1b6424b89b7140a423c35286eb052e1a444c9868522e11c9e195930f002e00a44f989d3136a0cc44af908f02d205ac14b814b0266263c4f392e70d0a5902334c815102e467c8d08669285e1c9a334ca05289a29da2e5d30f0b6e17e42f985eb002e00a42fe81ad0ba6174438d9545099a139c35a868f083a1be409990352e6e1d3455985cb0d06278433488908e9b295453b89c30b621a0ca9a474985420cb49e3474789ae510239dc35d211d1c9eb3389f28e3b165ca1f471187560eb44db46f58ee224ba36dc6eb1f3d1b6651a832d14211b5e197833313f11ac6462936e8d571ebc9e8469f8a86151437d813727c91a660d781ad05da08c44894697902a4a8233fc5b92d4d193e471832d11d50b9600b8029036606b417382e50dee04b2324c2bf24b2419a31ecfdf0c6b094c7dd462592163f42310c4d3269518060e4822a82ef182c0bb45ff94d63b422fbc9a11f52573a2bdc01b002215ea2f8c58d0fe917462db814c8b93109426445c78ee209ca2bdc5b705ee033c0ca455d81fe4a122abc0ff285d14d61cf859b0f6614d40c4454d8332584416d454789f605542a344b1896212d43fa88bf0eb114d62ee80452a9914ceb5887548a4f0e34a0683ce891316d43ba83bb0ed505ee1c5817b0911147e3df91a12cfd141e07d87bf0dc112e629194dd0a3d12961fb881489431efc8d086e123961d42139c59b28e9099613282730705126632086670e5e08aa229c4d3250501160428045003111360cc844786de062a219c7172a81109e034923688131b5c93586f8880f12a48fd808688031d141e091ce829b166427285d08287050c0a680b287f3192c3cf81f68033006434c43f5803252e21f0c0192e210e0600c92b686ff0064ae4433580325a8a194c0192b150c7e00c9702863b0064ad34313803259aa188c01924990bde00c8e9083fb00640fe42db8032550a167c019244d0a0600c871084df0064a5a422f80324882113c019244507ce00c942683e3006413741c580324b0a0d4c0190bfd00b600c802c82431134b1940f78c660164106803500f2182413640f3a46a17b423d406180b245cc17e4043875a1fbc40d83ca808315e47d49401272a01048dc812105b610b2020c061008639e47d48499092a3ffc22b8aaf0082038406d90451f9d01867d48479092a15d40279401272a03cc0908115249e03dc2048061155d03de7d48495093201a406d40f3a8023ea42bc93950dee10b2030c00d1cf24004109820b1fb63fac7e793a100ce01ac0ca404183b63ea42bc804f280218a402080431cf2081c7f58fdb282a500c216404380323ea423b93950c5206b432185ff03524c42020cfed1ce6500c200403f867e497a01ec217297d000600080f303e6003401e80f71b5500f6006820f042634d2000c227245e006401e822f044e06bc079865503e600343a4857d0e8e15dc2b8857b00024864318803f0c9e17fc30092f910f64a6c98d92651b1500fe00c857b0afa00342bb8571243200fc3a487470e8a150c68a873f0c4a4ae42508db6807f0034295852f0a6236ec18e8d8a800300640f980f3044e00f411781af001a1d243a383750aee1d141bf857b0c12010431293f10bfe0b94315864f0cb6150c43e924300022edc6588cad038607c401f8c970e02361a000c01901e618240f98227045e1d1c3a481af007a010431285ff0c56196c43f923910f64a6c43e9243001a0dfc1ba93f105ca1be427f857b0aee193c2a186e30e8a010c030933f0a5e000468a855710c2161c9b38c7b01ff0fdc45640619be20afc6bd404381fe37ea020c01901e607cc113803d035e19543a487470082188434b85fe808307cc0798609044e08bc32a80411bea385471c863125f20b0443e887b2486) (ReplayFast.packedGroup 6 0x94987824d07861b6c012835506060ebc1a58595036606b41d082e709bf1b8c48c434b875e0e2c1e58815102e467c8d094f1037e458c8e289a2860716541e186db06aa0e2c0d981ad261e5cdc4e692a11232205c37191a105ce47141d089ae804b0f0c36d824d0be617f41818723067e0f0c36d82e5074217e42f98017004a2354486876b0d7623dc06188dd0d5e025c795430387861b6c126838b06062434473890322c61c6c46e4303835e0cfc3b78324849b23341268347124a0c0c230800b066224c4332891286071a64181893d06aa175449043038df60eac1c683c3035a573c36d892112920cb415083cb102a467c3fd813b060e253c09b933a849b0d1c49283ab071a0f0c0d6824d2b9e1b6c4908949065a0d2c37183cb1036222c181835d0e7a1cfc32a86650ef224c426f95750d950c0e1a38925049a06b4ae7838d0756248419683cb102a1fec8cf891305421bb409b830303ba246a376d69d1286458c99d894e86970f0c36d89490b0e24841968922849b0d2c4a7824d068e24941c6893d0b1a1b8c3a888ad233e458c4a185eb0bfa1be4374c3550c6b052c0b4424d927a0d1c492824d0baa24841aa873c8bab0eac29fc32d1121093649e8347124a0eac126832b06aa2244490424d86960f0c12683e18db61de2126c347036606b4173964b07420f844a494a304990f861a583c30a7d0d2e2fc85f306950d1e0d781b3069254ba126c9250756250c49e858d122e0e340d78017035a00941a383cb07c222b48cf9163129e1dc4a1f859901865c2c49b868b1e7e42e48388e3f049a58921f0c5d52d810d1e40a8817233e46848b19285129e5d4449b41bf8d0a264a0b7c73b02dd05c6490819d13d905be0b883d9037e1b6c1658fe7037e05bc116c7310e6608b2165c8cd033a241a11dcfbb1fc63f947ae86130d9e143c16395d9295d07960d68f7f219a40cc16388e2837f05c41a9822d0bf217ac172869106de0acc0ff81af002e00a40d687f70e621cac175925f025a13fc0f290cd219240cc86786130d9e1bb444d87890d0a06fa0f2c5f90bd61a440d788250132420c17c88e682e3005c00f802502e20d4c1d1822d07c254a439888d0837718d47874171859605be1ec86db113a238c0b785f90bd606b4348887d11a905be1958347035e068c0d688e711aa232448383ab0542161c46e82392542246440a88170dd21b9c09e91a102de05c46df8da7047606ec0f248d9835e06cc1df968c85970b2c11687310fef17e42f586910fed0b2e1ec86db06560d1c3998729113a0b2c05b88d1ae161fdeaa988d4859717ac2fe86f90dc64d8407d88d113da282c15082cb2a661fdc4e383f71511234647188e70b0e4eca45ec5872ba922a6b1a83cc913b0e1c1c4898e912b16ac3af489384721a942b3487f8e8a0f048ed487d8d0a43c481c82c12191193e32788e690cf0e5c4c543d987720f62432c51904724a92430d44f0a310f9645f810887b30f641ba83e510ca0d6c1ac83d90e6e2184469486587b20dd41ef4861835e06b46ef8da9040a3702416c6850d06266a3ebc34f07bd1f2e273930287b30f643e583e68f771eec74447cb86b24c740d781ad2c46234a1ecc7cb036206cc1c183d9073606bc0d981ad0fae22c43b9872b064220940b481370d0a263c4c989af065e0a84965954b1345209634288d4858b005c0148133058a05ac47e47d787b2423c34289548f97476c1cd839f0fae0f6484787cb100317e42f581af035a1a4419c47d7a63a1f5a3ffd03d210e080c75d47d787ce0d641cd88e311aa234c0db81ad207d1f4639583208f97244ca7888ad233e172c3b98981130a16aca9b89588f77081c80e47ad8d0a26a2288c1b103660e741c142c58b960b14288828511c624844f6819d12522762142c28506561eb448388cd033a23ac1a188e705424f1a3d6c35b0f5a153c0b1814b145206744a147ad869217cc00f8a0b05421eb40b18137029629f43e5921d0692282c2f580170f7611b427184208f970cac39b872f2a664b2c54447bb88ce11ac26686550e6e1cbca998a890e0247b23d6ca4b02c6052c2a88a7c850b0a140b58906850b0a140d687ad033a05ac47583b923b60e7446a86eb1ee206dc469829b211d1eb60b588cc8a231eb4288816a8eb30cb415092ca8a231eb416285cb06b6144449089ed033a2762288c1011292153c0b1814b12850b1616287590a220d743d6c7ad11c5144616287590bd606bc00b81ad046219949b287bb0f963fbc2888fe88f970afc3e847bb9f8a14447df47598eb206b43dd850f1f891eee0d7850f1faa080c740475992be040448942c5835e06b47ac8f5b1ec61eec3e588d312be244c16082c52ce63d7c3df83490eb2205cb2b89628f9706b47ac8f630f960cac16087d182d6238a3e5cf63035a3d647af835d06b20d1c47188cd11d6239c16296712ce51eee7ac82031cb91eb608088cc8b97172c36d85eb0bfa1eb437c8017005204c43bb88e311fa1eec83788d28f771bac0d781ad0f76166493688cd2dc604047b882031ef51eee2fc85eb035e06b434788f70d0642d483682031df51eb636d87a98b6e454220ec41d0a411e0627392d484ef09e4a8982768edf06bc00f8029036659240ae476b8b3213949634259916a22e43f3879304b20d9c1e5471ba31a4a8236dc5cb0bf217cc00b802911c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe61098e8283d71b04809418f87f2229a02fd4f9013900f67f2805f20163d94741845b031e400c0f58ff108b2118c7e3804f280600f480b8fd70c0a082c218446380be402c7f2818f200607ac7f884591d06116c7b286090422118c2188fd688c7017c8058e8304223f940c7900303d63fc422d937d00de08740b188ab155e404c22e86c120111166319862d1fae404c037821d115507ae0c7900300be402c741845b1eca084c0f58fc701ee19247eb82f1204907ae02f900b1d06084c0c7900308b63f947b2803d1fae18cc257832711024cbc04c826b2a12402436081ea831f3d94741805f2016116c0198fe50c62063c7f88213223222643cb88851f8e1ae430180990f0e09ac10b8fd70bea1a9c0f5d2e12025063e02f900b0c623d94741845b00663f94a918fc7009e500c80b86050a1e22149ba820b1f4e3f5c035881880e348bc7eb405f9fca3a0c0c78f471eca0154019805f00e207fc1148225043e3fc47e382bf037a402422b8075096e1e64801924308be070c307870b01b506f67eb8f4700aa4fcc78c80730f321e5c92186b9037a070c0e0824b0bae02640f594db005501c67a3861b00e2118c4038103202612fc80140719e8e402425b845880bf3d940c78f470022017c7d3806d200601c428a88f78c36118c40388a7897e404a038c44500aa07fc1148225270212dc7f88fc70f32402492193f329a24cf478c82530131017e7b28033031e3d1c02a813702c601c40ff8229043e3fc47eb805f00e501c60208fc7114e3f5c03882030c86117c557939708ae4022453cf470c8a01bc9cb90030a2b12dc8044041802243f402080710c8a4e5c06d4041a1fa51ac211864308be4efc9cb94010082498a0c7cf65031e01a40338e8320063f5c01988f7088a24449568896831f36844538fc72492400c9f48fd7009e3d947418033088a3f94112946b21fa4ea4b3d80991e32092c133825f12221e643cb87a52536225c28a80d52012121c04e807f031e0ca2488c05900e9229e4538fd7121741147f248a79d062444801845f114e4ec48048457121524467f284b501aa402225acfe51d06080c22080d105fa12d478c87992026490c96b81c1013101967418203006a01940348fa729d6400a485ce83006a080c02c80790f2e4a6c295889708b349248014061818a367c74184590d820182385c70b0131240e276889e91fb1af480948fb8d86026247bc06500d2145247ac73d00161d0a223c195032615ac22348f1802a00440ae48efa66e0b82471c29727a523869ca84a891b30ed4a344265801a0992200c5bd08011f662228a6a8897112c3ec468d8e2e23622a3c5bb0a8d15060af854088671dc421946778d1a19da468c00d1b6d23361c796b0890b094c24248cb85124e42464d6112b2905e62ce8178913b16c48cd489b871e5b4a43ec391233121161d89478904b0e5cadf4819801a4e823fbc5bd2e11073630b81cc8fbf0d54b6a47cd87761dcca4d47b7a67207c494447898742172a3c2c965122606744c04755873a09da24bc32b211e125a010c3a50041141e3539014849b06b41d1850704991bb62d5898a84ef17e42f581b1035a09da36dc3530b951b5e39d82cb859623aa288c51107b11ace2fc85f31a3519b619682a12d9d18be1c58cd08a531b5c4ec833113a50c16486948f11ed0a1635284dd1f9508561a4852883c300943bc41a3849a24aa0b8c5f90bd6462c3474165835e06b43b187370f6d03f607e829912c903f62d383990b0e0f3c66896372502205c3e680fb0dc6154c3df91a112ee14944b5952b081a57944b94083871a09340d68754801f003c012824d02e227b4041834711c5020e2c4838b0786274c1d580fd0656193cb1b83cf19a21b8c40b881d01f61efc8d088452a56059404189e681fb0eac2c4838b1152595c31392e90dc6205c33c80910f7e461407d80fd13c21674b30840d0a3e27742a989e681fb0e2c4f89656810716242d385530b8a2774af2955b13c1003e2f585fd0df20934142800f13ca238c1c5834713a60eac668834713a60eac2c4819d0a1e58da007c19d0052005c09991ef11fa06740d68f67033a47bc0d781b3001e020c19680fc810706748f7838b035e06cc041965701fb54bc5024083833a0e2c0d68755102d003e0ce91ef119616241c5816d035e068c0d6832b0e6e0d741a48977140a0eacb2b82a10c4e22a49748815102e206c09e860b0dce1efc8d087df049e020c3369185233200e407e800f060a206410a902700ae18bc3c2400f83ba078400742858bd617f437c8029002e04cc012824d13da29c48f78101050900961e186db0d661bb417283a1004a235437a876b121a524447b46b38dda00941e185f90be617ac0d786db067e0d4c47388d30dea1dac48688dd0d661a3c47b81dd0d4a1a0c859476fadfe4712283c59507160f3c28396368ddb0f0c36d83550c6a009235dc68315651a6611c86a725de4712012c0250bab17cc3b890350bf21ad21a5c6a728cd00961a580248a0f1b8c40b850705d500964868025049a0d2c19583c30db60e2c0d781ad060622249878a11139a0cc44c2873b0d4e0a5c11889af0caa1a14363434b849a009419583c30db60e2c18188bf2ccd0c0e2ca81b3035a1efc8d0875129e21b8c33c82eb05ce03ec1d0817f01220c0c342946513350c0e2728766804b) (ReplayFast.packedGroup 6 0x1a2c93e408392b63bdc818820b20d501f61e78083102d01e619888e680ef0b942e540718eee0f8c2e5406f875e149a032c87f0ef101863429174808323446fb82011b9d00f60d781ad02ca054201bc3a504fd00ae2c38526803b167c11391a480370c6c18b8382802700ac805801d1ff6113c015801d006a11bc009801d005611ac01a40138056402c009862b0c663f5c0379025295a4872009cfe5002603547a340138056402c009801d1ff6181c1368e83002600ac805801d1ff6015478f40138036026474180371fae07fc015900b1b42084c1088fe51fe2004c7e34037805600dc805401b9fca00ac805801b1fae00de1058e82803700ac805845903fe00ac805801b115623f200dc1ff0056402c6d0801b0022019c0378f471d06400c1098ff1278200dc12f818e806f4f040ea85e30bca07dc124879e806b3a0c01a8da103fe00ac8058fe504263fc41058fd704223f1c00980990d7a406c80984af274a0044429830b061e4f049da40138c4609aca3581d30026004416b88a10bda09243cf81f4806b00d40209003003a3fec74180370056402c440832700c200f4804406180c23c6406b8fe480c300747fd8e83006e2204193804120064e147a382ef0ca20cdc7eb4041803a3fec741803700565494805403d80ee3d1c16981ea806b00747fd802b2016181c97c865b200600ac805863300e100ae7418041006a3f5c00e8ffb006e00ac03087db064e5332015c02b1f8e00747fd8437087a400c321803c80c300d47eb801d1ff600dc0308079105501860158fc7003a3fec01b8061200601f47d3806d247e4d3480490170136183404c806505c63d947f2840521fa120c78c409b803a3fec94e84f10902120c7b2809904ea3c6203ec02b1f8e00d47eb8207003a3fec9d7863720264b5c04c841f1e3243f47f24061806a3f5c00e8ffb006e018441a80798f425332030c0351fae081c90b82f30bea218c0158fc7112e018404c92d70d4e404a030c059003a3fec01b81a70c1a14f494e80610f325332032c8591fc901862d68fa7035a00747fd83eb1b3e0ffc2788f650136012c3be807f018e00647a3402b806a3f5c1038059003a3fec01b8d9f0c2a018403287990f2e484492186b925364f2ca90951103864f0c2c5824b056a0af403c900900564ec480185f5242e225c11c82f509da16b423988828057405c30c824b003a3fec9e5847d0d7200d47f2802b00fa026420f80d71e31026e27780ed2a6100ae7eb901300564f5a03cc01d1ff64f2c23e80351fae3f9402c80370442048478c809926e2034480993b91e8d019601a8fd7003a3fec03080372999018600e84511ff500d610b803480833fc439b901a807b53ec7f240358c8a5cfc9a9825d03ed00767418061201600747d38035200601b49244035807a018480580351f8e50547f8804d003a3e9c9dd8fd7040e01640d381ad01f6367c6d083ed088a01047a3804500323c6403f808d006201ec3bf968904a21e643cb852d0f4a1ae490b82f505e60a9c0c8851b280e11f404d809d072a08e41b64041806a3f1c030900b097e404c31f8fe5044a086200ec03d00c2402c01a8fc7282a3fc409b801d200621e47eb93e90436019c0208fe4803b00f4030900b006a3f1ca0a813702d23fc430d804d08be49249e693bf27e24d9400e8fd7202e13fc103840b056647ec8c5812a806b018480581c12006117c9e68fd7006a019491e4035807a018480581c120064f347eb8fe50406117c9f890170c8600d403c9009272e06f411482c11fe101e601e80612016070480193cd1fae3f9402c820308be4fc480b803508ae01e43cc924302064f0c1148ff08383018480581c103fe080c7f28fd7208a19147a38219a72e14520e0c061201607047eb890b1e8e12dc80488f7042f087c7f241c1807a01848058445009a070480493f329a23c6404c860f04a618ea0e0c061201612dc25a8f4681ef184c01a94cf05820834a0b406180c23f5c231900301ee548c7e340f781ee08740308fd708c6400c3188437042e501c03584ff26ea3e9a07bc0f7201201847eb8463200612dc7a38067042d03de10e8437093e127478c809901ee3f1c108881081ef126c24f821d081e10340308fd7007a013410b8219003a01ac0b491c10259018610e8437007a18cc10580f705fa1e643cb9243253610c4206806108ba127c24e90031e32026498d81c11f4e15047e34061843a10c420780f7007a01841fc8fc680c3402421880610d86026425180da88630bf419388810416087421b803d262e405c30285ee85fb087421b843105fa3f1a218c0f7086200f21fcc3f9214d03de105821d086e3fc407b8fc70bae10dc03d45d78c66087421b803d0f2e0c9c35c88810faa49dc7d3901701de4c5ca58918b20b5085e10b8fe4843308648534217807a013410b821304223fc440c8fc6842f118c801803d2a463f1c314821726fe540c78c809900624342231c21d08ba402423181ea895f07fc4554463843a1174804950111f5087610e832b0caa00f49f8873e843b00f47f8821d1f8e10c621883f984463f9210ecff107f212bc7eb821d1fc90fe62578fd71d06175c1fc84628baf548c1a49345200512be741803507f200f49f890170c0a016422d93190bdd118e22d8aae87f300f40ff83f91fe210c422ccfc704223a0a218c629214d)) (q (ReplayFast.packedGroup 6 0x98c19c8079066206fa041c00f002e00ac334407780ca0dbc03c83c3001e06bc00b81ad005622c400f81b300ed019600f8079042e0f0c0324079801e17e42f5807902060f64041951304f1040e081800f035e005c0d6802b1162007c4ec8731002e003c0d781ad0cd21ffc16087ba820701e400781af002e06b401588b1003e06cc18a407986de003c1ba851100f20e844ca801700561a14400407986de003c1ba8511035e005c0d6802b1162007c0d9872b064214a433440778fa214a2015c01f002e003c0d781ad0e6e40da014c185030e0dbc012c56b032d008600b807911d5007e00b800f035e06b4b114017801e06c400b81ad004201dc0158025003e003c2fc85eb02de26543489552803f16fc0128779001e1cec2fc85f3003e00a499d868d02ba1ad407ec7152ae503b61da91b080ef00ac00b80ed0b36003c0d981ad0b961b6c1d182e7045a01dc96340ed804a28bc00786d902dd031e2cd938e80ef17ac2fc800f0db21a44272882d21e9018627180e0804b003c36c83d8802f003c03080171b2e0ee42884017818e00ac030800f002e3f9c00781b3045a4d640b740178056018403b8025001e005c01481ad025603b411687790d1a193c0f2872d047503b60078fe6818f01dc4754025804a003c063878904ed031e495800f0bf217ac0d689950d221a1431e880280ef00ac007873a80c3003c03080718eaa0f62030c00f00c200ac39d82cb0b961dac36d80770742054409040618056003c1e180250dad00ae076896500c2003c0d881ad018e25641d6802b122600844aa823910b6365440b91a1250a25cca9480b7074606ecb59895e805703b44b28959075a05cc076896500c2003c0d68595004a01c44c0895510b63eec015881704a605f2076c00f077214440308d96818f003c0d881ad07120e2c4aa8021122501c61c68061001e06b429383cf0cf2205c13c95bb074a244a030c071018e25944aa838900c200942e583a30f660244a94895912e608e408140c780e22594030936b004901c60388061801e06c40d680c7018a03f44b2878511a600841c6895912aa08e4030887f0b7a0e8c8db895f092e258cb6c92a112ee205ca9d91a101d901861d68061130903f60638981001e0ee4288808307b202e4069897309a23772063c00f018e25941dc85110aee0662063d289130a003c2f981af0bfa0ebc469838d294e52944ac89630e4625ec38091631e9a37a484488c71196207a041c00f036206b49b483d880c3042435791ac80830e8ca94400f8bf217cc2f581af035a003c14d82990d6a01040308083018e1a443338165105a1afc2718a3f010d018602085f90be6003c35a8299053617ac4aa89590d4e0182020c5f90be6003c35a8299053617ac1ee83db07aa1a44020895512b21a143538e3723b501062f585f90d2217cc0d781b3035a0bb419c91db0cce1cc4416857d05ce511c271957d0589003e00780410bf217cc0d781ad10fe4a24359838501aa1ad44dc86a702e228bc26c80871de242ac1018965052e03f44ca41718baa010207ec771145e01f634281e0807b1dc4808403789b24a02007c04110fe00f40078037074a00944834037808217e42f986b5006e003c43f803d0bd61a4414e807d138e58643d683ad0d4e0934346864f222901f601281c12511003e020803d006e161c00788d50bd21462007c87f070a0f043a285f90be617ac2fe81b3074a0e0435a800f2c320644388807c807b00dc020821710fe16f44a381c3236e0a5c1d28711007a068c4c080fd12f500de0b8821702e201042fc85f3035e06b401b81a32676070c0ce81490d6a0a5c4c084b32c3255cc23082ec806f05c402080370385078626c85872345070e2fc85f30d661ad414e95730e56070a0e0c0d525cd05c60208171004a172c1d1887e82e301041658907006e136446a9289018a58c446e4041808205c40e083af03c200dc46a821d04321a149ff421d806e23542e58685074654a418241e180821a8c0b881c1004a0b2cb50901503c207064758171808205c410e88bf043e0704517421f8b960d54a46892b07320c0a10ec109137107060b880410d465a840d785bf09b20d1c4dc89f90212230c44586cb0caa070c4b281dd0ef242fa0b8c1710082068c1c581c1043706748c841c182e2068c1c5821700820ebcb5096670d46231c0e08793052e0d1c25983ca843300dc02096a10d4607062fc85eb0d221de43d6917482e300dc10b829d06ba1de40b883470be617f40b4873d02961c8a0b8c5eb0bfa05ac7ee85e6808328d4020890d038626140e08217151206744a7829d006f05c401b42178b96523401241c1835e06b43b14041939a1a9c0e096a1130a28d414e8041035e06b4063873720963b241019092808306bc0d8832b06620ccc0208a1113e60e849a341c18d4e1954b5082970cca26bc52784d7230622248d081c10a322a220e0ca35004a07042fc85eb00c226ba0fbc33107950186348806083d708e4a4541d592fe3c4201bc1b1035a02d401b41c386ba5c3a0e0c1b3035a0f841d1835305ce06bc0d687332bdd06f6503897f114906460d781b32be5063e42890990d4241420b2c1af035a42e483882031dfd05464ca892b012e2872090c9b9132a287411c839702071a2c980928481db4a144b940c7835e06b485f907704063c0a04dc397250a) (q (ReplayFast.packedGroup 6 0x4cfc418883510921f7431c870703de1b3c35290f68263143c1618006805f06cc39881290c5600bc0988063034a069c10382f903ca3aea0ddc829267d069e0d281b30262018c01787310e6e04a432e8eaf219a080c9079033105e48449a687b521850696098802f0e6e04a432090cf0c82055e1038ebc826300bc3208645211200bc0d987310e6e04a432e86450bc641ec74d805b0382421ca6084ff0a16500483e412b9d9a080c82740f7834e080c7648ecb0d9e184c1e38702805f197c2f1802f2b2203dc0d987310e6e04a432e86410c8a18fc2f1862b025608041038e9705f214bc0ab412b80c6069c1f6812b1d923b2c7668e8b0d9e4cfc29781c28257018c101904f298213fc0dd829281ef178c32f802f2b22191432087370e6206cc07b812902560fb4315852f0262425474e901f0d9e483c0d281c38c2620bc418887510921a72098c52f0cba191432085e30262026419781c11d0e3aa430986cf0a2e142c0e1804d1d3d070e27f850b26ca3a7a0e0c05b041a530481684ff0a1640840ddc04d26c903de755902f212e03dc860412b8c8a18fc0f8402f83661cdc094865d0c82191431f81bb053200bc84990bd0a5e04ac0abc09902630c940a494ad161104ae19882fb15f633b40a58faa805f197431f86410e6e06cc094802f03ba31ac198911d0a5e070c63d94a515a900be31f86450c821cdc39881b30252197c315865501320c947a483bd0292055c0a9925f064200b40e0837104fe04ac33c802f0d8e221c8cf813120ea080488e413180c64cfc418883510921f743d081ef02621b3c88d94cd1e0104c638495d10e0904ae00b812b026202a4b7341f1a1263a9c0f4c20d2055070e031852f0602225c7d68835008a1e847648e751e550706025967a8377190431f95730cba3ec20d9c65d0c82191431f864303664284ab98fb08367070c321864502521cdc0dd81c10cba0004398865f0c8218fc0d982070406442488590430d9e43f4a81804b1e524414b3d93a90cd6182c16f825f00b2069c32e862b1cea4d1c3cc809910ea07744df41c38c86191409487370376070432e80010cbe19047618ea11dd6080417c8e8f0132012c7a4967b05be4d1a0ddc1bb1d65070639887370252197432f86410c8a190c0e0908d1d42428c8528f79041a1d9428782c30066408c84d90fd1f524e34790847d049600147e741c18e6e04a432e86410c7e190c0d9816b2ae61a8c58641bba18a081c83f41298cba197c320863f0376197c32e81c3179e04a45f0865503d2067459584d903e22f6c34181c083e3462ca208ba083d31d5c09481c30ef218fcb0b41c38c7e197c32e812917c219040e18be309b219545d586a523d612ea0e1c7730ed106eeab98be28253197c32e896912da1904322863f0c8617b42f1862b0caa16fc0948be303761cdc3988777179e070c0f886810cf62f6c2cc86a303fa07a485090bd21761b3c297880f10ae156a0f4c6a30cf61a040f9910722ae455417c86cf03d107f6b3388c31116460c26692c683e7599c461888b0b621a8c33d86810b7e07cc8be8e450e9607f429684b10d9507f67e0889683e707cc75f88970dfe4e620f9c7010dfa4de490b41bb8cbe197431f864102522f8c35181ba83e31a0c0e141bb8cbe197431f864102522f8c4b4896d0c8a190c2f685e30c5619548c090bf22b2018c0dd917f0d9e070c340867b101e178441987dd0a39070e0948be3038607c45e741bb8cbe197431f864102522f8c32286430e6a06ea094c771025107c61c683af0d461b1c0ecc8871112467c8d0962a83871ddc24981c322ea547434841c38d462f8a0ddc1bb230242fc99a91588383599c35184d9278906ee351911e81331974320863f03761a8c32e81c119860ebc32a8099038616fc322863f217e190c8ac80630c824abc8c040998cba1d5c0e08cc30cbe1904322863f0c8617b42f1862b0e6e1cc43bc85bf03b2026485090bd217614bc36787090ab6215c45140999786195404c81b38366441a04cc0630132447488d81e58a5e4dcc99f409980c60ebc5e1833304022bbc64b95b903ca41d43ad90f928d609a4461809911161a0c3658ccf099a1d9a0f2c5bf255d076660b86910d0a453c859809900c64aba0e1ccd50b56070c3af41c18cba18fc0e08c5f0c8219540ec876919ae1a9414c90fa83b31ddc3b98cd519ae12ec35281c39186222c26c86ca83831974320863f0bda178c32a8c170d221a140e087770ee6335466b8519116a222c35186c683831da466b81bf8d4645d20ddd57319ad06ce1038ee6836318a411190a6803b187c338801e801f003c00e41af801e1eda022c00f008906b6007857a8287003c0a141a9801e15320d1c00f0a69064600781d88167003c0594019801e00620bec00f07e905c6007833482df003c18e4165801e0c4a0a8c00f0621048600782f68207003c0fe4083801e0b6a03cc00f050101de007826e80e3003c1174065801e089a016c00f03e500ae00782ce8043003c0f8401f801e06a200bc02d001f005c0d6801f00421cdc0d7800f206d0086032802b001e06bc0d98079064201dc038802080f300ac03b83b9077a008203bc00f0cd2005a032c00f035e005c0d688b10e56007a015c01f002e003c0d781b3035a00ac458806506de1f440d6802b002e003c0d788b10bf2019404180770742) (ReplayFast.packedGroup 6 0x25040e1d6c90216062c1b7825d032611340a381c302410976067825c84c7529c124825d819a005a082c1050325094e090933a807309241de859f032606640a98575032200e40ea4249819e0972114c0d1076d07ce0d9928883ab01949b041c38aea00e20d9c0cf0459055e1cf83b9035100961dc802524d905361f1826082631e3cab284ca81ff075407f81310386055c5418273128903fe09881c3029a06cc27f815701fe07545238a830b6a0eec12485cf290e520c2cc89e9073a2974a2189a483ab070c0a680ff03aa55342e9826311e507562a881b2826306cc09881f302da163c2a885af01ee21340a680ff0bba04dc0ea89ff261e23ca0f9c131029a068c0d980ff0aa224ca098c14d02ae094c09881b307da0fbc0b6858f0b6203dc41f826883871ddc0a64131829a1ddc098414d8366055c0a680ff1432154451541b3838605340d98a370e3a28920e1c7a9036629e40f9893f0eea16d40b6815714da4b5426685cf0b32295c2d681c283e706cc3bb817304e607ca0d9c229029a09ac512892d029a16dc97384cd11da0f4ca4c81b306de4bb40428a1f032e5b24090426b84521ddc2db81a3216e24fa134c6a30981094e0d18944845308a4aa6825325aa098e06a8f6c84a708a40ab80ff0f520924520422982ae053451585af02da0fc41f785950fea22fca9b89ba83671a0c11481b3125a48944cb422588ee007a0abc5b302ae166c2e787770b66055c2cd85cd099a09440a68a1f26d6265c0f2c68703670fac1f7859127ce4a120abc14d02ae06cc37a8a36836709440ab87cd14d2254407f822514a1055e2d982510366055c0b6836903ca24e20abc6a30b620fb41f780f702ae20fc1d491d9099509462d9942c849b4a2416987f6845b0334032894083df01c400b84170a410536128822d01fe07bc2da8771029a42dc51d8a57128e154452e41ef845a03fc1268599147607bc5344251845a23e4272859901fe23cc9c7825083df135c0f7425189ae07bc487424da58e08b426684e514d207be2d883ed07de07ba124c8ff0aa2241210cc3f107de086211dd3090a8a1c64177422fa6762324ac091ba843f0fac1f7821e83cb0fb41f784d30b6207949b7422d87d60fbc3418591071a519445a883909a6122a0abc3f107de16c40ab422987d60fbc0d242258d060fac1f784db0ac903fe2db81bd09ce4b1c10b86b709ce03fc2c0859b044a273c5348227871a134c969422587e20fbc2d886a32cce22fc3fa816d1c46134c49c422382964c243968168843f0e342c8821e84430aa4af4421f8d064faa04cc40d01321b8caaf8ba30cf2201494340ff8f0203fa10ec4d3234d086608485b122ed07c6942868b038f22d441c849081ff139c0f881730b6e26ec10b8a37037a287c07f81c6842f139c55441fd8dc61d4c33c955e83e7068c4a841f1a5ce24b20f7d66703cb1a8c93941d587e20fb43808536839b1a0c29341c7834e24b20e1c3eb07e20fbc2c8880b038320dc9de41bd8b3248a20ddc32b02d506ce2ca85911271069e34194f0834b1a0c2b2417787e20fbc2b487932c7d055e40486b0826313342e9412b8b764d5a094c3af04720e24355412797ce1a1c5d340f787de0fc43fa40998b3a56d482a80fb116e57dc923405b871a55acaea403983224a4c0474035837a0752017c10b0321004e32f81c7232607348da82450de2007a004c3890795001e0a494a702c203340678070800b00bc0d983ed0e621cdc094865d0c82191431f862b000a004c00390952242018c297933f105e20c4424800901ee4132004c063298213fc286940121fd001e00287310252190432280072182081c782400782521cdc398802f02ae001400981b30cba1904322863f0c8618ac2978035000e0bac81682bf195a2b940a58548800f14bc009865d0c8a0024197800709fe1434a00909c8013197c322862b0132176484e939500124e3201ac52f00c6080417c889729821764418883509fe21243ee870703de1a948399401227d004e3228f871ef6081c733400984ce508a002c157005e06cc39b81290cba197c32086450c56001400480131eea3e24730806304063dac9ca878728020acc7c284ff02ed004e0098f7d040e39a2009c0131cbe016c10687b51ed1004e031852f0d9e0be40dd4009800a00bc0d987310e6e04a4320864500261c9c7be80091eed004e03180130a1600d47c48e61267e4cdc9a6403580c6081ca608e688027398c1038f82800b00bc0d987310e6e04a432e850f007200141008207026206940ab87370cba197c3208e9721fa4e54a008e55024e00d48dc8db0800b06cc01c80630a1e1cdc32081a72982190432f865d0e6e055c094812b1d9a43f47d49395271a00cc796847d0566092c0028012834f018c28781a70066530488087b905c1069e7668ec111de4cfa01cc1b30e6e00e40d340098c2200220d3c6450c82425c297850f0f06191431594d91d3900e60d9850f02ae00bc32086450c7e04c416190bd0d4e1cc439b865d0cbe19043228039034b14940b58b06807306949c6824b007106961758c508073314417590fd1f523c8c23e8039000a00d20abc02f03661cc439b86410c8a055c844908720f604c47b941578e6e04a432081a502ae433a0d2c1b3005e1cc439b81a500c63dfc866850f298106960d987310c7e18ac17c80630a5e)))) (q (q (ReplayFast.packedGroup 6 0x50ba18ac5870b8a482c942426796aa2dbc0ee8b2e84bf097c133838286271a0c3428c3a862304245cc40ab8156203a187c0ab0ef50c2e055877c860b090c0a84035806a281a181c59909c24e3a17ed1a12d820bf494f4301871a0eb41e488172e8a1a1411c929505fb158c46642fb875a324217bc86b10e259dcb9e42f58b52071a03ec39700f90bae3b983e285cb0e4c4c541fd83fa1d42171c13726d90b862d5946c85b70aa4b0142d7a8fa07d4035936c859f1abc1164009a38a1e5400442cba86a471215ec77326390a4e345928504ef3ed49f042758d0a1a8c26c91a284e71abc268927084df0fec2924261875e463ca9b421f8ee23f9a10cc69b099a1e2a0f8c3af0712579a0e3c3ad2501070626c86a31f9506a6342839709b2486a0c3c38d2505060e3fd87eb07560774aee418183224d520bbc411295104ae2ce80b3082e491a08cc64d023102f606294a4815702ac05e858902da16a409581a882631bdcac3412b815602f40ce858902da04ac0988a37043226ea098c12b015602f42c4816d0262243c10c88de82630ee405580bd0b1205b41f883ef294604c440488c5116e471420189b12a6e2632098c0bd0b4e16ac541412ba512031405e85a9015616240b683f107de136444f82728233487421a8069246103fe38c870f003d02f607f80bd151616c4055816d07e20fbc2ca8809118a54dc4e440f7877e1c7c92940bd81fe02f434d83c101ee16b453f94a3121103de055859502da0fc41f683ef0262203205ec0ff2ae61bec38a8a7f017a1a9c4e440bd815616540b683f107da0fbc2d6880d017a1e3c09b95b3099502f6055859502da0fc41f683ef109d02ae07f80f702ee29cc4a580ab025628c405e8187030a15ac1d189ef057a27241d68890817b03fc07b894b02ee29cc07d80bd13de0464484412b81ee03fc48480ff01ee252c05583b9240a15ac0cc891f02562a2a055c0ff01ee05dc539894b015603ec0c1858d1212470c0e089ee820b0ee42dd8293150102f62c681c0815703fc07b894b0302298c2d080bd015606241b8836f12120484b048104830303dc07f894b012205dc5398181016a26aa0c0c58d03e105de07f80f71296167c0c0926d1462061c4a08a6304de071a082d6c9015605dc0908104830303dc07f894b02362422095c5b101fe0fb41f780c504ea2722092c181024a0b0c022808300d204aa0f2c4e3250d066e0a88192820716ec03b819a81ef161c2d481e502060fc41f683ef043e09dc41f8841108e1e3c3c687930fe6230c1b280f712a22474130892d2542251c2de9289267625148db80c5026e249c14782f90a6d09862d481e502060fc41f6954b0b7a4cec4a281370a6e1bec37240f78ebe0da407b421f82061a9c48e41e58206233a0d4c0f709b25cb20bbc0ab017a005a0a7c40d09c62e8c253410382ee053c0d48103121e23fc3e6854f1209040e0d4890f11da23fc2a789050b720f04a56961111d20eac10f88f9020614fc47241a9a32a06a4487877304c106a60d485c3121e5bf40f988d703ca23e20d4c58707e20fbc48788ed0b7a0f0416581a9120a0e942d388d72e8a1a141b4941c859716f4044871509e60b161268542829f053c0bb826d058a09a45348a57128e153c52e42c58b86170416741c3878206ba0a7c1770386053c1368a79123e087c51241c382ee13fc16281c3128e552c51b42c582ee087c0a741c187d60fc4375942f2556144a0a7c58707d60fc40e0814f058a29a453c934113ea1baca1788b31172212c3c9851313ee03ec3a68986858b07040a7858707e20fbc1628a572316267c4a38a6d0b4e1464456880b06d25d12162c1c1029e161c1f583f10a9e251c52e934113d21baca1788b31172212c3c9851313ee03ec3a6897c829f070c4a381c314d228dc2d096c9240e49b4055810b06b6053c00b41c3858a247c541854f14f1070627f953b05b505de0e081770a9e070c16b82db0b0e16ac26882ca85b709b452b42d78b56161c47c82d70b860b2a16bc54f11fe465447283930dd9070e0bb85530a9e54a41b780b704d223fc47981b309c64bec943417782ee297405b85a124b6070c482417782ee170c2d582cf8b0e0b2e34183eb07e20fbc2458839116a0d943a9417782ee28ac2d58587288e2974aa38869233e04244e24177878616ac3ab858702ee03fc3bc8da2858b28ac2a78a24854f0f4c1b794a283830704014c2a70051044e26a85c4811316ec8ca84f30b3e044c8d281890a42061c379836f06ea104c2048197011201da089c5bb09e6044c09282c3273a01dc00b842b02550b0e2dd84f30b3e06540cc844d00ee0dec96d422d847203b20e0c2c3045a23e42c383eb07de07048cf810911bd0b0e11684d111f108b6a94944706de0e8c47688e5075e16eca569611033223a4116832d112223fa07cc3a526a100a60a594a3294a00a41bb836f019e062407c8190854f045c085825d2949071e07f8091016a0a9c0e342bd81fe0cb448491b714190a9e34589aa852701140cb414d8ee6053210fc4dd043d0a06b6b928484f313ec0aa811124cd09de1f683ef09b2130213ac6af0212210c265427387da0fbc2d484c2838f0fac1f781c72d8109b61e9949906e20dbc05780a304d909be07f85870b22298a136d5bd04ba04840c9426b84ba111a0f8c3eb07de07c2134c5a1016e) (ReplayFast.packedGroup 6 0x598c17395992b820a1403c813883db180c0f64505874a1412285d1a12d3d141605a933b251223c4010818489e30a644f541c5816a0e94b0787c1030a09242b88111038a4d1a182d285180104e6182813889df169c17244b3877a12cc0c944e1a2c604245a544b38492054c0c880d88963205442d449f834e2d6a240d2851671007e1cf902925920642007c00f0f9a007a1eac6a700f90c561d88698839f13742d484730695007e1ea81cf003e2b5a0e7c3d51629007e00783d50b76042445f91a1003e2a7413c81570629007e00783d5021222fc8d094ad15020ee42dd819702aa09740629611076a53c433c86b70a3221dc5628423073a0a64a8e802d272609ec39b872d069e0d640e794110966007c2a143d587aa2b7c1ea800f09ba52b454080c524de2b421eac00f07aa2a04062837b0b76055c58d827915d61a9c27883f4881f2b34353812487ab003c54080c507aa2a940d388ad107a12c21eaca8107a703141bd4277a50a1a2c04b827686a70ed4b764337873a0a641db4315961e50bc57342f58852120216fd5490d4e21a441e83f485a721542a142d18536465a0c1c6210d461a9c56f40ab89a602aa054c1c5015106061988182829f16740a74015802a0602009c35300250a2e0ad82d2850b0b7c16841a98b5206a212cc389051506be1cc851e81e70e2412c40e7871622a2044c0c501d9016e1d683ab18c100d61d683af190d003e26c803515ae03cc00785a90b0e0e340e34035806a003c02d83151575016e00780f30b0a16a4aa395a910e100d600780f301121614b7e8279295a00d4b9b80e715b22b3c02d8ad081cf52b413c85850b520a14aa383db10e21e4c1c683cc806b0e9405a8185295a09e41e0933b251206bc07e8155009601349af83d508be17b406a868f00690226270852b05ea161454988db15be05b42d484731f96103caa386a90d5a21a4435880b0f7e468436991852d82575407386890a0a022217ac38d0b0a0bd217fc1a7152509fe1d6885a8483599c5ac4187acce2b7a055c6a7066d022612080aa801f13bc07985bb295a003cb9b818715be2b442d48279159e0cb4150889115b213cc2cf82c301121a7c06780cd00020f4a0c3c00f01e613bca568187162a2bc413c810915ce22fc463832d23421e4ca1784cb161e5bf4562418781e652b4007973709de161c2dd81870586033c066808303aa0dbc057827380ee065a0c3c279295a16ec13980c5033206541b7837902aa05640c882ff030a01dc025818707b6042445f91a1250a5b0433c827f157e0cb455e4187871a0a0495084a5030d09ce24f827307b5127e1408273030f2be45758b1b159a1bac15083a5016a5144920400f81e613bca56892f01fa4a24007869b018a09e40c38ad915ae127c5674187830e2bc458784f9adb22b9a24fc49f09e348cca1744ef81e6067454e8a930b520e3427096f11549138607e869b030d132e1c492a085030e341404125872e4a0a079c4cb04f20492007c5bb09e6167c04480010afe0b0c06680cf01e6217c00742c38b3e16ec16180af0899049657e812515c616a407e928907261a6c062946506eb48cc31042798b7609e41ba80af0146097403b819486eb16ec13c812304d601dc12e82fe824b52b42dd8afd15a62bb458283b10b521abc3af8273117e03148d08199032a4a141b7815502b22b040c8812506ea061457f816f285e2b8a265c4cb01fa4a2434d80c515fa2a6424f83992d6e20fa265cafd15a62c1454c84c3821212fe1cc96ee82470e8c0918184862b16a418a42ff83320de417f844c896f056c390969c892351f42484215842a5782248d6292c3612420ebd1f103ad12d62c381f989b207e2259c7190ca512c635383f4895f104423444a38c4a39ea24fc5a92695125e1ab8232848b4ac41224491ac52578c081448b8486023a122c2450d69120e5c48555172d081684590ed040a40fa240c56d0ad63bb2231d3e30a8511862f1930c88bf3cf413d441d8de6107222ec6d517b9116656c855515a9113e1728b148153005c054808e86eb090c1ba401f89f21b7cacc801e8897116c2278ed2887b56c426343e987320fa2218c39925050fa61f488be885f13cc2a1806d264510ae2d4847309a2130a210d587111a595220fd69d01ff1c6407f40bf882e02fc254440f8b565c6a169c72105a5102ea00827a8477052c2dd823a8813104c2354405809a058a122c24504f90ffe34196c087f3178c21043f58b5218821f8c27d04f6012c0e242d385a615221eac5db07aa1ad2169d57305a648c2046c673011a11ea110c33f04410fbe2b693ac87db129ca0f84aa85d31c9439682e885a3003416843eba942112c4e5912487c30ebc1da938a87b72be41968aea87b31974330801e836309fc0d8827c87ab0ac4acc43d381e615fa07fc4f302ca03fc20a948085ff15bc04740bb870e0bfa054c0a901750f1e679942f193d0eee1bc96110389016e19686eb00b50e062388091011d0dee1da827283131a6c07e4125874a167c3e0812503110dd6054808f0ade1f02078c6af23560422011c02301e210ba1b6c6a3234d0da6997830f10f502ee05d801686cb1a9c97a43478d4e188219bc6870d91078e39e88f503c61d0a19ad1c518810c9e351807c85f70ebc17d4325882212a2190c3a52c390c7635182e086374bfc4364317a3c6)) (q (ReplayFast.packedGroup 6 0x72e072838d0b22519445a88392b5a5554a07966d25124cec06780cd0282048401681cb1d8a11cc2698f9681cb0d74072421d877e5a92072c29725124cecad6959f019e03340a0821c8027004c072421f80761a543fe821f0ef2312c71f8c93071a519445a87e7115a0eb411c8281288a209409e8091012e0ad45cd946f1981087e10f955500761ff41138c0307121644b6088b90f260f2c19596c72512033c066803d02d5087ead6803a843b180400b41bf86aa46e20c1c3bf24be4f7caf69252821b0c2ca6f403d821a047400b403b807a00ec14a81a32a9a03140c18a9d15ae0ed434c831f1589060eaa680c5030500f601e803b052a06fc18f954d0d2a1a0c3e68adf0d6e134c353916101aa43ba0dfc7cd162900f601d8295063e00f20c1c6a303060d8410f41838eae5194456883d0305041e1c98399152900f601e803b052a1ddc83781a30d2a06fc08341c9884a454a0dfc6830eae1adc0df4107958a2a7456b88d9156100f601d8295063e00ec14a803d034616dcaa685dd019a1ddc3c0906f07c6072458a8ac5153a2b5c5588ae72d0605b41cc86a70472041a0e4d151025e0a1c34a852909261224b41864729fa23c42f280c308360744333821d0d0608bc04b81c9158508be7988f391ca6548c78e421d95222a7c547868715360ff432c91388393025c0ba8ac9084a3e3a083c7b115e101be345806f250903d6b06928480df558445a403b852a00ec0378afd26d62b5c54e83ad07161a9c07a8b150d6e599c45f88c723421e4c1e594f120aa19e4371810715e20cc41968ab112022b9a083c6e315ae0eb49b58a9d07160f2c2db83bd02724bac0cb8ae7019a0b0401381511562072414b903a81eb2b5c2db928926760f043b88433019e40d4a9990b724ae2bc43898b0f01ea041c27c406f843a0a5401d936b15a62a6403784c3160901be9b58a990b2605b456985b725121dc437a80c5216e2c0457f85ad08e601ba10ec03b052a4dac10e822715be599c45f91a105fd087614a936b0b6e1dc421986f5206a42dc1178581044e2a4c56d8ad908e616b40b686830a85076623986a3043902aeb338aa4807700ec57e8ac115a60e5c0558b05018f16c4b7840ab95a64a2406284d32c6100ee14a803d071a02ac5628ad70d0a0eb411c80c7162a1a942a281d915e21b1c2b387e3102a22b48fa8825099647143a7803b041e06849e192430f8d031e56b83ad2512031435386990f162a7426680c681571a0c247853f071a519445a888b0d0602ac233448f891e089c55d448f852a07341c69465116a20e43418591044e123c54941cd886607322a2cad7295a0ef458892eb0b5e02221a5c0c50b5a11cc269834a8a7f14fc566448f812e123a2a1c4ed283914fea478ac0899f16b423984cf12c109ce2dd827286c70ecc44e42958a7e150c5898add0d4e134c1dc868305324a0c364836306c20e4c4438ae90fd60cec14a85448a872b2c56e8b130d0e150c5518593072a025ca2287e91026123a2a2cab728ee2bda2a1cacb15ba14fc0a68b210aba2c4a2a0c4d32a9d14fe5818add044e2c4a29ec2a10ec114de568870115b514d654b8701154114a65668aeb154a510c58d4527952e0cc454745238b2e148a250c39909410fcea568ad081070eb419682a107e6020a094c32d054204a2290d13308a23bba28fc2ef01bd147655685fe8a233ad422890d6898b2a6457f810115c5119e569948f15bd10ee237864308cd011e35b88c0807b00f421d8b130d061314023869515960e5c942877316423f7c14d8add156e075e1da8510808f147c01e839d08762c4c3418299016a061456e851d16421a940eb80471fc1075e13d939312ce4034025835903ad147e01e839d08762c4c55181a7115a0a648cf851d16420edca268af68a3b00f43b984c588762c4c341965b2a3a00f221dc03d063e1a5421d87772aae2b1221dc03d063e1a543bb957e86ff2afc0ee8aa6863f1ddca8e421f88e608720c1d54d018a16c40c1406f92060d1a01ec03d00de2c4c18f88b90f26497456e406f807a01bc1bf84330b6a2bc41d583c115ae4bac0cb925d018a04dc40a81810d4e1fac55892f5158a0a5c10f437f80de10cc01e838d28ca22e43c9925d2b1e2b420e6c771206a1bd42cd822e807b01bc5818afd0b221a0c01e8a99034e22b445a883d1072222c1e092eb15a60314353847309a64f3c36284c507f61954211843b1aaa2bea01ecafd0d064dac34a803c80df01bc5828b15071a0734a32406f80de0dfc5818afd26d62b0494288b511164dac56080ab15a50dfe0378d5316264dac92a8ac480df01bc5828b15154a069c0e6c8b90f26497456f406f80de073457e8a99034e22b48cf94ad15a6574458041cd871a354ca568ad7162216bc130406f80de2bf4ae18b1480df01bc5828aa515f20eac2c981cc80df1644341837f00de2a621bfc1a711721e4c1bf8aed24ba2b421bfd44f034d0c7eab68b02845f16f41e08745045d0ba61d18745078216f4282933b2c224a24ac088f106fe0c7c0b7808b206a0ba4ab94123a676092494481530322048c12e451b8b0e5b0228bc7172ae626f432582a9077e041a28acc3f07aa321a288c6a528910f260848c6c81070e241d683c88073092401c80cd010607540328371015e06440a893868a1f097406c413987420ef419f82a92846) (q (ReplayFast.packedGroup 6 0x12a423494ef2c31082e02b8ca518564a2468287790d0a1a8c2d88c730d6e08e41da95371c92057c45f4209a4c610342388cef0cb2135c26388230d95057e1c996b481cf0e4c8d0853280bb103402e928680af015c09280e723162d8c0af8ae9198231641d6829701720e34a1b936f2cda22fca5391b723420354a7886792841057e02b80e718b20eb414b8bbf071a4cec09b9289018a2ba4ad6966d0aee326a073c05718221a141c68c59075a039c353815f198216c42ad415f824a1a140f99289197203142c68365115e1d4a073cc59075a2d8c8e288ad01265b0c6604093a512031434c405d88ee12a4b28814e80af049402b82972316017419583332cda17ec55b405d80ae04940498209070e22441e5881723422054073877900ba4154a7886e30cf2057ca1b8b2082bf057ca1b8d2482bf02e435b9693223e3d0c0ba8f9b021e057c08f825d2e9e064c1b783790361039e14b933b04264a2409b80c5019a039ca7886792756082c56e8ab71632060405f815115ed082e09b95ad0242105c0bc40e7954656b40734093812608261d783ad0415024e02b80930ef21adcb49901481270f4440b91a1285e1efc40a8125052e4cec1098137012656b40a0928904ba031407386270cf202fc0bccbef1916060467140e796ae2cc40c08b70812750bc1c38aa31632189c07386e110fa19e437180fb02f2556c9ca91af16150176a1b8b9a80af015c092829d03fe024c19683c504221a14104817304d2068456e87c52b1a08e435386b90fda2224146829100ba5b349c142119596307cad68345236e5a4c6258c430b4a083618b875e84130f1419683870412074c0b68b710d262a8a104d6c70d262b72049c387012608341d692a11122205440b919f04120842106c26915b9024e1c3820d18060eb44488acb18860d741a28c1f02d6024c08f81c2841b0e1c10683ad2542082440b420d96ae00241d7820baaaa2b74ad68c9280af082c092805704d22b741068aca80af015c60195d71689015e02b820d875a4974ac6881680af5b1c56e95ad00ad082e09283d1102e4684a178815233e0a74105820d0602084662181f32cce312a106cc8b03e6133a105c3d1102e1efc1058b450dc203ec3a68aca84170c043b78b5683a708e434281d284131a1411c82fc83a7074c15a848508fd075e0d982c283a7517c15b964f04a9072e2549263082a0892092c12503a6072c14c829b17522efc5f48bb117e60e3c06341d3824a074c0e58299182230f46018c4b0726031a0e9c12504961a543fe81cb03a6082465a8c5919820e5c0eb92848413092c3fe8695036e41c410583dd065e00ec2fd8c670b7233720e9c1ff03a647c4b498208841741c41ee9048841307fc71e8e3b22da3be410590b2824b049414d81ca824b084499d81cb05321a543fe9289024a082471e9045067104965d48be917621a9c26981248413082410695af0bc6074a108c2110116072a109c0d52511022e99d83c10e8a0f741eb92892a6640d4045831884230a640e542098b92084410482131d49084685782071de908362908211041a083c77a42119d8e08448894521a09241a41098e948897172c22585208b97112422a84571da917268898ec704164242221ceef08863b822e0c5db26be1be22dcc239013516d662385511885164e14b869485db036cb0082ec8aff02c4abb457d81a24a222bdc8f1260915de0c091b28ae30d24b014569a3f65bca2b3c2af021e4e1a2adc23901da0314aa7855b2df1158e26680da8ab71334a4b454d86a622fca264549872a51ea2a2c3950d0e025c1a392132889150e6498ce703ba2fca29fc4f30971066e1de819a89f3138caaf4475881a33ba21ac65f0e7d024e625832d2d8a024a130d1fb28ae12b2086c4e301b503a621a873e812b135c2e4409387964a841d78c9280af574c1e18543236e0524a5385a509f21adc062853f075a08e4130816d150e1a9c7f08fa508ea0a7406880e903fe3c5c73f8093012a015c08645439642150c2d795de81ef176c07b454395ba0984590453f973609845ab4529821e01c4059922c89f30e24b4244cfacce324a265d6d11086133a11dc23b2949130e066848f807a05821a2c345000d072e01d81cb19ee0e342478c85098634843bc86a50996337435b966721f6231c14b879317d20cc495044cb990a3484352838d236e529c2d280c50d6e54dc07890fb118e0a5c3c98be91e06081c95044c399ee123c642838d25124cecad680e5018a04dc66e829517d1123e67b8c3d0ffa1a54642848f1a421de435286b722e9123e11c83ad25124cecad680c5019e050466e869906422e3c65a819128dd0c861c6832d05fa5c8a044d1b7294e169404441cb8076072c24783210b625bc4639432187260e641cb8ca516fa54f461540a99ea60e9419080b50ade061408580b504ba09ac0a380a8891f354c0e54467871a5bc220dc65919dd0efe0db903a86c313b48bb96d086970ebcb6d431f866250da185c35d0bf508be06281d8843f1a9487d41cb8076072c682821f17ae31cc3539565128e56b46808ccb0b5a0774117421f839600ec10f80e51a090bfe1a392332d3d0b069048306843f34146158c73047256b466583b1128e4a241a58d00839700ec10f868303950a560c083310d2d004e1aa8297002508be147900f068d072e0e582271925) (ReplayFast.packedGroup 6 0x4cec0a09289128e0e340f0867903c62d842a98b5c82370a44021831700d6046c03582e9075a2d7c054818d831a4ffa08dc32516ca32dc65f80a918260a042a7832b1976046c0b54325805252945b283d316bd0c5e148826900860f0c2df87790d6e0c5c5b281090d4a04d426c88c309c6222c5ae8f0308b61b2a18bc6b7033a141a095c0cf019a56f4038812b04b90a460218291044e2b9a180c5ab0d4a1a1c8fb42e98b56119a148c06b00862a548c5818787aa2af204cc0cf2cc9010e021809905220ba455c81bf04b6061c17acb550a9e2d4a174c29105d22a4c8ca821085d30a440ce838b15ae260c56d42bba2c62b42148c6e9001d026602180990dd20a440208b550a9e06fc5a942918522096e1e085bd04b50a4637481878d6e06741e185bf0ef240540b381bf0a9e06742c481c11919026602080431526010c0c38211033a0264271828315b5026656d80990507154c56a421195b2153c56d41878086061c3a285bb0e2a03f409880fd08b2138c10d92b125ae10a423641878506461407d8211033a061c1f48ad8850706742c4974c80a7529c19e81490492130a021c0530b7a0f04021825ba512584403bc0cd009300f4b8940438086003c2c381230506089c54e404384b602e48c583a10b7a0f043a283ad0a2e0e34035804925124cecb0880c5019a23c435381e1065219e411b87d30522149c021404980d60e342c385170172462c1d680fd0d364a2499d80cd03c201dc33c857f0fa6084c29384df00910a0e0ce822484c3138cb29425b84b6003c0918261048d048e09182e884c3161c1d6819d07160f3c40b91a107fe5d14562425b808201ac123c3d5152108f62718098843703f438a84e30a8e078c9188159016612a4208807708f248b412384ab05ea1ad20f1c4e3019e09740598324826339c4098842f10aa4d720d5c3ad001e2c5458f8aa50b0a13742d380eb833a5c8203cc38b043501ae1c5819d04c1014e11e83c30b7e0aec0ce8053157201ac1aa807916e61de435b86a721f6447c14b8331166501ae1e185bf0ef20e342d58ab907421ba412d86b700d65bc45c6854f171501ae1aa821f052e042445f91a1117a1b8c09a84e303c5014e15d819d06020aec0ce823d078616fc2d5838d0ef20c5c0078339038a03e405a960f022209ac12e964702ba014c03580db071a161c2d583ad0b7e1adc274843702121abc45f88c722b23c0c85f8f431eae39248d08793097a39d414187af0fea22f41e588cb0f2e03ac36881aa86735bc454e4317871a0eb48c580b9097622fc46391a10f26146c45e83cb0cf21b8c3e981390a4d0c46270831085770f0c2df87790d6e141a121c243245903fe2dd86f7083e13cc09880ff08c61ce208ac6f709ee0454216423d847a067415d8ab9062e0c661ea8b46862f0aec0ce82b915721ba45a181bf0a9e2d02187c31114422e3207acb8b01ea2db215dc19d05760c065528279232a0bf658f82cd8a9e2c6a15dc19d05722a4413c91951592153c56342b98d5e01f215bc5870a9e154c54f81fd15350ad60a5816284c316242d48260855b0cc41a542a3968e458c59c426189b2071a03cc3a106aa0ef415489db2b82566403c425b86aa1bdc3ef93310e861cf4156966e84ab464456f423d8b0e08962b0925c84231bdc73e41ef82c248ac067814726d9077e125945883731c04184416186ae125c11586632b0503c62ca838f012e03c494288ad116e04f43c882b8821705240b0810b022e098a0dbc5950962189cb4592e8828716740f741258286159c05940f18d16025c12d928481170e7cb754057824a015c14c94470536022c0788c1116c631645df88d9198103c6045805705360494a23829908fa5a4c0db89a718062ea45a2859518960e4c0b683b5021222fc46187bf2342222ca7890550cf61a04373821103720aec16387af02fe08f4048809d0f460c3c0ef865701e21b2c06285628423049402b94470536022c0db8299168a300c6258109117e4684a788679285e310c10880d501a2101c02e84d7186908460928057288e0a6c0459693036e0a646018c4b021222fc8d0942f188616745d486b7077206642ba820b20ee0f74825832f1596529c60f420ba60e09820dbc20b036e471410488ad07ee2fca0dbcb31173606dc08487e51049082e5d88c9316ae06dc97b91c506ce50d20c7d42f0dd60404166408b80ae0a6c09294470532084c0459289018a063c5d48b3117621a641d8963d179508261c89454831f1dcc81a82a3017e15a40c740bfa562178c8fc4057824a015c652839304160a5c05c918b18e62f5c5be8595044a031406680cf01aa084435383c12676095433c93ab07f602fc67e942f0dd6040445688b30fd6212c147851303ba13ac2768ccb296e340205fc209017e16b41398d0084ab16f43538753234622b445a84d70fd6222c677828f0d8e077432a8ccb295a054410e8411252211a2112c057024a082c8c58b7d052e2f5c6529289042334143bc8c730d4e1adc08488bf11864684445942f29e233f433c8211099a138c20d86ca842345a49d584d708e9082e02b81251856082c06280cd01aa034414e8c7304721a9c1088d050b6203b2108d33b04222df41348b02842331cc353878b09ae33bc34291c50d3222b445a83b10fd61f9c4458ccb051e2094363815103b606d432a84110462))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e1598006869b147455687d90f4d0ce6206832789c6119218dcac5238a2a7209dd1e302750bb626a83ea85d301b408c42bb82de0612152c6650469096e57e82e9160901160228168843708e418d8518830f05b42398109117e46842f8850320a904c605c827a8247153c2aa8c7a81cb467c15d4043a4aa2ffa003c04301ca048c0988c4f000e14642018bf4800f010c07281230262313c1ad954b18ae22b48cf854f18aa05ac0be8007038631348b18c5a82632ae43748187077258e48ef8299037e04c403e84d903ce153c8f48bfe83cf153c646407d9802059c03e41878dd231c41aa854f237231ba091c0e500862b3c56983b907360d3c17583df0532048a098cb59064e2cd2091cadf0d4601f455d40ffa802565a072c0430b7e03fc0918131128e4a2406680e5030e063699d81410b7a0f04b0892890e8a05343b9870d06b6418c0b8808d0b4657fa0c3d289018a56b44a38ca3192a327c2d383b10d4e188441f884723421fcc1b28c070152127a0b2c21305365bd2072c1230b7a0f04098961126760504059928901fe03943b9835b0dca41bc831951d263a02fc10981e30ad23cbc17683d517390396098826901fe010c5ad85890246136435389471946169cad68c952676050494480c507aa0e6460380e5176a07748d1828f0cf21fc40f1883b012a3272098c123043603fc3b9951d030d048e07f813102ca048c1ea84031825048e098816501fe048c20183b50319048e0988165080603fc0988165021222fc8d094472a96048c2c491c5181e153c2a98399181a30240f0c4e303f9059607f8aeb0d5e04c407f86b7030e0e741dc829907be0cdc1ac82d715c256dc555413181fe010c653821b0262301c05481e101fe010c10d8ca70262301c25d88c30f1e16ac35280b90d6e19dc26c81e71946153c2a98ca1193a053c271840d087605920f3c5bb0296529420f80c5194213242aa8423193a5afc27183d908d904c625d88c311161fbc1da85ab0d4a275c11c813103d62d6c044828d018a05b41ca8c95294a1b3442281e7054a328c26c93ff0d9619f4301855306d1086e07f804315c507866538c9f16b616a40ae8ca302121abc23984d1030722fc46194b30f1e046a0aec3d3294904c6134855d193d048e1ea8b36822b11c473840ff81fe096c08a411982324a44ab9411581fe010c1e085bd2c224cec2df82eb030604c40918a990732145c35384d902ba4a0c08a8afc82630bac13c800f01fa04c454c869b0732078433c821b2e75045608a80c083070bac0c141318b7a1d1407e871502610ca632c86ca853f0f5459d429187624bd414781dd173d060e1ea8ac0824f0cfc38b818281ff010c07f8291024e0ee48ef82992a9606fc14f81e8862f0f54610429f8a9e099e1ea8c4483d30f546244127876a16ac1dc91df0d6e014c16882d70532552c55c81bf024e1d7413388c30fde153c0f484d9053d0b8e1a6936d019a033c247429f876a0ee48ef829905a2153c35782b9174a4ffc34181dd18720a7c85542678b560ed43ae88c30fde059c1338329062e0774146828f06d603141719460862f0f545d3412795720ee48ef8299037e0b4402981270e02153c0f4428587aa2ce20f4cb6d183623645e34127876a16ac1dc91df0d6e014c16882d70532552c55c81670ebe230c3f78267065213641a683b9076a16ac3af88c30fde477c14c81bf05a2552c18b86950672424c14690b3046e049c0b58ea7050a07a219cc2f903ba049c88a4329983a23645e44317869a0a7c88782f921550a7e1dc91df05a20d34aa584e301ae03545f6936d02d607740a3803d051a08dc916426784ce2d0a148c2910dd2340c0df854f19fd0a462df87790d6e136437481bf15720b842c486af02da52ac1aa8291062e12ec45f88c30f1e0a7a18bc6af295633d467d810908e62314404816b0a06140408e917f2e5e4502148c6af062e45a42718290862f33ec8b484e30aaa33b2170cb7b0a9e2de214fc54f19e613440dc42918a9e154c67540ff808603fc14f8291154a042445f91a107360ee41a783df0a320a64548426784ce5bda148c29f05c20ee41a784f105210b861da944707720d3c27886af00fa0b84562429f853e2a62174cac105570ed4180429fa32a16fc13c80c08443003c082c5a124da04140c541b988e652cc08dc52d098103fe021811b160a042445f91a1073216a42df87790d6e5bc409a91c515fa138c560973b15f619dc2a980ff1601046e2d483b907360d3c35b83df05320a4408488bf2342046c1cc85192de22b1208dc1091186222c357839b07720d3c1ef829905a216240b68399023613641ea86cb154e2b1c32c854f15862b24271822109220dfc855411b821222fc8d087510dc61d4c33c83b507360ee41a783df05320b442d4811b05565d3c42e841504ba564c0c9829f055204dc3d78239157e0dfc0dc8ac885230f54566411b869e0e6c1dc82d107be0a6415586f71502217412e40438086046c18b83c10b7a0ba44a395ad2676584462b8c4d0282169c1948b4903225264148432989b20eac2c480ea862f010c08d8c5b075e0ba418b8b4904d202a46298bf5064b1a1c9ff43178236010c03c8c5a85d3046c0218ace8523153c62a411b80860a4408d806b05d24a24062822716be02a435384d90f16302a174c2910236010c03582690d4e) (ReplayFast.packedGroup 6 0x31041ea8c8881930f0c94480cd128e05941334037808602240418947006e32240358cfa806f0224041804301da00dc0d48c26806f169c00383910b1256b4035803718c502260418b4107aa2d4a041c0ed0106001cb3987bf10d6160c8c440838086251c07685a90106153c5a188671719020e0219289019a4cec09083c10b7a58444a383d6806f0eac01b404381060d0404180f5019203b4091804318de309c11c86af0111010e003839102da010ca5380c5236e16940a4815d0d5e475c19991bd1749057613f8815102e1fac1a48258825346dc2ba856b0292092413180b3264a129a091c08301ea03246468cff075a18bc07d834902d5020e07a816d000e032407680832a9604a40918ce118821534644412381da032407a812901060f0c2c48123041a13440c1412381da032407a808301ea162409141298106552c0c3408382da001c094808319fe0c1c6374083800e020c0ae832d03cd05760a5858902f603ec0b1408382da3234622808319c904a6003816d025233fc63781eb184d04a60b6815d1a4633846208129191105760ae81cf03cf306c0f88c62839f458c8c680ba82bb01ac64640f581920a145a940c981da001c8f780c92a960a1414840c981da153c0648b7b16aa2e640f88b4281db03b407a92892b5a251c00380cd039e05740b6819d03ce099c6708c4101e23222133c1e70b7e169c0c6826681e308e41d880f084cf4a240628c270a8a31ba0f3c5bf031a33ca0aec1cf01ea56b40768b8b16822d4c0ae8b6c839f03d494480cd018a251c07685bf039e06742a781e7031a30a463885a90a89079e0c68cf4839f03d44a395ad01da153c5aa8b6f171a2d0c0aec3b104724a2406281ce81eb03b40ae80f5033a079c13382752a96346462082ab191109d66798cfb294a03141bd8c6e84cf33fcaa58d2283cf03d40ce815d01da5c540f3820d0b86060e2d3847304ea04243578182841b33cc61c835b02d205248e2960d19b1079e295818784ce079a07ac15d01da2e2c5a08b97041a2e4c0c38b7906b605a40a480f4841b5294062837b16a5061e0768187171507b6196834a830f08345a0415d81da07b40ce815d2a9616a42a7800705c20c04a21818718010c06aa5835b02d20524a17944f19b50b86aa58c492886347a0aec54f05c20574a5394ad018a33d41bd8c7082bb001c0b68301072a30a40ae8bf8872b0f842d5816d222e1ef43e1919f0eba225437d85ab140254c4275930886033314612854d18d90b862a7816d06ae340c6168ca7295a5294a518395018a0ea42168c7483db03b40f6954b05c2529c062854f07a10b8607681ed2a96153c5b78b99171a2d0c5aa83b3060107b600382e103d90f465cc8b8d06f62d5219ac38f16a22ddc5b5832d25410836268949281db161c07641ff8d460fa2064d4ad019103b607681ff02cb0d5c003835b0ee60f9c81a821302ca170426c974a83ff03b40ff81238b52048c10682672a960d5ca9b88bf23420cd42a985192a9630c41ad816b09c65bec0b48177028204ca106c123000e552c2d483d1076a153c0b3820c87a3153c0f44123aa960ee41f585bd25124cecb0880cd0242048c644855307a231e2091c3d102450fae1f58c8d04eb2ffc003839104e90fae003954b03ce0fac1a0c3410bf50fae2d4854f18ca059c1f5942e83cf079c64841ff81da552c1dc81ff050a16f4944933b2c22033409083d707aa2d021ebc3d108210a1618c8109117e4684142851916810a1618c8109117e4684a17800683ff552c17a40ed83fe067414280ed128e0f5a1f2c3d5184d0f5e0ce83d507ad03b60ff819d01da0a12183c42907c907ae67d889b198d03b62d480ed294e52b406281eb053f0f54616428598de0a144a39726850b03b4a56824e83ff07fc14f8b4c83ff001c14294a7295a56b40ff428586ae0e9c003839303da1d14944933b128e0f0409b814105ea0eb414282a1065a0f2c40a87fb060e1becab9841b8bb62642148c54f16a907ae1da86af0ebe230c3f781ea849f5c9c63740ed8b52001c1c8816d049e106ca5294a3029603141d4842d0d5e1d7c46187ef0d5e03b411c8c152dc20a42216cccd185a0a8435387e08837106c127816d097622fc46187bf0fde10a48798091085a03140f5c1eb07ad10b608684148853309c1a98cc6883733fc2a78d02849f0e440b68c7518ba2fe463783e105421364351944d117e230c3df87af111643cc12786c885c3529ca5681ff8292031417081ff0482230c46387ef0f2646f41d7838707960ccc59281eb164507fe5cb854f173107b600380c916822de45cb8b6d16a604241c49737065a21ca064c5a901922cec5bf8b4d04721a8c2a780ed017a2dea064c5a9000e5cdc20d81ff0852090446188c70fde222c3c9838707960cb45a58b390d4a0d9426c954f04720a3436580c90aaa07b2214c007070e5cdc5a38b7316b20cb41e588150fd60d94062854f294a2e6220dc3872e6e0a7420d8241118e1e4c1e58333065a2c9a120c1090481106e35b8b4716662dcc5ac86a70472378c3d844158aaa5caa208c5550a9e2e12055c19d0155101e08e816a87ef11ecad543eb87664e6a1f4c39725c90f760b686cc87b31a0c61f43d7984e153c61443d189c605da1e7ccf50a9e33ca0fdd34503f6191423643c5894221aa1bfccf922c633121b4c48116d5)) (q (ReplayFast.packedGroup 6 0x3c580418f8722063a0f3c3ad051902562d68094839f1634a0c41b981521412039c3bd00e506de0078b10831b0d44a124123873e0882086c00d04bd042e26c803a820b0e7c08240ad8b0e00ea050c00718b1027e125800480f302b41214073867a0b6a033c0050172092c2df87790d6e019c0cf8b4d0f8e1a9c3d28f4300070284001809e80cf001435b85bf0ef2001c1c980b909b2019c053869300f2001412586a721f63d0c8b480d51e063d5c02a803101421e943cc807500e6154c1999437173101e65ac810b00f1019e2df8779000a001c05c824b0d26048c21b84e3021a3cdc4718ef300ce00c485680a100b21e943cc8e7482bb0e1c463879302ba1a4c5b541238906063408488c70f2606dc2aa8b75030e048a0dbcb79030e2db20c6cb530aaa2d3a0c1c18316fd061e1c3815c83070e1c0ae8b7282fb1dcc8b2416581be14a427441639dfa05aa022c04502d5019e03381fa82c31a942ad415d87565d0a0a1d18909e60f12095d36f16c90496978813282373c241638f34821f572c90f40f1acee25d2076c683184903ae27a82d5243d00de08f84170a49005699d9289019a04841e085bd2c2201c40a080a704da05c4075814306ba167405984170af2082c0284005800a4a240668015014e09b41ab85bf006e03ae99d8141078216f4b0895ad25121d140c68171074e106cb0c4037800a4cec94480cd02420f042de9611002a01c40a080b3082e014403881710a4a0d74a5e400581d600dc0028015014e09b43498cdb183a09dc5b740eb81d6001c1c985a7006e001434980ed01e209dcb788bf681e331841ea8c1881db308466f8c69012e086a075c037000a0054136869316e60da4456919f09c100de00a80a7000a00dc003826d01d603b42d5839301e230ecb788c0081e30ecc2d5816d000e0e4c15080f1250a22b48cf81670ebd03c63668c8281db05b46248d1f01e23242075cb43061e2d5201bc00701d6458c45f91a107660a8401b969f000e0e4c00a826d000a4684076816d0f5e08dc3df858702360ee41ad816b02fa05a407d810f024205fc12e809125f9046e61296bb18d903b6b4f8519167d03ae2d38587000a005413680eb02da145413b8c0507b2134423994f10d4e22b441e811b101503ae18c8b58806f169c1788005002a09b41e18007006e458c0e788bf118e06748d087932d3e0cd459f4037865a0a841d5838d0b0e03ac0b6819d006e06dc9748627103a30fc243970081d72d1c5c8828116b102ee196940e814f529406780cd00e20ad2044c5a7037100de0ce80ba800b0d5c00a8125000a03ac01b808907aa3072044c03704d20d5c00a8007024a001407581e9076a0e4c2c38167112a057445f88c306b6468444580a70ea21b8c5078c3309b20ca45d3829b02c210d40f74037802a03ac0028357024a00dc0448c6481d703b4271812a81132184600403784d232440b18b5901da067411e400582ca03ac1ab8015000e04941c98269011200141ea806b182a0d6c2a980a7182d001600a826906ae0494003839301d60594044816d0d6e161c150870122c622fc8d0835320aa1d4c371867909f200dc2a98fb1000a05845d0817b865e1d820b0c35b053656840b0400586b6447439e873f065e00145d0829b03dd02262958587011222fc8d087530ea219e437184f90a32154c59e4165802a09a41ab8125000e0e4c075810b0d6e05948b1855318be1364351840d09c611bc053873722d105962c388bf234241543a986e30cf213e4342855317f5042e2958587011222fc8d087530ea219e437184f90aa62d3a075c16506ae00540928317002a0d5c092816504d2001c0bd80eb053e0d6c053810b0aa630da085c3b1054205b41c9886481d70674085823d01d505ee134831882cb0054602826916b206a40ce8c7506b6154c0538c7e824b16748db94a7049205241a28575019a04942b3820b002e01c4b54416398ea552c648412ba94652941bb812a814f138c02e817d02d2029c090415d8b520a840ae8d0318522dec1c783dc82bb0ec41c3832d02ba1c6c44a415d80d62e6203ccb55192201e463840ed89e608ea01bc00704d200dc076815d0aa6330a0aec553024701ac5b4410b80d62dca076c0eb01da154c61140ed8aa62dd4678816d113503ae1c381ed0aa601ac5c4403784d200dc5a58c6900f2317201bc00704d200dc2c48b59169a03261c381ec806f001c134807d006e2cd4602819d039d01f62a98c6a806f1364b9b838f0b4e03ac0f68b58802b00dc03e83c10b7a584499d81412512097408b819126b6032400a80ed044e0f92076c03704d2032400a83d51871005601b807d078216f4b08933b02824a2412e8015070a045c0c8935b000e09a42c380c92b5a2ffc6408c6318de1a2c19683ab281d032601b807d128e56b41348007029a153c06483c10b7a584499d81412512097400a8385022e50bc37588b311721fe43c9816b06560d749508c2919920b245ea40c98b0631946418c7118020cb4a0c830508e61344345850d27cd01f601b807d01da03241348c45187203d61da831c81db00dc03e80c900520ae40c340c9819209a46468bff1902318c1d9832480fb00dc00380290a9e01f42ab81e880fb00a403e40c98692042a044c31109c22d52041c3ad075e2d62021cb7f22c62d9a01bc043128e020c04480370192) (q (ReplayFast.packedGroup 6 0xd5c56b8a9308e61a0cb1e87730dca15942bd83e70e5209ba044c051077201940948109011222fc28581b68253042c58a8aa501cb1a9c218408980a2042445f91a100b60e7419b83df06560d64353969f15e214f4558405b821222fc8d0810b048e016c18d406580a2003c56b8adb15be0224b4f833701ca22b2023c051001e04a43a29289267616f41e080cd019e0ba40c1859f0072075403288f11192034c9fb89e308da011a0c1d289018a16a404f82ff023504a602881292dfa00e40bdc5bf0ef2042c35b817b162a103c56f417b843e01f603e8ad682ef096c5694175a9222aea094c051013e04a4086413b9582067454841298b7e1de4b4b809e824b2c040ce8aa082372a740ce8afc821b06ac58240eb959a2b245608759157d02c605880eb012e3c9a075cabf07ea0a841d882c081632a441fa92332509027e549819d15a5023606780de81132a4c13b8aba80fb003c5698abb0a6e04ec9424067801e2b6c5808ac9036e0bec57a82390d160c8202dc6af0111014600284030039011e2bc856f083a5c7200ec00500a202e40238297000e0acc02d8067003a4a2499d89470782084c06680cf024200dc0bb820a803b16fc35b8779003a138c03e86a722d2170c80a407d8d6e04d463a401d800a02e4000801d294a16ec11d80d50ada15e41f682b4803b0074002829700ce001c03e84150d4e33ec5e98cff00f6331a033c349077a529c2b880d5055e04a200ec0050172019c271840d029e0794254843b0dde0072033c0a7000a019c2c485bf0ef21adc003839100fa1364353859d01723d0c8b49015234605d406a86791f3601e408f8121032606540b4836f06f215d40d884ac80b701440028007056602e4046928926760f04ad680cd024200dc033819d0b12027c1d6805a813f02c4033408d80ce067400385890d265cdc02dc17b23110146023805b00ce014404692892676251c06280cd019e0ba409085a903750236023805b0d26001400384d9052e019c2df8779011a027ca528215056a18d406280d501f60cac075818f039e28fc5e0409f872213640c192d3079d02362df80470ef2016c35b80510d26019c003839109b213fc0538183011a4b4c67c408d886e011c26c8067013e1abc8b48f0301aa035c7ab8f4300aa00c40408e750f321e743d29239013a02242ac405189b2019c2df84e900a202349448947018a16a40f6408d8b7e1adc3bc812503e101462df800509d2000400382b309b20a5c03380a70d2607bc944933b0b7a0f04acf857d049a03340678141024201c40b896190bb60234158810d010e0144935811b2e72128c51f81750e6e39947c695231f2107be2df84e909b21adc0c18779024b1a9c8b4405b8d26016a023c04700ce001400392892676251c1e095ad056603340678141024200b4070812503de00dc030820b882a33ac2a98cfa83e331ac2aa8c6e83df16a499d812105d24a2406285bf09d206ee0dd81ed849e07bc2a781ed19e907be67981ed834e48cc1a341bb80e205c420993db0811049607084cd000a001c15980670b12067402d803701620eb40bd9186816306742c49189033a21ac0bd87bf075659cc631405b800e019c0ce85892312019c1c8886b03764684b4f805a808f001402380b90d6e019c0b985bf000e0acc0308001024a1de4058807d043e5cd203ec07d18e102c635b8067033a07b480a408981125742023c0070d2602c40f58047294a029c15a8635018a03ec19580eb039e33340ec8cc4808f02c43498067030616fc3bc8046830707ac63a8c6d097e060a044c8bf11861e3c04440b18d26019c00383912e6e02c40ddc067033a21ac43887bf0f2646141e680fb037507b67d8855302cd05761d6815c83d70f8463a83b11999049611d94a3294a16ec05382b50ada15e427d836f06f2033c092802d2d95060e2d488950eba2804084870118b902c62d48067033a162400285c5099a037c07080cd012202c4090970725d105ee0ce815d872221acab48870809f4a2499d824d019e03340a08121005a0d34027827a821f0f2467c40eb99fe31bc1bd8cf280cf00142018005015203ac0338005000e0acc5a6810f16fe4a2499d8947078256b406280cf019a050409085a916f600b416f8b770a9e00dc5bc410f81d62d3403384b481d7161c0338007070e043c944933b128e0f04ad680cd028204842d480eb09b2071c4c58b5081d7033c002802d056603aa087c5a909b207040e38b5881071a0c05d407b854205ea033c005000e02a403384d901062ddc5a6819f0b521f243cd807b2512031417f407b800a02a45a686a70b5211cc2c280070d6e2dfc084837b11862314062878f294e52942608b6716f614c429684250a5e0a84404830903ba01ec6a34083800a02a40418947267604dc94480c52b5a001c0ae956d115a20f43fd822716aa2d2c087842a82bb4a24066933b026e033c06295ad000a02a4003806716a22dac0c396d9102a2e2c0b8818106ba2cb2087c52f1041020e00280a90106001c033810f2ada22b445c919f0f260904013818306162cca087c0050152001c0ae82411721019e23e8005231602e4003806705664a2499d8947078256b40668141024203ae01b8005231607ac0034037823e105c01b8051021e03ac13241eb87260bd42c386a709b2468c33c81e308222e4c2a98b8283d3) (ReplayFast.packedGroup 6 0x6bc210886b02262c32002c007003a00e4002800f000606cc1618b1e8073001c00e800f01162c6c2a7942f163e22e40918793160a09fc8c58acc803b001c04680870e8a16f401c9289003a003c00f809f024a1c5407e94ad01c602ac04d819d152e5b6454f409b81362bb2055ce7108ee54149ae409b85422a6415984c515fe04bc2e086eb278e3e7417c8f7a80d71a0c11f403981360074007801f015647bc01c859d0b0e01ac0a18ada8157161c04d801d011a0894549409b811a00740438a990b7a003c00f8b010e2a03f48f78aff0cfe1084279815905a50076043801c811b014400780b71282462c2de933b003e4a240e180ef009a065438a80fd017e078cae582c4800b4894002408ba3160012044c01f001e027c56d8941295a03ec3368ad0810f29140028087003e1f3456d4087800a007c1ea87cd159101f6a23800e80df076caf8406785422bca032c3b9238d016e276847302da227c3104047a46e0a1c0348192806b48dc03480d8803f001c00780510006007c8c581f30321007e00f80350a9e000c0288aff15b20f545228ac6806b000c99d800f0b3a007c1e085bd0e8a0acc2958051006a23242bd84772af61dcc56983d50aa62b0457d80b904c100d6001852b26760ba494480cd003e003c0288151082e58f42a9888f15f5007e2a78035003d00e60358ad8806b0674043401f80060f042de87450726161c2d3852b001e01445498a9f09b21a9c2ce91a30cf24a2499d80c5003e2a5c464818708e210f200fc15303c60192001c003001e153ca94836f2316511c2d3852b00a2011c01a84cd09c6064c09b801f158e00e4075401f8b0e154c7d883e88007000c2c3805100b605b400f86b70a9e01440d4806715be2b3435382991fc1007e00f918880b72a940fc8a928007016c00186b70a9e05b4028806f0772019c56f86a707aa2b341ce8299066e0f7c57c8359242a0b5cadb406789b21adc1c98587001e0144033810907aa22fc2a991a10ea619e403e8ac703c22b0a03ec39d05320cdc05c951d272609f439b823721ca45bc2718aee80cf13642c3805115b2019c1dc800f00a20e7414c80b92a3a0f7c399814f050501be02885bf160a1de403e8134800714ac00780511532067c3e387a507722a94351847d0d6e2a4c12383d5073a0a6419b80b92a3a000c1ef85350e5a3d0202dc3930b0e014402d806f010f161c17b918880df0704552405b80a20674055806f00b622fa03ec051001e138c2a98afa80df0674007805109c601962a98a9a80b746840078051056d011e007918b016e169c028854f01b600d606281b3158e2b641678b1a801f011c02d814d00a2042c00385a9001e02b401a85c510d2467c084844e80b7001c023800f00b602243b98fe6808f003c0288007008e0144003800f070e02b42d4810b038e00d2023cafd09de07a201ac2e515ad007e434919f003e0424582815d1549007e438879310d60e4c5698a9301e22b7a007c047006a0f0c003806502e6067c3e39211029a014414c80ad0216019c0078b150d5e0fa4562400f80a20a64085800f015a019c2d4801f07265bc417e4067957607fc56f401f80a20a641ab810b0536022c27f859f2052007c0ab809101ae03442b98129010e4db41fd952100da0bb44ab85de80cb011c01a800700b70a64028805b0426019456b83d51589019634a810b0d0605f202dc29900a2003c0328ad71622016c58a406580a2042c03280e5048d00d60468007006a019c028800f00fa0144086810b001e01bc0c88227160101be1c98051001e06e4a3880c280cf00d40468047251215f406680cf03a900d6003808d008e019c028800f006a01bc03ec17b162101be0288177070e003c10885c325a20bf201ac05106ae003c07c80b51ea60a5c01a80f70ad602c4062844703324b7c1de88f080cf001c046804700a25bf40bb829d0b7e00e4033807d018203d4b9b87790b2608e4345828100de38fc242809a821b003c10840f796022c5c17d87cf156900d65878afd006a1f3c55840f5959a2b040648abe81832c5457e80c915e101f603e8ade811b001c046805103050236028809f023603d40864047808e02340608007029a014400785a905fa0e4c07b8adb2de206da07bc39302f6153cb788ad881830234023800700a2003c2d483b90b7e0224944933b018a033406780c101ee064456d8aa1036e151456440f787720e74acc830d07bd03062d185bd0e8a11ec1fb88c9080203dc27e408d808e0144007808d01824a2499d80cf02ea06440cacac907aa2b6a0c8c54f15b20f54563417581f206e40778175018505ee2a78b0e82eb064407c83a5048a11841f840c38b7a0872060c5bf0ef2014400786b701822b6c10f8b1e818301442df87790d6e0304061817b059a05dc25983d302e9030e02880b50162031406c40c195ae087c58a40b18a9e2c6c1bd8ad8811b014400781250b7e03042a7819d153d011e028800706ae16fc02383b9021602c4b7e9029003e4bcc4f581570122023406785bd09d24db435b806d06b21cdc045846b07f6030c0948b150d5e2b141df8ab082530e4c24640c395ae0a4c55d40b1808e0224094933b026e4a2406680c50b7a01441ab800f2c7a1dcc372959f11e254741f3903520de1bec39780c303a20cac34d820501622ac2094c0890b7a4cec028800f0216)))) (q (q (ReplayFast.packedGroup 6 0x307a089c003187904360018c2a8217000c55b410780062efa07bc003176103d60018ba881e7000c5eb40f180062d12076c00316f903ae0018b9a81cf000c5c340e580062e3a071c00316c503660018b948193000c5f940c780062fa2060c00317c102fe0018b568177000c64740b1800631ca056c0031a0902ae0018c92813f000c625409b8006345a044c0031a15021e0018cae8107000c63e407b800630d202dc4451dad00de35385ad0b1e016a01ac6170f550056001805118e634043498ccb16fa1654652839102da015c01a83c126764a242de96110282031412e8015005a000c2d68057194a0bfc67b803700c233f42a88cee806b000c6398d011a0a1de42d786a51136001cb78807b18561b8c67b8bd70172556435b8cef006a0222028c00300a24cec94480cd0242031417481410b7a0f04b08801f2b5a555402b808316c632f405082270d3232d460880b3006e018465c8551195d020e001838d26764a240668121018a050409b85bd07825844ad6959f2aaa015c00a802d01c21334041832b06ba586434d83cb1122205440d888b0d9619540438409006e13a2043c00302f1020e001955502e21804b36889124023d2a00ac00326764a240a095ad2b3e0f043a28057002a0e9c20d89e32c3205ac119908101f659b45e581cf17dd019e0018c1f0e02311a032c003188e300cae88c4a80a3007c027c7790006015c013c0032d265a5200fc01f0e8a50fc21987710b32165c2e984e7004e01441e0933b251254cc81a82132af6050406987130dba4ac42f2867507060e9c04d827b1e5e06d422e804f065632a40c78d0680a3007c3b885d309ce50fc2cb859908661d141e0933b2a6640d4109957b02821c4c36e85c12562179433a841907060e9c04d8f2f009e1aec1138c78804f007c3b8943f0b2e174c273859900a2009c5c64051803e1dc42e984e708661d141e0933b2a6640d4109957b02821c4c36e92b10cea0e0c1d3809b1e5e013c1138b4e804f2e042a88b8a803f009c02880650ed6471445c8793116a1f9c342859500ce007c0c3869319bd019e65b854918b501960138051075e0b2a028c065075e01445b086850d262dbc5aa8239064101963b5806480a31dac3498050804f019c0438027197e020c6244027804e599c2ca88bf23420ffc3b58c3a804f0e2c3b58167013e16c404d8026813f315c0638cb2804f0ebc3af88c70f26009c5d796f117cd02262129158810f019c1c580870112027c2ca86930ed65cdc61083d90175027e03380870112020e04d86932e6e1dac1c58595013e321c0418c68813f1a4c3b585b7044e337c5f586a72db2061c68e881b0b2e4c0c4458827099a0ca4686409b835a1a4c3a682972dc20d7403e814102661804b1d969881131dac62d8227196d021e03380870ed61a4c1d7936f117e468404481a701923062044c3af26de0ebc45f88c723421e4cab6942f004e03243b5869319b201f45e240878ed616bc1c580890d6e021a044cc0b2de22fd2043c38b0ed616dc0d686932cce1a8c45f91a12ada326438082ad06962ee4195874d052e5b8403e90f9028247f4300813280fb06b43a682972dc203bc08f802d0a1d019e3b5806716aa089c5c640678ed61a4c02880659722089c5ac40518b5e00e41c380512ada5bc4456960b169501460648b6a80732d7c2338b48803f22dc3c888b50fce0e2404b825702fe0afc079401d83a60022007c003182250bc6214007ac1a1d42002c68501d9000e0018005033a014400e8007152612940018005033a001c028801f15420d5c54a94ad030e2a5a003c007001e462c00f805100ca00e40eb81948073003c2d0918b016e00742d5801f00a22b6458b8ac70b7600e2032c01d00a2000c00283c3285e1bac45688b3233e1fe408480888073021c226401d803e003c0288003000a067400e8aa5163e01044a081d7295a2bac07d8b1b15f20f6c0e74005800a00e400f807d00a20e640338195295a2a04062806515762b4426c809e80cb01440028039003e019c0ca806502aa003c540807d021222fc8d094f10cf2078c0008007285e0ed406285bb07aa2b1c26c811506d9019e0028039003e01f40288007001e0e640b680b9073a0a6419b806715b62b44a268a8109b20ecc15088bf018a59e444e4067800a547414c83b9073a0f7c1ac8733066e003c05c807d00a200e40038357073205b41da8109117e4684a78942f0cf2480c13e9395046e572c3d7948100cd00160288003007205cc003801f024a52b457682a115a601f42d58357001e0e640b6801d09761b3445f813b23424154a1786e315fe1adc279859d0cee001203ec01d00a2007c58f94ad15f22c141dc8adf0d6e0f543538acd073a0a641ef8359242a1244adb403980a200e404d807c813f1a141b1409b86ae161c00e8a93020e2a94003800f003e2a840848065117e4684a178751153e1b8c2ce853e80fb00e40288a98807301f404d800f000e014400f803915a5026e007918b003a0a7c63a408d8d0a08e407388be811701a4036936c810f031416740058972107a001c003003e014456d8087000a2a4c2c4801d15be1a8c26c853b07e5021e003800300a22b4c1c3801d04a9000e25a800280732c0408481d7117e275457f4005aa96048a001c01d000a003c0288aa5003a001c8f78b1b0b3a161c0018b1f0b52) (q (ReplayFast.packedGroup 6 0x46c4a38051031a065c0cc80c1026e03140c0408982760e643bc809b0d4a026c1d886b7021243ec46382970f2607dc06040198032014c08d4019811a039ca5680190276089c08d82690111023604383bd02e6023409d811b29460142046c59502da58f419b809b00f60ed4046810882cf4a24062802501ce05c41d88699148a01ea07dd2eb25120ef401cc76b005602540bf85b1007233a43418540807300ac04a817f0b62042446387930376333c0b38039030e2f6c6848ca9007617dca46874d1a0e13b407d41bb844e00aa0dbcce9034e2dd20bfccf1044e3432017c1ad0b6e166c017811704ba113207dc0fb035a02540158051071a00f406692eb06f205fc1138b8082ff22fc3df88c502da163c404838102fd06960d28655036706b4987835d0e9a18d43b59237069a3ea4118931725b21cfa0d2c0af0cb202f40b7c76b005605bc1138bea82df1dac015930f0b62599c4638793044e2f140c3803917722f9c2fb855117c902f6987809500561a9c0f58bd917821dac5e884cb03b202f45ea40afa61e025401580af03d633c42d8876b19d2134c3419328815f00ac057876b261e089c0b3cd0d199e0cc4b6f40af80561dac1138bda812f135c8f24095812a094404b40a3a08e102a04bc0952a9600ea04ac5b7012a1dd424984892af6174432385e5042e0f8c837805b0b82199c01d835b0e8502563c086b72a9a031401283b90056011c3bb87a90ba2547404a8097014602bc6178551187102be35285af0459028e35286950d0645d204bc69501461a9c8a780af21de03540b38ef922c2025c2208d0c82cf10945c440af884a30da04bc09721de034479d40958d2a1adc0b3831322e901ae2db87ca80b71dc485b402b833600a60d9805b00560254014876b16b2321c057806b18fd02be27388270ba615b4111409580b600ac0d981ad0ed6321c2698473012a31fc27394a925ce0fec0d28b58812b1544648402b8ed600ac0578c832a9652940148c6d012a2d42057c6a3261e31840d996d1117e46842a88c7709ce4b9c2e98b5129e20e64a178679015e314c0098777175a0c7c636402b836606b4987858b036e134c35185b108e606ec63284ed02de0f8462e936f292222fc5fb87f5005605b45a5416fa61e00945a5839902dd06eeaa594a507c203141b641b780b61adc1d98d53036e08bcaa641b78d46134c1d981b3036e31c411794a4836f11cc2d8858b09960d8463584e71c4506ce02d930f0ed606cc2cb80a704da1ea441385f7003e31746368c750d4631ac2658c7083671dac02d930f191a318c64083b30b221a0ca2681d9117e03148d0954d2d8231ba02dc05b036616dc3b88217216e31e20d9c1b300b613b43b8943f0b8e085c3b585d30b022d3c63b82130b5a05b43418473263a507463541b380b6251c10b8c7a80b7016c4a385b70ee2174485b8c830aa2320202dc05b0d06251c99d82e90b6e1dc485b90352af6322433781c880b711f421b933b128e0ba427f83fd0d061dc481a957b0bca19bc20c805b225101ae26d83fd00d50256b3388c30f1e22fc8d086a3019a033c06285b70366320c04a8c7709ce4c0c640942f007601246294039acce22fc46391a10f2600e4b3388bf234255b44638793071a06cc950832b0c6a00ea0d9d4ad18c200ec05386e919021d246294039aada00e40d98b50807352b40db80390dd200ea0dbc38d254255b4196942f00762dac1538cd8807300e40d9c029007506c634281b100a6063a0d8d30f03371dac01d4185aea20732078ca910362552c59d80f1261e2ce40c5832d070e06145a383b3079646340cd41b1968603c4987818b030a0a8c45f91a1285e2d043d481b11675062e0c58b3b033622fc8d081b1aada2cfc3b580f083370614b338b4683172cdc078877707c506160c580f1030a553406284930d361bd417587a906062d0c59b8b41167e0e4c37593ef0b5a0dd20c5cb3d01e206143ba83c11522528caa28b430aa22d020c2cb3b152203c42db83c103320314a518b430ee250fc81a85d30b321a6c2668b3f08e616b4263956f107d05be96a84cd250503661cb8753238a163406c4105853603dc14c805703061a1401280bf02de0ee48e288ad116a467c4458185031602ac0d4944d26de4784363817b06ce1bec12492f7007e152c10781052229062e1758056830b0bac35b416f869e015a082c5e3276d02be342868317f9028e34283d8804b0064aa58105007500661cf8019033605bc0c5856b2c5e03541db40198032028c9b68025019e00bc0c240a38032028c05781210309068e35b81a9033e1a546ad4185a88e00ea00cc3b9073e06140c5856b2c5e065c0668019022e23c20b7c1a3073e09240cd8185031615acb1780cd02de015c070419b873e02bc0518229033506be028835e8357067c34a90e68007000c2da41a980065a4a0d0c0030a85015e00180568077000c01d419f80061ff20cec0032bb5065600196268323000caaa418f80062b2a0c1c003180505f60018adc82f7000c633417980062dc20bbc003193505d60018cdc82e3000c66a415d8006332a0acc00319cd055e0018b1882ab000c6234153800634020a7c003034105360018b028287000c67b413b800633ba09ac00315d104be0018cc08253000c58e412580062bda091c0031641047e0018aa28237000c58541158006) (ReplayFast.packedGroup 6 0x80c31d403788920062016c19b005300fc00284e70ba600dc9b5803905324c3c0d6876b104e00a42b68217005a088c02881eb0d4e00f467a8d030d06134ca1c403d807a0f1c8f1837e807b07ac341803d16fe134c2d69328807b0e64229402d86aa05ac203816901de00f412e802d091500fe02b8005086e0a5c14c824b00a60d540b5840702d2011c090945b0ef206a435b807f014a42fc781911f1e86081c02c80f3044e03da01cc00500d606fc02b40378ade48ea01ac3ef2615006e00d945a803f010401d400b803e0f042de93770e8a010c30d8667001655cc94480cd09d200d401c80032d22126c24a8273119100d624e8034803f4ec4918853900da2154ab9400380261c5c04c83c10006007c02b9269007d007e009956300061cdc1e085bd26ee0a2c00c84d70132030c42a8717000a00dc96b801f21b613a405c8131048a41648ce403781865ba400f90df0d0a063a001c01900260264061885500060cfc01b400380260a2c00c84d70132030c42a8717078200bc02b8213007e145c93084432a02000c222845b0d0a4532015c04b0385007e21281288027007c02b801903521adc00990eb08b63ae2009c6b7035200ac00f8057009a004c870404d811648f2009c019003e015c21180128057007c02740278ef2009a008c2ef246a4c4403c80110205007e002801f0d46048a00fc019003e0ee401282d10062041401584d70d0a0fa48f2855f2a9e03aa018c39b0fad00ae26b8105053203d404f83291176042200fc00500321de435b804d0082007c0c7802b012e03b2015c0970e8e03aa00fc47d0d6e1de405c8f4300561de426b916904960a5c06a8f571e06020402a8031013a1e8c09f80cb029a048c0858659003d013627484d722d100ae3bc90fa800b001400c802b049a00e43b98049878251fc02b82bc8073011c0b5803906aa54cc02b872f005d011e94480cd04a6251c08e8117002900e60b5873706aa00de02b802e80570064002802b2a96052ca52823b0ef206a435b80cf019a13ec00b8f03080a11448a0402b8032001401583b9008e00dc01c82e30282051c1dc91df05320b441cd835b02d6047401e825d033215ac2ba804901b6023c274837d009a0b9cb219644809b1cc49f8834c80930a6405980d7034500e6002802b07721a4c1ad8019008e009402b9363070a0dcc1ce80390e9a5b840778147009204cc12e816480930134025834d0456197c915401383521adc009403980ae058c0d486b705ae00e40ca90cb2076378c8428201020e074c07a4039830603dc1df80a0806f51fc02b931c805700640028779005600540548269033e1a5427484d722c900ae002877900320d54015816b237205a4077811d028e0a1c090825d0166142491693f101fd00ae002877906aa00642748dfd050e05a200fc4d72cce22ec8c14013a1c2111475c400580320254002802b00261adc3b581ad007200dc02f923700924bb403b80d70f66007c1aa9065069a49a403d86a72256111476c407b88a210e47738ea10512396203bc05f00924bac3b580390ba64b9c00f835520ca036c22590fd0e62592a024c1ad019a03549738049003d017ea52823b01aa016e2b692c6806f0254002876b007206b400c8037247a4184021d1a908a21114869403984da029c2fb801e806f00640028013034a1dac0d6930f036614440b781f51f5240da009d751002500beb5e844508b64372002c0052ea2001400c8013a512033499d8121261e567c12683c10b6e016c3b8876d2a6655ec2e985e5042610641a688070932012c3a640058026025401585b70ed600bc0a5928b2dc21a9c14e8695000a43ba017c76b002606b404a802b00321a9c35b92370d2a00148a784451df1004e3b581ad003200bc009933b049a050401687710ba6084c0518508802700640d2809500561a9c9b5930f0026221c444919f2342043c01b969f034e1ba45ad40138032069401586a709ae1b143418019034a025426b802f021e22fc8d0809500561a9c36283290cf21a0c05e8013078d00de08784db0d061b1444491a1034e010c5bd402fa6d64c3c04a802b0b6e006498184cd0e3a07ac35385f700fa02f419488871112467c8d0810f2d3e069c0954019803200ac04a8039251203140178037128e33b42d6805f26d65d446748347107e46840db405f803200e404a802f006e251c67685ad00564c3c66183b10d4e4a240628c2325ea1fb43f891a1107618846748269238a2dd201bc019006e166401c84e5271d00de00c8095005e33a400c8095005e00e494480c5005616dc0c2805b0dea2dd4675803719d900e601c802f803200bc0cd4039803202540158cf1076a00e41de92eb018a017c3b58018807300e400c405f83b233a2017c019005e251c0a596e1015d00be00c81ad012a017c057874d2dc203bc017801f007a033407d405f835a171c9448077003d016602c803100be39d200cc083003205c41d8808901ce009409d808d00f608e43428321010e2ae408d408d8112039c054811a8113006404481670136042445f91a1238a01ec1ce829926c6046a044c39902da00640b883b10276022403d82390012471445687eb112604f404d82f30b7a492ca9c4089827600640b880892b3e0234198832d023603040c68086811b04ec00c81710112567c1e085bd073205cc1d883cb102a))) (q (ReplayFast.packedGroup 6 0x14013802f003900de9f8816a803700b404280de8033006c00c803721a5006e86d801b21a900063c08000807b148c0004007800e000201ac035000100e602d8000805b00b400040338ed60002018d30b000100be2d980008057165c00040298ba60002013c5cd000100962cd800080471664000400988d6002200ac0050c86147a009c0e1000b0014008c19b000100160028015002600042db81bd0021007e00084e509ce001401d40118cca004200ec42701bd0046000800506ba0042007c00f176a2f040e78bd2803310fc00c401b8872006200ac0950001004e00d829c8023139c0b4816b001611bc98b80e8801f2f4c59481011769003602280e0801711b4014801880130d3400c400789ce00b402280de80071ddc0064001800e0034000810d0d0a0e5c0588003251202b42d881608007003400380b10d4e000408680c50006054c00485ad045a02b2001c00d000e02c4000810d000609e4a5680ed062a0572004d33b019e0334003800d0006000400480ed00820e8c0a182bb09a6034406981aa8013001c00681530b5a033c08c80c501620004086854502860334062800d000e02c43538001021a1a143c591c50d32133426b88b5076204ec445815d0d8e054432a84ae800f002c00783ad0022001c8e288ad233e002409495d10126048a004c00d00060014009800f000e00448e288b50fce20940da88ad0fd60eb4004832b0472000401381a9053a01bc0f34007802216540b9800b071a000c006800102aa00543bc809f007e06c408a818f055a0d2c003800501ea0cacb4d40158002000c006818f0027011cb8940118002000c0078013002a1a141c6801102f200740758893115a047c0df80d8803b004400e80e50002000c00783ad002a1a141c69289018a1a9c1b2878b0fda133426b920d23420064a2280d90122017200ec227001d00460088002802b0acc0c5801195720042009c00300a6004600f811e801f000c00780bf157205f2007c00b017600040c18003001a4714456919f001e00240be832b00a605ec8b180ab008e05aa007c0030322014c0be400b80161a1400186e904f20e3408f817d02da16548e283ad0472503c456813d0fd652b4092889305e6048c0c481e68017000c3748001031d000e000800b031e1a14005800d000605340be8135295a0eb411c83210249002e0018057001a251c0134003801e00340018015072e05f408f8135029a0eb40b6801c8007003c005800300ae09a44a080b726764a240e180c511e2038410c80c2801f002c0068001001e09a40c7400f821a01440c7400380ae000a005c0010d2a067c02b800d0076001400a8fdf086e3adc0b9814f0f921e6c01383c10b7a56b4023933b05d258444378f8121be420c019806300e90006000801b0007003401340018002006c005800f03720e9405a800308be4d7c07e400f8002003401d8947008e5c4c00a400b800256b401d4003805603e2000c01b0172000400680230299000600d80b900460e3400880c5019a003c2ca817d0d4e009426684e32346000400c8013049a19e41e085bd267600bc0948551084a055c870859d0016000c464863f092a1872017c13702b609cc0929691052a042a012c01b27a5004606e928909c6004a007d18b003602e4011811e8017176c1e080b900360034958800f03960064008800b005d000e25b80990232030c31f83390005008e0308004801f02e427181ca801b00f4006800f007200f4021400f807a00c2006c03d002600941dc8031295a0cdc03280f10b2a00fc45f8399033e468427187510dc60d0c0fe800f07360b44154942300e6598c1739593025a00342f28022807f0194a4f80f0807b1dcc17580572a3a09c4024818f004a00fc05f803d05d6012c3b9906e80971a1408280f70ee6077a01fd289018a0bac35380570d0a0e5c012878b099a00fc1d88179238a22d43f392a9288900fe342839704721a641b280e30fda4684b57815e80630ee40d4804302da0e640188685238a22b48cf803f0212065411c8159289244ec06482d1025d00c6018810503060e749b1817c80631adc0d483b90062027c00d839d07be0d6416b81a1210900c6021839900260ee42d881092de222fc46191a10fde53c433c803105a20a6c1ac866507be08d4119839d23f6409419381128063065435b81a900260ee416b804d009604540188174809b03d40638031803602e409884e300622382025c3b903ba4214146828f00360dac0628a810326019c09b94608087009407580bf0b62010c078801b073a4d8c08f4043872e1a140b0403f82f65134055403d85d64a240628177062a028201cd1c5115a467c01c80530676041408481228073015c8e288ad233e0ee41a183b700720dc408491e10df60c8c0a4817c8073015c1a18013025e02ac8e288b50fce209410481b5054a0322016c4e701c100a6014845708aa10fc77140298886116c2229144803700b402b8029052e0a6400d9289267616f40628137029a05f4085838d052a049c092402188de112c00c401b805a0a64014801b00ae0a5c0a6817d023e048c1c68109286e22fc0ce91a1286604e200dc02d053206a435b87791c96015c1d08029052e092c020960f1ea602d407c811104f20714135856b00420eec0ce801b2c8e447c85f80db1e06456416e82d909d245fc83b84370c26) (q (ReplayFast.packedGroup 3 0x6c0098021001656140348017000600441ae835506921cb400481af028a00d2004c01f00260084003835506ba4e54006800501be002c034834903f640dc000801f000e0d241aa835d000a037c006802d0026002c010958500060044195800e80070034002801f0026006c06f800b00d200e4014800700e21ccc01e400186b6000c00080132a960022003c005000e0032009c00d003e001400387370051004600f8025016e00c400840098e821d0c93a8037001100461fc91c8801b007c00280df002a007c0098019003a002c01480050e6e003400840198056008ca044015803e001400c801f002a007c010401d803e) (ReplayFast.packedGroup 0 0x3300760004002801f001a00b400380df0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37718 : (runProg 6 (evenMask 217) (s37718,get4 s37718 0) p37718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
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
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h87 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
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
  have good : Claims4 f s37718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R Z7455 u80 80),(R u1 Z3 1)⟩,⟨Z991,Z4476,Z991,Z991⟩,⟨Z1730,(R Z5425 u87 87),Z1730,Z1730⟩,⟨Z2522,Z6536,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R Z7572 u24 24),(R u1 Z195 1)⟩,⟨Z1147,Z4676,Z1147,Z1147⟩,⟨Z1936,(R Z5552 u87 87),Z1936,Z1936⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6790 u68 68) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z478,(R Z4096 u12 12),Z7695,Z478⟩,⟨Z1380,(R Z5006 u12 12),Z1380,Z1380⟩,⟨(R u44 Z2138 44),Z5738,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3018,(R Z6878 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z714,Z4294,(R Z7851 u64 64),Z714⟩,⟨(R u93 Z1497 93),Z5148,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6216,Z2329,Z2329⟩,⟨Z3321,(R Z7233 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7491,(R u65 Z27 65)⟩,⟨Z1024,Z4520,Z1024,Z1024⟩,⟨Z1763,Z5453,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3855,Z7601,(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),(R Z4915 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5601,Z1967,Z1967⟩,⟨(R u56 Z2792 56),(R Z6809 u68 68),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z501,Z4138,Z7730,Z501⟩,⟨Z1408,(R Z5050 u12 12),Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z5810,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,Z6962,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u15 15),Z4344,(R (R (R Z799 u8 8) u12 12) u15 15),(R (R (R Z799 u8 8) u12 12) u15 15)⟩,⟨(R u93 Z1531 93),Z5317,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6344 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R Z7293 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7512,(R u1 Z44 1)⟩,⟨Z1065,Z4563,Z1065,Z1065⟩,⟨Z1825,Z5488,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3883,Z7630,Z293⟩,⟨Z1322,(R Z4955 u12 12),Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z5646,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2846 56),(R Z6829 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u79 Z539 79),Z4164,(R Z7765 u64 64),(R u79 Z539 79)⟩,⟨Z1445,Z5095,Z1445,Z1445⟩,⟨Z2235,(R Z6000 u68 68),Z2235,Z2235⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7032,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z906,(R Z4384 u87 87),Z906,Z906⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5352,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u44 Z2442 44),(R Z6404 u24 24),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3456,(R Z7402 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,Z7542,(R u1 Z103 1)⟩,⟨Z1124,Z4602,Z1124,Z1124⟩,⟨Z1850,(R Z5523 u87 87),Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z6753 u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R Z4068 u12 12) u87 87),(R Z7656 u24 24),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1351,(R Z4979 u12 12),Z1351,Z1351⟩,⟨Z2067,Z5687,Z2067,Z2067⟩,⟨Z2942,(R Z6848 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4264,Z7808,(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1468 29),Z5121,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6088,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3237 u61 61),(R Z7197 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z944,Z4434,Z944,Z944⟩,⟨Z1654,Z5377,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6476 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(R (R Z7430 u24 24) u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z7466 u80 80),(R u1 Z11 1)⟩,⟨Z998,Z4492,Z998,Z998⟩,⟨Z1736,Z5433,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R Z7576 u24 24),(R u65 Z227 65)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨Z1943,(R Z5566 u87 87),Z1943,Z1943⟩,⟨(R u62 Z2751 62),(R (R Z6794 u24 24) u68 68),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4103 u12 12),Z7702,(R Z485 u12 12)⟩,⟨Z1386,(R Z5015 u12 12),Z1386,Z1386⟩,⟨(R u44 Z2148 44),Z5755,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3023 u60 60),Z6909,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4312,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5156,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z6232 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z7246,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7496,(R u65 Z31 65)⟩,⟨Z1033,Z4530,Z1033,Z1033⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6624,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3866,Z7607,Z281⟩,⟨(R u93 Z1281 93),(R (R Z4938 u12 12) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z5608,Z1973,Z1973⟩,⟨(R u39 Z2801 39),(R Z6815 u68 68),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z4144,Z7736,Z505⟩,⟨Z1412,Z5077,Z1412,Z1412⟩,⟨(R Z2188 u108 108),Z5938,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),Z6983,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4350,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6356 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3376,Z7312,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,Z7517,(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),Z4568,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u44 Z1829 44),Z5498,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),(R Z6697 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z319 39),(R Z3899 u12 12),(R Z7638 u24 24),(R u39 Z319 39)⟩,⟨Z1329,(R Z4960 u12 12),Z1329,Z1329⟩,⟨(R u39 Z2002 39),Z5657,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6835 u68 68),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z4170,Z7772,(R u79 Z544 79)⟩,⟨(R u124 Z1449 124),(R Z5102 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2239 u108 108),(R Z6016 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7087,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z921,(R Z4403 u87 87),Z921,Z921⟩,⟨(R Z1627 u24 24),Z5357,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2475,Z6420,Z2475,Z2475⟩,⟨Z3471,(R (R Z7410 u64 64) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7552,(R u65 Z127 65)⟩,⟨Z1133,Z4619,Z1133,Z1133⟩,⟨(R Z1867 u68 68),(R Z5531 u87 87),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2681,(R Z6762 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),(R Z4075 u12 12),(R Z7663 u24 24),(R u1 Z420 1)⟩,⟨Z1356,(R Z4986 u12 12),Z1356,Z1356⟩,⟨(R (R Z2077 u103 103) u120 120),Z5708,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u62 Z2964 62),(R Z6853 u68 68),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4273,(R Z7814 u64 64),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5128,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6128,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3259,Z7202,Z3259,Z3259⟩⟩,⟨⟨Z958,Z4447,Z958,Z958⟩,⟨(R Z1658 u80 80),Z5385,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6485 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3533,(R Z7434 u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7482 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z1005,Z4510,Z1005,Z1005⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6572,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3842,Z7583,Z247⟩,⟨(R Z1172 u24 24),(R Z4906 u12 12),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,(R Z5576 u87 87),Z1949,Z1949⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6798 u68 68),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z491,(R Z4120 u12 12),(R Z7711 u64 64),Z491⟩,⟨Z1394,(R Z5023 u12 12),Z1394,Z1394⟩,⟨Z2156,Z5769,Z2156,Z2156⟩,⟨(R u124 Z3029 124),(R Z6936 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4320,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1506 29),Z5164,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6276,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨(R Z1039 u68 68),Z4535,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1814 u103 103),Z5466,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3875,(R Z7622 u64 64),(R u72 Z285 72)⟩,⟨Z1304,(R Z4943 u12 12),Z1304,Z1304⟩,⟨(R u39 Z1978 39),Z5616,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6819 u24 24) u68 68),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z509,Z4150,(R Z7740 u64 64),Z509⟩,⟨Z1418,Z5083,Z1418,Z1418⟩,⟨(R u44 Z2198 44),(R Z5964 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3089 124),Z7004,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4367,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5335 u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6372,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3410,(R Z7361 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3725,(R Z7521 u64 64),(R Z87 u68 68)⟩,⟨Z1112,Z4587,Z1112,Z1112⟩,⟨(R u44 Z1833 44),(R Z5511 u87 87),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4052 u12 12),(R (R Z7642 u24 24) u64 64),(R u72 Z382 72)⟩,⟨Z1341,(R (R Z4967 u12 12) u87 87),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z5665,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2902 49),(R Z6839 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z548,Z4187,Z7789,Z548⟩,⟨Z1453,(R Z5106 u87 87),Z1453,Z1453⟩,⟨(R u44 Z2244 44),Z6036,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7163,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z930,(R Z4420 u87 87),Z930,Z930⟩,⟨(R (R Z1631 u24 24) u64 64),Z5364,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z6440,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3495,(R Z7415 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,(R Z7560 u64 64),(R Z139 u68 68)⟩,⟨Z1138,Z4654,Z1138,Z1138⟩,⟨Z1871,(R Z5536 u87 87),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R (R Z6780 u68 68) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4082 u12 12),(R Z7679 u24 24),(R u65 Z440 65)⟩,⟨Z1360,(R Z4993 u12 12),Z1360,Z1360⟩,⟨Z2107,Z5716,Z2107,Z2107⟩,⟨(R u124 Z2976 124),(R Z6859 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4277,Z7843,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),Z5133,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3296 124),Z7212,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z971,Z4452,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5407,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6500,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,(R Z7442 u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7487 u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z1017,Z4515,Z1017,Z1017⟩,⟨Z1759,Z5445,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6592,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3848,(R Z7587 u64 64),(R Z268 u8 8)⟩,⟨(R u72 Z1241 72),(R Z4910 u12 12),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6805 u64 64) u68 68),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z497,Z4132,(R Z7726 u64 64),Z497⟩,⟨Z1402,(R Z5037 u12 12),Z1402,Z1402⟩,⟨Z2179,Z5796,Z2179,Z2179⟩,⟨(R u124 Z3033 124),(R Z6944 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4332,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5182,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2357 109),(R Z6312 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7507 u24 24),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1820 44),Z5474,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3879,(R Z7626 u64 64),(R u72 Z289 72)⟩,⟨Z1315,(R Z4951 u12 12),Z1315,Z1315⟩,⟨(R u39 Z1986 39),Z5633,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z6825 u24 24) u68 68),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4155,Z7754,(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5090,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2229,(R (R Z5984 u24 24) u68 68),Z2229,Z2229⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7022,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z897,(R Z4378 u87 87),Z897,Z897⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5343,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2420 109),Z6392,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R Z7398 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,Z7531,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4596,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,(R Z5516 u87 87),Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R Z6739 u68 68),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R Z4064 u12 12),(R (R Z7651 u24 24) u64 64),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1347,(R (R Z4972 u12 12) u87 87),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5673,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),(R Z6844 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4258 u87 87),(R Z7793 u64 64),(R u79 Z556 79)⟩,⟨(R u124 Z1457 124),(R Z5114 u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6068,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7188 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z934,Z4426,Z934,Z934⟩,⟨Z1645,Z5372,Z1645,Z1645⟩,⟨(R u49 Z2492 49),(R Z6456 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,(R (R Z7422 u64 64) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3774,(R Z7565 u64 64),(R Z165 u12 12)⟩,⟨Z1143,Z4671,Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R Z5544 u87 87),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6784 u68 68) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z455 u77 77),(R Z4087 u12 12),(R Z7683 u24 24),(R Z455 u77 77)⟩,⟨Z1369,(R Z5001 u12 12),Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5724,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),(R Z6874 u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z692,Z4288,(R Z7847 u64 64),Z692⟩,⟨(R u93 Z1490 93),Z5141,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6196,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7218,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z985 u87 87),Z4470,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5420 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6524,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7448 u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R Z7459 u80 80),(R u1 Z4 1)⟩,⟨Z992,Z4478,Z992,Z992⟩,⟨Z1733,(R Z5426 u87 87),Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6540,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R Z7573 u24 24),(R u1 Z200 1)⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨Z1937,(R Z5553 u87 87),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z6791 u68 68) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4098 u12 12),(R Z7696 u64 64),(R Z480 u12 12)⟩,⟨Z1381,(R Z5007 u12 12),Z1381,Z1381⟩,⟨(R u44 Z2139 44),Z5742,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3020 u60 60),(R (R Z6880 u64 64) u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z715,Z4296,Z715,Z715⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5150,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),Z6220,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,Z7238,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7492,(R u65 Z28 65)⟩,⟨Z1026,Z4526,Z1026,Z1026⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6613,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3856,Z7602,(R u72 Z275 72)⟩,⟨(R u29 Z1266 29),(R Z4916 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6812 u68 68),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z502,Z4140,(R Z7731 u64 64),Z502⟩,⟨Z1409,Z5073,Z1409,Z1409⟩,⟨(R Z2185 u108 108),Z5842,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z6969,Z3051,Z3051⟩⟩,⟨⟨Z830,Z4346,Z830,Z830⟩,⟨(R u93 Z1532 93),Z5318,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),(R (R Z6345 u64 64) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3372,(R Z7298 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7513,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4564,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1826 44),Z5489,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3884,(R Z7633 u24 24),Z298⟩,⟨Z1323,(R Z4956 u12 12),Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z5653,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2852 56),(R Z6830 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z541,Z4166,(R Z7767 u64 64),Z541⟩,⟨(R u124 Z1446 124),Z5096,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2236 u108 108),(R Z6008 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7033 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z907,(R Z4394 u87 87),Z907,Z907⟩,⟨Z1606,Z5353,Z1606,Z1606⟩,⟨(R u44 Z2453 44),Z6408,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3458,(R Z7405 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7543,(R u1 Z104 1)⟩,⟨Z1127,Z4603,Z1127,Z1127⟩,⟨Z1856,(R Z5525 u87 87),Z1856,Z1856⟩,⟨(R u124 Z2669 124),(R Z6754 u68 68),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z406,(R Z4070 u12 12),(R (R Z7659 u24 24) u64 64),Z406⟩,⟨Z1353,(R Z4980 u12 12),Z1353,Z1353⟩,⟨(R u72 Z2069 72),Z5688,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2946,(R Z6850 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4266,Z7810,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5122,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3254,(R Z7199 u80 80),Z3254,Z3254⟩⟩,⟨⟨Z945,Z4436,Z945,Z945⟩,⟨(R Z1655 u80 80),Z5381,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R Z6477 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,(R (R Z7431 u24 24) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7477 u80 80),(R u1 Z12 1)⟩,⟨Z999,Z4494,Z999,Z999⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6560,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7577 u24 24) u64 64),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),Z4707,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,(R Z5567 u87 87),Z1945,Z1945⟩,⟨(R u62 Z2754 62),(R Z6795 u68 68),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z486,(R Z4104 u12 12),Z7703,Z486⟩,⟨Z1388,(R Z5016 u12 12),Z1388,Z1388⟩,⟨(R u44 Z2150 44),Z5756,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3024 u60 60),Z6911,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4314 u87 87),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6240,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3331,(R Z7247 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7497,(R u65 Z32 65)⟩,⟨(R Z1036 u68 68),Z4531,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1800,Z5459,Z1800,Z1800⟩,⟨Z2575,(R Z6628 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z282,Z3868,Z7608,Z282⟩,⟨(R u93 Z1286 93),(R Z4939 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5610,Z1974,Z1974⟩,⟨Z2802,(R Z6816 u68 68),Z2802,Z2802⟩⟩,⟨⟨Z506,Z4146,Z7737,Z506⟩,⟨Z1413,Z5078,Z1413,Z1413⟩,⟨Z2189,Z5942,Z2189,Z2189⟩,⟨(R u124 Z3083 124),Z6988,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4351,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5330 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6360,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,Z7328,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7518,(R u65 Z69 65)⟩,⟨Z1095,Z4570,Z1095,Z1095⟩,⟨Z1830,Z5502,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6700 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3947,(R Z7639 u24 24),(R (R Z321 u8 8) u15 15)⟩,⟨Z1330,(R Z4961 u12 12),Z1330,Z1330⟩,⟨(R u39 Z2003 39),Z5658,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6836 u68 68),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z545 79),Z4171,(R Z7775 u64 64),(R u79 Z545 79)⟩,⟨Z1450,(R Z5103 u87 87),Z1450,Z1450⟩,⟨(R Z2240 u108 108),(R Z6020 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 Z3175 62),(R Z7107 u24 24),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z926,(R Z4404 u87 87),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),Z5358,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z6428,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3489,(R (R Z7411 u24 24) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7556 u64 64),(R u65 Z128 65)⟩,⟨Z1134,Z4620,Z1134,Z1134⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5532 u87 87),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6763 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u12 12),(R Z7674 u24 24),(R u1 Z426 1)⟩,⟨Z1357,(R Z4990 u12 12),Z1357,Z1357⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨(R u62 Z2965 62),(R Z6854 u68 68),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4274,(R Z7816 u64 64),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5129,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z7204,Z3260,Z3260⟩⟩,⟨⟨Z959,Z4448,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5389,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6488 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R Z7435 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7484 u80 80),(R u65 Z20 65)⟩,⟨Z1009,Z4512,Z1009,Z1009⟩,⟨Z1753,Z5442,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3843,Z7584,Z255⟩,⟨(R Z1173 u24 24),(R (R Z4907 u12 12) u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,(R Z5580 u87 87),Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R Z6800 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z492,Z4126,Z7718,Z492⟩,⟨Z1395,(R Z5024 u12 12),Z1395,Z1395⟩,⟨Z2161,Z5773,Z2161,Z2161⟩,⟨(R u124 Z3030 124),(R Z6938 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4322,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5172,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R Z6292 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7271 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7501 u24 24),(R u1 Z37 1)⟩,⟨(R Z1040 u68 68),Z4536,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3876,Z7623,(R u72 Z286 72)⟩,⟨Z1307,(R Z4945 u12 12),Z1307,Z1307⟩,⟨(R u39 Z1982 39),Z5619,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6820 u24 24) u68 68),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z510,Z4151,Z7742,Z510⟩,⟨Z1424,Z5087,Z1424,Z1424⟩,⟨(R u44 Z2199 44),(R Z5968 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3091 124),(R Z7008 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5340,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6380,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R Z7376 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7522,Z88⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z1834,(R Z5512 u87 87),Z1834,Z1834⟩,⟨Z2626,(R Z6726 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z383 72),(R Z4058 u12 12),(R Z7643 u24 24),(R u72 Z383 72)⟩,⟨Z1342,(R (R Z4968 u12 12) u87 87),Z1342,Z1342⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5666,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2907 49),(R Z6840 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R Z7790 u64 64),(R u79 Z550 79)⟩,⟨(R u124 Z1454 124),(R Z5108 u87 87),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 Z2247 44),Z6052,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7165,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z931,Z4422,Z931,Z931⟩,⟨(R (R Z1632 u24 24) u64 64),Z5366,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6444,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3496,(R Z7417 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3765,Z7561,(R (R Z162 u8 8) u12 12)⟩,⟨Z1139,Z4655,Z1139,Z1139⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5537 u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R (R (R Z6781 u24 24) u68 68) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4083 u12 12),(R Z7680 u24 24),(R u65 Z441 65)⟩,⟨Z1362,(R Z4995 u12 12),Z1362,Z1362⟩,⟨(R u109 Z2110 109),Z5718,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R Z6862 u64 64) u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z671,Z4278,Z7844,Z671⟩,⟨(R u93 Z1486 93),Z5137,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),(R Z7215 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z972,Z4466,Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5411,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R (R Z7443 u64 64) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7488 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z1019,Z4516,Z1019,Z1019⟩,⟨Z1760,Z5447,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3849,Z7588,(R Z269 u8 8)⟩,⟨(R u72 Z1244 72),(R Z4911 u12 12),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1961,Z5593,Z1961,Z1961⟩,⟨Z2787,(R (R Z6806 u24 24) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z498,(R Z4134 u87 87),Z7727,Z498⟩,⟨Z1403,(R Z5041 u12 12),Z1403,Z1403⟩,⟨Z2180,Z5797,Z2180,Z2180⟩,⟨(R u124 Z3034 124),Z6951,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4334,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1527 93),Z5186,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R Z6328 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,(R Z7289 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z7508 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1051 29),Z4555,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1821,Z5475,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6681,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3880,Z7627,Z290⟩,⟨Z1316,(R (R Z4952 u12 12) u87 87),Z1316,Z1316⟩,⟨(R u39 Z1987 39),Z5637,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z6826 u24 24) u68 68),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4156,Z7761,(R (R Z534 u12 12) u15 15)⟩,⟨Z1440,Z5091,Z1440,Z1440⟩,⟨Z2230,(R Z5988 u68 68),Z2230,Z2230⟩,⟨(R u124 Z3100 124),Z7027,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z900,(R Z4379 u87 87),Z900,Z900⟩,⟨(R u93 Z1583 93),Z5345,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6396,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3430,(R (R Z7399 u24 24) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨Z1120,Z4598,Z1120,Z1120⟩,⟨(R u44 Z1838 44),(R Z5520 u87 87),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2652 u60 60),(R (R Z6747 u64 64) u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R Z4065 u12 12) u87 87),(R Z7652 u24 24),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1348,(R (R Z4973 u12 12) u87 87),Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z5674,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R Z6845 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4260 u87 87),(R Z7795 u64 64),(R u79 Z557 79)⟩,⟨(R u124 Z1458 124),Z5116,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6072,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7189 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z936,Z4428,Z936,Z936⟩,⟨Z1647,Z5373,Z1647,Z1647⟩,⟨(R u49 Z2493 49),(R Z6460 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,(R (R Z7425 u24 24) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3793,(R Z7567 u24 24),(R (R Z166 u8 8) u12 12)⟩,⟨Z1144,Z4672,Z1144,Z1144⟩,⟨(R Z1920 u103 103),(R Z5545 u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6785 u68 68) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z459,(R Z4088 u12 12),(R (R Z7684 u24 24) u64 64),Z459⟩,⟨Z1370,(R Z5002 u12 12),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5732,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z6875 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z694,Z4290,(R Z7848 u64 64),Z694⟩,⟨(R u93 Z1492 93),Z5142,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7224,Z3318,Z3318⟩⟩,⟨⟨Z986,Z4472,Z986,Z986⟩,⟨Z1712,(R Z5421 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6528,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7451 u80 80),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R Z7462 u80 80),(R u1 Z5 1)⟩,⟨Z993,Z4486,Z993,Z993⟩,⟨Z1734,(R Z5430 u87 87),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7574 u24 24),(R u65 Z221 65)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨Z1939,(R Z5554 u87 87),Z1939,Z1939⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4099 u12 12),Z7700,(R Z482 u12 12)⟩,⟨Z1382,(R Z5011 u12 12),Z1382,Z1382⟩,⟨Z2146,Z5746,Z2146,Z2146⟩,⟨(R Z3021 u60 60),(R Z6881 u68 68),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4310,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6224,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7493,(R u65 Z29 65)⟩,⟨Z1028,Z4527,Z1028,Z1028⟩,⟨(R u39 Z1770 39),Z5455,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3857,Z7603,(R u72 Z276 72)⟩,⟨(R u29 Z1267 29),(R Z4920 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨(R u56 Z2796 56),(R Z6813 u68 68),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z503,Z4142,Z7733,Z503⟩,⟨Z1410,(R Z5074 u87 87),Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z5846,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R Z6970 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5320,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3373,(R Z7303 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7514,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4565,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),Z5493,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6693,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3885,(R Z7634 u24 24),Z300⟩,⟨Z1325,(R Z4957 u12 12),Z1325,Z1325⟩,⟨(R u39 Z2000 39),Z5654,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6833 u68 68),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z542,Z4167,Z7770,Z542⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨(R Z2237 u108 108),(R Z6012 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7035 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z908,(R Z4399 u87 87),Z908,Z908⟩,⟨Z1612,Z5354,Z1612,Z1612⟩,⟨(R Z2459 u64 64),Z6412,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3469,(R Z7408 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,Z7544,(R u65 Z125 65)⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R Z5526 u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2674 124),(R Z6756 u68 68),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4071 u12 12),(R Z7661 u24 24),(R u1 Z408 1)⟩,⟨Z1354,(R Z4981 u12 12),Z1354,Z1354⟩,⟨(R u72 Z2071 72),Z5692,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u62 Z2952 62),(R Z6851 u68 68),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4270,(R Z7811 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1471 29),Z5126,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R Z6100 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3255,(R Z7200 u80 80),Z3255,Z3255⟩⟩,⟨⟨Z953,Z4442,Z953,Z953⟩,⟨(R Z1656 u80 80),Z5383,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6480 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R (R Z7432 u24 24) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R Z7479 u80 80),(R u1 Z14 1)⟩,⟨Z1003,Z4495,Z1003,Z1003⟩,⟨Z1749,Z5436,Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7579,(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),Z4708,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,(R Z5571 u87 87),Z1947,Z1947⟩,⟨Z2770,(R Z6796 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z488,(R Z4118 u12 12),(R Z7704 u64 64),Z488⟩,⟨Z1389,(R Z5020 u12 12),Z1389,Z1389⟩,⟨(R u44 Z2151 44),Z5760,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3026 124),(R Z6931 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4315 u87 87),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5159,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6252,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3333,Z7257,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7498,(R u65 Z34 65)⟩,⟨Z1037,Z4532,Z1037,Z1037⟩,⟨(R Z1812 u103 103),Z5463,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3873,(R Z7611 u64 64),Z283⟩,⟨(R u93 Z1287 93),(R Z4940 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R u39 Z2804 39),(R (R Z6817 u64 64) u68 68),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z507,Z4147,Z7738,Z507⟩,⟨Z1414,Z5079,Z1414,Z1414⟩,⟨(R u44 Z2191 44),(R Z5956 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3085 124),Z6990,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5331 u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6364,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3405,Z7349,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7519,(R u65 Z70 65)⟩,⟨Z1101,Z4572,Z1101,Z1101⟩,⟨Z1831,(R Z5509 u87 87),Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4050 u12 12),(R Z7640 u24 24),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1333,(R Z4965 u12 12),Z1333,Z1333⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6837 u68 68),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z546,Z4172,Z7782,Z546⟩,⟨Z1451,(R Z5104 u87 87),Z1451,Z1451⟩,⟨Z2241,(R Z6024 u68 68),Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7116 u24 24),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z927,(R Z4418 u87 87),Z927,Z927⟩,⟨(R Z1629 u64 64),Z5362,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6432,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3491,(R Z7412 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7558,(R u65 Z129 65)⟩,⟨Z1135,Z4651,Z1135,Z1135⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5533 u87 87),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2688 49),(R (R Z6778 u64 64) u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z429,(R Z4079 u12 12),(R (R Z7677 u24 24) u64 64),Z429⟩,⟨Z1358,(R Z4991 u12 12),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R (R Z6855 u64 64) u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4275,Z7833,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5131,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,Z7207,Z3261,Z3261⟩⟩,⟨⟨Z960,Z4450,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5397,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7438 u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7485 u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),Z4513,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z264,Z3845,Z7585,Z264⟩,⟨Z1238,(R Z4908 u12 12),Z1238,Z1238⟩,⟨Z1951,Z5587,Z1951,Z1951⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6801 u68 68),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z495,Z4128,Z7723,Z495⟩,⟨Z1396,(R Z5028 u12 12),Z1396,Z1396⟩,⟨Z2170,Z5778,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R Z6941 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4326,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),Z5173,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6301 u24 24) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3341,Z7284,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7504 u24 24),(R u1 Z38 1)⟩,⟨(R Z1041 u68 68),Z4550,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1817 u103 103),Z5468,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3877,Z7624,(R u72 Z287 72)⟩,⟨Z1309,(R Z4946 u12 12),Z1309,Z1309⟩,⟨(R u39 Z1983 39),Z5620,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z6823 u24 24) u68 68),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z511,Z4152,Z7743,Z511⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5088 u87 87),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2209,(R Z5976 u68 68),Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z7013,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z883,(R Z4370 u87 87),Z883,Z883⟩,⟨(R u29 Z1568 29),Z5341,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6384,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,Z7390,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,Z7523,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z4594,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1835 44),(R Z5514 u87 87),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,(R Z6729 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z389 72),(R Z4062 u12 12),(R Z7644 u24 24),(R u72 Z389 72)⟩,⟨Z1343,(R (R Z4969 u12 12) u87 87),Z1343,Z1343⟩,⟨(R u39 Z2035 39),Z5667,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R Z6842 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4254,Z7791,(R u79 Z551 79)⟩,⟨(R u124 Z1455 124),(R Z5109 u87 87),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2253 44),(R Z6056 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7166 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z932,Z4424,Z932,Z932⟩,⟨Z1641,Z5367,Z1641,Z1641⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6448 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3498,(R Z7420 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3767,Z7562,(R (R Z163 u8 8) u12 12)⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5541 u87 87),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2720 113),(R (R Z6782 u68 68) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4084 u12 12),(R (R Z7681 u24 24) u64 64),(R u65 Z446 65)⟩,⟨Z1365,(R Z4996 u12 12),Z1365,Z1365⟩,⟨(R u109 Z2115 109),Z5719,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z6869 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z682,Z4280,(R Z7845 u64 64),Z682⟩,⟨(R u93 Z1488 93),Z5138,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z6188 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,Z7216,Z3300,Z3300⟩⟩,⟨⟨(R Z983 u87 87),Z4467,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,(R Z7444 u80 80),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7489 u24 24),(R u65 Z25 65)⟩,⟨Z1020,Z4518,Z1020,Z1020⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z6600 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3850,Z7594,(R Z270 u8 8)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4912 u12 12),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R u56 Z2789 56),(R Z6807 u68 68),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z499,(R Z4135 u87 87),Z7728,Z499⟩,⟨Z1406,(R Z5042 u12 12),Z1406,Z1406⟩,⟨Z2182,Z5801,Z2182,Z2182⟩,⟨(R u124 Z3035 124),Z6954,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z793,Z4336,Z793,Z793⟩,⟨(R u93 Z1528 93),Z5314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z6336 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R Z7509 u24 24),(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),Z4556,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,Z5476,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3881,Z7628,Z291⟩,⟨Z1318,(R Z4953 u12 12),Z1318,Z1318⟩,⟨(R u39 Z1990 39),Z5638,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2841 56),(R (R Z6827 u24 24) u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z536 u12 12),Z4162,(R Z7762 u64 64),(R Z536 u12 12)⟩,⟨Z1442,Z5092,Z1442,Z1442⟩,⟨Z2232,(R Z5992 u68 68),Z2232,Z2232⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7029,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z904,(R Z4380 u87 87),Z904,Z904⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5346,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6400 u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3451,(R Z7400 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,Z7540,(R u1 Z100 1)⟩,⟨(R Z1121 u24 24),Z4599,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R Z5521 u87 87),Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R (R Z6749 u68 68) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4066 u12 12) u87 87),(R Z7654 u24 24),(R (R u72 Z403 72) u80 80)⟩,⟨Z1349,(R (R Z4974 u12 12) u87 87),Z1349,Z1349⟩,⟨(R u56 Z2044 56),Z5675,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),(R Z6846 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4261,Z7803,Z562⟩,⟨(R u124 Z1459 124),Z5117,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6080,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7190 u24 24) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z941,Z4430,Z941,Z941⟩,⟨Z1650,Z5375,Z1650,Z1650⟩,⟨(R u49 Z2494 49),(R Z6464 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3506,(R (R Z7428 u24 24) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3794,(R Z7568 u24 24),(R (R Z167 u8 8) u12 12)⟩,⟨Z1145,Z4674,Z1145,Z1145⟩,⟨Z1924,(R Z5546 u87 87),Z1924,Z1924⟩,⟨(R u56 Z2738 56),(R (R Z6787 u68 68) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z465,(R Z4094 u12 12),Z7688,Z465⟩,⟨Z1375,(R Z5003 u12 12),Z1375,Z1375⟩,⟨Z2133,Z5733,Z2133,Z2133⟩,⟨Z3011,(R Z6876 u68 68),Z3011,Z3011⟩⟩,⟨⟨Z695,Z4291,Z7849,Z695⟩,⟨(R u93 Z1493 93),Z5143,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6204,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩,⟨⟨(R Z988 u87 87),Z4474,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1723,(R Z5422 u87 87),Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R Z6529 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R Z7452 u64 64) u80 80),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7463 u80 80),(R u1 Z9 1)⟩,⟨Z997,Z4488,Z997,Z997⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7575 u24 24),(R u65 Z226 65)⟩,⟨Z1165,Z4705,Z1165,Z1165⟩,⟨Z1940,(R Z5558 u87 87),Z1940,Z1940⟩,⟨(R u56 Z2750 56),(R Z6793 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4102 u12 12),Z7701,(R Z483 u12 12)⟩,⟨Z1383,(R Z5014 u12 12),Z1383,Z1383⟩,⟨(R u44 Z2147 44),Z5754,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3022 u60 60),(R (R Z6882 u64 64) u68 68),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4311,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5152,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6228,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3326,Z7245,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7495,(R u65 Z30 65)⟩,⟨Z1030,Z4528,Z1030,Z1030⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3861,(R Z7604 u64 64),(R u72 Z277 72)⟩,⟨Z1278,(R Z4937 u12 12),Z1278,Z1278⟩,⟨Z1972,Z5607,Z1972,Z1972⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6814 u68 68),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z504,Z4143,Z7735,Z504⟩,⟨Z1411,Z5076,Z1411,Z1411⟩,⟨Z2187,(R Z5906 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R (R Z6981 u24 24) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4349,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),Z5321,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),(R Z6353 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,(R Z7305 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7516,(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),Z4567,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3886,(R Z7637 u24 24),(R u39 Z316 39)⟩,⟨Z1327,(R Z4959 u12 12),Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z5656,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6834 u68 68),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z4168,Z7771,(R u79 Z543 79)⟩,⟨(R u124 Z1448 124),Z5101,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2238 u108 108),(R Z6013 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7080 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z920,(R Z4402 u87 87),Z920,Z920⟩,⟨Z1618,Z5356,Z1618,Z1618⟩,⟨Z2469,Z6416,Z2469,Z2469⟩,⟨Z3470,(R Z7409 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7545 u64 64),(R u65 Z126 65)⟩,⟨Z1132,Z4618,Z1132,Z1132⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5527 u87 87),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2677 u120 120),(R Z6761 u68 68),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u12 12),(R Z7662 u24 24),(R u1 Z415 1)⟩,⟨Z1355,(R Z4982 u12 12),Z1355,Z1355⟩,⟨(R u72 Z2074 72),Z5701,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u62 Z2953 62),(R Z6852 u68 68),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4272,Z7813,(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1474 29),Z5127,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6116,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3258,(R (R Z7201 u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z954,Z4446,Z954,Z954⟩,⟨(R Z1657 u80 80),Z5384,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6484 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7481 u80 80),(R u1 Z18 1)⟩,⟨Z1004,Z4496,Z1004,Z1004⟩,⟨Z1750,Z5437,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3831,Z7582,(R Z244 u77 77)⟩,⟨(R Z1171 u24 24),(R Z4905 u12 12),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,(R Z5572 u87 87),Z1948,Z1948⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6797 u68 68),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z489,(R Z4119 u12 12),Z7708,Z489⟩,⟨Z1391,(R Z5022 u12 12),Z1391,Z1391⟩,⟨(R u44 Z2152 44),Z5768,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3028 124),(R (R Z6934 u24 24) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4318,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1505 29),Z5160,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,Z7260,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7499,Z35⟩,⟨(R Z1038 u68 68),Z4534,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1813 u103 103),Z5464,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3874,Z7618,(R u72 Z284 72)⟩,⟨(R u93 Z1292 93),(R Z4942 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨(R u39 Z2807 39),(R (R Z6818 u24 24) u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z508,Z4148,Z7739,Z508⟩,⟨Z1415,Z5082,Z1415,Z1415⟩,⟨(R u44 Z2197 44),(R Z5960 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3087 124),(R Z6991 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5334 u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6368,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3408,(R Z7352 u64 64),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7520,(R u65 Z71 65)⟩,⟨Z1105,Z4586,Z1105,Z1105⟩,⟨(R u44 Z1832 44),(R Z5510 u87 87),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4051 u12 12),(R Z7641 u24 24),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1335,(R (R Z4966 u12 12) u87 87),Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z5663,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),(R (R Z6838 u64 64) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4186,Z7787,Z547⟩,⟨(R u124 Z1452 124),(R Z5105 u87 87),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2243 44),(R (R Z6028 u64 64) u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7127 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z928,(R Z4419 u87 87),Z928,Z928⟩,⟨(R (R Z1630 u24 24) u64 64),Z5363,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6436,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3493,(R Z7414 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7559,(R u65 Z130 65)⟩,⟨Z1137,Z4652,Z1137,Z1137⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5535 u87 87),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6779 u68 68) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u12 12),(R Z7678 u24 24),(R u65 Z434 65)⟩,⟨Z1359,(R Z4992 u12 12),Z1359,Z1359⟩,⟨(R u45 Z2090 45),Z5712,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2975 124),(R Z6857 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4276,Z7835,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6168 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7211,Z3263,Z3263⟩⟩,⟨⟨Z962,Z4451,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5398,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R Z7441 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7486 u80 80),(R u65 Z22 65)⟩,⟨Z1016,Z4514,Z1016,Z1016⟩,⟨Z1756,Z5444,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3847,Z7586,Z267⟩,⟨(R u72 Z1239 72),(R Z4909 u12 12),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1956,Z5588,Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R Z6804 u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z496,Z4130,Z7725,Z496⟩,⟨Z1400,(R Z5036 u12 12),Z1400,Z1400⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨(R u124 Z3032 124),(R Z6942 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4327,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5177,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z6304 u24 24) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7285,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R Z7506 u24 24),(R u1 Z39 1)⟩,⟨Z1042,Z4551,Z1042,Z1042⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3878,Z7625,(R u72 Z288 72)⟩,⟨Z1311,(R Z4947 u12 12),Z1311,Z1311⟩,⟨(R u39 Z1984 39),Z5624,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z6824 u24 24) u68 68),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4154,(R Z7747 u64 64),Z512⟩,⟨(R (R Z1438 u12 12) u60 60),Z5089,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2215,(R Z5980 u68 68),Z2215,Z2215⟩,⟨(R u124 Z3096 124),(R Z7015 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z894,(R Z4374 u87 87),Z894,Z894⟩,⟨(R u93 Z1580 93),Z5342,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6388,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3422,(R Z7391 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,(R Z7530 u64 64),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z4595,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1836 44),(R Z5515 u87 87),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2635 56),(R (R Z6730 u64 64) u68 68),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4063 u12 12),(R Z7646 u24 24),(R u72 Z395 72)⟩,⟨Z1344,(R (R Z4970 u12 12) u87 87),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5671,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),(R Z6843 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4256,Z7792,(R u79 Z555 79)⟩,⟨Z1456,(R Z5110 u87 87),Z1456,Z1456⟩,⟨(R (R u44 Z2263 44) u60 60),Z6060,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3211,(R Z7169 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z933,Z4425,Z933,Z933⟩,⟨Z1643,Z5368,Z1643,Z1643⟩,⟨(R u49 Z2490 49),(R Z6452 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z7421 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3773,(R Z7563 u64 64),(R Z164 u8 8)⟩,⟨Z1142,Z4670,Z1142,Z1142⟩,⟨(R u109 Z1905 109),(R Z5542 u87 87),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z6783 u68 68) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),(R Z4086 u12 12),(R Z7682 u24 24),(R u65 Z447 65)⟩,⟨Z1368,(R Z4997 u12 12),Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z5720,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R (R Z6873 u64 64) u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z688,Z4286,Z7846,Z688⟩,⟨(R u93 Z1489 93),Z5139,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6192,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3309 124),Z7217,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z984 u87 87),Z4468,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7445 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7490,(R u65 Z26 65)⟩,⟨Z1022,Z4519,Z1022,Z1022⟩,⟨Z1762,Z5449,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6608,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3854,(R Z7596 u64 64),(R Z271 u8 8)⟩,⟨Z1254,(R Z4914 u12 12),Z1254,Z1254⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R u56 Z2791 56),(R Z6808 u68 68),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z500,(R Z4136 u87 87),(R Z7729 u64 64),Z500⟩,⟨Z1407,(R Z5046 u12 12),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z5806,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,(R Z6958 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u15 15),Z4343,(R (R (R Z798 u8 8) u12 12) u15 15),(R (R (R Z798 u8 8) u12 12) u15 15)⟩,⟨(R u93 Z1529 93),Z5316,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R Z6341 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,(R Z7291 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R (R Z7511 u24 24) u64 64),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),Z4561,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1823 44),Z5480,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),(R Z6685 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3882,(R Z7629 u64 64),Z292⟩,⟨Z1321,(R Z4954 u12 12),Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z5642,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2843 56),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4163,Z7763,(R (R Z537 u12 12) u15 15)⟩,⟨(R u124 Z1443 124),Z5093,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,(R Z5996 u68 68),Z2233,Z2233⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7030 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z905,(R Z4383 u87 87),Z905,Z905⟩,⟨(R u93 Z1592 93),Z5347,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z6401 u24 24),Z2435,Z2435⟩,⟨Z3452,(R Z7401 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,Z7541,(R u1 Z102 1)⟩,⟨Z1122,Z4600,Z1122,Z1122⟩,⟨Z1847,(R Z5522 u87 87),Z1847,Z1847⟩,⟨(R u124 Z2663 124),(R Z6751 u68 68),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R Z4067 u12 12) u87 87),(R Z7655 u24 24),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1350,(R (R Z4978 u12 12) u87 87),Z1350,Z1350⟩,⟨(R u56 Z2047 56),Z5679,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2939 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4262,Z7804,Z594⟩,⟨Z1460,Z5118,Z1460,Z1460⟩,⟨(R u45 Z2297 45),Z6084,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7191 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z943,Z4432,Z943,Z943⟩,⟨(R Z1653 u80 80),Z5376,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2496 49),(R Z6472 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3512,(R (R Z7429 u24 24) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z194,Z3797,(R Z7569 u24 24),Z194⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨Z1928,(R Z5550 u87 87),Z1928,Z1928⟩,⟨(R u62 Z2743 62),(R (R Z6789 u68 68) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z466,(R Z4095 u12 12),Z7694,Z466⟩,⟨Z1378,(R Z5005 u12 12),Z1378,Z1378⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨Z3012,(R (R Z6877 u64 64) u68 68),Z3012,Z3012⟩⟩,⟨⟨Z696,Z4292,(R Z7850 u64 64),Z696⟩,⟨(R u93 Z1495 93),Z5147,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6212,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3320,(R Z7227 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z989,Z4475,Z989,Z989⟩,⟨Z1729,(R Z5424 u87 87),Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R Z6532 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R Z7453 u80 80),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37718 ok37718)
