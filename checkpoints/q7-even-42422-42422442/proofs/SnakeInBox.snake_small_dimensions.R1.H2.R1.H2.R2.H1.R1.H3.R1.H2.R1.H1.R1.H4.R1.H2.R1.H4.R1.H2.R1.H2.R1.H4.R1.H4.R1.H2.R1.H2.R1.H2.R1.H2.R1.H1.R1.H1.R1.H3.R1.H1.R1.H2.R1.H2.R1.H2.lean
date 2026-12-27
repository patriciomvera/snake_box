import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163272949836) (lf 57349) (lf 57349)) (node (lf 319525) (lf 117659287601196) (lf 319525) (lf 319525)) (node (lf 14564253893) (lf 1130537661385048152) (lf 14564253893) (lf 14564253893)) (node (lf 1080995317913796782) (lf 972868784883367974) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9597722763) (lf 8855256889685120040976) (lf 9597722763) (lf 9597722763)) (node (lf 532527) (lf 8855446067257749012544) (lf 532527) (lf 532527)) (node (lf 1089988771729391762) (lf 1153040260990173192) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056427)) (node (node (lf 44531361898505) (lf 1008911876090232856) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 1107970729880502284) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 9002902902068126203924) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 48929945329673) (lf 6715389548831227346974) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 1130534359360454692) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 135252279214136) (lf 15638241445) (lf 15638241445)) (lf 107212852920344))) (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (node (lf 466953) (lf 112161863598126) (lf 466953) (lf 466953)) (node (lf 12175328511995280900106) (lf 6789032397843495747592) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507124990184) (lf 8560262128882793775160) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95117487743115) (lf 774704900767711256) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 130851279847436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3350935)) (node (node (lf 10134659219) (lf 16107044888) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 828747553519894548) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321431) (lf 118757322850326) (lf 15101321431) (lf 15101321431)) (lf 3424597)) (node (node (lf 10478164998020038606868) (lf 7084369466302363254814) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1130531060959739942) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 17181491270) (lf 15638257863) (lf 15638257863)) (lf 878288799225069596))) (node (node (node (lf 13221568645) (lf 7526974222785304559632) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 90169080578056) (lf 130306960629901) (lf 130306960629901)) (node (lf 134706416615604) (lf 9003074066341757288518) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7526974222789667537028) (lf 783720896249823256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 137997836746760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 101164599672846) (lf 53332287348821) (lf 53332287348821)) (lf 3490073)) (node (node (lf 810733704834072708) (lf 94568469331996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 12349300792) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709958095064) (lf 8781713111068560949270) (lf 123709958095064) (lf 123709958095064)) (lf 3244397)) (node (node (lf 999886538786652302) (lf 123155906297886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 1130537659237564472) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 135255500439656) (lf 16040960235) (lf 16040960235)) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 7527046280379342618640) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 12214501430) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 747672310303211528) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805122822326) (lf 9003074085033454960744) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 96217938927759) (lf 11677319192) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 10403020812) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7969669061156398088212) (lf 1827037) (lf 1827037)) (lf 3326259)) (node (node (lf 100615985488007) (lf 864776895999770652) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 16846274670) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 108862791794726) (lf 1925315) (lf 1925315)) (lf 3359103)) (node (node (lf 125906229502117) (lf 819749695819005996) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1130531063107223622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080994218402152652) (lf 8560118002699601379364) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 918829992434565166)))) (node (node (node (node (lf 1106053) (lf 13691805772) (lf 1106053) (lf 1106053)) (node (lf 466983) (lf 98967723868206) (lf 466983) (lf 466983)) (node (lf 14564253833) (lf 1071984265065775208) (lf 14564253833) (lf 14564253833)) (node (lf 7584211053) (lf 8707908129171172032550) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 8265006115321614434320) (lf 13624270987) (lf 13624270987)) (node (lf 7583834159) (lf 1080976068271833164) (lf 7583834159) (lf 7583834159)) (node (lf 64327135043605) (lf 81373255860236) (lf 64327135043605) (lf 64327135043605)) (lf 210014640521278)) (node (node (lf 5435957261) (lf 963882476215304216) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 747682759824424974) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1107966880113098772) (lf 6241820701) (lf 6241820701)) (lf 3227975)) (node (node (lf 10330573028832560988180) (lf 6715398556030482104350) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559197) (lf 140754334023716) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845)) (lf 95668450738200))) (node (node (node (lf 872488965) (lf 783705503086870544) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 81372987424776) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 8707908139066776682552) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 85767544340504) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 698140414741495816) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 6789140486433576091660) (lf 122610110881943) (lf 122610110881943)) (lf 3178761)) (node (node (lf 14161207443) (lf 6715326497336932417564) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 10403102742) (lf 3825655833) (lf 3825655833)) (node (lf 14967038111) (lf 6125057705276382412822) (lf 14967038111) (lf 14967038111)) (lf 3359067)) (node (node (lf 846763051944411276) (lf 7527136360068471586846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 1130534359494672422) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 15972810832) (lf 16040911015) (lf 16040911015)) (lf 85767544659996))) (node (node (node (lf 11074183301) (lf 6420178585559972954128) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 12080283700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 9127460872) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974963) (lf 1062977062656868432) (lf 974963) (lf 974963))) (node (node (lf 7527046286980976582788) (lf 918828887084204056) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447573) (lf 1130531058946473992) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 129751902421006) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 810733704834072708) (lf 95667980976156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417588) (lf 16845930564) (lf 12886417588) (lf 12886417588)) (node (lf 843877) (lf 107763145932836) (lf 843877) (lf 843877)) (lf 3244399)) (node (node (lf 303139) (lf 7527055302971760164908) (lf 303139) (lf 303139)) (node (lf 581699) (lf 107762542051396) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 17181802604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810742501865848876))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 123157516910646) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418129) (lf 9002758780282980319240) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986815065) (lf 1153056760107286632) (lf 7986815065) (lf 7986815065))) (node (node (lf 10671480971) (lf 98961684070424) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 828747552983023628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 118757188632596) (lf 1810587) (lf 1810587)) (lf 3506487)) (node (node (lf 819742003734659206) (lf 918820091528314908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 2097307) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 129753513033766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506559)) (node (node (lf 1026919682161262724) (lf 7527136367765052981292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 127553751547984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1067481769849749676) (lf 8560181053094384680996) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13087653934)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 7527136368864564609070) (lf 7046897703) (lf 7046897703)) (node (lf 15637979273) (lf 140754334580840) (lf 15637979273) (lf 15637979273)) (node (lf 62129722695761) (lf 9002893914660080746552) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 7896125277042280857616) (lf 24740957921293) (lf 24740957921293)) (node (lf 925741) (lf 131955086458956) (lf 925741) (lf 925741)) (node (lf 65426915254343) (lf 90169349013516) (lf 65426915254343) (lf 65426915254343)) (lf 17248944352)) (node (node (lf 79724123619464) (lf 123151745450008) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 1130531059349127182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 9003074038853966594068) (lf 14832738461) (lf 14832738461)) (lf 3293515)) (node (node (lf 253979) (lf 7895990176750040891422) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1130511269750145062) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 112163272884248))) (node (node (node (lf 2483134469) (lf 918813493921251344) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 8264961099116549947444) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 1153002877594271752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 8781713129760258621496) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293082253) (lf 10469212184) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308920467) (lf 747682759421771784) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 8707691942095406694412) (lf 135804116164759) (lf 135804116164759)) (lf 3244301)) (node (node (lf 46731190509587) (lf 7895918118056491204636) (lf 46731190509587) (lf 46731190509587)) (node (lf 466997) (lf 1044920335768289302) (lf 466997) (lf 466997)) (node (lf 12986944728738600517712) (lf 9076545764274534137878) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375457)) (node (node (lf 8117414155484147122316) (lf 105563719991326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 882806692436803640) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266164902) (lf 127557845188696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 7526983229984559317008) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 131953475846196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 134149546344456) (lf 16040681615) (lf 16040681615)) (node (lf 7986798679) (lf 1071986461069115472) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448974183116652550) (lf 1080958476085461016) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 1130537656016338952) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 8707691943194918322190) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 30238650343447) (lf 7896017197248293535772) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 2056272) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 127554355527716) (lf 1990885) (lf 1990885)) (lf 3375481)) (node (node (lf 1351843) (lf 95669054717996) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1062957274601717828) (lf 1630403) (lf 1630403)) (node (lf 110016382146554406048989228) (lf 6789149506826970382372) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 864785697394393132))) (node (node (node (lf 7305658333200028598407) (lf 95667175669776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 8855355995265201438784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271052884082704) (lf 8707691939896383438856) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 7852597305)) (node (node (lf 11745222791) (lf 12080021528) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 85221547048972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 17181081620) (lf 1826971) (lf 1826971)) (lf 3375425)) (node (node (lf 963870386419851398) (lf 1008892084881096732) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056363) (lf 828752501791981604) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 107764488110136) (lf 7315693637) (lf 7315693637)) (lf 774708755769425936)) (node (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468229558381068294) (lf 138005084799056) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449960495) (lf 8560262117887677497380) (lf 7449960495) (lf 7449960495)) (lf 963877534855512118)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (node (lf 860197) (lf 105564793733166) (lf 860197) (lf 860197)) (node (lf 127556637982856) (lf 140754334679156) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507192107241) (lf 9076689898154307928120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143932933) (lf 117657408552976) (lf 42333143932933) (lf 42333143932933)) (node (lf 532497) (lf 1080987063388209236) (lf 532497) (lf 532497)) (node (lf 103367511432038939215151174) (lf 108861046964236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303352131776)) (node (node (lf 9731948680) (lf 1080981565829988376) (lf 9731948680) (lf 9731948680)) (node (lf 35737953558581) (lf 10403086356) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 101165136543766) (lf 6510338079) (lf 6510338079)) (lf 3244369)) (node (node (lf 1269899) (lf 7527082316872943042590) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 137999850012710) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 118760544075846) (lf 7986798663) (lf 7986798663)) (lf 1335320))) (node (node (node (lf 4630814725) (lf 9663873040) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 7896071253637961613364) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7969669054559328321544) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852433461) (lf 972885277557784644) (lf 7852433461) (lf 7852433461))) (node (node (lf 112710479093893) (lf 86867055984664) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299813) (lf 882790748243132424) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076770979996205891734) (lf 8707836057283482812428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)) (node (node (lf 29139004465157) (lf 7084324429206577840156) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 11007123492) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401323098192) (lf 9076626829067826954262) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 1080950779504394270) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 138001057972280) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145189) (lf 17181638744) (lf 16175145189) (lf 16175145189)) (lf 783715955963707422))) (node (node (node (lf 4764917767) (lf 6420241635954756255760) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 105565330604086) (lf 3154436111) (lf 3154436111)) (node (lf 130856783528134) (lf 8707601867903835865096) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805928259798) (lf 9076843038133824847960) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731956875) (lf 918829986595848216) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 140754333794312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 9003074035555431710734) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 84023517546404981246148614) (lf 7084369465202851627036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 15570526312) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 135250937036836) (lf 1990887) (lf 1990887)) (lf 3539321)) (node (node (lf 1351717) (lf 7896017206044386557996) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702338) (lf 1130538759554515012) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 132507057823949) (lf 9002758795676143108132) (lf 132507057823949) (lf 132507057823949)) (lf 13087637548))) (node (node (node (lf 9731907719) (lf 98965710602256) (lf 9731907719) (lf 9731907719)) (node (lf 385069) (lf 12885590080) (lf 385069) (lf 385069)) (node (lf 102158438002440724053245970) (lf 1044909887320621064) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1693418338862694456)) (node (node (lf 9346855575561) (lf 12214255640) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091735) (lf 1130531059214909452) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056395) (lf 7969822183543728963604) (lf 2056395) (lf 2056395)) (lf 3522881)) (node (node (lf 31337759301641) (lf 117658213859356) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 1044925283906158628) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 127555697705016) (lf 6778560549) (lf 6778560549)) (lf 1080953530431176720)) (node (node (lf 1035927981531652258) (lf 112161729380396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630343) (lf 1044953871208480856) (lf 1630343) (lf 1630343)) (node (lf 16175194343) (lf 8781695104366632828964) (lf 16175194343) (lf 16175194343)) (lf 13087719478))))) (node (node (node (node (node (lf 90117) (lf 1080976073842098252) (lf 90117) (lf 90117)) (node (lf 3825524773) (lf 8855446056262632734764) (lf 3825524773) (lf 3825524773)) (node (lf 15637995717) (lf 1108004265991782488) (lf 15637995717) (lf 15637995717)) (node (lf 1974385) (lf 1062940778772955174) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (node (lf 64327403610181) (lf 1153049057083326472) (lf 64327403610181) (lf 64327403610181)) (lf 7986864191)) (node (node (lf 5435957263) (lf 1080969471201902616) (lf 5435957263) (lf 5435957263)) (node (lf 135801968418983) (lf 1130538755796418572) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 972858889278717972) (lf 6510321741) (lf 6510321741)) (lf 3293509)) (node (node (lf 48932092846101) (lf 7084324430306089467934) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 1130537657895387172) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 17181376568) (lf 16443613413) (lf 16443613413)) (lf 89620801110040))) (node (node (node (lf 1597587) (lf 702640708586242064) (lf 1597587) (lf 1597587)) (node (lf 860217) (lf 1080959575597416494) (lf 860217) (lf 860217)) (node (lf 1679563) (lf 7969624018563054534664) (lf 1679563) (lf 1679563)) (node (lf 140753663541484) (lf 9002983986652628320312) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112709673787531) (lf 783712100156669976) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 134149814779916) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 12013707411) (lf 6346391615862070296604) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1044920335634071572) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 129752439291926) (lf 1843423) (lf 1843423)) (lf 3539285)) (node (node (lf 10478164998020038606860) (lf 7527091324072197799966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516143) (lf 1062940781927301158) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 14496235600) (lf 15638257831) (lf 15638257831)) (lf 783715955829489692))) (node (node (node (lf 10000375941) (lf 702640712344371216) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 963869282075836468) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 91268592222216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134706416615604) (lf 1044953867785797712) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7527046280383705464964) (lf 810742494416699416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 972862740790706184) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 107761669537806) (lf 5973401685) (lf 5973401685)) (lf 3375389)) (node (node (lf 85771907383428) (lf 6641611578635998052380) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 16845832248) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668572) (lf 1153056754604359702) (lf 140752589668572) (lf 140752589668572)) (lf 3309933)) (node (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 140749837656120) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726059) (lf 17181769832) (lf 15906726059) (lf 15906726059)) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 774698306382430224) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 8265105215404137693238) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 7969741112153366380552) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913385) (lf 1153051262549065832) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671497359) (lf 819754091852234776) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508503) (lf 738675560435449868) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 90169885884436) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 118208171532423) (lf 7896071240443822080028) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 16846323828) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 11140726822) (lf 1925283) (lf 1925283)) (lf 3383707)) (node (node (lf 810742502000967812) (lf 7896026213243641315372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369609413) (lf 1130533262130511942) (lf 15369609413) (lf 15369609413)) (node (lf 1080994218402152620) (lf 8707691955289546227748) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080959579020197934)))) (node (node (node (node (lf 1138821) (lf 1335380) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 7084369475098456277038) (lf 319497) (lf 319497)) (node (lf 15637995657) (lf 1130534363923857512) (lf 15637995657) (lf 15637995657)) (node (lf 62129856913489) (lf 1153049059096592422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 8855301925681393827856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686673) (lf 13690896460) (lf 7583686673) (lf 7583686673)) (node (lf 102762089264516544363790356) (lf 7969660049559096819724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 210014103650366)) (node (node (lf 5435957257) (lf 1080976068271767576) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 1130494775464869902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 8560262109091584475156) (lf 6241755165) (lf 6241755165)) (lf 3260743)) (node (node (lf 10330573028832560988168) (lf 7084333437505344225310) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685058221) (lf 828753601303609382) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 95662008287256))) (node (node (node (lf 1409359877) (lf 810727101253746704) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 6789068426640514777096) (lf 1663115) (lf 1663115)) (node (lf 16443662547) (lf 9003056044246666379320) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 963856087935844376) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 10402988040) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 7969732107153134878732) (lf 135804250415303) (lf 135804250415303)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 7084261378811794538524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 738675561106538518) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826975) (lf 8560027923010472411158) (lf 1826975) (lf 1826975)) (lf 3391835)) (node (node (lf 990878240020267148) (lf 864777995511398430) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 1130537658029604902) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 16375513168) (lf 16577781959) (lf 16577781959)) (lf 963856087936163868))) (node (node (node (lf 13221666949) (lf 6641539514444890226704) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 8855401024664405458996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 118756383326216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974935) (lf 1071984262045827152) (lf 974935) (lf 974935))) (node (node (lf 1171471) (lf 94563637493784) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 1130533257969762312) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401625) (lf 130851414065166) (lf 5973401625) (lf 5973401625)) (lf 3522845)) (node (node (lf 98966516703364) (lf 6715425576528734748700) (lf 98966516703364) (lf 98966516703364)) (node (lf 516157) (lf 13288128539) (lf 516157) (lf 516157)) (node (lf 876647) (lf 108862657576996) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 319523) (lf 783720898799976492) (lf 319523) (lf 319523)) (node (lf 614467) (lf 972885282054144068) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 135255903092846) (lf 1941613) (lf 1941613)) (lf 819749693805658147))) (node (node (node (lf 11208417415) (lf 6715398548333900709904) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 131953610063926) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1153012773199069192) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986815033) (lf 1153056760912593012) (lf 7986815033) (lf 7986815033))) (node (node (lf 11745222795) (lf 963869282075574296) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 882790748511567884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 129752305074196) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 963857191810515078) (lf 7896125283639350624284) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 2097403) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 130853024677926) (lf 1876069) (lf 1876069)) (lf 3539327)) (node (node (lf 8412526040113556504708) (lf 864785692092792876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 138004279394384) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 9002902910864219226148) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 12080930868)))) (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 864786791604420654) (lf 7046750217) (lf 7046750217)) (node (lf 15638143113) (lf 1130537662727225452) (lf 15638143113) (lf 15638143113)) (node (lf 7584194665) (lf 7969885253729721565240) (lf 7584194665) (lf 7584194665))) (node (node (lf 42333143965709) (lf 112159850332176) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444817) (lf 1008923970718318676) (lf 4362444817) (lf 4362444817)) (node (lf 48934106488855) (lf 91268860657676) (lf 48934106488855) (lf 48934106488855)) (lf 17248944320)) (node (node (lf 79724123619464) (lf 131948912214040) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 1071941932995690510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135041180) (lf 1153055654958497812) (lf 123160135041180) (lf 123160135041180)) (lf 3375437)) (node (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 135253084520516) (lf 7047274567) (lf 7047274567)) (lf 13086916632))) (node (node (node (lf 4630618117) (lf 79170474541072) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 82472499068936) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 9076897063737167347768) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479126669) (lf 783713199668314136) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 1130494775062216712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 9002839847275296391180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383)) (node (node (lf 29139004497941) (lf 8855148809891132719132) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 1130533258909286422) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457348696) (lf 7305739397988488773654) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408225)) (node (node (lf 1302559) (lf 918821191039942686) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1130511270958104632) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 129756868477016) (lf 1908841) (lf 1908841)) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 711647911599128592) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 7527136373262611120182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 135249057988616) (lf 14966907023) (lf 14966907023)) (node (lf 7986667575) (lf 1099008059235991632) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448981879765196806) (lf 11543085080) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 1107970729612066824) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 9002839848374808018958) (lf 6510288921) (lf 6510288921)) (lf 3490079)) (node (node (lf 47830836387863) (lf 8264952078723155656732) (lf 47830836387863) (lf 47830836387863)) (node (lf 516123) (lf 14496235547) (lf 516123) (lf 516123)) (node (lf 1876163) (lf 129753378816036) (lf 1876163) (lf 1876163)) (lf 3408249)) (node (node (lf 1368227) (lf 7084360466799689891884) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1071964473856475204) (lf 1663171) (lf 1663171)) (node (lf 132507057873101) (lf 7969741127546529169444) (lf 132507057873101) (lf 132507057873101)) (lf 918828892922937388))) (node (node (node (lf 1122313) (lf 7084360451406527102992) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 112163071557696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890756624) (lf 9076626821371245559816) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 7852466233)) (node (node (lf 11745353871) (lf 864791188308672536) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957911) (lf 972862741059141644) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 13745439023113) (lf 1080949679992766492) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 882795697320525860) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 108863999754296) (lf 7315693605) (lf 7315693605)) (lf 783715955024183312)) (node (node (lf 100617059360903) (lf 918828887621337132) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 135250333057104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503521126143666995246) (lf 8707836070477622345764) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1080963977066709046)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 918829987132964910) (lf 3825508361) (lf 3825508361)) (node (lf 127557845958792) (lf 5460866824533992112136) (lf 127557845958792) (lf 127557845958792)) (node (lf 141303419363565) (lf 1062950674377605176) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217805837) (lf 123154966773776) (lf 42334217805837) (lf 42334217805837)) (node (lf 925761) (lf 15033172052) (lf 925761) (lf 925761)) (node (lf 103366625961301253300994070) (lf 9395896332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141303352131776)) (node (node (lf 9731932296) (lf 14362001432) (lf 9731932296) (lf 9731932296)) (node (lf 31339772813337) (lf 738675560972320788) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 107762206408726) (lf 778327) (lf 778327)) (lf 3342675)) (node (node (lf 1286173) (lf 810734799982854174) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 972868789379727398) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 127556637229126) (lf 6912794663) (lf 6912794663)) (lf 548888))) (node (node (node (lf 9463472261) (lf 5829873768000938803216) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 8265006135112823734324) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 9002686722688942260232) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443654372) (lf 8707836088069808390212) (lf 16443654372) (lf 16443654372))) (node (node (lf 112711552835717) (lf 963857187447488536) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 1130511267736879112) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 9003074034455920082956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 466969) (lf 16845668388) (lf 466969) (lf 466969)) (node (lf 141302345490649) (lf 1153022669743390742) (lf 141302345490649) (lf 141302345490649)) (lf 3539297)) (node (node (lf 86441664369572064459407374) (lf 10603888670) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 1044936279022436408) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957033582820) (lf 129757942218856) (lf 131957033582820) (lf 131957033582820)) (lf 878297595452440606))) (node (node (node (lf 4765048839) (lf 6641602564839673528336) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 918834385179476022) (lf 7449468967) (lf 7449468967)) (node (lf 122059348295822) (lf 9002749773083725561864) (lf 122059348295822) (lf 122059348295822)) (node (lf 135805928259766) (lf 9076897081329353392216) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87420906365063) (lf 95663149137944) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 1130481581190922252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 82473304375316) (lf 761939) (lf 761939)) (lf 3326245)) (node (node (lf 100615985488019) (lf 7896026204447548293148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 16846225512) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 17181212708) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 3557138469) (lf 8855247897879028072492) (lf 3557138469) (lf 3557138469)) (node (lf 11953868503918561476612) (lf 140750642962500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507057823917) (lf 9076545771971115532324) (lf 132507057823917) (lf 132507057823917)) (lf 810743601377476654))) (node (node (node (lf 9731907717) (lf 7084369458605781860368) (lf 9731907717) (lf 9731907717)) (node (lf 4362461229) (lf 8265105220901695832128) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 1071931485487497224) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 1140973581) (lf 918839882200645656) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1062934733606715404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 9002839851673342902292) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 48929945346057) (lf 123155772080156) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 1130531060825522212) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 129754720993336) (lf 15906709733) (lf 15906709733)) (lf 10939924496)) (node (node (lf 1035923583015338118) (lf 963864884029325356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 1130531064315183192) (lf 15503909063) (lf 15503909063)) (node (lf 132507192058031) (lf 1153049058962374692) (lf 132507192058031) (lf 132507192058031)) (lf 12886237248))))) (node (node (node (node (node (lf 90119) (lf 13691543628) (lf 90119) (lf 90119)) (node (lf 2617548809) (lf 123156845821996) (lf 2617548809) (lf 2617548809)) (node (lf 13356277897) (lf 1130538760896692312) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 140748629082150) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 7527136352371890192400) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 131954281152576) (lf 925743) (lf 925743)) (node (lf 48933972254741) (lf 78074720927756) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652382)) (node (node (lf 1140957193) (lf 12885426200) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 140747891376140) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 1044916484390387732) (lf 6510321693) (lf 6510321693)) (lf 3162439)) (node (node (lf 48932092846089) (lf 7527046288075924013086) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 1130538757407031332) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933)) (lf 86865915133976))) (node (node (node (lf 7158066364012550996100) (lf 711647907975200784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 860169) (lf 11677630510) (lf 860169) (lf 860169)) (node (lf 15772262603) (lf 78074452492296) (lf 15772262603) (lf 15772262603)) (node (lf 140753663541480) (lf 9076770962947600744504) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95118293049483) (lf 810733698323546136) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 698134917183275016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 135249326424076) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 14161191059) (lf 6420178592157042720796) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 1130531059751780372) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 135249997512726) (lf 15101321375) (lf 15101321375)) (lf 3424599)) (node (node (lf 85837127663780156267462668) (lf 7896026205547059920926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516127) (lf 1130533259983028262) (lf 516127) (lf 516127)) (node (lf 16577847527) (lf 15570108496) (lf 16577847527) (lf 16577847527)) (lf 878297595318222876))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1008905279020630068) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 101164197019656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443539636) (lf 1062968266563715152) (lf 16443539636) (lf 16443539636))) (node (node (lf 7527046286980976582794) (lf 819749693805658136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740181) (lf 1130522262853320712) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 9530114062) (lf 48934106603545) (lf 48934106603545)) (lf 3391773)) (node (node (lf 98966516703378) (lf 783712102706954268) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416630964) (lf 13153894427) (lf 12416630964) (lf 12416630964)) (node (lf 140752589668568) (lf 91270471270436) (lf 140752589668568) (lf 140752589668568)) (lf 3342701)) (node (node (lf 999903581552459918) (lf 6715398563727063498796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 891820488761327684) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040943819) (lf 134156257230956) (lf 16040943819) (lf 16040943819)) (lf 783720904101576748))) (node (node (node (lf 10134610055) (lf 7895981161854204739600) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 8855401025763917086774) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 8560036922513145774088) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913369) (lf 9076897090125446414440) (lf 7986913369) (lf 7986913369))) (node (node (lf 11745239183) (lf 864790088797028376) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 747682759690207244) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 101165002326036) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 118209782210711) (lf 8855301932278463594524) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 16510050422) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 118758396592166) (lf 1990851) (lf 1990851)) (lf 3408255)) (node (node (lf 1026919682631049378) (lf 8855256905078282829868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758931077) (lf 140754334302278) (lf 13758931077) (lf 13758931077)) (node (lf 8855504637150434525356) (lf 9002839860469435924516) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 688195) (lf 1204357) (lf 1204357)) (node (lf 860199) (lf 7896026214343152943150) (lf 860199) (lf 860199)) (node (lf 15638143173) (lf 1130537662458789992) (lf 15638143173) (lf 15638143173)) (node (lf 7584211049) (lf 882806687403638840) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 117661435084876) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632852) (lf 82472767504396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1720439936224313406)) (node (node (lf 10035389073414974177288) (lf 13690830872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 882790748645785614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 9002983966861419020308) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 10330573028832560971784) (lf 7527055295275178770462) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058205) (lf 1130504672680280102) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845)) (lf 100059182293016))) (node (node (node (lf 4630585349) (lf 819734300642705424) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 666607517010395144) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 9076843020541638803512) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 1008892084880637976) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 16845438984) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 7231952416195958210572) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 1220629) (lf 7526983236581629083676) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 747682760361295894) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 9002749780780306956310) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 990895282651873428) (lf 7896071241543333707806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 1130538757541249062) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 16509747280) (lf 16577781927) (lf 16577781927)) (lf 963877533110681628))) (node (node (node (lf 13221798021) (lf 6715326490739862650896) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 117659824472116) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097415308) (lf 127552476479496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974903) (lf 1099005860212703312) (lf 974903) (lf 974903))) (node (node (lf 17043571204107) (lf 963864884028997656) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 1071941932593037320) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 135249460641806) (lf 6510288981) (lf 6510288981)) (lf 3359007)) (node (node (lf 1237015) (lf 7527082315773431414812) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 16845946950) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 11006509092) (lf 1892581) (lf 1892581)) (lf 3309935)) (node (node (lf 352291) (lf 8264925065921484406828) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1044942876092203076) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 135256305746036) (lf 62129722466349) (lf 62129722466349)) (lf 819749701120606252))) (node (node (node (lf 13355901063) (lf 7084333429808762830864) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 918839882737614912) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756684) (lf 828737103596027912) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 7986683961)) (node (node (lf 96217938911367) (lf 1008905279020367896) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 1130511268005314572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 134150351650836) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 963870386419851410) (lf 112160655638556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 135251071254566) (lf 7315726437) (lf 7315726437)) (lf 107212047581200)) (node (node (lf 1368103) (lf 7896071249239915102252) (lf 1368103) (lf 1368103)) (node (lf 1468229559387742274) (lf 129752774836304) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1957999) (lf 9076689887159191650340) (lf 1957999) (lf 1957999)) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (node (lf 466981) (lf 7896071250339426730030) (lf 466981) (lf 466981)) (node (lf 127557845958852) (lf 1108016360619688046) (lf 127557845958852) (lf 127557845958852)) (node (lf 7584194641) (lf 8707755016679445807160) (lf 7584194641) (lf 7584194641))) (node (node (lf 42334217707533) (lf 9664364560) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834157) (lf 1080981565829988436) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 101164465455116) (lf 65426915254295) (lf 65426915254295)) (lf 17248813248)) (node (node (lf 79724123619464) (lf 688152) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 1130534357884059662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 90170020102166) (lf 6510338135) (lf 6510338135)) (lf 3178833)) (node (node (lf 1302683) (lf 6715425577628246376478) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130512369261789222) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 17181474884) (lf 7986864231) (lf 7986864231)) (lf 117653516083224))) (node (node (node (lf 2483200005) (lf 963849490866044944) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 7527136372163099492404) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 6789077433839769534472) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 1153055657374416952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552868493) (lf 810734797835190296) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 828747552714588168) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 7969876222341210996748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 1107970730551590934) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348688) (lf 7969822184643240591382) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440993)) (node (node (lf 10551960965571011592206) (lf 112160789856286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1130512370469748792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 925801) (lf 134154915053656) (lf 925801) (lf 925801)) (lf 13087506460))) (node (node (node (lf 2617368583) (lf 8855148803294062952464) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 7896071254737473241142) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040648847) (lf 17180983304) (lf 16040648847) (lf 16040648847)) (node (lf 135805995245751) (lf 140753326932048) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87420906365067) (lf 810743593928343576) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 1130538755527983112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 140747018469390) (lf 15101272279) (lf 15101272279)) (lf 3522847)) (node (node (lf 47832447000599) (lf 8855247889082935050268) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 14496784472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876131) (lf 130852890460196) (lf 1876131) (lf 1876131)) (lf 3424633)) (node (node (lf 1400995) (lf 7527082324569524437036) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1130537660042870852) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 8560036937906308562980) (lf 132507057873069) (lf 132507057873069)) (lf 918841537910636588))) (node (node (node (lf 1677860873) (lf 7527082309176361648144) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260750) (lf 963875879145603136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755344) (lf 1153022668803866632) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7047159865)) (node (node (lf 6420178585566483398790) (lf 100061195714584) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669491) (lf 1130522263121756172) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 747678907372978196) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 31337759301653) (lf 10469670940) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 891802896575283236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 12348686392) (lf 7852564549) (lf 7852564549)) (lf 918841536031588368)) (node (node (lf 127005875364007) (lf 7896125292435443646508) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761479) (lf 138005219033168) (lf 1761479) (lf 1761479)) (node (lf 16175194347) (lf 9002983975657512042532) (lf 16175194347) (lf 16175194347)) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (node (lf 7046897701) (lf 7896125293534955274286) (lf 7046897701) (lf 7046897701)) (node (lf 127557845942408) (lf 5534653800828964536328) (lf 127557845942408) (lf 127557845942408)) (node (lf 141303419363561) (lf 1098979471933440056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 131951059927056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 925713) (lf 16107044948) (lf 925713) (lf 925713)) (node (lf 103367511432038939215151126) (lf 127552744914956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 1543675923) (lf 1080987063388209176) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 747682760227078164) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 108861718052886) (lf 6376054815) (lf 6376054815)) (lf 3375445)) (node (node (lf 10478020865789331144716) (lf 8855247890182446678046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1130522264866586662) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 134153707094086) (lf 16040927463) (lf 16040927463)) (lf 1597464))) (node (node (node (lf 10000343173) (lf 6346382602065745772560) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 9076473698983914684424) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706416615604) (lf 9003074065242245660740) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 112711552966797) (lf 1080950779503951896) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 90169483231246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408153)) (node (node (lf 99516339626131) (lf 7895981168451274506268) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 11141341222) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345474265) (lf 972859988790345750) (lf 141302345474265) (lf 141302345474265)) (lf 3178861)) (node (node (lf 105014031999119) (lf 8855401012569777553438) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 1130531062167699512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939)) (lf 963877533244899358))) (node (node (node (lf 9597689991) (lf 6715389541134645952528) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 7896125297933001785398) (lf 7449468943) (lf 7449468943)) (node (lf 130855441318030) (lf 1153011673687425032) (lf 130855441318030) (lf 130855441318030)) (node (lf 135805928128694) (lf 1153055659521900632) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 96216999387271) (lf 963865983540641816) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 698139315498287116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 6789077440436839301140) (lf 778323) (lf 778323)) (lf 3326247)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 15838961772) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 101166210285606) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 88255274414894044026257412) (lf 98967589650476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 138001997496390) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507057627309) (lf 1153012775078117412) (lf 132507057627309) (lf 132507057627309)) (lf 819750800632234030))) (node (node (node (lf 79174032212100) (lf 7527091316375616405520) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154485265) (lf 8855401031261475225664) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 140746615816200) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 44531361898509) (lf 105558753935384) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 1071941932861472780) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 1153022669609173012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178821)) (node (node (lf 48932092846103) (lf 131951865233436) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 1062939682415673380) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 130854232637496) (lf 16443580645) (lf 16443580645)) (lf 9664225296)) (node (node (lf 1035927981061849222) (lf 1080958476085788716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 1130533263338471512) (lf 15503909063) (lf 15503909063)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287)) (lf 12885450816))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13690830915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 131952938975276) (lf 7046750245) (lf 7046750245)) (node (lf 15638143175) (lf 1130533264412213352) (lf 15638143175) (lf 15638143175)) (node (lf 62129856946257) (lf 8560262118987189125158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 864770298930003984) (lf 11476787339) (lf 11476787339)) (node (lf 4362461201) (lf 963882476215369804) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610133) (lf 5534689831825006821388) (lf 64327403610133) (lf 64327403610133)) (lf 210014640652350)) (node (node (lf 44531361882121) (lf 112155823800344) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 10403037198) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 1098959680724140052) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 10330573011789929414664) (lf 94568603549726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559213) (lf 140748495478820) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 13153992772) (lf 15906676901) (lf 15906676901)) (lf 94568939094040))) (node (node (node (lf 1089541) (lf 774698303697911824) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 117659421818926) (lf 7046897673) (lf 7046897673)) (node (lf 13758980235) (lf 5534689829625983565832) (lf 13758980235) (lf 13758980235)) (node (lf 140753663525096) (lf 1153040264211398712) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112710479093899) (lf 819740897712504856) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 698139315229851656) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 17181016076) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 12013723795) (lf 6641539521041959993372) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 1107970730417373204) (lf 466999) (lf 466999)) (node (lf 1827031) (lf 17181098006) (lf 1827031) (lf 1827031)) (lf 3490135)) (node (node (lf 103914386137229) (lf 100066161770526) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 1071947981182058534) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 15838576720) (lf 16040911047) (lf 16040911047)) (lf 819740898585133084))) (node (node (node (lf 13221601413) (lf 6346391609265000529936) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 1080962874132299828) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 107761266884616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 1098997064119550032) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 864785690750451736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 1044920334828765192) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 127552879132686) (lf 6510288983) (lf 6510288983)) (lf 3440925)) (node (node (lf 98966046916740) (lf 7895990175650529263644) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886417590) (lf 13154607172) (lf 12886417590) (lf 12886417590)) (node (lf 140752589652184) (lf 101166076067876) (lf 140752589652184) (lf 140752589652184)) (lf 3162479)) (node (node (lf 8191210140077751713934) (lf 7084333445201925619756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1130512371275055172) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 135255768875116) (lf 16040943787) (lf 16040943787)) (lf 810742494416699427))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 117659958689846) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 8707610875103090622472) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913337) (lf 1153055660595642472) (lf 7986913337) (lf 7986913337))) (node (node (lf 96217938911371) (lf 918833285130780696) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 1130494775330652172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 9932767252) (lf 2056413) (lf 2056413)) (lf 3424567)) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 16846340214) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 127554489745446) (lf 1990819) (lf 1990819)) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 138003205521488) (lf 15369543813) (lf 15369543813)) (node (lf 1080994218401956012) (lf 7969885242734605287460) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 11677491246)))) (node (node (node (node (lf 1335429) (lf 1597524) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 100067235512366) (lf 3825524745) (lf 3825524745)) (node (lf 14564237449) (lf 1130538761970434152) (lf 14564237449) (lf 14564237449)) (node (lf 7584211025) (lf 8707746009480191049784) (lf 7584211025) (lf 7584211025))) (node (node (lf 24740957888523) (lf 918813494458548240) (lf 24740957888523) (lf 24740957888523)) (node (lf 368657) (lf 123158993305676) (lf 368657) (lf 368657)) (node (lf 1761367) (lf 7969669056758351577100) (lf 1761367) (lf 1761367)) (lf 141303419248833)) (node (node (lf 79724190736521) (lf 117653516222488) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 1044920335231418382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1153040261795479572) (lf 15101304989) (lf 15101304989)) (lf 3260747)) (node (node (lf 237595) (lf 783713202218582046) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 882796796832153638) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455)) (lf 100060054863896))) (node (node (node (lf 1409392645) (lf 864770297587499024) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 7084369478396991160372) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 7969660047360073564168) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 1153049060304551992) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 1080949679992307736) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 738675560167014408) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 828739302619283468) (lf 135804250415255) (lf 135804250415255)) (lf 3195149)) (node (node (lf 29139004465171) (lf 711654508668895260) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639449) (lf 882790749182656534) (lf 3825639449) (lf 3825639449)) (node (lf 12986944728738600517712) (lf 9076536757075279380502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163)) (node (node (lf 990895282651873420) (lf 8855301933377975222302) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 140754334040102) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 2097232) (lf 15503777959) (lf 15503777959)) (lf 1008892084880957468))) (node (node (node (lf 1543577607) (lf 7084261372214724771856) (lf 1543577607) (lf 1543577607)) (node (lf 1062944631225090188) (lf 123157382692916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 129751499767816) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 140753058463824) (lf 7986667575) (lf 7986667575))) (node (node (lf 25840603766799) (lf 1008900880973791256) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 1130534357481406472) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 17181032462) (lf 53332287332377) (lf 53332287332377)) (lf 3408159)) (node (node (lf 17044108140563) (lf 810733700471226396) (lf 17044108140563) (lf 17044108140563)) (node (lf 499739) (lf 1269840) (lf 499739) (lf 499739)) (node (lf 1925349) (lf 118758262374436) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 417827) (lf 8855220876281263800364) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1130531062973005892) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144652) (lf 17181868148) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 864785690750451747))) (node (node (node (lf 13356032135) (lf 8855220860888101011472) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 7896125303430559924288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256791060496) (lf 7969822176946659196936) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 7852597337)) (node (node (lf 10671480967) (lf 1080962874132037656) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 891797947766325260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 135249863294996) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 963856087936303132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 1130494776941264932) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 17181229094) (lf 7047258181) (lf 7047258181)) (lf 878288798419763216)) (node (node (lf 3691372583) (lf 8855301941074556616748) (lf 3691372583) (lf 3691372583)) (node (lf 1468220762288046086) (lf 134150821412944) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7584210991) (lf 1153030367264423972) (lf 7584210991) (lf 7584210991)) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (node (lf 303113) (lf 8855301942174068244526) (lf 303113) (lf 303113)) (node (lf 118760544960648) (lf 1130538762775740532) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584161873) (lf 9002902921859335503928) (lf 7584161873) (lf 7584161873))) (node (node (lf 24740957888517) (lf 8855401004873196158992) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583670289) (lf 14362001492) (lf 7583670289) (lf 7583670289)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495)) (lf 141303352131776)) (node (node (lf 9731948684) (lf 1008923970718318616) (lf 9731948684) (lf 9731948684)) (node (lf 1515577) (lf 140754333843470) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 91269531746326) (lf 794719) (lf 794719)) (lf 3211601)) (node (node (lf 1269907) (lf 7084360459103108497438) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 91269867634726) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 13288210502) (lf 7449927751) (lf 7449927751)) (lf 117660831105048))) (node (node (node (lf 4630683653) (lf 1080943082922508304) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 864790090139303988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 675614716265152520) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007157) (lf 1153056756886061112) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 819741997224149016) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 1130504670667014152) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 972854491232206860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522833)) (node (node (lf 46732801155093) (lf 6715389547731715719196) (lf 46732801155093) (lf 46732801155093)) (node (lf 532537) (lf 1130538756467507222) (lf 532537) (lf 532537)) (node (lf 1585320401457315920) (lf 9002839852772854530070) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 963857187447930910) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 101165472284728) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175145191) (lf 135254426697816) (lf 16175145191) (lf 16175145191)) (lf 774708756708950046))) (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 8855301946572114755638) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 7969732104954111623176) (lf 16040845455) (lf 16040845455)) (node (lf 135805189939383) (lf 9003056061838852423768) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96216999387275) (lf 864786790262095896) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 140747891343368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034163414) (lf 8707908115977032499214) (lf 15034163414) (lf 15034163414)) (lf 3195173)) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 16846094424) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 134151425392676) (lf 1925351) (lf 1925351)) (lf 3449251)) (node (node (lf 1466531) (lf 810742496564248620) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1107993270875504708) (lf 1613893) (lf 1613893)) (node (lf 130307900154029) (lf 8707610890496253411364) (lf 130307900154029) (lf 130307900154029)) (lf 11544059948))) (node (node (node (lf 9739988966106397196292) (lf 810727103401459728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 1080969471202066496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 972852292208951304) (lf 5839167571) (lf 5839167571)) (lf 1693418338862825528)) (node (node (lf 1187857) (lf 963870381587218456) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1044920335097200652) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 9002758786880050085908) (lf 1728667) (lf 1728667)) (lf 3506497)) (node (node (lf 48929945346069) (lf 8855401011470265925660) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 1130512369127571492) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 118759604551736) (lf 7852564517) (lf 7852564517)) (lf 963877532305375248)) (node (node (lf 819750800901554310) (lf 8855355984270085161004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1892551) (lf 17181139024) (lf 1892551) (lf 1892551)) (node (lf 132507192090799) (lf 8707908128071660404772) (lf 132507192090799) (lf 132507192090799)) (lf 12214362166)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 8855355985369596788782) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 141303419347177) (lf 140749837041720) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720907) (lf 711654505045000216) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834129) (lf 123159664394326) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215052822) (lf 129751768203276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675)) (node (node (lf 3422724115) (lf 15033171992) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 1130494775867523092) (lf 4362543159) (lf 4362543159)) (node (lf 778271) (lf 10066984982) (lf 778271) (lf 778271)) (lf 3391829)) (node (node (lf 10478164980977407000588) (lf 98966650126366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516151) (lf 1044926383417786406) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 135253218738246) (lf 16577798375) (lf 16577798375)) (lf 711654507528044572))) (node (node (node (lf 11074084997) (lf 6641530507245635469328) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 918833285667848244) (lf 7315234829) (lf 7315234829)) (node (lf 130305886822541) (lf 1153003977105915912) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443654324) (lf 8707908146763358076998) (lf 16443654324) (lf 16443654324))) (node (node (lf 6346382602072256233604) (lf 10603446296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568007182266614972436) (lf 85221278613512) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777753) (lf 91268994875406) (lf 1777753) (lf 1777753)) (lf 3424537)) (node (node (lf 99516339626117) (lf 8855211860285916020764) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 16845684774) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1153040261929697302) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195245)) (node (node (lf 855771350710796430) (lf 117658348077086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1071957876786708536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960523) (lf 134155988795496) (lf 7449960523) (lf 7449960523)) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 7084324422609508073488) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 112162400469046) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 7231871349203642138632) (lf 130856783528078) (lf 130856783528078)) (node (lf 1112522164304265398) (lf 8781713156148537688168) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956871) (lf 1080959575597105176) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 698140415009931276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287955020955674) (lf 675621313334919188) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277107)) (node (node (lf 118209782145171) (lf 7527136358968959959068) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 15973179502) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 99517413499013) (lf 7084369473998944649260) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 1044943975603830854) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497500845) (lf 7305739405685070168100) (lf 130307497500845) (lf 130307497500845)) (lf 864786796906020910))) (node (node (node (lf 1006739467) (lf 819734302656217104) (lf 1006739467) (lf 1006739467)) (node (lf 7583686701) (lf 117660629778496) (lf 7583686701) (lf 7583686701)) (node (lf 16309182611) (lf 8560262102494514708488) (lf 16309182611) (lf 16309182611)) (lf 2056435)) (node (node (lf 1140973577) (lf 963875879145439256) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 1130537656284774412) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9002893894868871446548) (lf 1810525) (lf 1810525)) (lf 3195205)) (node (node (lf 31337759285257) (lf 6641602572536254922782) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 1071946881670430756) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 134152767569976) (lf 15638241477) (lf 15638241477)) (lf 13087408144)) (node (node (lf 8486322024707295297670) (lf 11543412780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 1130534362850115672) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 8707691956389057855526) (lf 16040911023) (lf 16040911023)) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p26812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eee2958fb9884611622f3c5110bcd3e060e98f809f6f1ccc38fc75f0e3d3dbe1e3856f1edd3ed609284fc87bf0f1c1ef4fb38b063af27d8c59307e13ae60e98eb89f5f03ac012475789321c9626f87250eae1cb275cc2fb1d713e062d68f809f5b17042f0475b823a05dc0ac473f88a613f2230c75d0e7d117622e84ed08c11ace3ad86b28e931d3c3a44f91847e15c421a8f908dd71d8c37583549f57148c29f4fa9817a050a7d3c6290cb117962bd85c10c3217922a4c54907e10fbe1e483ee9f4b074c75c4fa3807a01f27d0c57d0c3a3c3a32fc59f0cbd3e7e1f88f9d81a21ad43844f9b8b3e16ea7ccc4f309da12ca7c2c36904dd1bfe37f875d00b63e1235cc037090a04741ef81590dfa1d6c35c4f9789e612ca164c2c906913e5625782ff02d90b1616482c506e93e4e211845e9f2316f42e84f8f8c62196a7c6c11d02b13e2e2ad855d00490bce1798374887310f421c84fc9f1316f430485970be50c1e2cb83f086070c0c18383749f0f074c0fe4f858e0e396a7c1c01b018d3e0617e81fc9eff3dc42f04f7d81ca04627bdc45502313de60d381489eef168c7724f7589da110a7b9c5a51d4a12a62af8600894b12a425284fc9ee3157c31d44bb878e15d424183de897312e427584ba9edf12141ef4f6d87ea135a189c0d9022d0c46188836106253dae01d810f0cc11ad63a786b49ed3003400481688d7700240b542df8e961aea16dc2df06b20b6a7b3c1910a2e0e943448e7f036d3d9629383f509653ae60378eb89ec7148c2a14f61947a3d7e1bc837b13b93d7601d807d0026030a0b8c17119ca06046bb417182fe0614674416d82e200540b6421d843a3d746a8821b1af13d7610f82271a8d08766268c45043a31027adc1d1008a078a7acc33b066e23927abc42308b519163228ce91aee05d469046458c8a33940be8cda8c8b060c0bb8d188c7f04840a045eb8c8a154431f45e78036029c744454f8bd6153c2f34f558c7229e27a9c46108b2022407a4f518b1a07aa7a7c081017d07161ae83570a4a07127a6c0e900493d2e090816a9e9315347a3c54f0c013d16277845a8387065406481c29e8704840a34f41810203d2330c0810185197632e85590cc13a560ca8e9509f93cfe2868efe9e7b0ea47634f3989c23ce279dc5230a823ce627284588a8f0f3c28683e8838714ac0e145458a8e13842a24f378a1e3bfa79ac2eb0ece1b9e3ab86e69e670f3c2c483e89e63093412a822f01813b161d88ec49e5f0bfc25a41af832606ba796c5250a813cae04080c09e53075411780249e4f0ea41dd4f25802e15a272dc59b07e30f241f84e339c6619c43378e249c6738cc33a8e5a87e70f2402d83f29e470a9c1ba4e218cce19947104f2183a616a42b44f1f8a46116a78ec5a900c207ea78dc8790c72225278cc10919451d8678687148e0b1c143ad86a88e3b1d843b1871c9e2f2fc43318bf49e2b08b413747218eae1c82789cdad0cc636aa788c5690cfe18bc27e4f0f8b3a16ea36cc1c90db207723aac7330a651a8e351875487bb0f1c1ee43ed87920fb2786c75b0e093c2e7858d6704023542785c219041a3512784c4e909f61112783c05d00c6116a416c835105a055c4124f058c763bf633f8efc9e070f1c2b783dc9e0308b41ba4eff8a46150277ec62b09f93bee116808701e93be677c810901f6331277ccc850206326a064c12102850316062800b01913bde0c8839d02a206da77ac64b0d093bce39b87390ded3bc60ca81c29ddf14740c88153036a052e24e8eb50da105160a2800d02950f160e8803f0b160b3c0f443c3878a0d5c1e14eed8a6a3bae3458ee99cfa1cc2773c7350d7f1d5c35f4ee583a60bec0fe4ee3810e098407a4ee18afa16ea76fc2af06e93b76153830c9db7012c0a34ed9803605aa76bc12102dd3b561e781d1009a009221dc58508760fa258ac22d04951d1e3ad874696272c5458984fc8e071cbc38146d78eba1b5a32fc6290cbd1b6e09183748d431a8436d408b8332022a764c50d0dab108c22246a78daa14d4353873a8d9b3b243664ed38bda09d2768c5ad03f907fe0e981fe9d9f049c0b44ecd824205a2364c50f0d913b2e07982749d931d8c3984ec7845a09d2762c52b032a03cc0e24eb183263ac2761c1d30b5e07fa760c38907813afe38086b18e9e1ac2757c1931d5d1d063a787409d7b18a431d4ebb8eba1bfa75cc5af03f93ade36287328e4f1ce43934eb58d461c92759c7270e721ba2758c5111d5f0e240d746d98e061cbc36c4e75870e3a72372c5111ce91b1e37287570d8d3ab611682709d57153432d4ea99d5219bc3388d769d5335e43398db09d4f35fc6da86751b7d3a962d2865a9d470e1c1dd4ea1817206ba74fc1d503ae0dd274ec22d04a13a6e33386651aed3a6633286631b613a5e37986c58ebe1b1274ac12903851b8e3af86e29d270f4c1ea84fc9d2311dc24e42538176077c1294e8f854e3a36116838b06e93a2e09681889d1306bc0d5838d028d1be635386f89d0f04840124e85832a0712741c6f11d031d8c3664e7f8ed21b4e39c86d29cfb1d8c3b04e7b870a0eea73cc38b049939de3b087630de139d60c980bd0d930e3c0d746a58d4a1b220d6c193035939ce0c7850506fa0682738c1910a320e5c0db4539884a110a29bc53909b214da737c5c906de13f2736c42908b1) (q (ReplayFast.packedGroup 6 0x41461d483c0a09f0ea413a504d8a1e3f9a825c6530d1141261cf864d0d11069609d81a4a08f03846ea504581c209d2821c5a303f141063938768a07f1a8c33e503d816206ba35ec6c50d7940ee2af85e09cf70e9c19e8e7aa07301240f15037829a191c18750358b020792819c50f1d5d40c628781aea05f1604816c03f03cd40ae02181469d0f019474341ff80ce07fa814c04502353fb62448fec8eb7019c3ad502780863de40a48e9f1d11409602281e6a02f012480b50238a523a127bcc0431ef140862c6804d1be13b960358ee4a03f01242c582d303d1225e1fa8896a03b163402683e88b8f08dc1ba44a78b8e08da251c4a7094613f280dc24106e93e260268f888e7f113c39f50198e1e1ab280bc581202b0b340f450138af20f72754c5791d514046153830ea01f0be41a3500d8b5e07ea382c59700a200a408383f10e0a01da122c2c70489137e39084dea017162c0f45009854e0eb4187500389c212da800c38b1d393fbe05a84469fb300fc0308f889faf16040f34245848a078a7cec03f049d3e262d185811be33e1c0fd81e904d2079a6f7c58d03d137b61c383bb1bd70d8c1284de78b1a079a6efc03f03c535562938f929a97149c2594d158a563bc2226c38d0a2206b2223c44709ca11321edc03707b5338e2d780e503f532f62ee862083ff09ac2d481fe84ab048412a8f4a8eb709ac3a740d381a632f23a4c3a707791c2601984310a91197e29986e10e65152623887170e2a3aec7868548860f015c183825d1f390b2e15382d4859308d42b440d381a601846a682cb07d6015c6a58fc916722cec6ac859907e21c24385874905be197c20985a31eee353c0fd8f871fb23454332825705c21d6c6ab8d5b19c615f416485bb03fa187c6aa8f891aa5197e02b8d510cbe353c08190011d41352e16583eb01a6351c6a584131a9e19cc3368fee9a97351c6a8866b0ce235646f88d5696ef13c427d845a8e73155c2f042cb81a6352c6f3873916ea2ddc6ef8fc91bda198c6f58def08ba07f416583b90691377e6ef866b0ce237b46f58df18b5a3e9a6f4c5c70107020c11b4d4b9fae400c6a54de79be237a42098de69be310242058df08cbf197c6a850079d1e10c47fe5003881635427ebc0d30b66197e7eb86691f923562172c3ab078106ce26984c71231034e65e8d451a9a040c80181b3082610446a48d4f00ae396c38686dd0b3609640e582e10e121ad406980d100061c1c75d84bb1a2a0b9432f41b3841a3542069c1b301a53afe2b8807f006608fc04e8ebf07b9400e8018f0a8e7310246a7472f87561cba0d9c1b30e72072a802c59d0af618642dd465f9ab2197c6ab50038816352a800c52d09ad3ffe7818ffd9fba11c27f7cfef08b90f6e24283da9ff715ec2dd4fab9e3a3eaa7fcc6c51ce53fbe7f78d589fef16141f44fef9fde355a7fac3a9077d3fce3178fc0906b134c26388349fe314342214e8f80663a3a7f7c6291f813fb62ba83de8d3b1a740684feb8bfa11727f4c4ed0a853f9e1c481ac9fcb0eac0df4fe3875e06fa042c08501813786154812a9ba30ab4095475f8ebe37841068dd09fc314440d5469d8d6a1a727efc4ed0a813f7638787009fb714940e04fd99a96353c2498d149faf354433a8d469f9f109c0454f9196ea2ddc27e4ef58a560702754c43107b915262a483dc9d4f017c39b4ea18b26185c1f8876108e537e630b860f1bf13a3e2188f0289d713ac279845a9d13027c0124e6f8d1e0f0a710c3af1bab149474247638a1e06aa3afc223041237523aeceff0a463f323a7c5a903f51d2e2918f568e730b840b6473782d605bc1d7872f8a563a12396ceff0a463a3a35cc1770d711cae0358fce8e53064c744471b8d0239ba38ccea91d4d1c463048f908df7198c71043e18a363bd20d0c18f034106e60c881b883bb144475041c9839207720d1c18f034506960c781a4833b063c0ce419f831e067a1ecc3c707b10f6e1e383da83e30f1c1f041bb832206ea0dbc191036d06d60c881b48397072c0f846cb8df61b2a35bc6fb0d6d1bbe39c87368d831ce436042a58dde0a9236fc72f0dbd1b863af86e086ab1d7c1aa46ed8ec61bb234fc74b0d3d1c3e3a787188d5f1d7435744df8e5a137a376c72909bd1b8639584de88f31c6c23c44218e1e108236fc71108410d563768354854b1b84152469f8dbe0a92003c69f000d1a7634e80069fab157c2f1430780ae0c1a7e9c50f1e593d460e88f509cb7016c72d4ea387523a8a21dc3cf08753b8e0338ee28d93064c364412b832e04aa31ac67f0c6908de0ea823683f7074c0fd41f983a607e20d4c193035106ae0c981aa8363064c0d841eb83a207aa0f4c1d103d107960e881e483cf07440f341f783a607da1f4c3cf07d1172634085c88567075c159448187aa12020f1c1d103c507060ca81c0838f06540e341bf832a06fa184c06b06113dde0358f769d8701bc7614fd186d20d8c1864fcf83a605b407081f684ab0354012424f849e0d6c12a4fcd89ca117a7e5c5fd0c413dbe01b8f6e9e3b1384747c4e508b509a61d68e8e83fb01840e98f1d0b52098c13481fc85930ee41644fc980c23e0236ec6ef0db907f60fe8fc785e20dd27e2c42308913f0e2938f569f83169432c4eed8b8239b2768c5171dd90c260e983091da13efe27984bc9f7b074c17e85ad03f1) (ReplayFast.packedGroup 6 0x21823a3c23f086a2184141829d139217f44fb471b86ba0dbc12887d30ae61c6c39e474580fe03ec04e471b847e0d741b7825109f613a42248abf0866042438d473d89f613a45528041007e00f42258afb15c6086457b910508262b745758af3090a27ca2cacffd07b915ce57084fb09d211242b98105047e01cc1ae836f04a2165438dc11b10c11656219822517d115ce10b81e5047e0d741b78251032e06642b98ed50b291a860c9893b027627ca2cac4e909f6112c88289f88ae708fc1ae836f04a22dc427d84e90892353430a89f70c3a2e1a1ebc4351d7d07963e9800f00220d741b7825109f613c41b284e906d613dc38d857304e20f5c10b822504421a842ca8b7f181207945df46a186d613dc5718af715d207962c085a31f0207922cac4e909f61f4c1b783650ae609c41eb8217044a1654225827506ba09440829105047e039443041e58ad2079431a4595809a012c5718b7916362c4c2018b750e0a35321ebc4f109f61f4c2ca86a107ae2abc10c8ac708061162350c595154a08fc1ae836f04a20d942b9827509f613a42258ab9086a03947c688608b2b0dbc1b2857304ea03943e9803f15f613a427d804108960d741b7825106ca15cc1388b5f032613c427b8595155e2bac10c8215179a2ec47e48f7708262f5c5978bcb096e125449e89f5012621922cac36f06ca15cc3e9803f15f613a427d8041089600f41388257004e0d74128859515c610d443081091a9916563048215220a15c42de81931276174439e87430e8a1d1c38186a10be607c40e4858f0b2a04ec7c38b2105fa2c9a7c6caa502122afa557cf8d009a01045574f8d957200fc5b94ba7821604145784b7188663532589c197032a05fc0b98b7116560bec0b4457396262ce42b98b1317da085c10c81fb0b462b1a5b6c51921b523260b98f8c8ae72b8427484fb0fa60104225835d06de09445898b5f15f60104304857316e610d44e489f704b62e9c5b64573808208641008573086a2f345be8b8e8ae708042b9803d0c1216f40138193127617444fb87450d422e9c0e488c902662c72589cb1316bd2df62d181fa962706640cb8ed50fa600fc0138b13154a082c57281fb0b46089457b4b1396262df25d3c1fb0b4618825becab904162e3c0fd85a3044a2f32589c4350ae21c4638887430e060f7257dcb1321fe2bea589c23b047e2df2584cb0904ba09645d34b0989f613c427484f71612096c589510187a2116a5d1c1970332441a3e9cba306ba0dbc128910109f613a422487d315ca08041068ae31fae2bda3e9c197033208fc3e9910508663b545cb910984023532883c1e703a2154c01247d5872e0ed23e9c19703321f4c3ea8024a20b4414219842f15d5441657884351791440e5e8841117db2fb4100821715612fb65b6820b155d2f465e88219041a2db25e8cb7904022e7a5d1c35d06de0944880819703322e8c5e8802503a208045be4bd186ba0dbc1288afb09f613a41e7844b17a2440c5f68b7ca207154c0f3510189f6065c274819903a600941e785530896440457d910303ce2df2881c3cf17a22fb611d87d508622fb2880c4e909f60f3c225910109d213ec1e7844b047a1f548818aeb085e2bc2881c3cf220544062a983cf220208fc3ea9103886a10cc5e4510183ce2b8a87fc23d15c543f60a981b4a04316bc037902083cb0b3c0f250fb8136068a2e9c5d30bb215a287cc3f501e63faa2e2c6810b8a13f287bc50520b943d60ae8163004943ce28b818f0a0a1b820f5c2d303d543c61198274a1df0f3c1e98442a1db145c8248ee90a6543ae1d7852902ca3bc2874c3af02c206fa873c50521a9439628290d51d6e14ca871c50521aa3adc29a50e18d9a14da35bc6b70e75437e05c81b0a1bb13cc27684b6a1b706e486cc6cd0a65435e73e8e81074a42e40dc85ed0196118a7dfc5271f7e118a7b3c647029a3d9a86ac3830122068a869c0df07fe1172868c5e90c41433e04680cb022d433623b84c5091906ee1d281ba84ef0d6c86541eb8b1607aa139c27706c609ca865c0e50bfa09d2864c58103d51276325849ca18f02cc0d550c58d1e1512861c5ad03f1430623e812aa17f019c0fb50bd9f4a117285dc5ef21730e9428f868aa16f0dfc0ed8331058142d6215808aa167161c0f344a98ab212a2858c1f3068942be33c90530d1106ee73f81ba9da7032c76950ad8b0e0792855c50f1ec542a62f78686a14f169430050a58a02133429750a381663ac2850c42308850af61a882bca13f17f4072845ea13b053424ec47709861272844c42b2111426e2ed85d50ad141e628d9078a133192c84bc3990d114256072826ea127410424e50498a2e412238ec4770986192c246871d0d1142462868540a11702b4845508f81ca1d72846c5ef0d15422e0508024a11303640455087854e0b62842c6930a89420e28f9048a10302d408d507f8dce1b4283ec5a903f141ee28781aca0ef0e3c83b472383e6037413746cb8d961c8a3acc6f90eb141e63258688a0ef143c81e50758b0e07a2839c38720a10ba60f782e8a0e3138c77f506f80ce009281dc551207541b62879066a0d71bbc29750698bba02d412850678d1e3d8a823c3b1208d41962638536a0c70e9434490619cfe06e282fce7d0d11417609981a0a0b70b7482cc3690499415e1b1824ca0ab19e4829c6a30ecd))) (q (q (ReplayFast.packedGroup 6 0x4d441f46ad827604dc41145e583a2011401244638b0a011c21f83e886d72d74014c6d90f4617943a3824903ca01bc36c87a30e8e09240f285e500ce1e8c27d84f108c6170436c836b09ee17942d4871b1dca089410b8bdf161e2cc45bc805101fe161c12481e515ee0064004802900fe3c840f482cd059e2c8c31a81731f7a095c06886b50d5a01da38dc22515f51b6627d84f10db22ae444b824903ca00247eb857b0e3616ec2ee901d07f2105a55cc4fb09e2401420384588493011412448978e362fb42d1889710ca2b5a44bc71b17da085c2d18b8710cb15ec44b47e18086044a3d1c71b15551d1e59c821f16b109262c3824903cd1c6e3a38b3d00c21c6c0f287e10f451d1e38d820916811c6e27d84f10e8e1c6c02e806100c6017c596820d15711c6e3a38197032a079401d871b0fc22b74594816b02d20bfc4324add97a23b94595821916611f8612487e095732cc4802846290cb13c427b840b082612ca3a3c747001200ec0f2444b832e0664225474795c22ae456f814d09e213dc03e81e5021e21945e8840b082612d43a38add0402034a432c4fb032e13c40cc81d310c92ae656f8ae11572074c8814ae189f613c47834adf89f613c42c381e704923c1c0f24add89ee13c40a684b517362e4c5c78b1d092612140bb890e90eb216c04d887495a70dbc1ae819303320304062804504992b360cb819903a601bc0124ac789f6064c2748199018a02fc02384429587032c22d4ab180d60bec0fb4aa98a3e06e2553cfdd07b927d674183b4912301bc806477596b2083459e45e5841608945cf45938a3e420c73f8ef68ae7079457080fb020a2c1c02e8aaa8897154c2aa802483cb079422585730b2640145f44593912217942b9859304462edc7c083c517e6198c5f745938d5e15ce55485730bca112c2d481fb04ae2b8408485ed1122074c55c81ed0eea2f144fa859300ae2b723bac199032e17940e98aa7004a112c3ad8ae1021213ec27488911572111421881170ee92a9e2b9861703ca179444881d31572112c8028ae10212401c5534aaf9ffa3a3a554c5730bca22440e9819703320f44012803f04322ce2553c03f156115ce0f285e509f613a444881d31572111422590050eb62b841b7819706ba06645e6843100662ddc1e88025007e00f41258b79164608ec2bc857290cb4404012444b955222442f281d3032e06642258be910ca0f44012803f0d5f08646a6444b912217940e984fb032e13c40cc844b007e2a9a225c8910bca2aa435784fb09d2074c55c844506de0d741b2824b10ca403413a8aaf156203942254ab1979a08645b94aa7804a2a961e884588d5f08e43f086af154d1f8601f8ba28d5f074c55c8aa5032e066435787e107a200940138aaf021208ec2188b791bf23ffa557cae304322bda554c4fb112213c42058458954f2bc411d8d4c954b2a9457540058862001244bc61f0b751e8e59c82151681179644888970bca21942058bd08bcb179444b8aaf15521e8a3f0c4fb09e213a427b8aef04763e423d1c4fb09e213a427b84551f2208645ef45e586ba0dbc44b824b03ca1e8c5848bd109f613c42f28f090806116a3d1caa706ca0dbc1378aaf06ba225c125819315621f143d1823b01362dd43f08f0908062f42558c89115622ae60cb8199079e01040124ab186de0d7444b824b03ca13ec27884e9088a2f442f2845e954f225c5534aaf87d6225c4328bd1155307941ae836f112e092c44885e508223c22553cae504022b8a552c23b16e5225e5a78199032e3b5427d84e9088a22445708199032e074401f80251daa2d1c2188b3d041a08245ac8b410826405c5aa8b19090a2002357c3eb10c9027630c85e0800b00cc23887090e2e0014357809c91232abc4488897154a07924facbd313ea2c32552c4fb09e2401422c49f58eb62e3a44bcac7032e066410b89f516f122465578b5903ca40140f2857b0332065c1e88aa703a6009401385af09f60dbc1b284e9080611145588eb9201a101c7c0827519c62a945d388910b76187c5fb489191222f4c5e58bd7165e183c24a88970c3e2f6a448c4f109ee12dc5548af3180610c44484aa995522c0460a8b350862183c027817b08e2406403b4aa9912210c457e8adf0c1e125444b861f160922463258890954b13c427b84b709f613a42228aa5157e2ae45548f8d15862b4c218849511212ac60f28ab1159a187c1108bc2959b2a9c2d78ffb03c92ac60f2857b154e16bc55885ba956b147c8314ab18c3e2b5a553cb1b15622afc5528b1303ca13ec1b7819706ca13a40cc820917da2ad476a9017080e111455c8aa7158610c4242900504e22b3412d8a1a96372c4c27d819709d206645d3820b04422fb45728b9717163b5480b8407088a2e3c58e8b9b0862121408d888e96272abc563820b173d2bee1108bba95d3168c2dd486f90de219c42f827f1115219e13d828910cd21be42c886f052a21b20f5c04903d52b7603f8f9e955f089455549f59daa10624f9c55f0bd124f616785ea90cb13ec2788458860f01fc07d83068fa7065c0c9804902851d1e0cb819302851cf60cb8195095a05aa38dc19703323e2a36cc59d0b421162350c5570bd115ce35086d907b9112e084843110c107965ae87d306ba0dbc12884fb09d207942b9873d047e1c6c020844b00f61d1c5e491050212) (ReplayFast.packedGroup 6 0x13445494a7b8a220e347c849019202132c53d5183a08212628c0c47d09f945fe36886bf0311338e1c681930a2207742f38ce2a2fb0b648bc8f0499c7338c5cd5025a2f2409416a517b819617b46aa500d8a3e0e947408e7d201945e616a858b05b145de32384bca027147426290129c670b5c2c38e32a2eb00f40a151738ed21b4c58051719cfa2c728b7c06502d145b602e807ca2d73d040048f4ea2d30ce46225167885e2dc28b2c3ab1d09458e2d6865a8d4b1a943b45153945609f45f48a04811313e404484290b8d084610891531889458626e871f09193a5e74b83b48297193c23b851d02951af635e818ca2bb14248ae515f9e8200247954a8185320a74540515d826a068282bc64d0cf10ef682b83bca0c70e6c831513b87160b0c89d515b87d24074023824aa2370e2c0ef911aa2b300440118142a227167c889865a94530a0c14e8a28a2af029404551558442454e112820b1bf944f689e86d0a2a33d3477a514f8c962ad28a6c3f708b9452e2ee8622a29317242b451478846449a8a2c6910785404e23b814a99070e9428f901321713176641821918b9450e2738b9a94c7192c53151418bfa1a4288ac3a5222931ae635820d190544fe153830aa27b1afc0c5513b84860dd289cc52b226d1c6e38d824aa26f3bc40328e84a26b0e2c09f80b7035144ce03e912f007a06a2898ce7d163544be01d807c956f2adc1118ac8a25b017c0b4512b9df63d0412851298c9a2ad2893c3f50a4e1162892c3690495448e0858cc4a24318ec16e511f80ba01f400580f4a23b3da4113c05f00f9086e28e83a51636055c80942038406086c1078d448407310c1018c408423089c108820f1899089e6b382271885445e1d19078a22715442dd4d3f9c4e34fc0bc8c80a2170e848854ecb80be05ba5f4c29915062fa41d4911297d3444c14c8a83222e0cf4534891f062e3b2c4e08151073a445487f864d03da2fa2765d113045a0a747658aa2a23700ec12551198c8e1a32771cee306e9445e14c8a831d46444a88ac22d04de3ab406585ed220e2aa2572c1e115c9444e1418a2aa22300340b7510f84ea09bc2d4910d80c23e1a885c5ef17ae441e73f90b8a20b146c5c35103845a3b2a5c9c5db17253b2e1d88eca9d23131474842eb82a20baa880c14d1de143fe28f8ef6a1fb3ef483e8ec303ee42fc87dc06b1f7d437e05e85111f8942a627584b4a11b055432982eca1071a545b54ecb8bfa3b2a81bc5ed206d41be34c8d82a0c71934854505d85262812825c5dd049d08d611a85c8a07b0fd420b503781963e4a5dbcbb70ed540661fa845ca02739fc0db500d963a40dc0db4fff8a5617f40798f929fdb075c6fc4fe383ea3ab2769d0b91da62aa2706c4351c193ebe340823106e92f5e28f8bd69f530b8c5db4f4d81de3d327cfc3a103713a360788fae81db065c1548e8c81cf03b40734f91827e437a7c6ce9f0ad13e2e0ef8f2a9f073d0400486609eff18ec16b4f798c760b627a8c13d027e0092792c58b0c753c2687a8ef09e0f102422d4ed580863ea275fc36906b60b5a073c0e700493aa67788e9502dd3a8615586349c670b5c16c8e238092079a360c6c10ded172621485c89bf30aa40124de787163a3474f82ab0ad12c3e0308b0e99c704f40124ac789e61162212c425084e08da274c4e909f62b1c2244c15835a2fcc0d742c99d3e0b241ba4c09808a3f5a601c0671f012fde0338f8697e7010c0614bef835e06b4021866097d341fc1764bdf85560dd25edc3cf07a210525ebc0cf03712f4e1ba8e9f046215a2552c3d315492f0e1c58bc297a307841274bcd803605ba5e5c06103ed2f260438236978b2da41344bc3849a2efe161837497770ce46c14bb78df20ed25d8c38f017a09425d3cb2f03ce00fc20e4b9f8bea17e42b44b9b871a06b25cbc52708bd2e4e1c581e1045a09325c7c3f5097117de2fb85fb0ad12e2e0818ea08bcf002c2f34b8787464232577c51515dd219e143886696ff147487e43d781f60f5a5bcc38120b92dd60378ce2806300c47544479879a11e2152c1cf05491a7e0e7869e8dbf0f2c36f442187961082593c383164d2c7628f8b1c96370e7c58d453f8a4614fa5b9c50d1f892dc601c90128e7b01b439e4b59806e3fb25a3c05f1e952d061c7903c848b01141224b3d87563752598ce330cc619ac3348e2283bb064c0ee41c78a56071a56bc58915ad2b361e88acc965f01346f34b2d809a3d4225bc3a51d0239f428f8b1d036e191c0a684b69657140c2328534964f142c87d4b238a160ed474b90fa964314141c084d30a663adc87b4b1d874a1a2258dc51b20950b8e28f8e811cfa06dc171868886a3142c1a841c7876203cc0e34b138a2e14ca587c05d04e52c3628a85050a652c1e0b28fe28a7f143429f414b829606da582c36306ae0932580c51d02a606da089c0e302252bf628c85351da21cc42f68e811e7a032c0dc4afb8a562bde0718e8495e714cc578cee90d112bbe2608e9095d709c413a808120dd2b961c5905905ad0bbe177845e95c714440d74ae18d4e06e21a8c09303450bbe7a0806908b10bb6177835105d92b7e02181a71f063de256ec587048e079a56bc04b07d12ae602f8ed68bcb065c0cc85e4912f160c7bf47a39d763c0a3a3c0b50bc11c6e2ee80c08db3006479246b58c321802356c6ad1056)) (q (ReplayFast.packedGroup 6 0x39ec5fb8c1e846b49ac2968009046a0e2c0ef903f0832106c02383e70096092c1b48efb05ba0b54295845909e6135c3108fb30c7612f42ac8ee51e1540fe11a81df071649ac93a85b30c3e093c1268043008e0da47cb841705aa18dc25f831724b6145c299903f0e6908d6296926b046a106420d83e507ce4344214912709ad08d6296926b001e0024008861f0b6e16e493b82350ad20aac34a8385075249ec2068047009601340f282dd17be18ac75e82611eca2efc60f527b8a5a49ac30f85b70b7249dc11a869524ea496c008800f0ad203cc0658417097e39ec7b484d70a4e449c23d8423097a031432392570a2e2bcc55a839f109949e629987310e663a043628aa9107549de007801101ea065429584591cda15a41558695070a0eac04452759e7204fc5cd52738a2e2bca938c5050a02210a4f9c55113e5374e29686948b2b10bc2b8859498af374c631820118ad374e10b820b1ba549be5df9234a4db1444221526b8a5a3db41fa852d177e1a5473d8fa5246949a61d28b6c9077211c41d8b2710a1499e0498922a4cb468c063498393062c9c49540af815e0092931c5550ac617a286cc58720591a862a686a0836b146486c81b481ff03fc0818c48a4c31414281896ca4bf211c1468bc8a4bb140c44940f58016002407a4bd387162f4a101c203188a085c6a3525b8a0a14044ba4e0d9c1a386a91ec6c5164d416e56b82d69f2f0e2c82d4cc59f2e1162642c36106ae0b7260fcd650402353a083c337247904061be837b128103e6083810101f2326a5dfc4d3177d03e607c8c48820303f40808c1e8d9b1b340db4107998a32140838c24a45f146486c81b6977f131c91742c7858e2efa92cc5890c75495e92b8c9b020a312292bc1090216307a92ac36906b60b72929c569230e007a89fc06500ce44fa928c503136948b61bd87d690bf48b442f524f8a0629ca6fcce9f1bf20dd26b5c25d04b235aa41ac3f510694936266889490bf217c4e3828f10d948b614c922ca49715642a6863a9eff07440eb8f7ea493177486f5247899a26ea922d24705324912923c8490502213a922c28313152b8e0598ae29eff159c2aa8f7ea48714641cb8ae09793260c147884e8abf0e340c9855f17922f7a919c4d3246549064fa81b8a47f0e845b6523d864e268291dc5032473140454552378162046a91acd650416312a890c1e7224148ce26688fca463131c46650db8a320e5c86d522f899a243a916c281051a2162915c4d30cf545e61bd88689ef345e47bc4bcd80262f3242fc28304f2217a769ce7d1d0208b41d68ed2a453138c31a46418aca154c3205227875e2bea912c3a1160141d6128804920e9488e1c4921ca4430d141e1521f9546487c83982851455487e5518291140942b659790ad1eb6111a90ec3a707810b9e1d2815105cd3d1e787859d1e8d486e26590ff82a645fc5804af78a560eac57b42e785ce43fa90ccf5b207206a290bc37505e209ba90ac1532279484e2c5863c8c6718cc527401fa3ee007c2b4516fa0a645ba908c03f00f9414e00d801501e9007e36c801f01e93c2618e8e34834b0e0428481a49503414c33d4a298a523c22501ca81140641cc514520f80d63b3a906c3ab1a291a361cf868c97af0e8c5eb4971826625c2905cc951eb6351a904c165038d481e0238660a40b11ec27e4f118b563c4232ac6550979480e2f58dcea40304dc8664bb18bba2ec2175c2a306360baa8ffc0cb08b945ce1d2917320f10b961c482e4a3fb04a427e51fb827633b28fcc5870bc147de00e801701e918b6316863c8c6718e454d42b38c6611f41594fcd89c23f328fac3ad1d5946461cc9190a3e711fc31a51f1992a04246ba51ef999e040c6d751ed999e03fc62a51eb8036003406051e9803603028f3ce811cfa3b4a8f2c14d038d478e3489072a3c30de4132468d8a361a328efc3f50835477636291ae92e304dc4b851db86563a5c5bc51d9828a04d467251d7807603028eac54d0c013cd60aa8f34a3a70eac8e8c387078109961cc8264a39f1bc48e6ce7d20f1472e0658ab4a3931d9483c51c78c52196a8e2c5a10ad140361d6900c84cb0cb41da408784ca021a79ac39f0ca63cd458d51c3849647062c391b2a37f07cc13751bd8bda0f828ddc22d1d3a46e612691b7808a46d62c081e8a36700fc0f4500d9d0239f480683691da546c62d18bf6a35f0e04284813b03410e4e1c983b49da70e9476951ad8d8a06828d5c04d1bdd46a6006801500f9469e022900aa34b13b422251a3808a010c16a51a1818a329a531c64d14c5467e8b886f0a223467c88880c285b30b6402482d6a33f004c00480c2a33b197471b42e3873e0b8c36151538a3e0e940db505d874a0b8a554c3a5155139fe2db83f708312fa68a98ec51cfe2a0c5f4905ca3370fd47df4e7f9cf62704534839d123e147c87f864d1cfd46661c28f26a32f17f47c94fcf8466029c7e7519587ea42a629390a8a32717b40658272a17b42f41395191976e1a2a8c3c1d503a609c283fce8d230d39fe73f868885cf41fc1735061a1720e9428f9060a31f0b548bc81e68d1b194c346518d8aae178a8c5c5ed217146260b0815b0049461e13990f103e600925efc67f17bd4616021804505b5280e147829d14053e462d48f86840f313462182071881129e272842b1829021e04384a69527) (ReplayFast.packedGroup 6 0xb5e16b8f7f0e6649a436289811e6231b25d1c2ab067a007c08c80e5217e036406f811b076e0e1460f86211bd23c2c1618b2f008a2e8c1ba80c709ce428260fc2491e152b9607181188557007c15592370a5a1a5400f82ab0716307c30f8ae51daa0eec1b18ea9016a0e2c7754f05879e0f4420b4eeb897e456c81e8bbe9d530aac00f8ea91daa02d49308e7b1c67032c57b9269198b43b44d34c1f803e3aa40728e7b217e0842572c57d15c90aae155861d003e04643ad82108bd3145c775853288a7149c6624441983e031a155c2ab1ba50e6e2a985610bd10aae00f83851d52037c06c82ab0b960dac1cd83d1089e114c08d83bb06c2468c8c78e330b063e7c2208f049f3f498c7a8926487370aac30f839b08350aae00f8ea907360aac1fa8b7524dd3e2e26384d3225223da75fc4d324610aae00f86211d52037c072839b0556108c22c852716fa49ba155c621070a0e6c2db85b9082e0f3c59782ab1d7d3dfe282895d12f2086c49a4f4fa1da257260fc01b02850e6e1cd861f0a5a3db426b8419224e108c60f439b8a5a1a542968f6d070a007c75480d901be038c2968f391daa0eec73d8361204a468c26b8ecd0736149c7bf926b24ea031a798c38303453b5608d801e8d4b1a947394ea98232007a578c0130012031a563cb2713bd200674b81a281130aac04444578a4e16842cf8ac68737108c310840d080e3ce422142d78a2e14cc28282d7156a24d216bc95d0c9e25e200fc52d0d2a3aa457885fd0c3a200422b801f0a5a0b5c7b68fc309ad0b5e2f684bf05ae0cf491d80ff07350b5e29682d69d7f416c16a42d7871a0eec7b68f1d08322e6c80e8ad705ad3aa657885fd0bda200425f8457003e14b407f86951cf649c41cdc5170a661cc473e839a9c0f146429987311cfa42e26f6c0cf247d2bce1cb8b0095e3200400f852d1eda117241ac0cf1f3d200600f8af11ba639ec8cc8af30c3a17e40fc80ff106a2002579cdd31cf6007c5794835906a106a578c01f1bda2bc400f80ff1ba60cf47d2883510012bc630e8af09bdb106c64dc61d08b912d629384b498ff2b5c75f46cd8d9a14d2631c5af0ad1307e2c2901d07d23a8460f4c258a321b0c3628e810e6606e408185348557075c1b482ab22910c2618484b295e711747d29235106a03fe07f912318492bc600f845d1ba60cf47d283f524dd20067038c7f041a318a253caf10a691296253845a85af0d841ab82d688af14ac00f852d1d0a0eac34a443d803600340614235886a326a00fc01f071608d422b85f50bf2115422885fd0c3a186c6e98f8b094a0eec6f6836106ca0eac040905920a60e2c76a917d087a1062289c125028512967c5845708aa114406583b7067a12948b7851324b60e2c5ef852d0836021c25f84d708f63d3a289c0f507163cc40f08800894b0cf41c58bdf0a5a3bc425280e9032a106c20c808709ae0f3c1f2867f02ba2bca252cef101de065429681c30a260dc475484a508353e2e1c5845521be3e2c1dd836324fa09327c5c193076e0cf493b81ff1e153186100821718c10e6e85c868b10920e6c4264bdf83a2494a0e1c38b049a3e2c128401f803e08d430e8dd31cf607fc108408788320f3c1f18568803f070c11a80870bea17e422a84510bfa187430d8dd3070a0edc19e81ff24fe13a45ef801f224245ac9408446a2430f8c93641c381de03a40ca8235010e1154228861d0c36374c1c283b7067a2f7c0ff927f250610641e783e507c6070c7f69120a50749b4940cb2f1e1549fe785927da03a106293dc3991da149e627784f908b1416606081df20b2468a4c0d0ed13012c8e1c18b22956f2adc1108225177949de1c582c3059a2e6c0d484e7203549d67a881aca4d70f542b2855b0cb612f292fc37d0345494e0ea824ca30b1b1437990d187320ed281fc5030a02286a5e4cbc90532497a7fbc501101d3ece2c385e89ee346143304ac7958e12f2750c5831ee217a2703c20b044a381a6f3c50114f1307e02582da94eb307c47e84c914e9307e26784c111fd0f9e1d383a91d8508d6935823507ce307c20c8621197a3fda60fcdd307ce0e2c11a926b1e72187c2db85b91bce39ec5fb8c1f06c6094404080c10846449c221840d24dd307e2968fb31cf62fdc1c58f3907763ab440084230892116489384ef09e2135c5df8bc30482307a400c38b22560064065852d1e560fa47988251082e0b0c167836f06e212fc26b8bd308f63a84323925b10013ece0ca852b01d20eac7788aa508b213e42118af307d2057426b8416936f131c26689b698db43b44944c21984204246364de78b7216dc30f8dd307ce08d49358f39019614b40c990df07d248ec20b84bf09ae149c8938aa51cda13cc27c842b173639ec09e8af31bce0ea48b78f4f9e9e12f26f3ce7b24760e2c06583bb1bce494c1688ea11e9f191c4004af3871603bc1d58f291bf1200628b8af3156a0e8c1cf89888ab3140c280880087cf08d4935852d07ce106420d8f4f0b0a15641f44f4f8c420f9e11a83e71e9e49ac79c861f0b723f141f4841724ae374c1c284bf019614b426b8527224e2a9427d842b1f6603cc07783ab1fda02227d9c51724b649e277dc50321d90f9e11a926b1e7214b41c683e7083606bc3308559a28e135a1f3c38d046a49ac79c852d0b6e3f5c0d786610846449c26b8bbf1ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c56482490b0e2be4631856908622e842d38c0b04e2096c20483fb17f6287446c84c5143501a6034854916b62d24204854b0ada0744631858b16c515b62a58033085e18442e5905b0ada18842e88bfe8adb15b42418b568adb22442fe8a888a970f44340867f03a2152c2d385690b1608345d584090cde2e722a5c20d1751152603483d10d0219fc0e88ac9159e169c2b4858b15a20fce331866f15aa3e34562406980660fcc55d842f1592181c2f685cb20b60dc41b385490c42287c36c8271156e01a47c08f8b204a2b521f9c0330c0e17b42e5905b007e018c2a5856d0c421814217871108121b6435983f315ea162c3378afe8db317b41b8836704ea224450f825d1615181603186070bda0dc41b386050d6609d4448820d17211ace087807c8c0b172c1b8835f04a22bb4219823f13ed0fce00181d107e600fc0f3823909de0f440e884e70d0213e41b98f110ada00cc21786050e861c0c7478b030cd2102460c454b8066181c2e58bcf085e2f3c2f6905b0c4210245fd854b0b1630342e8c4831511152e82d85ed06ce07446318ba717423ab412d8a1e8a93095c12d8891156511c60018b4c88c3083459f43f397662f62019c00317ba3dfc5f5803300062f747bf8beb07a21a0427c837309de139c0e8858b1e223e2c754409d8d023eca019cbf10cc619bc5fa8f8d17cd000e5a88b4920b61a0433f81d121ee00cc2c0859d0db215a40088fd7013a3c3c1b8835f0c06187412883f3085e000c58b875b21ae034456c43f3a2461d6c5d2820b15960346087912e813b1a0404e4033969200cc217843101a2301c1248af881a343dc5a4803308622c92019d0f71692416c1f580d122520fcc7a280cb08320174908810f00662be21f9d05b01a244a487b8b4907d63d143ad8aaf1d1e1bf43808f0d0e1e042472d84710c222e92068d0f707e603441248af90e122abc56d40d187e6180c87b8b49177a301c57c800316221d6c5d0820b15862b22001c57100ae040c23885490e2e1c5400184611d763c343598d0f01a2152c13c85d0977b43dc1f98b2587d613e4277845b155f1d6c557820d044a2acc561c05d021e4842557c20d15cd1c261f584f909de2b0a1f9cb251692180c38490f702122abc019c67f180e2c442b880330eb61bf45d08f0d07e6123c3258fc1181d2c9687b861b0b0e43dc8908baf04162ebc1068ac9041a08245de83c5009230346088b25202a303a384c05701fa1c22585cb11041a2c2a890c3eb09f213bc89051298d0247e2891c3eb1e8b13e47a251218eb6116a790c59d24f13b567909278806700cc76a50f787d649e25e0c66f0cea2f0286fc491175940565e78b590dfa3c3480a85ad1cb62e8280ac67f0cb2196c24782fd07e62e82775d1a9028d012602490149833198c7758c00982330443318c18a1af082c5d7505b89f2139c2228249088541667bf81d10b1a318c5eac20b17412ece335866317663e2c5ea46058b7a18142e850258cc62b4236ec20d1565072e36e81ca9eff07442c08f7e98c71a0433f83d118c53f0e23085ce9e4b19fc7924f9f8cfe16b432c4f8d8cfe16ac25586589f1719fc167921283772c7428f81ba9eff1a0433f83d123892f6634084f906e613bc2738bd9178e3cd61e88f109e0b19c45f84eeb8cfe18ea76ac43507b91fc632587f09d532fd43358bb89c671a0433f81d1079e16342b44aa7885e15c45538474995708f46554de9871206a2687c42f0ae20fc400083dc8427081c10f82131a891f8601e87e0990313342808b1298db17bc768439386460e4a62bc52507563bc2618c1511dee0c6c8bf41c986920c3a01ac0350aee072260fc2cf234d2fb65f68c81030630c25f6c18502fe343a1f9c59b07e51c4621a80330e21129e28b84a697a701840fd43bd870e0ef25d1c4d30a6d28a61d58a28971705441ce922e95fb0a8c79a4aeb874a41e2556c515098e14ca4dbc381034126060338b7c893f192c24f4801874649ca00fc01f1ba51c7602b8b8a8bcf064c2f3457d8afa2ba235cc38121ed0ac615891f28b930dbc1b585cb06ba09422afc3a515f90e6e8c38aea8557147c86b42558a361c7211bc06504a902261e386b8803f0224155801f15ee428c73d83b70236046491b809f0156039406f82370c3a37a422a839b08320f3c79983e90aaa155a1cdc193059a450c1634237823648dc04f80ab0232037c1cd80e50abe42fc1c681930a5a188460482370b720fa481e8bbf18ad08de26b8f6d0a4e08dc93c8e6d0b722a947c6439b8492498c750839b0aaf0e347a88fed05b9115e1cf8a0a86d30df440040898a5a1a54155801f070a2bdc19e83b70236046406f80891302115c25f82ab003e187430f8bdf0b6e16e42ab824d06d20dbc1b88f05097e422c5e9847f177e0fd47b284b5238e3b347cb4457803e046407290bf0236115c15545578482155c2e484ef0cfe2a942b44981803e0aac08d8089016a498419e8e330231155e161824106ea13c455285e488af3c2c3ba8241058e0b5e556822516b502260448ba30c3a0b5c2119127177d0b5e25f82ab003e046c08c80d901960cf457b80c7008e40f47c589b68113007c155833d0232039485f811b174630245f6861f0c3a036406f80cb011a0edc57b838505ae149c55282370b72022489342378a4e2a942ab85a108ae08dc93c8f691bf1) (ReplayFast.packedGroup 6 0xb9407b860307a20f3c6ca8da119e200dc5538dc90c32370c38e8ccf0eb608346b745c385ca206c36c84bf00460f441e7861d0f6a1e741be84190672203c0398ace891312246e745598efe0b9440d85c306fa1b642f685590f220d4436184d51cfa0f843cb45598b861564384c39906720da22e1c0230bfa0a1c3d245a985ca206c2e186d88ab3202404987b485cb0b942ac85a88b17162c3e14663870a1d22221c9f70d710b961e983cf05ca198c22146dd81964182338c0e10db9198e27f85a9804617b440785fd0fd20e8c26685e885cb0b942d487b51566008c33187690da61f0c3bf8bd70bfa1fa2331c517004617b485c868b074617f43dd42e58b16008c2ee85a90f6a186c17287d90efe0a4c3ff45a9804618642ee85a90bda1f641c185170a0a0f441e78415097e14cc87285e90e661dfc1d186c50fd2068c070808d022d16a628280230c3217b43e183a50bd212fc5ed4561886210bc64f426d84da158473486671c5d158633186711c6d09b671a8e6b0cd6399a11acd87046a369a011c8210e1a156c2b0860115b6154c1e883d30046148c308845b04da09ac2f191150f85008e011855b0ac2180456d8709097e17b440d846b15da14da011c70d0ab6158430087090bda2b6c25f83d107a60f3c01180e51e3a116c22285270a4602cc40d876d074a16a42f485050f011db63d087bd07c23ba458645a9874a45cc2f485050f59008e3b790b90ed21b4c3b783d107a6008c293845b01962aa2011c76d0ede156c01180190aca19643bb816b0c96054c59a8d43166e16a4348470d8ab615843008adb0e121c3426a87c3102a45cc3ce47f18c9a1fc257ac00304991c3640d85590ab615843008adb0e1212fc2f68e070f85072e0e5870c95e71a448284aed8e6239f485c87c295cf000c1b8835f04992b6e1e883d30a5603cc22d4ad987120eea56ac17f19c12b465798e830fa92b3e8ae81350d792b360ed80d295971e74579881495933bcc1da4ac5a47a1cca561c4d71b711e4e26984cd0f252af609b8c309577000c6f84ab7a30a0682365c63919d912368d786cb09192ace1e983cf0a2202cc2224aaf8a2202cc0d84265873209923a4c33d0e912a9628890c684cb0de48e78264943f37641058c5a943b0a9c19e83a7061527de75b853689130f3c6ca80230022050c407848919e123661d185e890070e6493947ef98aa08146b74743829a191c25c471588ce14d2387cee90a5d1b663848bdb0db21512384cbdb0ab6154c2dd47058756408a381c3a91e291bfe11d8cb88dfb203c31c87ee8d9b14641ce86cc8dbb0ec474246d98c3a181a308c50d21dd181e2918aa48c0b148c27e45d1826a33a22e1cb4f16a236bc2d4c53d0a763a4a2c5c3d107a614ac071845a8adb0e141e0456b886636322a5c4c709a61e5a0f8c48903e10bde17b8fc68a9317042e18274890f353c10b8c4a88e30e2482843fb87f6347424a8d9e87f7124c2488d2487e7086410a8d7886e71bfc8b340698b8247542f04033809a000c5669020800701a40198be7000638cc8d583f317720b3c5f8866f0cca0dca1f9c66d0cea0dce5fa859f17d501a61b9803300d22faa1b9c40d000501a6034803317723c9478240698066000c71991ab059e01a42d68f17000638cc03485a307e501a601980031c660dcc0348bea86e70dcc019800317ea46ac167866317e10fce0198bea86e7000c719859f00662e641068bea806700cc001858d079e1a0433f84051daa000c019840524f2000c019840f06e60fcc1068b9c87e7000c2c6837307e60fec238901f00922f021f9c4ef000616340198405081e13d471985a509660dcc1e7867f03a22e7c1f943fb800616341b9867f090e18ec1fd4471841a2c7a1fdc20d17550fce30b8a95041a437c5ca43738066000c2088b5a8067000c019837307e641640018e3317c2168c1058b9487e708941b9c00323560dcc1678033157a2b447bf83f315910dce01980030b1a07441b98abd1efe0fea1b9c03300060dcc82c822117690dce2d98ab680670fac3408003079e19fc2c68ed50065027629686908067000c719809d06e600cc2ce8bd4806700cc001820b17422e945d4824904422b9c5c68705202e2c7c0c0840d17390dce1f58f211591027611286dc8067000c719858d09f213bc0e88033013a0dcc56483fb08b216a436e43fb8a922b221b9c003165e172c1b8835f04a20dcc001804d09f213bc22d805d0d650dce2028002813b000c71980699efe3c82019c03300e6000c719806920b23c8420d40698b6600cc03980031c660fdc20d4033844a000c71980330b5210345ea40338006100493c400383a211c404e8c630ad601a47bf800300660dcc5e7802d085e0f7408586151ff90dce1128002813b000c2388f7f044a2f52034c4711efe0f44001905b0cfe0744112820b180e2e84894809d0b5e426a001c03320b6000c0e880690b023dfc5e3837307f62f8c21792790d0219fc2ce8569100618745f243fb80063dfc82d91290c3e2f921b9c00300d23dfc019905b0c0618548948be280d3000c5a681d100d20fec1b98acb0b0e152663186dc86e710241e8905b0cfe074479283730cde19a46098c17225202742d5909a86e70f4434084f906e613bc27381d117fa30042c386631e2230121fdc06907a200cc82d868106e219fc1b381d1180e)) (q (ReplayFast.packedGroup 6 0x205610082191c151f7e14f828b0fbd202e00f8be886a30e041a8464385320a3c3e8446189aa3bfa014c38703a6152c1d48bdf00524014230414983ae07441c582d480431fac010800f02921ec45f185550ace190c8fd880a8fbb142409a8ab68faf07540eb8b5f16c20dd23e6c5251de11f262868f2c8f731bc47408e7d0eb11e2607187368f0f13542a2415797ca327c11f823d1921052e0ab814a8eb32aa48c990b88cf7132c5f8465b83a607541d88bfe8c7b145c34545e3899e2cd20a0c3b50eb219ea00bc56702820e9c2ae865b0bc60ea41d58017004205a43dc81d303a2193431e878902a234bc1008d308c7b074c13c81ef0f0e054469845e382820e9c3e683a7075209e43ee41418aaa159c0a0835f0bc618f43eb83c117c6158c0e88b83047a304c40a82191819178e0a0835f07761f2419e85e2901319343fa45e38282159c2ae865b0aaa16ec0e981d10bc62ebc1008b888bc7158c2aa81d303aa074430e85e304e220245c08b6f170a096c32687dc9013074c1008bad174a193411e87cc8f930504230c1d303a211844048b7a828315542b38bf50f920e141c483b90c7a05045f187991a261fac09987b08f931f5c3e481d503ae0dd40e8823d16710506007802102812fd63eb81d303aa074431d83c317ea18745fe4bf583a2074c31d855d0aaa16ea50fcbf5143d2ffe070826e8f930dac3e48e9e8fb7378c11d8cb08f930e142ae855503a607540e88f0b0b762ffc3e48c011aa6186413c82710fb530063e481d103a63c2c00781d50042080411d82791ad2324c3ed861907352ffe0e881d31e1615742aa81d50b761f5c0ed8d530c322ff613c82710fc900a60ea81d7070e2f7c01483748ba3133c2e84bf5842e0804634471b8a1a3d8a109c387001e07540e8801d0e362f7a103c213040e359c1028d5097e314740a98b9897d70e048ed4be782fa312a5f2c23f0476354a5f1c7eb0c72202a009c013001203020a5c4c3029527d64fa81b697c336046bb86691af12f761d88dd497b7097485c4bd982a613249174bd581c63bd25e7c3b101c206fa5e3c3b117392f06854845d177b05342f68c829773133459a4bb58e62170a5d9c52707ea3d5a5d5c4c90a652cf61c4850f20622cf40d64ba98a2a2cd2586c4c916192e9e1cc833920f239dc3af4b3d98ae2d3c59e4b018a3220d2390d0cd0e422c025d0c3f509692e7e1cc879296b708b405280eb21692cee3988e7d15d52ade1be8ab68d83063436083b490433a04738437180060dc459d882104322d6a5cec5251baa00447784b99872e2e568bf81b697230df419c8e9722b91236284813b09192e360a990128e431c843684b639eee3ae420a4b5785f62f2a123c243048e0dd25a8c46d0ec23ec25a7c081008600425a6ce8516930d5c0d74b378b82169c2b44b358a0214ca222c3e501721112592c50d0a8500460088e86945300445144b1f802249d22abc0110aad2c5e0088fec962300446fc4b0b80223d42581c01123112bfe008915095f3004483f4af58022338a576c011173d2b6e0088e8c95a300447a640e78022039a164c01105910e6e008839a9597004484d45f7802217da559c01121e9174e00885d2954f00448134a758022422a11bc011046d280e0088f288ad300442b44025802200924fbc6911405240652089dd0b9a2942410c6810af6178240dc03d1e8520562bd85e38c3e178a407c67f24b1202610c820117411ee63dc82790f6d1ffe31c89fe8ff3153432c47f1824a3a541ab81ac8fdf0e5c1be8505184a068a3f4c32b15a11f6609a819e8f8700441d6822d054e09a407681990b92468c012913f237d1ef60268b2f200237ba057c011014602ba3ddc01101563a223dacd19188a05cc67247ad94ea24022f2c0110bca079235dc00d0d7510d63d68435196e10bc65a4435886610d471c47ad9c8a32e42188e3a8eff1dfc626820b1acd1dfe112820d18850f4628b909887270df41c9401180221ffc14c83d10efd1e9619c87a18a0a2c4c779875e8f3b3fe4399479781c20ec4763479386f21e4a3a1ce811cfa39c43a190968f270cac1da4791876241123c0d0db04ba17a23bbc5290ce11d7e1be90d08e2b139c27785428dfb0e9458084c921c11b361d3875e8c830cf476e458b8a2e2e1a2b2c46b0ab70e8c636454b87523ab21eac4cd21d90f4e058824a879f054436640238a2e1c5200cc5170b85004600c83d10022008c03e83cf0f3a01d43bf43cf9cf6190437e8c5080470f3c2ad85650cb6008c40d83d5097e3d942a54023879e008c1e991270b151dbe26990ec8db31c3c824458b8ab6159432d84d70db10f461e7881b1fee1e4c2c583cf1036008c1e883a523fe2db23b6c38322b91d7e19e90108e931d246f1822118b11d2610a821718e11c461d28b008e1b1fbc6ad46d98fe236da31dc75f042a08641008dfc8c233ba4852460781ca09ca2e1c4d30a6516a628b90e48ab315c438843cf8046181a1b8c37115e90b966308d4c8047008c172881b079e143c83382e510361b643ff879d0732135440788150a36192c83c87670ed23ad43698e91159605340aa87c30ff214942a9c3af1de10f3e172881b079e143401186110c363d8a244c2170402086463243cf879e0b9440d80230d1e154c2b2863b09110f3e40483cf0a161ed21e7c7ff0b5215642e191590046) (ReplayFast.packedGroup 6 0x5e18380168613193c01543078472003a182c38d15c50c062b08c9685a702cc288852b01c62d32133c4cd16d9091611a85610ad508ee40a8d5a83fb0cc47ac41eb8c9a00aa0f4c64b0055074e0a69176834f3e9418440898c9641e42658a8080ff077c58b4077860a0c041ba403180a601fc34e402b806200ac629403180621642015c0311b8219d40158dc7011235b403080771b9600c46e08b6516ce09242c3803f21b232940f48abb15ba090c11185af1b02367c0eb82f7060e2f2c1338ccc811300c41068dc080ef00c46e08b6516ce089410682190446314c6b68d591b0200fc56e81fc805700c46e0802b1b26089410682190446314c6b68d591b0201dc65283d70ab21dcc6664077878a37340188dc116ca2d9c12281fd1b9601dc6cf84090ac501de6d680311b8200ac2b78d92809f0ab48604031806235b42e7804f18a607ac0448cef202e01da044cdad009e314c2058d9f006235b40158d931cb61c1c75d84bb07b501de6c0901f0cdd013e30580318112314c6d6804f00621aa2027cdad0216314a018c08918a63ddc692804f0056364c0e981a719de00dc03b86ab1d762d646e68031194a307c3a040318056364c018893d1ab1074e0448c53034e33bc0bf81731b023ddc69240898056364c0d38cef006e2d942aa8d590112074c6668ca51b5a00ac6c9843104761d1435887010061074e0448ca516ca15546ac875b1b9636b411d802b1b260424307800505a50226030803b0d6633340e9808905a7102c6cf40899a4a014c0158d9316ca15546ac85790b46443417081a719de0fac04481eb882636da044c3fb0111074e5b285551ab23ddc0f541a78b46074c5b28b6705a6123c3bc8c5308260184886803d081636dc5be83ad07f604841138b470602009411b8e85046613b41ba808b034e032225dc42f0862371c1248ca485a70b4c80b8d5909762df403085bc897736b40158d9305a6405c6ac80391eee34942d1877918a6104c6db840b1b3e01641f787071d76459c25d8dc71b9a2194168834908e205123bcc2d3202e1d0610b8d5885a70b4c3548c5285a72d942aa874083d708546c0402b805637043bc841118a500ae33a802b0ef6373456b81eb05a61b940a2477b8ef2314c20785628ef300ac1128dc1042e356480b86a984423602337c6731b99173e1008d588ac719bc6db40498b1a0122015c5cf081e00ac6e085cf1b6e1aa46ac8563078a1de22b1c5631b811de63378dcc8b9f173c62947738eb6372a354c02b0432370233ac2191ab1173e0158591844a37022b1c6751b6d00ae2c88dad0b9e333402b8cef02060fac5b28411081a314c6db802b041606046b680770d523c341f783fb00d63ddc2b187419b0208546ac45cf8b9e0174033860b18a5173e2e78d590822314c5b285630c17082c6b645cf882216f610b8c528b23100c6cf456f885e16f430585910ade173c6878fc30e0d173e2de87010e82173a33ac6751b011dc60e081bf09c22d223a3c2cf20151ba6006800902dd1b760cb8a750b911a1e35c8eb71619196e8d584468c870df437886f31d021b1473881770341127e67c817318dd111628d849e84b30eb412c42478006091a1cec5110889052e1ce814a8c830de43f4463b8a121f620f8c03703e1159e18d8afc8ac7000c7c44227807a089a2aec3871fe90aee1d38640806b0aec01a455580063f62175c58123650ba60e98c62858f0eb490b4259a30e2be2109cbcd222108261c68b1e83af000c89d41d580060b1a0e8c39d05d50526293919681832cec8324029845a2ec2010cac90a65007605a904a801f190c007801d070e2f7c0ea81d10496008405880bd0ac615542f087e503a600a41d591f70182186c6b58b38818335bc12c8cce8043075c3f281d503a20e1c125808d0f62082405a88050a1603040d1819f06960d340968149062e0cf410986e90dce1b4c37787670041084e3fa880905d1075e3f281d70413084c3bd828b1039075e3d887eb070207540e883870496023405a88050a16068c060c6c30d8a3a0473e873300430e1c3a38bdf0042205c347802916be0e441d388090d0d0086556881115ee1efc1d085190a6606e40db84bf019605348ca401d8c8607540e8801d17be39e41c78020803b003c32187fb03ae0d5c1c8820903aa0744125808d0bba03040ea81d107a620143d8801d156d075e10480c10fca07540e883d303ae00a2104c2090aba1f8c3ef87728abb0a1c1448778841307440ea83d30e8e075e1c5802081831f94143877a8053172c1b58e9f03a62cfc5b5825b0c361f5a007c00f0ff600a4321400f801e190a00ec3390f31003e0eb819b0412003c0ea81d1003a15741ab8bdf049603042ee863a8abb08240e981d504e217f431d41d78ac615742aa81d303aa159c0eb81d10f62064c1c78bdf049602f42f0865b04e20b2430d8b6a8cb70eb41d887bf0f32164c3fa420983aa07441e987b103a60df410487b90cb61efa104c65b04120cd43c1463b8ef60a7c40e43d3871e0f4a104c29b03a6074436e87b906ae0eb418b831f041208545ef863b0fe6187c6ee4643802e1f4432182810ee21f1400b87d10cb648b43db81d3066e1ee63dc87d48dbb074c0ea827104de17b436e4b6197b62aa25afc1d304b635ba3a3c5630aaa07540e8824b0e8e2f7a59ccccb04b632fa55bc50b06d1))) (q (q (ReplayFast.packedGroup 6 0x25e4049850b053a2a84347878f075208b488a855d23ce07b418b86c303462de41a68a4d05ce198c53347fd888a1ff2402c283144d1f1654687131132193c1d5897901261f143fec29d15411fee1e688f68fef19fc76f477d875a479a0e3c50f0ef900c60e38030800f071c00347f5871e1e1229fc68f0bfa14fc35984070c490bce1d48387045a0bcc75142458b960dac2bd83870aba08b479e854b0baa168c5fb83db0cfe0bda11ac24504691fc6099813514851ece1c687848f2b3b6c76447138f2a22643898a7f0fe21eca3f9c42b22ad1fc653f8287144e440c1498a008fdf03b4134816e8e271c4c54f47ed8bd636d23d7c5170f5d1fa673d87e88fd7135c6d147e9a1da29723f3ca4b0d7225da3f2d1390ad51f8e2808a968e27246c3ef84d3149a17ac54b84d70e251f7e73d87d1879a299a3cac7950f5222623d9c29f15411ea614c8a7e81f71fbc07d810924851e5654f88990f2a26fc3d487b30f830e2457947b3a3c6146444c897915421ac450047a992361ecc3d4878e8f670ea43c7822d0a3225e428291e717691ebe26990e48f2b246c44c89bf0a2e289c5eb8e810f291eae87689a48f5300a41d4822d137e2a348f387310e811e9e2f18a948f3f102422e479ba01a1cc23cac7310bc62a5a3c7c28f14011e2e32689a48f0b143c81881ad00861dce1d78773010237523bdc5590ef511c619c8020888b1a3c23843cd8cba07aa1e5cac516550b8e28583a5156e0b8c92f434f897e174a0e3c79b069e1f8c28283cd079643cc3998765155a41243ca878f088a0e941d187850f3e071c3c544458f360d3c3f18505079a0f2c0c785170cbe43cc3998aad088a1e523cdc7e30a2e0d3c28283cd0796063c269865e888b12fc22247718a56038c7c9475781b63a121b4c39706d10d3e1a787e28e8b14a40c98423176613f41ce847d0ac1114e1d585290f4e1c121a7c453069d174e86e8b968917029c05c802488a7133440644458eca0f26344868b0c8e17b422943c781d21d121a9c13f0ac10d3e3ab881306a60d3c3f18517078e1f043d48770878f0f1c1e485d3025a20343ef8444869f1f8c28b83530ffa1e6c24588070a060d3a245c517101a14443e8848a869f0ce41a7448b878e0f3424541d183a21b9c3d945d38a520f1c1e48705075637a40408ef10ba6011c6c484ad1b091ea6280880c8f4f1aa4778479f82ca1e123b8c3cd0796064428c865e886f11f40ae813d1bc10d4e21b87af0ee210dc3d78517079a0f2c1a987570f5610dc3d7879f21d643b43d347718a021ea238fc77101b7036c06a8024888b0f1c1e683cb0a021112245c5010e3e122a376c0db21d10d4e0c8865e869f0f341e5853306a61cc41a786ec86a70f341e5802106a6197a3abc75710191f5e32587d68eaf1d5c3f1c43710311d5e3f185010ead1f8e1e383c90fbf2d4c5a5840116891d561d583d71fcd1c7e38f87548fb337ac8e847d7866619e23d9c76716391d5e1e683c90796146c32587568efb0e3c36480a5035a02dc33a47138c7236d226fc14d17a90c26170830889371974015444589be122a21bc4450936038c21b870989aa12861fa872c886f10dc1cc849b17aa0534409851b20f24104250449b89361c4c38487c11fa61eca384c49b0f821df421b87130e121f2440347098126142c384879a891b18e424647d1825a04dc5cd87ec861319741844713886e0e6426a84bf10260f341e487128e4b192c8c190788e27192c83c851b23051b8637091c888d3138c5d04437886e1df42228af70ff9111624d87c0886f126c3fe87c10c9e315c3d9814d031e2034284843709361f0429283cd07920f2c286909108c212fc409851b0e4a111221bc7fd09361f0432787b3101a14240c78c57075603dc40380930f8a201c3e083c7079a0f2c40f8469086e1c4c7628e7d0dda1f9c831851b0fee059440947c58d1e47448d047c38d1e4742250c3cd0792192c25047bf8f721eee06581b9156a1b4c32387692316114e1fa84528f6f143c2a0449b8f6e203424d84c31025126e24d8eff09c60fd47b2872d0c8e472a3dbc7b71026126c1e483f51b311ee61fa8bc0893712fc26a849b0f2a1ede28e83cd0792192c3db84988937135440984bf0a3a126c3dbceb50ece2baa24dc3cd0792054c24d47b180ea0cbc0c64799848207523c1cbe911351dee1168359055a093474e804500490d467408e7d16c10c8e3a08eb706a10c761f5874a86030c8c194831d11c9091612283008ef3010c8f481428ee714942c8c5911de11d1629584230a2215843a2836706be3bc400881ac8e8b064c3f884fc8e83140c01147018416085c6ed4495892a124469946dd871e06ba139c0e104e51ace2918fb88397016c0e58e5a8d6311ac87146ab9a6634e42488d34801f003c36e46a9801e2d3a34ec00f166d19d60078bc68cdf003c5ce464f801e2cf2305c00f0f8517de00787ba815f003c0574011801e00422e9c00f1451082600782088aaf003c2ab4087801e021a2e7c00f161516f60078f348b23003c581456f801e2bfa2b5c00f15e915a60078aec8ac7003c56d4561801e2b42073c00f01cd15660078aca8aab003c2fb44ed801e2aca25dc00f0ba50fee0078a74846f003c11b43db801e15a2012c00f00490f5e2708ef0802f15147b184091e39003e00b800f051a1fea183c7310bc5) (ReplayFast.packedGroup 6 0x374c40a88c9919236ba427c815109e2232464c46b1509213e6e98815119224f4107925b109e451c23585ed11b2285a49ecdaf08d6133453b48c99ba6205449e8dae909f496c542855b1431206620a8041083520566e980230dba2dac5b48269041e0a649388a0284a70e2c12947ef80ba484236ec7ef0dba12fc107829924e2206450146dd8fde12fc107829924e2280c40a90eb01961b7240cd0eb0dba032c5d947ef85322062385c5ab0b3e106a26ec4dd17711b5e2358a9c896f17f48a343ed897e0f2201bc4cd0041008e01b820f00460fb48a385fd1766032c296925b0bd61a546e78a71096e436c54086dc896f17ac29686951b9e0b7c53843ed8a5a1a5401a42df897e0fd49238519072e1eec5e04035a1d60d0c1808d82804717ac6e98dcf1e36374c2f5820f0046373c538823907ea36846d7846705be13346dc83ed028a1c1c01a8cf085bf49844d987ef1491008e107802305be1ccc42740239ba617ac25b80372206008a25bca711b9d12be0a286ad19e1008e107926121d6008a18cce811cfa2aa481b90b885bf1b144228895235e21e20dac3571bd501460cb9180806f083c2968145006e1ab434c8cf0806f0fd410781450a5a123c18c84bf0d3228d46788da105c243ac1f687070e163aec16f803718aa014446484af1766032c6d7925b036a11ac4e14037881e104c6ca8dc31b5e00dc2338f02895f14b418c8699041e08e40a28cf107ea36841f68707006a480a1f6c48f07da0fbc2cc8059095d00d675d86d716b200d46ca901d1ab50c661fa852d156e43ac25b91470bda1a646dc92470632320a485c8bd099e26e225bc20f0a5a2adc87592610d3236e49199247096e119c2358a89099e242a55bc52d146b0d0c180906e8d5b1ab44218833026621da118c41b082e15fc1f441f984620942038c071146a07e42a683e895673c6c6bf47458a221d12549c38f03592a2e28c8ae086030c045174a81850e264a471ca711cb90c0618088e282cf059c0af8024895f00ac2578d2691c70ce419688e2945f0c044798333145d29c67aa8a3c927b11ac2338a709063134c418435387321cc47d4873a8633053449e420f8632083c0c986e506a52976271900286a714b434a925d1406420c40a826906a5205692e8a03160e493428b853310ae1cc473e8e8114ba191c1fa91532172053440a4a03a49a43b4441484f99022252107c3f5041d1b7628b85330e623a045548856841f083c296869506321b7240cc52d0d2a1b769268db8841f14b434a8319041e0d4e2f586dc841f032c25f83190dca49741a9884f016e02942968695071e083c0d6881909c613848bb484f863205345018a809033297440c884e841f173c02e806718aa35bc1078d83059a08146ad435386a617ac296869506321b7678d8dce86a70e3c0d483190dca497425f80cb0dba138c2708353109e191c25e814d150306d442b484f8a2e14cc398905f074a200c4274353827a0d4a53ac2a706292976401880110d9175e2ef85d707b528fe2808894946f493c8768a0a946b01c4821841888af0e8c22b4a03814a280a514ce271a7605ec63a4a1b89e6449a501c0b709d927d6272808a896b13ac25a4023804623c426990ed1465174e7b685d2896b12d425e84bf0c8e200a4cac73f09791fbe1cc851706f20cb401089f5097e05343f744b78a4e145c93d92430a6a1cc42f680cb096e13cc5cb47ef87ea24f23a1c0a50fdd0c6618c86e51406286c91d9135074a1464296899521b614cc93985e9245e032c39886470bda05347df8f6d0e8526561c784bf132a138c36e81ad07ea1ee4354893c94371b9451485010a0628fc48391e10b260a1c3788a5b1da6286a514c527074a1464296881f132a14cc939922f0e62191c0a684b71eda12f24cac4bf07ea2652501c319074a1b94919924f134b49cc2f4922f16da191c2f6814d0196466a4cac527096a3d9c25948158bda3efa3a1c5270a3212dc3a184e308fa0ffc40a493d8972191c55a80cb2151207e1c784e308fa1b740d680b7028d0c6618c881e922f01cc00f481f85321b944d484670fe714b4308c6951b5d0c6630883190fe643ac29683430d2a2eec47843198c2243ac29682b506861a546c1832b063223e2308d0eb0dca1fcc2968695068617ac3084023a476207c0118a8a903f0de41cc8517103e23dc48640238732008c39d82870df21e4c46d48f78656133c010481f8732008c39d82870df21e4c470481d86c644dc50148198a520ec47428ef102ba039a387c50310aa209442984650b16133c3874817a092265240ac025014a1b723f9c437226a15bc2b0816309da280c3f9461194b2145c40a9049146a184451b48159eaa3c22409c3a723a1099e8248ee91745033e1d080cf04cd204600a8009028d203601e8eea8b8f006c09185c690133b9c3d84807977e2a4c48b48058c7219f23fecbbf15851e9626987a48fdf02dc01241599d8a2852003c15905be001a0c4c137031118be317812909011f1603a832f03151ea603587ee8727467c1c940fb8a0a03ea3c7c64d14c9184623386108efb0e040d146a78aa23f52331c22d0efa29522aec48b1d6114fe3488ec0869b13845f742e78a321a9c58041ed91321c4c0f687a9053a2a84141853f144d09162fe8623048a18920f6c8990f522a3448d871311321f144df88050ffa)) (q (ReplayFast.packedGroup 6 0x149c7408e7d037206dc065814d203213ac2f69119097917d626985e884bb18ec433825d207e264c92180cb0bea49ea433c63b143120be1be8e7302ea1f5231dc281249e145c29a873106a218ea414c639026e42da31dc25d13610c861a88730829f23ec77b8a528133146428185350e661b143988e810c76457404c834b151606dc0a7803084bf05740b185f684bb097c12e8023064221c434ec29313a10c8612f825d004620a4133c27b10d1097612f80e3160e097481f8399141e238419085170a6a1cec37c875f0d3a07044a4425da476097c071852d0d2a335412e927a84bf2864927825f21d6099c43d84a7105d097e927852d01c62c1c34a83a31da217b466a845d1d86097c7024829a1d6099a40ec27b11a1202682486d88e3f2c9c5bc89d28db32b1c4ac469d8f26282201ac1c100690e462768ef0838314a421b83910156027c06d84ed03810e4629484370d3a1c7c27680db07211a761c6813f03511a0e64d8818894f134c1dfc5170db1099e01183bf094e099c281827d14161dbc46b463181964062133c3bf14a6099c47d44a7918e277c4f484d31df50efe01183be885310a450b8297138d10a6145827d13dd0efe1cc8293050e27244e2864d0a06129a1c8ce8506c627d45a64365853e219c14989ce810f3d2434e40238046021c1b29072855f08b41574365813a021c25b8023013a021c0ef91030c61077e1b58ad10b91021e0438023249a077c8e883ab07220d942968a3f0bd249cc6dc85ed0c8e26520efc08700460efc51f852d249a10a40ef85170a661cc473e8e7b1052207c400801f101217b4323911f223a2c244ca8b8e8beb17b480c41df8852008c1df8387032a14a41d5870521d63bc489b83bb217e05742fa861f15ce2f0c40e81df003e44bc12745f58bea1dfa214c087249a28fc28b853308521cc473e886b103e1a0c42b8b6d04ba21c24cac5271eda3d4c22b912720323ce4032887d89e62652435c023070e2ada40fc5e921720e8c42445c59662395a214c80110e10efe04e808700460e1c2148809074e0efc2b9833d103e12ba038c891217e2f2c0fb800900d601c22b9c8090a4e22447de82fb097910a6043924d085215cc20985c48ae7021c296924d08523db43bf8a811e8e451c22e925d0196145c29987311d022aa443590eb0ae521ae876886b08ca21f2214cd65041608046258d4f07ea484402e84288b8b3c2c908805d00be1712440c5ef11b121ae876888090532124435859310511c3e44e90bb10ad15ce424870f10a1021e011808720e615ca3bdc2250416382a35ac225042e37ea2ebc22d03ea175c17b459d8c2639522b9c08700460e1c1e083a707560f0c87e8d6f23de447c1058c548a9717042ce86b4858f0e9c3fb42b387ea12f2157c1f3055e17941ba40878046021c1d4822d070e14b47518ec50ae61dec73a8ae701762b241ba82b3055a158c16342b387521dec573822d15922f0c1c3837505660fd42a54ac98ef639d405d822d0752065c8a0839a8ef717743484573810e3b14011852d0ae61a44318c5fd159603ac79e454b8a4e1dec0788ecf097a18c47528ac90a9515ce1b5857315a3172c5694acb87ea149c1d4822d070e17f479c91271e7a152c22b84f301e20dd41578ecf159218c44ca477b8a4e3cf438185ff241e3e3c25e42af855e07d43bd4ac99d9e458c25e498d83e61c0a405c63913750afe45f899f13760ccc09b8639057d1ade1058d168cab075412545f5a4223c2a1eac4e11ee9021e4c686b7013a021c02e80d12422093c30f8f0a810f008c04e898d0d6e0fd41c3852d1016495c55b80f520a63d04032808722be1dfc30e8f39028e3f9a043c3f50a4e17748a385f50c3a17e420c808707aa11ec32a8344950331241058d628d6f149c85f90eb0d6d26361fa852700462ecc0af845d09d61c142f6809d19363be407f8a811fce089c8ca84bd097e48ec897864700c229b4233898c8b8b0fd45bb85c4931b17a440083a5131917162e28a88958b407463f4ab7875643ac1a283ba8d6f22443ad80671ea5195e2a88eaa8c1b18346d4410d8a6e1adc08645c58a4e057c22e84eb097a195c2e24a898a4e11742758f730979057e1fa8f1c809f057c02744298a4e117422d8f990852429a540c5271766116c21591d693733da400989b894db36941068d62915f22bc2678972946b46e41284a119b6208346b249b9a3d205a22ebc67f0bae2b9a427cbed18ea213c713417182e230a4622818318951ce62a687388a930ea411683871cea13d42a485e0936724f4724860d1ca124f630486131c9512e627684b88db7065c36d484f830233f240ac5031219202676190bf20fa07dc86190fa8fe7340c63b81731a7917162e286008a63414c07a814689eb09442c3824a83f312a430085d703f10ace27a82b306e9115e27c912687ab0e1c1dd836323560932107c137099e202429840cf90223b32011c815111a008c6e98815019e17f48a58daf08ce29ca067c815041e033c92d83d50a2e115c29987311cfa451c2f690b90bd20e8c4c54457902a48ca1eac20f019e496c40a90eb228e17b491984570bd1033e40a820f24c20f543f9846714da284406789a887ab083c9308dd3102a43ac6d7846714da0f545294023902a213c49e8887099a205410792711ba6008c296908316d243b4134887a927b) (ReplayFast.packedGroup 6 0x24fa3e7c9390522259204ccb270ebe27bc3e789eb08ca02620cfc2ab0dba21840cf852d0d32041e1a381071b0520f6281883c833f14b4281869911960d1c6c187311d022aa4867819e9197146428185c290c3007c155852d21061b7434c8b6904d21f2a41ecb2b121614ca3d0c01f01ca149c84f8117023210ac41e46d98e661b1426985930db20ce43d0419f8e621ccc740905d0d8a454c0ba819f067225623d0c5190a062e2c29987330e761b1437c86d90ebe43441bd8936876b134c28b85030a661ccc39d86c50df2260c1cc83b50f420dec49147cb8692360c3e3c32f1eb10aae36e801f07520aac04e8ec08dbb22bc00f4035845a00d4058860a8c63146436e42ab803e218415589350c62129e28189c3094e269a318c51710fa0efe590899e85571f1c430801f07520efc15587311cfa3a043ac82630c622aa23e3c861003e14641d480f70a06095c15587310e663a0473e91e70d8a3bdc8a98b1d045a2de4593814d0c8e1f1c36689e50f96119404c89e08f8f03dc4ed87c708ca02644eb42ab8a32140c1558532877f146428183a523ce1cc459583be915f03942fe901890fb0cf48cc4861803e20c442cc3a901ca17f48788847822e046441ec03b018d20c61d4822d2195129e23284a6903f0e240e08ab68e830ee41ba46dd899e2af201ac38901620f4c83a8de8803f007c510923b003e2434269801f006a37b44da90eb21da297a01ac01f006a224a31dc5e31d6e1db2173c8611062210428b85330e661b1417345c793921b0a252c7af125905960b286cc85cf1db44474035803e288401a801f24760b9a221d2191e150b9e57b82e713690c8e4cc8b2112590b9e48683a30c75007e173801f08ce21c4173801f08ce140c41c83f50a4e0e8c26985f51002269487685ed0c8e215c252888285cf0b9c221803485cf00d41738af70a4e0e8c11c85030646064c1c486dd248e0fd487685e9134e17b41d38e7b21a6115c79c8e6d1fce06bc2e38aa68dbb2bdc1d1857385562692173c01f08ce140c173802310b2209c1d1852707ea008c26985f51002269487685ed0c8e211c42e84a588ae40648938f39032a059443e42e7806a0b9c221caf70a06110c1d2863b11c1110e36e90ed139e26221dfc8af13490b9e01a850307462bdc19182e711a618ec4c342e796821394173432386460aae28b82aa8647145c29987330d8a43b419189a7126a22fc35c8e7b133d0c8e1d189a485cf145c155825b8bd201c62f69126803f007c038825b05ce0a5c51642e780e215cc438425b80e215cc01189d0821b134c26688ca803f15cc011801f10e20a3c4e8401f8ae6007c086924d0a2e0e8c12d8740821b368c00fc0350a4e15cc01184bf003e04341c4916517de43ac2728daf224e18740ff8a6c821b008c08685370e661b1428188010c8e0c8c17390d51e9d0c8e0b286cd04fa250419189dc85cf140c87689e6821b14dc39986c50046140c41c88010c8e0efc44181650d9a04345938844821b20f4221885a803f043401a83890a4e15cc011852d1eda36bc2528bef1f063ce46f4861b0a6208d4207801e821b12fc01a85730046140c062881f05ce20dc1d18ed11cf6274c50d8ca7122e043250dc09524cd274e2f680cb1ad63b0c22e481f8ae614dc39986c50e6239f401185031076207c0e985ed0e623a0455488911ad50976269825c8e0b0fd40e94573806a01c451b85730dba0eac294870501aa3bc4276807b1892046c02188e10302339a4e7d0eb132515ce4e78e7b13a501c62818071097e145c1d1853504b7272439840718a6e1cc473e80350a2e0e8c34585ed0ae601c412d45738a2e14dc3988e7d07461a2c2f683a715022b6412d8a1b0ae52a068758a371cf620da51bc503140714644fac53509d713ac39849df8bb62f424e9c50315ee0efc4c449cf8a6e1cd435f8993075614a489b8ef102ba05344338ad90bee238418b8e8b1bd1219e4a488e10886282212dcda904b6358a41bc8bf0b9b267c221893489e717344c342ab897e491c3dc83a50f75074e73e8e810a4e0aac8a98b1d09e6074a36ec4d3116512a62328467106d097626688da806b00d412e890d09a626d491d8b130642288201ac25d10ce12a42968695006a243436e825d10ce1e741cc8339076a273c81f827b13f1273e37b86ef0de239f428b83ed16251e761bd89f88c8705d43ce44a984ba25b443387a504ba2432214c5050c850976216825c86cb10a407b8364810f12a4043493d8c2a24f2122c68f0489271e2608ba88397166c0e54309891e0c2232ac02303d9034602e80d083e315d40f8460b9d4608b41d485c9070e195225ac38b0c150b7e3d2892c84bb0974433850305be0a044c9425d938e09742338867096a140c011839922f2145c23844b58a0612d24e3c8670a06271c16f88be939339f41e442df87320b7c4d249c78a0609742338867107212d61fa83990a4e038c80c845b096a17b421584ed0bd201ec25f8417008e0452430c02310c127161bd8470932b0df44b6447189a611c247dc50506fa0082468c32b06f200821a7c5190eca1b3c3998b1d2172454c55485330c8e17b40a680cb069d21ae233888c90cf29cc92788670a2e48cc2998731136213ae1d284ea90cf0974233924f10ce038c8758a0290cf48cc9278b07203217b446c8a368c77134c4d244eb87ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c57943238992140c29787311cfa2c6c12889a71cf61732179c3af1d0a06fc27082f284e72f3c3c8827306b60bec79342f38dda056c2fb8729022200f40d5404f80f2045200fc04f1d8a006400f804f05e629fc28182be85e70bcc0708671179e13847f38eaf024217dc18dc05f02310bce1d48ad9006a140c28b82f3099214cc39887351cfa1a8c2818b1b04a2269c18b83891cf6192c915802b0b660bf422142f38a2e0bcc39986e30fa200d473d8a01149a20a454b404f8a5a006402784d3029f1a54561404f80322bdc0a785030a2e132429987311cfa094402743038cba07a20a7c517029e0bce281852d100e14ca16fc0df0769053e3988a2706a226fa00fc019003e259c57b850312f2094449a401f803e00640a782df0a06145c26985330e661b145938b790e6a1a8c3988e7d01c20ec40ca82f306061c7c404864b20f20f84153834b0bda06840d18791025a02341ad833b245619e42d9863705ba188486c8114860746f476342f3947227b48768b93071608b47638a550fee155216fcaf7029d0aae5e7867109de03841d881950e063b1c179806b0bf63e1a0a7c01f0a06006428b814f09a614cc39887330d8a2c9c269850305560afe12889b0855726b44f690ed0cc5053e0a78b0d0e661b14593850304a220c44c3414f8032145c281883109a614cc39986c5029d09b64b1892b04a30e945ec401f8032007c32e850304a2134c87681e915ee2952128c5170a06134c87685330e6239f45339173222e26220a7cb271401007e00c801f0a06053c1d18af71431053e28b84d30a661cc473e907915ee29fa00fc5030032007c0a78931124a132c0ecc64b1001053e1d28bd912f1007e00c85170a06007c2e187311cfa26fc027d1171325007e28183a517b2134c5909273245e191c0a68a4d0d9a29fa00cc019121a0b7c00f80190046094200fc01f0eee00640278a5f0b2626d2027c2df029e006402781d904a31e7491c81d283b30b9c296869b003e0eb40c9822d071e02c415583d303b209440018faf0b8209a43168ead06060bdc574826c809f0b7c0a782e70032007c15f879d0672074c8689251009e1bc216fc2e7003229ca0a7c2df029e006418d884100460a4c49d431b8032053c16f801f033e3b1401188510526261216fc2e7029e008c00c801f110a27a44af850521aa1b143998ec5064626a20cfc37d0a0a14641cb819f0a660084321922e829f49840a7801f01c22c1c00c82e705be1e944b642df8ede294a0a7c2e700320b7c1d282e7063614b434c8517003e006493083230e621cec0a78e811cfa1be40db8b1d029a191c3e59009062e29cc3af896c864714642e1414f8e761be43988e8105ce006428c814f132a0ce43ea431b86361e8216fc2df13510c6e00f910324c2145c2e182e7003e14b434a8b6921061f2c13486d9020d0b9e214801f1d8a007c17383a90a5a14fc28b801906360c8c00c89690a0215ca191c5050ae50c6e49683230a0a39ec30842e78032243400f8ec505ce006418d850109d50c6e00c85730c210b9e91d86dd0a2e0b9c26984a90a650b9e00f90f924c2007c00c87930636008c17389f9094a15ce1d285728f274984308859314bd18463b789a28637498442c851706362ed2275d2510b26296a254c7310032007c4498793136910a600c890c8637145c43e8ed30645062618d81888033007c762801883a7145c1cc8470803300640e988be876b01e408c41d383a600641da84a9146d0ed628c84eb0a32140c00f8533097e03943dc41d38dba006428c850313ea119c41c4019803210a40e980190046215c147898683a71cec37c87311cfa3a0400c80230a06007c28c8ef703a60ed423383a522a62c74308814d0c8e119c296869510d61f2c8bc9009062e434240bc3ad1e45184642e89c510f50ed6296861103a70ed400c8389003e0ea43988e811cfa008c2969153163a479c0a686470466074c7b68a5d18291e4e73e8e811552032c3ac838903e644cc07f45d39eda074a1dac019076a10a628b85030a6614d4233924c876b006401187330d8a10a441d83b508ce140c92388371cf6331227ac10108e1129e0728fea81330634039811480330264281801883b30e3c0588e9d07a6178204cc09903b2174c25343d3871e08b405884f4855708b41e94099855607642e98099003e1cec37c87311cfa0e643c9881701ca149c2fe909f1f9a434c215820883b307642e98503248e2c4a3e7c6db028d0afe1d68193071e08b40588e9d09ea1fdc2ac85551fc5076615587330dc6174c04c801f0a060764150c517073227144c341d9875a064c1c7822d01620f4c74e81d90006091c13482a1057d0aae2e982ab13610abe00182ae8ba7146428185c308531cc42968e7d163a191c85c85ed1d02454c0a68aa90196174c0e9404f9cfa2c7432390b90bda3a048a9814d1552032c3ac83ad201a07cc8f390f106920d6c2e7804f0bee06c427184e114ba12f42048114833f0df40cf84290faa1b0c0be88208f370df449a46d98a321cc4399873b1d021b1437c8ef714b239c4417895c833f39cc1be842903061f5204cc6dd0556067c04c879b0db2232a04cc19f0dba0aac04c879b8f36145c41e479b8e661b141dac98306720ed204cc01f033e0aac36e80f711961cec37c87330d8a095c3cd831701321f3c3ea837b0536) (q (ReplayFast.packedGroup 6 0x452366c8b10382245448d922717aa23e4366814d10051a9629580e3072a0ecc211845f0bda069434ec5050a2e17a48c8863d03061a9208fc18f023e1baa133c69d04ce21c234ec2670d3a195426383990c9649cc417c501144915862b08aac905314144ab48278a0229222b0c5610e61208e26381ec90431a6415f4809955a0f3e8e6873084cf202414382671072063492483ce84cf0a1c133481d8dde28fc5564809850e0e544228839100b2e4444a45619cfa0f4221bc01914f610dc00c85611765200e58d904115dd1f8628089148cb717b48a3401d816a177432d801c8c7f1f8431f47fd8d22487a2c8c3af0b211fc644881fb00ce11723f5cdb3189e060467547e999d2336c0bd8c288fcf01b40b547c180f601e401247ab8c6638d2346c44320821a323d4cab917a9110e28d84428f4345c4361475f874a192c5c646078bfa181a0dfc3af0dda06fc3af811682233d6c6ef81108f3b134440247938b6a02223afc15b015d1b1e31c813b235e1b1c85b41318996201a003c131000d19ee19c867a8eab3e1418a471f8a162faa370c64b20aa445a36ec65d14c600aa117c3fb0221073e1179088839b07340e786ea8db30fd479c846087230fec7ce811a813f143c2928afb17aa038c9138357169a06b4055809f024213b47658ae485c7135420a41a5834a207448141a5851209fc463414b8a520e4200bc1a5123e0b8c0a580168d9b23e4329891a8a933d8c914856884371a3c8e9414b8d1e474c45f868f0a8a47441d3891511f2052c26a891a802f0b8c48f81a5121a1a3c00b906d0a91005e10d83a50a3e1a3c2a28f63072617b400b80cb0ce3441c0dc4017802e0462331c64b119917ee325891a872718942038f3885c7247c0d282e30bf624141c9829910710e4e881822d20ee432c1d688bf11620e4c47c45fb8bf6241218fc31f11f117ee14088e085c7247c0d285fb05c62412316c35b04663052171c8d305c60a4c41c42e3921a2414469862d208e0e6445888bf164e026c59182e30d860c5c80688f88bef0e345cd813d0bee06ba321c4770dc118b628785fd01ca3bfc22e84090231184613d88d28bf72414469827b11c117365db90968b830a9c16e4549818a1524653457381c6045a2adc4d520790e4e3268392894b183c6de4327864e23ca0d2c91f034a12922a4c549012a024c45045499046026c41341a5834a234c14889208a7f09fc47041a592420694255c29d107106960d2821b95ee22fa0d2c90d20ee22c42858921034a23842f790bb19061d943b4814d0d8a1b4c55480cb022e02343be88f11cf623e410d864d123600ac8ca84ab1511069683b88b1075208b488a91e70d86039479e8549023224542ff808d221a069443e88f08a0746bc48a44eb8e861b2226dc6931b9112a648d821b11f11296490829b120911962648517073e194c0d984db24e509b62828250831b48ec0c641b3963605540d9418d831a007c00c826d15190bce3b38eb51d210636232818d003e00641798a73003239ec18142f394de134c3f4418d803e290400c801f151a0f2c3988e7d1636297c00f8019151a09444da83cb0e6a1afc3988e7d09920ccc88b8a73031a28841798075112511969308465003e0064252826d12d512963d28465a4c2007c23284a514e60f2c3988e7d1636445c52f887d144112961e587330d8a25b45bc8a4088cb006400f8a8c8883010c220444382aa194c74842598bfa0962214c0e31f990f869138a5887a7280413d8a26879f0a24143889c879714545d5436586ca21ba1dac289127d0b2e19e82ca8763210c593886286a305540a9884c8647006415fc52d0ff9053e3f88951026e25ba00fc01f0032134c1d9814e84db1324325880282b30de40e9414f8a5a053a00fc01f02b106ce3299092831b09b40c6415982b2006423381b303d909b60c5812d029a1d520d9c4c90a5a1faa0acc01903da140c28b84c90a66094442b8ec50e6239f488b8870803f007c28180190a2e06cc15f826d064611940ac84c90a5e1cc473e858b16360d420acc15908ca145c281852d0b161da437787ad0a5d0c8e5358a7d1636194c0aa87671d6a3a4453b426d8a2e140c136846506461324128852f134244c43984323935a0f3c52a42bf8366007c00c92270a0609b415f84650a2e140c4d68b2b0ab61cc450a8ed3052227b2136c9af04a229f20d9c26d003e2bdc0d942f381c20bca0d9c51700320c8c0d98b2b0e623a0418184650a06156c28b80190a5a1f045068ef7132106ce2818a6b073e06cc264865324e506ce28189bd03662e2a191c52d074e14fa136c32304da007c57b84c90a2a140c29987311cfa2c6c9138a570b160d467628a0a864709b40ca801f0a06006428b832314fa258c23283cb0a6a156c4f68733142a1b141d880e10ce22f3c1168b7909de09bc3d48a3886472bdc136c0190a2e007c281826d04a226c42818251099214cc3988e7d1636269c28184c90a661ccc362825106a21194191435192662de473d899c84db145c281835104da29f44d683cb08ca2cac2ad89ed0e6228547408ed31dee29521a8c51706a2134c28187ab0a0614cc3988e7d074a2e2c5b690b914ca256c06585ed08ca156c1e58a0d1e7a278a1a8c4d30a2e140c29987310e661b144df8e7d1d020e9c2969153163a053432386cd0fce11942c5886723ce) (ReplayFast.packedGroup 6 0x43431d82a113610f4e1d283d2821b04342108e7b056a007c3ef8501099e119a3efc59314c1119e28c83a90a661cc47408e7d23ce45cc55487590576032c1318d54884339ec210810c884f164c4ae442189a6119a086c63b1cf6269c1a5876e813b027400c84211cf602740c680d78032028e34f87fa813b027408682b5003e1e0415f408b8466035c21380a301151eee6b28a11246a08048178d4e8f5f0324843478fa21e04623c0c0e51765072e1a8882c821b14b43bd8699021a36e415a801f0f1e0b8415f82570f023db48a38da104d6072c6b747818a5a1e02086d24d24660a4c086478f8a5a1dec34c83471b061e3c110821518aa1fbc6ad478f8a5a1dec3c0c69917660afa3bdc2b5003e0ea41c2809d07811db68d687328e2710fc08b46cd844208946bc46b58d6a3172352c77b18d51a7e24783028d3b33c40bf8c548ce3018403e465b843236920d0c3830a0a0682324c81922d918ee15a8ec5003d17d62e781a88ad71414458401f8ad6007c04c8113117e0c844e389148be32b5461c456b803e0264089856a8b8f11944d3456ba2e615861a586628a5f1b4c3b4911688f3441453b44218a5a208208fc18d1235007e00f811f0fbd0aee85181ec823f047c15d8019003e428c04c83a107a6006492d85270a321082233c51924b614cc39986c5171629844f3876d12b90bbe21185271f720bbc1fe845389763f1215dc01901320e8428c8527057628fc1e98421886e14ca15dc0230a3220d4740873105762cd413e89fe87a712fc00c85190f762eca15dc023249a09f4086411f803e044c08f801921460f3c45f876f1cf6269a08fc113117e044c04c801909a6008c1c28857130e145c872893503260d2c3b7880111b2269c32385ed074e0a9c15d8d5508ae3b8a00fc3d3023e108400f891a88430f4c08f8a8c87a7006408fc4530842047c04c846707a60e8428c8a9712f2133419b88fa87a749241e9446794fe114e04c8421074214645d99147019617b4338443786321cc2210c099022626fc1a589b1072a491c32d85e8879f1414280892e876b063445d437d8a022a721a5c50113750a564f8890514f218ec4b341d987421e020b2c5011101047e04c816503b2047c14a82890696133454e434b874225f42828780852b2a149198294854b036422d42958132259c282888082cb044c04c81651361047e08f8305031a246414488fe82cb0a244e1411f860a0062047cb3b155900be282811e800f0e0c798808f034200bc00340c188d6030204cca090226059404c425d9c0e45ec5b641a3819635520b2c8e11326164c73d8a0e8133044c0d18a19013200640b240999432238404c8295132502661c680b3155e04b412e89930a320ce45128501166a436c39a80cb0d7e026214ac19f129105960c6816511b907e614a88c08347217c011852d0d2a0afa0b2d03f0ac1047e28089448227047c57b8112823f047c0898a0902ca063447041658a5a059438988e108ca283c0d189490a0a2c34404873306961b148ae8a24834707e42b54165870a008c0b28871129223843d789d08227047c0898a18823f068c57b811f022628f2048c093012227520d1c11f054a0df432a81a311e10df601181ed06fa0d94415437d8a2a0d9437284c7222e239c40a876908ce41aa1b2c6e503190a9608f82a510f223c4269851705cf255c87289dc854b047c4788113023e28f40c682678a560e240ee83c722c9076632a8364823f044c08f81d915ee1b340c6830512cd076608f811303b1096e194905683b307644b3852d0d2a10dc15f41d9870a076412d82e702ca22c212dc3ab03da096c5df8267107220541d58517222e1d9c3b48eb50dde14bc23389070a56440424e426787561f9212dc1ed0746145c83c87671d6a14ac778814d093a22a2115c16505cd07661d5818d0fca07620fcc3ab067a44fc87441d98a5a068c38984d3031a0e8c211925b04b5068e1d183cf24b60f2a0b2c5111fce114c0d7411f823e044c0b2818d0345059608f811302ca068e57b890482cb047c1d185050ee217b42fa411f823e063400c850502ca226441984c103b1059628b801902ca195448488cd08ce438a08fc11f03da0596263850503b1047e0898023023e0434282880121da191c4f8816513cd047e216822b0706123c282818f0a2e0e8c0fc85e9100243b429990e50be2192439887330dd61b140d181a1011e047c34f82a50842197c23c876d107107e628b84bf249a171c873411383f2044c13388d5031a0df4169894286fb0df413381f9022623540c683990d3a17b43b841f98226099c0fc83b507a107e6089850503f200640c688eb0cc7131c0ec43d19482007c47843b585a6255a0fcc39503f2044c13380e30a563e4c2f6837d0a0a1a742f488e9098223aa0fcc83104cd044e1338113076a00640c688dd11b6145432581f907a10ed618289490f4a2382089c11304cd0c8e32e802b0c961e3a0fcc7671d6a42745ea41138226200c08981f9076614b434a8323060a040435283b482270ecc29686950cc6044c91d818d0032246c2fd84c71001044e05a85dd088e189c20881128cc7198c0c686108cc70c1441888370a0a09ec75f87a50cc6200241bc27b128120c60718bb2900706342d3c28912410ed613d83b483f302d41c580e30a563e4c7ab85a703f202d42ee8447080a))) (q (q (ReplayFast.packedGroup 6 0x27627a8519003e027408e85a702ca0764528801f0b161da437785e3149107661d08519023e0de4195919122f649020b2c51905120c843d3411d89ea03045428a791bce03362678880818313d4482409d813a0304128864102a6140464185ef148d030614489130a0213040ec409d891e14b43d6809d04a2489428086d30ed211e204ec90302ca23f201bc379006d023e04e808f1325027600f809d011e145c49a83bf117d0276047809d019a07b4923808f0696144406083a3032617a42f682ee819b023c2b0409d87460272047c0cd011e0f241e9837d023a272a1bec3a506fa19521e9c3d303da14bc00c43d381320b3c4a443c9811e033492d851907422c046f686d30ed20f4c92d8ded091e2efa066c0c1011e0f241f68a25085a180c06681ed0a5f146447084378bc6149c21b43ed8182023c1d283c90a22064c28c8b010da61da434585ed07da07b4177c4230a4e115c90282ee87db14bc58043d387da07b21e4c01907a607b2047c08f074a0f2444c83a5147e493412e43c9947e2f6441c408f947e006404781ec86fb00bc40441b99f4e07a2060c0c1138606e4060834b0aca264a0dcc517018221544248b870ed21bbc41285e310a506863b4907881830df40608a2c819b0e9428c81910a02130423b927316da17a432f8651019a0682060c37d037203040f68519105e11ac4fa40c1818206e21bec1b922160df40dc8ded097e2c04369876922163a0439883a10a3216fc2e385e307922a522e3c3c9123116fe4e384c91225131e2638654837321c42df8a3f113a14641d08b870ed21b4c0dc8881097e032c3dc88988b7f1c3c40e8768878f21e407d8956859f130416740b981720f1a2d4c125028d15ae74c802a8a2b0a4446944f788ce225227ad0a3023d014e029882a83633d6c81c81b089bb1b143be44a980be05aa0d5cf5b207206aa0a4c0e50291127652c8a790c622412226cd29041a34aa139c2b515ee09ca1cdc0e1037d09ce136848f073509b6139844d093a013c08f826d214612a48b98996895309cc226849d009e0e64404850122e6266a136c273089a1274027899f04da255a24ec11f089a07fa246c5eb09ae238a238c3330dc1119e28a85e30a0218e47db9200889b09cc343811f089a428c8b98af71269113615a8273084f14b434a87ca884345cc4d8426584ca45cc4d54273884e047c21090a30ad6131c4048aad21da0e9439888f9117e39f48de8272884f047c21090a30ad6198c4704421800e23c4132890487630b4c08f41d59162075448a411f8762006408f43b187620f4e0c681cf011d0ed60698f7c8763063445f8019031a489c051439b8a5a489c34c83430602192c8ce437b9dfa0ac21b8c3ad21790d4e199879c8367146c0d9422b871208aa193c51b0939007600e90ac839f205400b401f856a007a050c0a1039d083e280820e863f0d7c1b8424b84963c9a167c381059d047692d8519023a25d2167c50102760982161c9270b52212a150c2a1047e32aa150c6ff1be50a56620820b1a89092e1ad824a84c314643b6853284a743b44a5424b81ca413a01bc501006d073610c821718f100de1cb8519006d06862df85f30dbe1d3208ed0d521ca1b141a78822806f0cb401b40978e623a048a987330d8a14141c181a11e62025c08e8e81032200c61d281cd006107fe7ff811283e707fc79c41d5a35e1b1439984cd09ba12320cfc50507422022086c50113fd00c68a980311551035e1d8888e800f001c15a801f0a5a035c43e869510fa420c5e240d780a6001c15a801f01ae18ec116838b20d2006402784a9117d035e06b852d0d36013c1a38d83020f0c7c19340d7800e0ad400f8053009e0e2c116877b20d2035a029c00700460ad400f852d00a6420c08382690a5a135c5df8b54820f001c34f865480a7001c32a82b5003e21f434f404f831a001c1c582b5003e08b4296804f20d2177432a802304a63a7473c8ae7020e1a540294107972608b41d4919910fa03b40ea82cf058619741cd84f70c6a1552027c00707160ad400f822d0a5a1a44839804f0caa420c029c69f16d2205a027c0530a5a0ad400f8007031a1a44839838b045a02d42e4824b0006205c083819f009e109a083cde724662e2c52c40538a5a0ad400f863b000e06343489073071608b4029865521062da440b85c680a70ad400f863b000e41cc1c5822d016a17241258003102e041a003c007031a18ec00c8bbf00a5027600c83b524a22022003c0070c76491c1e98bbe809f022c22680b30b9e03740274007813a18ec00380538fc222fc1d285fb24e5001e247809d0fc218ec15a801f117e146429987311d0239f48a98aa9163a05340658647021a2414003844d1f9e173c0f987e121da23e2003c7e10a3214cc3988e8122a62aa402983a50e661b14080802106a60c5c8068006821b027431d88bf0fc20ad400f85190a661cc473e8e810752479c3ac826304c23552003c8a711ea1e3400388c4813b134c1508593013a0ad400f810d052a29ec226812d027a0dec28082590fbd0dee28c83391732053453d8593074a2db493984710196191c1bd8fcf004a07cc4f342958542496c1d2851909e90436150810d052a379c226813d14f60e9415a801f245e2db4939814d0196191c7e7802514b207ce1d681f314e90a561508519021a0a52150c63b0696) (ReplayFast.packedGroup 6 0x17b41148791117100de45b8777014500c600e802f0052006400f8099006e00c43bb83ce80630f340184037803e00643b7803192521ddc181895a805300bc00e801924b603dc018803700322e2c128802912b500de07b8037006314640c8801f04ae14141c082610a6604e409787310e6600c426e402f803a007c12b80f70a2e00bc0c78505070214cc39887330d8a1df48d789b7027204bc01886b9117209cc3bb890e80633a04018402f803a00bc02740998032007c44f82730eee22aa027c11f003e0e6c00c8934805f006400e802f12f2496c0144037803222c2017c01922e622c2014c3a504ba047a00ec01924b6145c29987330d8a007435c8036803b006400e8974804306541d6822d070e39d41ba80bb01520ab4073898d0049007600c925b0a2e14cc39a86bf0e661b1401b8845026e1ec200cc0290032008427a801d009e209c0608f6103a500a601084f5003a00640278a3c8043023c00c801d009e267c0148019031a007c8b98020805300a400e8019009e29444cf8a4908d6133c37e8099149900a600e8019009e21e200ec0ef0032063400f8fff0032145c0178b9f0dee1bbc2f189bb003e00640c680ef00521464017832b06f21f5437b86ef0bc60e5c92080cb0c82013c08980b3022a04344fd801d1599044e0178019003e06340778641004300840f6410d805e146400c832b06f246442f6818d072e068c92040ef803200bc1d9804f0a5a1a643e5402f803e03bc00c818d004200bc00f80ef0712006427a81ed099206340148511009e14b426b8fe7101a06c4243402183260082077c01909a6007c762810d138603bc235810d0a2e006410789ba821b03bc0178019031a043415d80998a2e006438287310bc60262086c71102a61b4435f87c481df00bc06084f5113a0336148886881830d9400c402f8032145c53c84cf026e178c39a86bf005e1ec4446402f803e00640c6802f04da052453f402f805e14b434b88c8805f03340608019003e03bc0868517003e21ec44384cf005e178a077c0cd093a26c2066c0c10032013c00f80ef019904363bb8a7e81df14b434c923301de1ddc24640efa4122262066c9b10032013c0c692330a5a1a641d2848d1bce0972060c0190ace2964060888d003206341cd801e818300641328467003100be39a86bf23ca0622010c5fd005d006606680c1004203dc00f869f03da12dc00c40cd819a008414788d2819b007c03880c19242145437280190a5a1a4415f409d9d8a22d2047cec5003d01c61c7819300e1014611683ad0fee1554028407196b617f4028c22d075a1fdc75681f5055e156412640219072001c47884f50a2e1f84482837907320cb401084cd122900be2938d5501e2014200fc01f022601c428b8b21011e00bc4a4408f803e01c40c68267005e044c4178159143101c6470802f805e134c047802f003e0634133925b00e203dc1d185e90bda02748a381ec813b496c404408f805e023c28b801f0226496c2e187330e761b1437c86b9173e259a047c02f0a2e023c03880f7031a0e8c00f8113013a030429983cb03da03342f6863d0ed61be45cf9232819b14ac0ca8fbb07fe0142060c02f031a0274924807104fa043204ec02f031a108c03880f7003e027425f84c903da1d148938bb3073a0fd434086010b4a03a425c409d805e145c04785e300e2026636b8536811f145c1d187311cfa1a2c2f6801f005e0634295807101ee06540478f9301de014404c81ec80a33ee4288842308ae01441fe84fd091611ec2294099874600bc00f81130e761be45cf8de71011023e3988e7d003e044c017873b0df22e7c2c58a8480e300bc0c683a30a2e007c0898423011e099c57b80991132211435c86c31cfa01c43454099803e00bc0478af709ee044a047c02f031a0e8c28b801f0226026404787710bda18f43b287690ed61b1437786f90d72178c5cf8960811f00bc1d18517003e023c0894099805e06341d18517003e044c169808fa49a223451f88d0805f00bc00f81d5022500de28188b0805f00bc07b801f006e08ac0f683a304ce073c4044037805e0a1c482402f803e0ec441c401f805e007c04c88b30a2e00dc5908924806f00bc00f8517011e22cc04c84f513162e7c37b86ef0bc6263a00fc037005e007c04e8935133e145c35c86c50e66178c4dd409d806e00bc047801f133e13d41d18517069626c406089ba806f22fc017c09d0132146401b8b21011e027401b882f074a00bc28c811f019a25144a384cf04b9033604c84f514320304512402f81322f643208501005e13d45094037813a023c01b88a30132236c16791af11ba1c14361403791b6026427a803711ad0276047809d023a033400f814f04da047c28c8165149a10dc52441658a0a0e0435c813304c21b141a78bbe829f09b40b240cd8a0a007c0cf8165029e0d3c3628b791492033452841658a0a246c48a88f123ba0d3a0a7c505029e059452180cd1495059628283810d72098436184cf1cfa42ec54a411d813a023c08e811f04da22c428c8975086e25e208ec09d116225d492d80cd12f903061bc88f6813b14641d0808f013a007c060811d02ca047c924852706321bc413d8b9f13b90596047826d023e007c9248f5f152e1f8c47b8a4c823b0274060811f24921842060c26d09ea030453f8519023e149c53c8319060d)) (q (ReplayFast.packedGroup 6 0x5cc0c08d208737312c0bb8c3286df0dbc54a439789ca3fa21cac4e51fbd0df628691a521210de64b2897706df03dc1b781a306f245cc489437984da14240d1851d072e064432583790c862ad41f5841f01963c7a1a6c34d20f10de626184770e49068e1368379034622f45d3893283470de40d18913174e25ca0d1c0f706fa2e9c0d1437da08e237c1ca90790ece3ad426f832686f303dc0cd836f92420d960d19173138506ce528813712e5068e0d181b312e622748239077144609ec4fe41a3834606ce262864b05e606cc0a68a6b075e1f34136432b89a204dc31c832b072e0de48f086f30dea1b0437186a30582087c1a94289803e0a2413e434f8ada48820d9c47703650bce28d82f3212d0d368208326831b13540c6434ba27a06da1a0c68f1649021e2118523010d0cb62518480810f1d2c043845e864b15348c643198a1a4282183c7b5186605fc66d42ef85de17c40c28183184d0bbe61a8d350302337216ac4f31369099e58c8aab02e62ca2109c68f20a106a60f285e506de0d741b585cb15a60934274416186da000c16a40e98c9e058404c881f01d1058607483890c9e00a455b414b807a00ec6f440e995ee03a49068bcd02960c1c1c482670a56084c17781a882970e241d580e902c22bdc327814b01310c1e0748af707560e2437481dd1fca0d3477841af898608fa0b0c1af060e138489b40e9875634540ad81610e6e056c0b0855d002e193c0748de90e863dac18c43219af6313c0bf8cea8633135c0b8833d05cd03a60b0815b0aba005c32780e90b9e0b9a183c1a9035e3b5c1eb42ef875645940088ef0829702f405283ab016e052c00b802905cf135c09882a30fd907fe0ff81d285a700c404b41ff86720ccc0ff82d300520982169c33900150b3e2bf85850c4d01fe1c58375162201fc05682be84df08b4072870304de0eb41a042c3927a26cc30786171cbd0afe1ac9124857b066c8ec42bb826a33c2003c00712e1005e0038016855f001c5a842a3800e18ca14fc0070e390a4e00388ce850f001c4e6427d800e28aa139c00708dd09b60038aa284cb001c5474261800e222212ec00708e9095e003847284a7001c5184251800e29a211fc007122108ae0038a9e841f001c47641ff800e28ea0ecc0071239075600388ac83a7001c48f41cf800e254a0ddc00708d9068e0038a988343001c4e0418d8a3e1efa077c56b01dd057e34e8d82825f020408791d6821b1354086400b800e2a0c005815f08c1002e0d08a7f001629e423b84bf120a06cc1f0400b94fe001c0058a851506068c4d8818d0ed2441485c812f1431068e003890500162a145419047143229e42f7868d07c1002e0d18a7902be29fc00589b1244e10a452c85ed0d1a2412005c0070346057c53f8a830a46139484f8a1914f2002c4b383a1120a04d40e7415f800e138c541815f09aa2e847b280cb01c6053432381bb1361073e53c84ff036314740a984c5171a1c843338b948347001c54184611dfe29fc25f8a79120a11dc0d98a59244e1082005c0071506143c0058461034326c453f83a5031a0682005c00715063f4c0d18a7f14f211dc00584bf000e2a0c0d8877314b2068c53f81b3120906c6292850f169a1d8c81880e906ae19ba005c007034629fc5418ec514323f4c25f850f001600241048a3d14e211c448241a3800e2a0c0cfc50f08c1063e2bd8fac831b1c9c53c890502a60c9a0c4c67f0d020f6a0b2c335064a21ea0acc2850502222a0a7c7db047a08fc6544149889e128a09cc50f173504be2f6908e823f001c4bd411d800e293a08ac3fb0235044e405899e821b148484840fb81f617145988e2b0cda399207dc6370df62cc472c86731c5903be6da8dbf0cd200aa073c0071409030600385eb0f5502ee00387fc815336ac0858c50813b187c51a4099800e226a04bc0070bd618cc34a8dce811f001c4fb4053800e1b72027c64b074a42ba01bc3990b9900c60038782805f001c54d4029800e2fa2011c007148900863158480803f001c541401d8fae1d443a98e7d0dc60af4344401981ca0ed2003c0070032007457b84270041007600e899f0046006408f8781003d008e01785050042094400e8a4c8043007447840198a2e008400e8019004623c426982e68047007443c4021803200740148023003e20a432a88f107a2094423285dd133e28cc5738020805300bc011801d005200c401b818d009e03ec14981ff12fd013e00e8a3c806f239414988c2806300bc00e80530f4a21ca017c019003a255a014c023003a006400f8a3d078e440c4cf40238a2e00740148023005e21dc52386b1098e275a017c01d099e130432a88ef00a61ac446140238052007400c802f0062023c0a2852d0586266c4bf85d10046135a018c02f0032051401485050a2e14cc398801d04a2195401890e513ae27642e8852d0ba500c600e801f04ae025c42d402f8052141428b801d003e23bc029846b0d620a7c46188e50abe0272014c01d0032253c01484cf114900a600e8019129e25540148019003a140400f802f124e4824129402f80320074280883f08d6280a014c01d0032229428b894f0a0220fc4aa846b0a6a1cc474089510e22023c493401d803a134c00c81d4803b00c428285170a661ccc36291af0d721cc41c0818f005200bc00e801f006e0e7c15185e90dd6) (ReplayFast.packedGroup 6 0x22c0d384ef09e214a48968ecf1d9a0d141a3854d07520e140768375205a492c92a408b85f601ac0948169033a3b942a68b571d723ddc40c8b6309da19c404583e8833b067417d8ec31d8a05b20cecf7708363ddc17d806b1d9644345ab816d23523e443958797208e1054144826d0c421c4c35040e7870a0b2a03fc23314a1003e007807e812b09e4073402f83de00ba00fc01f03a5014e04a8052805f110c759908c803f076c0ce81a104a2007c04a822b02aa194c179802e83b7067412881a115ee00c408e8567012a08aa0cec59304a1034e0698016822308b40884191875200641a7411180320ea4072878e81c318e44ba40dd8aa21fe2069c14502e1006606e80190222038473d8e6f0bd608cc1988d7e8033034c73d82fd04de044400c8229140d0066070837f1cf60374088803f01a60064823864703b609540c8819d0d1e356a0ceca9112fa06744e142299cf6037401f80d305fa08a212ace7b01ba00fc06982fd124208a6347827b0a8a104c11d41118322037407081111d46034c32390470522261c58e87670d461ffc114419d8266142c12a41118032005c07080dd208e034c32385b5022224d458e87670d460d4c4ba4111802e034c17e860301c20ea43238e7b070204cc1358b1d04aa1d9455a91150a161b14065854f13f206740888be484d70374823826b01a60bf473d826e84ab2c748d68764845316d419886768323098c06e403588123d5a00cc255006a03748238191003209aa0c8c19f01b900660698647163a1d9c3518765074a064406980dd03260e241d48ad905fa09c41148317006a39ec90c80e10c8e3cdc00c8277097e0d5415c867884ef0ea456c8317006a03741c48e7b2432038406986471e6e006425f82b70cf109c61d48271058e3f0212ac0dd209a04b41d48ad9062e00d422280e1208e034c3238a0713860dfc0ed8b1d0eca1b8c16082338c722a72070ce7b0466294407083a901ba411c4cf895721462b642878017062e11840f1423381c2037473d844512ad038673d80e101ba411c4cf41ff83120b22070ce7b11e2034c3238e7b01c22c7473e838303fd038673d80e1045a2772070c0d304660bf407042339cf60374823899f1cf623c473d83a907760d6c1bb91e703ff1b0c8ae8a4881bb0ea406e835b070e039c14890cb04d903861d4909481bb037408f8e7b023a034c1d483bb0782074c17e82ff05ea04cc5e781a101c2000c0ff877f0eea3c046ef41ffa06a1604116809d1f3503861d483c1023a0e043238f0b0b3e21948dd80e717ca1e840ce40dd81a60ea456c803505fa181c073829104d9034e06e80e104da034c08f80350522039a069c0dd01c2034c73d81ff01ce0e1c11683cd046507fe08e86c7005d038606e80d303a639ec08e831703fe038408f81a102660e9490d825483ff03740ff4255915e08aa06ece7b208e03741558293042625f452889c321460e2401a9219209a0e945488a07025a17ac54e81db09a218e42838df504aa13545504213875209dc10942ab9cf60374155802b05760bdc3258aa085ef0ea43e1864b14021b1c54b42bb8c962932155c19b0a4217ac0a282ab12420d0400b42ab85562944524868f05750aae0998ced0c7233c43478a9c852722c4851801681bb034c8238e7b01ba00fc14941e383c62932149c29309aa1184290907114ba17ac25982fb005603bc3dd86650816287a149c51504d645cc1488a0084d70a444c340dd81a603743018e7b070e08ce007826f045a175c0ecc31f05ed037606e831b03b10386070826b055606fc119884684f71a9481a870c84d70eb40708fe505f62ffa131c0e51e7e1d2c2048f7c83c70e943c9403f83c63d6c01f811a849705142f5800719d907fe73d90a3002e22bc17341d981a639ec85880dd04f5034e12583c304c60f341d68ad91cf63c9c1ac835d06be0e1c186830f04d604441e5808b07a618fc06981d9023a0cbc6a38ce503b607fa0ecc29305220762069c1110c3a046408b803b02ce0fcc06943d3822e02bc09483d18a1a108c30243cb9cf60eb47938359061a09ac1c3811107960f4c1e88749042a102c209872c87a317b47938359070e0eb41e9868f208e0c3c0a683d11906270a1e8cbbd05a908561e88215044637da1e9d1451e4e0e1c73d83ad06b20c3413581110c3a0f3a1e8ce290432378a1e7c3f31aa2088c6a343cd875a1c8a131c2631fa10f2e30d854e84f70eb43aa4265803e0a6c136426181ee0b4a12fc25f030205dc60e425f990e05ec60d422f8c3e495c11a889283ff04cc4a041b394a204cc0d94163908a04d444a415d9e723d8a060c5eb028a1ab478d8cfa812b025407481ff02ba0d240604095823e058c0ae81d3023a04cc1c082a30bd60514017833309a208bc6834023826a008a049c093012a2502117c10b159d058e0ae809901c62bdc0b1825f03a60474117811f17661c7c132425f81322bdc1cc8162845f038c5ea825f022d0576018815d00620a241368031045e22bc13e422f80622bdc07b816304f6039a060c6950181058e005826082bb02840718afb17aa0d8c0ae816309da446c11742899d8a2bdc14443c986921f1c3da43c7871617021dfc4951c310ed635d87b48767348c627817319d50ec61d88d570aea35221d8c5790aee36421d1ce0f1c3610c4658439d830a34821cdc7e90736)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac457833080a7025c029405d8082035201ac89113021172014c02903a6047408f402983a600a41738261011e00a405480f70a4e0a8c2f582e105e6052c897805d00be00d48ca408f83a600a404781650bd60a8c1a28d7e811f023c038828304f900d67ae916d006906766198be702f50596199832904a502a60b280290bd60a8c03980a882cb01d4149415180e605ec0bc839c827f09cc1f84131872a006484f908482070a8421a89f881ab011c08d40b982e6323a051c65d03aa00aa04dc893108a026c43440978682028c8758096814703a4169408d89aa246c00b84d50172028c04688bf002e453c065811908121d2a046c3af0dda06fc3e680d502b61f0404640b989aa12fc04381ed014602e429283af1de2053448a82b9120902e648a81ed08ee22fc1d2851b002e192c83c914f0ece032c75a831d0931025e15184d7012e0c7a053c4890899025e09881af100d0236057811a80d703a442b8099002e01ac287875f08c22262035c099002e03a4429806b1cf621fa035c50f08c20542018c06b011a025c1828030812f02340748096811b01ac04686e50a2203a405c81dd206206b4053867510bd02e603581c5017214941ab8ef1071a01ac7f081210f2902360598ae3154a046c1ab85e7007a19ba035c08d00d60efc01840ab9562154c0fb406b811a04e4055808d027204fc09e87b3071a40c400b819d03821d0c2b783cb01d201ac08181651aba082c62241c1811a04e409f838d206203a4143419d811a1ecc1c140ab838207ba046c31b07ae02ac0ce808d01310a1e42f866117b9023604680e9042e088414380b706b90a1e11082170ee60cfc36691b51a8d0676055807315c902ae1eb819d01623b140558287074502ae0588f5b01563b14074850f0ee60f4c19f82ca833b005c074809907960f341c787f5033a0cd451743cd81d20f321ebc31b0ae6005c07485eb06921f1c559431b81d20c6a1e9c0d1038a3f6c40d81ac879b3b1442f43cb8796017c113912f0ec50f2e2928fdb1de201741ab9132877f489c00f43a381d2002a017c871110600bc44a415982b20e7e14d889c870703a41a3437f802647ac0b542918c1236a2044c3a50111027e2878b4114020a4404f437780062cb4864873f0831027e04f8aa120da002a195c10f19a5027e1bb891b152e2934195809f137d0dde16f835a86df115420c435d8692482a1adc50f0bed0386070895684a301fc67641a7874609440d3413392ea04cc1aaca49026a255a1a9c15710d10d3627084e306990d3e7b282ff17410d3679784b28683489c01842d3a44e0b4a198c28104f905a62688168800f001c15181450bd633b218fc5eb000e098e0a28d0c810f074c00b871b002e143434783411dfe0c7c1318086863f005c1a0850d1dfe0c7c05a868f1242039419843418d1e12ac49043318a7e234a0fcc50d0232046c03280af0a46108c0cb91fc81db185407641a5834a07e446b4327845a0eb413487ce810f148c2868f57010e1004850431f8daa103c08d410b8216185401642998b2e183c177428f85320a3c4f8431b9d8a0c3614c82831431040e08383471aea041c18691f102060344660430d82163112184c299053a26ba183c0431e7e3caa17dce9b1afe19b46da42f780562f84336866b1b610bd68e8838706c628d2170c2a305c102162918f57010a3c7a179cf191b550bbe1f8876104ad09ce3b0827285db1aac1768e13092e3892176c493077d05ee6228d7702f6346206bc85702a61c4436786d10d8a3ad419380d681071094041844885c713541fa8faa85c317ac62842d587ea0b8a165c203208608720dac363238606d2164c4691dfd0a9629182a482b309dc0ac886c806f146c3258036858308b431642bb871a17d2016c02d0b290ae61cc834c82b30a0c0ac418f8c32063a15bc00b11190abe258862e82c30d7c0b042ab8a1e1d8c01e8728851b1b9400b4287851a0a0414342978b02388a0e8c22d070e0ea41ba415182a20c240f64151a156428c2878b4105c21974074816d209a1a3c2a781510c9a0ca40e88b1d1b8e34e43b389010dce0b3417682011a5d0a4e819801701660a4c3728839052e234a149d06d12410a2616a89c283f306940fc42798a8e1182082c1051841024e20c84550c490246048809284ef0a6414e8283142d09c602f8ecb1c4205aa137c171002d05d61378175060d096e08382690f8d08a612d822884df0bbc24f817702f630aa0c0c6150c1e38c20a4c7f3029205dc0c08c3684db16bc2d184188293340c66f817b1859008639f8149004105d60ba817d02f230ba135c36f14ed096e30b860c84ab0e9487f42518866383211fc235152208fc125cda70c2e36ea11fc6131b16369430a842f152108ce6bc8d7319820a7c6ba4229894a3692107c73f023107be91387a915c9076e004800d0f1205aa000c1bb055e1c5c00087a2823b0474014819b0546092a08ec029023907563258898839f2de409986bc820b042c0828cae820f0cec08341a7874632b42178cae809f1474027401d8666132c325851b003905a61cf8168833b1e1419f8c4482d30ca4326825b215e1d4c26c9160812720fc049894c8123024443a413b84be322a011c39b002d001e00381d5041e04ec11f4007800e008c0e7408b811606747bb91de81db185c731408b833a0bec0358b571dca) (ReplayFast.packedGroup 6 0x66c0d98c28850706cc2f5835d00fe042c67f4147823205140a381250fa606bc1398376802b07742288014833703dc0cd809f050e0d94005405780ae0464141840d0c4e18840e4875b06924552141c0570c06007c07b82c3005a0bbc14181fd1ae10bbe08c811b0692072431186270eb646dc10242c38232046c10981c90c46189c3ad91b705c9084e1a481fd1ae905fe673817f1ae9015e08d811900ae084c0e48627236e2604386428d840a3104125c42f06a108560fe8c4480af0d2404685eb18a245a4538401f849605140d781650496085402b801f0d2508560a282a303920d2410a424b811a015c08d824b051a0b0c26d428d8586015c0ec801f15ee0a1c08c83b3051a07e4040816d1026031a161c05705860724143830f0c4e046420682f501020cfc06342c380ae0d24190424b80ae076457286bb076508560fe8d7a80af104c20782c3081217ac1c6807900f607641258e3f19ae015c10a8603072108567248b5d01ee01fc17786270b1e16642cd81c91b8e38241a480dd15760852125c5eb071a088c125807f0c4e07241a48e1b1c2a0a7c668424b8c06092a161c10f0bd60e546dd8223041a0e5c03f82c30c2e1d6c70143978c42189c3ad81c9069237fa1cac0f71ca6398471e8cbb0c2e401a1c8c24b0bd60e367298e411cc20a7c66c424b849601fa00fc5eb02a207646278af71b8a01fc089838d0642007c1128dba871b046408d8b5d037e077402181451e86027c6d381531666005430784511a81007e08c811b236e0d1400c8981003d04760728f46807700ec795811d1ed50e0e1a48a75068d0df6021843d028d0dee006839086db3a9c06d84a886cf2d1c55c803d02b70ebc0ad875686bb01fc0d98d0686b70d5c0da43539c860834700429583de07041858415047e195c2594103849e040a102cc471abe08146a4423d85ca007c11e829486a309747ee8b70847b085c100823d18be10bc4fc401f803e085c1008c6684f3495c1a941318afe09e2003c131000d0c6618c8006813f027c003434f86b6001a16ac2d5000d0236046800686871c2400342c98592001a183c307000d021604280068683128400342e385c6001a152c2a5000d07e60fc80068427084c00342ab8556001a19fcff1000d0cc679d8006864f3c7c003431f87a2001a0aec15d000d06360c68006863b1edc003427984f2001a18dc787000d0c3e1cb8006861741c40034305872a001a09cc139000d0c063e4800685e71b6400342ed8ab6001a173c549000d086e10d8006848b091400342e1a18a001a169c6b3000d0b2e3a580068573118400342b3a0da001a151d0ab000d0a8638d800685272c94003428d8e2a001a143d04d000d0a0e737800684fb40c40034273a0ee001a138c75d000d09963b1800684c31cb400342539fa6001a11fc547000d08ae796800684233b2400341ef8a42001a0eec53b000d076626a800683a7148c00341cb8a4a001a0e4c68f000d071e2a28006838b150c00341c18a82001a0dfc53d000d06be2878006833f14340034151820a2482076c0ed0b3a393a082c1510452001c00b85230a1a067c85081af000e005c0cf8b73023203940438104833f001c00b850d033e1b5408d80070a4606be2079090833f005c0a8843f0342067c0d6cf7b083106962de837a83433cfc003410d821a001a0cfc409000e143436a810f0e95054600380170a1a3bfc0a8811901ca001c00b850d081a101c850854b0d6506160038f3f002d054600380170a46104c8484123800e046c209841106f904163018017016a0692067c007209a0cf4356409d800e010c354812104e2118428780c880a7111c11f40158b5213f2008c0070a1e0e3c0d68007002202741c7822d002a0eb436d84ea802b001c83b809d071e44cc029822d1f0e15341c786e522b609b2008c00700220d240e38015013a3d2c029836d06ce3e7c187830116850276408811c802b001c1c7850f035a204400384eb000e014c0089077071e064c0068015235211f40918121019e3e1c1d683270006072417e84d5013a2c52067c0070a4216b42d784bc817b3bfc003409d817a026400b4053851a001c0298011068604140a881c7013a213c0678184813b014c008834302a20e3c116819f013a08420cfc0110d25061669f8a29030a05f461f419da0f6001a082c007071e143c0d6800720ee014c0088343060205440e3812d09aa07b42f5819d020a02f400b8d7f022619ec538419d8bd605b478d81cb1a6d05967b1800682a3001c83b838f0a1e20340d6414b9e6e001a08fcd771a32124c6b9411d800e0e3c83d40d583da05b432e82ec8177192c1a88d38816317fc2d84053800e0e3c2878053035902660a8819c812f1b240034053800e014c05b86c880a73d0c008834903260eb41c7830b06da0c9a008c007071e08b40c9904d20660ea405280b7012e0b1c04c91f50e0600440298fc1062a0ab42b14099800e11141c786e5045a025c751819303b1025e1a28ea280a7067c003c0070176014a04ac7391ff5018608d80b5181100a6030874e803f31641058dd6800f007c01480530132006413e8095000e39ec029408f8c8e0aca003c053000e0e9c01480990472180c8518ad9168202c408d801709c617ac15182e707ea0d3c6518dab1b3a103c0028d9080a70994014809903a6014c00581a122e6)) (q (ReplayFast.packedGroup 6 0x684207801b0efd00ce165819f0daa034420c4027832e079405781a88037067c0e981c10102100404085af013e3e941788891075a074c0cf83190b960dac0e0801b05d2071401381c903a20ee435381fe804f067c0e981c5010216bc18c802709761a4a013c19f03a6020404f80ad03820c642e5836b00360ba418f834911223e9413480330846102406d842d08fe3bf41d886a70c0609640dd80270e2e3aec1ee8c47044a362a00dc3190bbe160c2ec85510b960dac0cf86d50102027c056889100de3e9401980df0036003420482d7063e049407080bf00321a4c35a40e1850e155c1a440df8632172c1b5819f0daa0204056806f084602bc89782d7065a0c7a04fc09f010202b620381a0813f00cc10e808108120682019c08100660372040c2cb0eb60b4a03fc09f11e2051409985eb19da29440a288f10266020443c828b00fd02062f58ced010201fa04fca4901d2267c0d788f105721d7c04f408191e229242688af702260e84040814501c204cc674850919e206c40df82b914990206139827f13b901fe504808100fe044a040c8f114921d7c1d2818d149901fe079872e80cf287c03f8067053a3c6a033c07f028a0b943bf8067002a18543f54067812a3fec8408324805b0f0c016835906c20f02016c02d070a0e1c56f8cf102ca06bc0998016805b019c0b281af025e071c04080ad018a031c2208047008a0f04016817b0726153a016c3a71ed2005c1d980f7068a321492580df0c060b94102802d0519037e770877e815b019c0b281af025e41cc8af80df07f602b41e08363023a118c80e824c823b0f041d3836302ca138c0e38345023a11541c9818102560b345828095040d0606256816c823b059427181c71e7210640c7811d049a405c2c0874702563e54173406782ca06bc097808100ce06048e880c5018e0644023826d03f506061d383e703e505ee0c7836e82bf1c0461e40b98292042405c4155861e0c9a0a7c2b3018a09148af411f99e633dc6888d0119fe0dcc68340dd8632092410840db839a353205ac64b0f15020e1c3835b077500f605a81d3059207b426280bd035e06840bd86451a3235d408f803d0ef245d40a981550106325400d89bb0862164452d40b5859202d42628bd51376054c68c40b5838e19140bd80db005635d407b81a109a202d45f082fb152a3e8444b818081b70c140e3817b1a32036c6ba80f7081635cc02c82991afa187408e832681b7037475e8718816b180c0158be105f6104430f901f1ae235ec1258d46810705ec2028d7080230824008406d849e053c041400f83b2118c007804700da16241f180b50d52046205ac16d02720f1c059c0c715e23b62007c047032a072c08c808100ca1aa406d8b17069e003c0948439018e3ccc7cb406d82da0a9c35d83e9016603240fc800f86be0772001c11b0d76000c93e80b503cd000e001816d0d761004036873d0fce0d3c7a5801b02520c640638241001e0be410781bf02bd077640782dc826b04d40b8c017011a068209ac135083a106c8d5814b028a0e6c0b88eb9040d04d608d801f08c610645ba8249040d03f6204840f0826076425f860303fa07740f6880d235212a409b808d192a35d46b9826519ca346407e8497026a054c4dd41dd881e104c30180f7026f32546bc8d75200e35c209ac477026a04dc777892682770b140a240b984be04ec05c8c22806f0cdc01b409b9126026c4228857056e142c1b441cf83921892098c3f50836105c0258130813f027c0f6403f861e00fa0d5c047009609920d1c3ab02d904ce1aa82b5026e04ca0adc57b0392056a0cdc64b0fa1056e39c85ba820b074c22c40ed86920852044c5fd01e9020e0d389f880af0724150403f821e0c9a00fc1d9003e0054209803f0bd6015c30986151c99015e082805701062bdc089832f0b6a18e40448a9680af041402b80ec81070a6c53840578676180c3498af703c6044a01fc015081e104c204801f03b2023401f8627037e07242f5834903fa015c0418a71149229345d3875f01c200c44cf408381ee384470e8e2b1c2e401c14f832b1965015e0fe83490bd603dc02b81370c7233ec7088e1d028a10bc1a882730356379202bc5eb00ae29c454b864113762e9c01880e080af03dc7088e1d0ae210bc12e8fdd07b100fe0468a51066612fc0ec801500e6023402b807f0bd6103c03c807b003e00fc1a280831522056c13981450366066a0adca91074e01fc2f58a51153a04dc0ad8ec1028a066e1ae842f19fd056e5488a9d0a0e12fc0ee815b05121d7c04f81cf12ed056e0ad920c810700641d3819f088e3fbc19f853907aa02bc149808309f613e41568740807f03dc7088e1d049610bc6f28a911fde00fa02bc34903fa09ac0cd80570015066e1358031057a0de202bca51026e015c5f8809f057a25da02bc1a31379005602b8151003e076408d8119002a066c0a28043046e06bc04f8273016606ac1418615042e3532141c145006217ac03f828902a6085c696419b802a015c0a8801f03b20a440cd8151042e17ac141807f2356355a148c01f0c2a046402b801f052204743098da4802b015c0a8801f03b2005417782c2802b046408d805702a2007c0ec8145008608dc0c981af013e09cc0598031002a17ac03f828902a630ea00ac6151582182463e801518f50bbe30a8c488587) (ReplayFast.packedGroup 6 0x70415c80150066005c07b861b003e0d3c58b81ad007a006406682b7067600dc06d8a968033186c0cb81c903a62b9c1c584fd0a2604a423f8ff31ef215a40f08b0507050056003803303a60b7c02e901d1e660fa42bf844b0b0a188400a81c1081e007c08c811b069e03642288025018e2b9c7da8f96802b001c02e803307d20b3c2bf84e5037e00541fa82c9054a059c14a4015800e017401983e90aa2153432c82cf037e15fc79980ee800f001c0ec83f505e60b241a0830b060a00546a582a501ca01ec0b38f72801f31546ca810b1b91001e16f8007007e071c0b2830f023203940198027023600b400780ad1e8e101c082400f91221d3c79c40078d2600cc16f8027000e05b40b58127074e00640cb800f0a9e1ce412381fb1ff63c2a007c1d3004e001c0b68e7b0bd60b7c0b58197074e049c35d80490066005c00f81c109ce00ac08d800f01a602cc75c83b906ea0904033403d912200a4082402b804e05b400c8e7b003e0c1401581d30382139c16f816b032e0e9c0938033007a40746ef8053070e406a01ec3cf01163c2a015c40b1e8e0412003c0490066074c01e804d0056051400f830b060a01841a280071ba21f0405082a51bbe102c4488f0a80c305143228016809b00f401981d30b96153c44b8739207602541b5811101422f4c32c80690f820384087804d05523c2c1238587076e1784776840901f501361c381b5010647041a282bf062900f602480330232046c01e804d08c605ec0ad8228809b0134015ce7b0cba066c015404d8066051400f8022807b012401e85eb1cf60c8a024c03305be074c0d78273063a17dc2a7801e807b0c8c73d8145017e0942013caf7004d00e601f8401080e024a013c02709ca3b140e580f715ca2f5491380e315f60d0c22d803f081610145e58367013e013420486931aea339430182570e2e3aec5088d791ede35c2013c22b05722b945ea922701c62bec2048413013e0134119400f801e009c00ac1090836105c2bf801500ba08fa00ac0150572003c013c6bb0461005608c841b082e15fc3858189055e0194013831e801f105c180805d0461000e0468061001e05340018415002a05f401e817719ce369402486ae802b01846d1400380c2368c6cb800f00b205340468061000605f4249803d02ee312467383ef0202104480b87071b0e353475d82010af200e41ef8d63090615f46d5400f80f2347c030808b013a0d4c04e8061000631dc03d810101920db40908d031b2e022c700805b0b360fc43838ebb001e104404f8015021e442471c83c5023a0bac0eb8e47086a07c200ac117002a442204ec06104c2365c04e80610006312403d8101025600ac24880c90116358c007810f14da080420881231a9a027c6c3811d05d6075c2428235150d04ae06482ff0cb9032618582b91a960d348898294813b000c04e811902361aa4616409d8192048404e83130f8103260808061011633d4100820d1a9a34142c083c51f36341c3328d0880f3347c6ba80611b460184046800303063124673807b00f2094c064407980f601e47a581ef063a032208ed02f165e105a084c30b1a95040603c806105c20234080834f1b4604246ba8347023a347c0bb8ce7059a0b446a68dab0cca00ac17e82011ac504766ba8da305fe022c0158d630cca36ac1e29108821301ec0c1817d19ce032468f410185c2084a046c18500c3000c624841300c2088c6d240619aea104c32d8da514da35347e483c51e250136083872f02d9005608e91b6801f06640cb87c1157d000e039808d0212040402681190236018409584190006118c0ca81bd002a003c3cc8b2e825701cc08c806502363ddc09580451fae46dc2f28799076e403a095c07305c901860308d1e809b018468f808d00e6106c20b8073011615fc172804d00660fa2080c1010416381208ec79918110406030808d02023ddc6934101844a393a001c463002a0764007858d0005023608e8151002e088404681011c3d023608e8073011a106a08ec0611a3e01cc08c811b0d5205fa030c061021205e46ba4109811a071c0a8801700e6106c080c61d05a5018603982171a9a40a403082171a9a01cc04681730201018610b8d4d029a01cc20d90170292018400b410199ce0b340a340ed93e61882070c1190f3e09c201fc1c71b5e102401f840f0826370c65380e11b2901562cd8055027d038630b8109200d037e90a8b7e8097010402586bb073501b6170800b029622fc1cc8935172226ea00dc21d01da101c0708203043a00d40768fa5075a040406f861f0036052c036824f1d8e0394183826e80db087420182030036005c19d801700da0fd406280c70086076c0ba410181d643c2076c0e103a63ce40e0821d0406038422e91b1006a3ce493c84a701be072430f801b002e040406084b5018a09e2060c1fd01da01d4060410181e203cc07584a7002e01c410481fd020206ac03682ed06fa0ed2080c661081a01b2070c203043a18743ad85fd1122055206fc21d02ba101c0e340dd81ee0adc06dc7dd12f10336080800a817f06cc49040af853a0332056c6930d49027e17c81a3068d01be3258c728067074c019806f033e10040e0408184ee0562037c03303a6067c0378409038101be037801b01ba081a037c19f0066074c20381c080670b4c0378319200a00ca037c1a1081a))) (q (q (ReplayFast.packedGroup 6 0x187c0f680170996004c0e3800b0392001c038834702da0262009c001038e0724003800b03be2b9c00b825b045a17f41388d7703860d22007c0070bfa32f4310841d002e02f4025843a80170684007800b002e004c00084cb23be07b2009c00f001610745978c4b1b62087c6a7400b800e17f400580cb04e1002e000800f00161014031912f0422005c0e381c907ea07b4265807317920cec06f400b8002001c2fe800a801f001c2fe8331081600040e3861f08060c6400b83f503da132c00a8001002e10d408188931fae0a5c35d80b88013071c00385fd0012168419840098002001c2fe80090b56002e20d864908b9002600081c90012001c2fe81d307ee02c422c81f51f320d1c08380d480133b14003c0070396002410d81c907860eac89b80ab038e15b413d84131bbe08ea004c30d056e00040038031108a00040b883991009001e019800f000e00a40e48387003e00242a5840700161f6400082b3029e0114042400b8002002400f800b001e008c01482b30392001c2a5840703b210340f68017077a093c0a7877900260dfc0fd91ed10ae054c0158a1d019e17ac78d811e8057000432e81d502bd0026000800f0052072431385db0046156400f8007001607640f6802d0832118c1f4800901121aec0fd80f9005500b600f81d9005207240078387005a48740b6402d8002001c22a8891003e07640f68023001e00a40e486270ab2002c8f6802b8002077c1c3801710ae054c19d80a704860b1c0174029801e002c00b801f005200b401a838b000e008c015403580020302016c029003e001c011800f00160d241c5802b805607ec3bf800103a618742a581c52256101c78e402b800200241fc801324ae277c44983e90832152c11a40298002007c25f8007002e003c00581d3032606bc04b8a93054602dc052812d0c3a186c5738029062e0d24104813d07f210641f481d90aa207b424084fd04aa114407f802c8053001c151861b0c3a003c04b80a5035e2a4c1c78017001600a410483f908324074562824c8053000400585eb0f8e14c407f8ab2803f001c00581c70c3a106c448877e800f0004005801f05e602f41988271035e03d48298143000d009e0008347020e19740b6806f00ea02ea00fc00b003e008c3f8877e803f00040ec81ed097e009c0118017001e074c01a840708ba3d4c07a806500523cac1c7802b005a054c35b801e805b000442b402b8002005c01384bf03b207b42038023001e00a422e80f51e560e3c0e98f5300ca00d403a802a8053101c79c840d001600a2015d24502a6007a014c001045e0592013c1c9039e0b84012c40702b9008e00085f90a9a002c8a68e7f01ea0fa200cc5f90b6e073a007c00f00ae002c007800105c20acc062801703b207b492b80d6802b052c062400f8002217a006c1d313e615ec1ed84071dd9002e000911f001a002c00a81ed001e102422e80290bf20c9c21581d31eae005c039801923ae3d7401181532489008e000838f097e491400fc00103da005c1d2851d003e00040f6851d036e1b4435f8187031604b40fe8107210e3e9c188401f802e0c5c1a540198002447c007840903a63d5c207800108ba3c740b2861b046a3be444940158002447c007840903a63c740e481c4801f000400783f9225e447c77c8001001e10141fc912f0422071c88f82710002224c30d8234801f000488f8260801b00048d4805f095201f41fa82e303b21a0a005c1d92329001e3f38022800b00040404003874a0632000c001002a001c001803f038e36bc08c8093001e00e430c8f388007000c0038001035e00cc01381c9037e01b40058017067245cc06e8a9680070054003831b05e6187416a4001800e074c0e08001080e129c0138033002e0ae40e281c908260b7c30f801f069e002c1cc8003000a00942dc85b70c3a39b41ed8119019616cc25f8335001a18dc158864702822ad43cd400d802e0cd41cc867d0ea23a0473e907905022aa44c84005800e074c0e08001080e0b7c2538b7d038a187c209811b002a00cc1bd8045047900060e981c10006001c15c80150066005c16f8001001a01ec0ed8115023606b401580ed0086120413382d709f9000e0e980d908563c1c08c4001800e074c0e281c1003200ac20484a7000a038430d8029000e180c07b8003002a00046638dbb1b16359c6cd842f00a900060168001041a3582000c29f000210bc664402d9b0a0a7c6614005800e180c07b81d30382006401584090006095c38b8ebb094e00540198451021e1884016803724963a845e98239007a00141068d5e800b03dc0038603002a000c12b87171d7600f4002820d192500f66c58005193900b6003801908a218840e9802b021e070420484a709f20b7c0128197057200cc01680070c4203dc00184a7002a0b7c11c803d1b0a362c6c782990432016c02c8d491abe346c56e824300ee07da01ec0070c0603dc00182570e2e3aec16f8027000a328464c829916b201646448f4b191900160028e8f1b3500de003860301ee074c0e084090006005401b82391b2236740028ca2806f001c0e981c10812129c019802da1661a845e98f0a8057005408c844f0831006616f8025000e074c0e0803300320384082862108120fdc08d802b018e17dc09a402b832e15642ed85d5034900660e98007213e0b7c01281c50392) (ReplayFast.packedGroup 5 0x76400488991cf63c6c03f838100390046000801b0032005c00f80251cf600440f58882804b000478d82628023000400d8019002e39ec44183291aee001c000801b003239ec32b8025002e007c44e83b7002216d41428bfb17f2342c43880af045a04ea012c1c70036002473d9223000212ba004c1d90011008e73d88828037006c15b402189a2225200fc00102c5001676280048037001c000839e8033001c0e980190036067c34981c48037000408680871132132c325851b00360c5c19e8f1b0bd6013c33c87511cfa1a1400f80e910ad007e0038001113a0514356860f1a0d006e00083a71cf62b6478d85eb028a1ab46764019800204340514015800e0c22009c0071e8d00460038f9a800b001c002400f82263142006c19d205609f2005c00b056a04cc2f581450d95002e14e8a9c8013000405140078066001c2fe800b00120dc476340098002001c005822d048a005c00480eb01e20034209800f0022187c0e180128023001c00485fd03a60e4c0e2400f800e06bc008400d8002001c07880eb0016077c1229103002e00242fe86251f9606fc2ed81d9001a0044003800f00a20e2c009c3490069003e000802703d900360008007045a005c8d48fa300fa446c01d82ab0692004a005c001002e002425f80070bfa002c0e7800f019603cc0068317002a01cc0ec81ed01be2f2200ac0010012002c006800f03b207b43bf8c0303d10036000800b001a031400b80150c0608745979257067604da00ac0010012005c00385fd0016073c00780f3001a031400980f124223e8c16d8ea10c41004e07e8034801b0004003800f01e203ac0058013001a0aec1328fa320720872006c001002606bc0c98007001e03ac07985fd0016073c00b800901a219849038bf308320034000843d02c200847b84013835e001c00780f101d617f400581cf04120d22007c0070bfa002422e84090002001c0048ec50bfa074c22f842b0016073c00b800f17e603140618139001b00341e4400f8002001c76285fd1f9a002c0e7800f04fa0b041ab8274801f000400b80f90676026a005c009000e17f4005840708b9002e005828f00020024003800b01e203ac2fe88691126003c1a480250002001c0df861f041203140ab87bd0469003e00080171126003c30f80090676104c20681a71812006a007c009000e17f4012400d83b21aea005c1c9000e17f4311800900320032004c0071d8a00040e381c90012001c2fe800b045a003c587921100fa44bc88d824f0692187c2ac87190c520bda007c00f000e17f41fa8330801f002c0e380070bfa074c007861f00260c642018fb8802700040e3800b001e)) (q (ReplayFast.packedGroup 4 0x1c14380210052007402382ed02dd001e004800500060a1c003800c801339ec0024003800200440028009000639ec0054003800a05140178003001200042f5800e801300140748145000a4834090872f00ca004c0b7833d004e0e140748009249606e2009c00100230764098400180220002005c49b000602d2000c0030032000400280e9000d0006002872f000200b4068800a8003001439780e9025e0eac89c920d004a00b400f8041002a006c00980230002327a009c0050e5e4834012802d075644e400f804101ce1ba47628012802b0014906800d0c16039c374801385aa004c179400d80620012004c2a705b21eba002c003000a0052001c0090006005a004c2a100120032005c3e5042100260438003a2e6000c0134007800e002c0044031800e01fa017c0a90011005600a800880030004048402d800245b2015c001137100a600091ea804f00040f640258002089a011c0071201008692b8008803f0004908401d80023caa00dc0070a9d006600389c280230a74004400d800e1a4a004c0010032005c01080070002074c00d8019002e225400480e9050e0e24035800d00fe215c78d8121024a0ccc1d2851f0ebe42bc04788988013000400d88950032005c00f8009002218dc2f581690045002600080070036211400c8017003e) (ReplayFast.packedGroup 1 0x198017000207640138007060500060028003050e001c00480010736068401580208013068400283ab22721cbc00080030736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26812 : (runProg 6 (evenMask 217) (s26812,get4 s26812 0) p26812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4596 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z5497 u62 62) u126 126),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u100 Z1846 100),Z6644,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2835 u127 127),(R Z7605 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4845,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5743,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z2133 u106 106),(R Z6868 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z360,(R Z5007 u76 76),Z360,Z360⟩,⟨Z1400,Z6094,Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z7262,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3635⟩,⟨⟨Z580,Z5210,Z580,Z580⟩,⟨(R u29 Z1506 29),Z6388,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4716 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5557 u62 62) u126 126),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z1894 u39 39),Z6720,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7712,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z276,(R Z4906 u76 76),Z276,Z276⟩,⟨Z1254,(R (R Z5858 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2215,(R (R Z6942 u16 16) u80 80),Z2215,Z2215⟩,Z3328⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,Z6190,Z1419,Z1419⟩,⟨(R u109 Z2409 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3710⟩,⟨⟨(R Z694 u16 16),Z5247,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z6428,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5623 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1970,(R (R Z6779 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R Z2996 u106 106) u124 124),Z7788,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z295,(R Z4952 u76 76),Z295,Z295⟩,⟨Z1333,(R Z6000 u104 104),Z1333,Z1333⟩,⟨Z2243,(R (R Z7071 u16 16) u80 80),Z2243,Z2243⟩,Z3437⟩,⟨⟨(R Z506 u76 76),(R (R Z5100 u62 62) u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7388,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3813⟩,⟨⟨(R Z772 u80 80),(R (R Z5305 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6524,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4804,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6810 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7834,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z334,(R (R (R Z4977 u62 62) u76 76) u126 126),Z334,Z334⟩,⟨Z1360,(R (R Z6042 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z7181,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3561⟩,⟨⟨Z555,(R Z5141 u106 106),Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3880⟩,⟨⟨Z927,(R Z5447 u106 106),Z927,Z927⟩,⟨Z1737,Z6580,Z1737,Z1737⟩,⟨(R Z2781 u126 126),Z7516,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4616 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5519 u62 62) u126 126),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u100 Z1853 100),Z6658,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u24 Z2844 24),Z7618,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1210 24),(R Z5798 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2156,(R (R Z6902 u16 16) u80 80),Z2156,Z2156⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z369 24),(R Z5023 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1406,Z6118,Z1406,Z1406⟩,⟨(R u45 Z2336 45),(R Z7270 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3645⟩,⟨⟨(R Z588 u16 16),Z5223,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1529 93),(R Z6400 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4737 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5577,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2921 113),Z7718,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R (R Z4914 u76 76) u106 106),Z283,Z283⟩,⟨(R u93 Z1286 93),Z5966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6948,Z2222,Z2222⟩,Z3351⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2421 109),Z7307,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3733⟩,⟨⟨(R Z718 u80 80),Z5259,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z6436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4770,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7803 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z299,(R Z4957 u76 76),Z299,Z299⟩,⟨Z1345,Z6008,Z1345,Z1345⟩,⟨Z2249,(R (R Z7077 u16 16) u80 80),Z2249,Z2249⟩,Z3456⟩,⟨⟨(R Z510 u106 106),(R (R Z5113 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z6312 u16 16) u80 80),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3821⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5422,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6538 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4811 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z5700 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2046,Z6815,Z2046,Z2046⟩,⟨(R u60 Z3060 60),(R Z7842 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4984 u76 76) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1382,Z6058,Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3578⟩,⟨⟨(R Z559 u76 76),(R Z5158 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3885⟩,⟨⟨(R Z933 u84 84),Z5455,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6606 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2785 u126 126),Z7533,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4686 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),Z5533,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1860 100),(R Z6672 u64 64),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2852,Z7694,Z2852,Z2852⟩⟩,⟨⟨Z261,Z4870,Z261,Z261⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R Z5812 u62 62) u126 126),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2197,(R (R Z6932 u16 16) u80 80),Z2197,Z2197⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5037 u76 76) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,Z6148,Z1410,Z1410⟩,⟨(R u109 Z2364 109),Z7284,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3668⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5229,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6412,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4742 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z5593,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z6763 u64 64),Z1937,Z1937⟩,⟨(R u113 Z2934 113),Z7723,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z287,(R (R (R Z4919 u62 62) u76 76) u126 126),Z287,Z287⟩,⟨(R u93 Z1299 93),Z5978,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,Z6987,Z2231,Z2231⟩,Z3375⟩,⟨⟨Z466,Z5067,Z466,Z466⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6270,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2457 u16 16),Z7330,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3758⟩,⟨⟨Z722,(R (R Z5266 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1593 93),Z6494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2626,(R (R Z7468 u16 16) u80 80),Z2626,Z2626⟩,(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R Z5648 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z3016 63),(R Z7808 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4962 u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1349,Z6020,Z1349,Z1349⟩,⟨(R u60 Z2258 60),Z7123,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3463⟩,⟨⟨Z518,Z5121,Z518,Z518⟩,⟨(R u29 Z1473 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5429 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,Z7490,Z2757,Z2757⟩,Z4326⟩⟩,⟨⟨⟨Z139,(R (R Z4824 u62 62) u126 126),Z139,Z139⟩,⟨(R Z1196 u88 88),Z5721,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6834,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4989 u62 62) u76 76) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,(R Z6070 u104 104),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3614⟩,⟨⟨(R Z563 u76 76),(R Z5173 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),Z6358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3990⟩,⟨⟨Z962,(R (R Z5462 u62 62) u126 126),Z962,Z962⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6620 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u63 Z2802 63),Z7546,(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4703 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5540 u62 62) u126 126),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6708 u64 64),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2867,Z7703,Z2867,Z2867⟩⟩,⟨⟨Z265,(R (R Z4892 u62 62) u126 126),Z265,Z265⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5843 u106 106),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2210,(R (R Z6937 u16 16) u80 80),Z2210,Z2210⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5043 u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1414,(R (R Z6174 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2386 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5238,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6420 u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2589 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R (R Z4114 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4749 u62 62) u76 76) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5602,Z1095,Z1095⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨(R u60 Z2962 60),(R Z7741 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z291,(R (R Z4930 u76 76) u106 106),Z291,Z291⟩,⟨Z1325,Z5990,Z1325,Z1325⟩,⟨Z2239,Z7017,Z2239,Z2239⟩,Z3422⟩,⟨⟨Z476,Z5091,Z476,Z476⟩,⟨(R u60 Z1432 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7351,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3763⟩,⟨⟨(R Z748 u16 16),(R Z5294 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,(R Z6504 u104 104),Z1645,Z1645⟩,⟨(R u100 Z2666 100),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),(R (R Z5661 u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6801,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7821,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4970 u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,(R Z6028 u64 64),Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z7164,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩,⟨⟨Z536,Z5127,Z536,Z536⟩,⟨(R u93 Z1485 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3864⟩,⟨⟨Z883,Z5437,Z883,Z883⟩,⟨(R Z1733 u36 36),Z6564,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2772,Z7498,Z2772,Z2772⟩,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4836 u62 62) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2107,(R Z6857 u104 104),Z2107,Z2107⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z354,(R (R (R Z5000 u62 62) u76 76) u126 126),Z354,Z354⟩,⟨Z1392,Z6080,Z1392,Z1392⟩,⟨(R u109 Z2325 109),Z7241,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3619⟩,⟨⟨Z573,(R (R Z5181 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1501 29),Z6378,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4034⟩,⟨⟨(R Z984 u84 84),(R (R Z5479 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6630,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u103 Z2819 103),Z7553,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4608,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z991 20),Z5499,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1847 100),Z6646,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2840,(R Z7607 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4847 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5745 u62 62) u126 126),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2150,(R Z6873 u64 64),Z2150,Z2150⟩,(R u63 Z3229 63)⟩,⟨⟨(R u24 Z363 24),(R Z5008 u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1401,Z6096,Z1401,Z1401⟩,⟨(R u45 Z2331 45),(R Z7265 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩,⟨⟨Z581,Z5211,Z581,Z581⟩,⟨(R u29 Z1508 29),Z6392,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4733 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5568 u106 106),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6724,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7715,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z277,(R Z4907 u76 76),Z277,Z277⟩,⟨(R u29 Z1255 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R (R Z6943 u16 16) u80 80),Z2217,Z2217⟩,Z3333⟩,⟨⟨(R u65 Z440 65),Z5058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),Z6210,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3715⟩,⟨⟨(R Z695 u16 16),Z5249,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6430,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2605 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4761 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5632 u106 106),Z1128,Z1128⟩,⟨(R Z1971 u104 104),(R (R Z6780 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7797 u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z296,(R Z4953 u76 76),Z296,Z296⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨(R u60 Z2245 60),(R (R Z7072 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3451⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5102,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6308 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7397 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3816⟩,⟨⟨(R Z773 u80 80),(R (R Z5308 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6530 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4806 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,Z5693,Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z6811,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3054 60),(R Z7836 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4979 u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨Z556,Z5142,Z556,Z556⟩,⟨(R u93 Z1490 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3881⟩,⟨⟨(R Z930 u84 84),Z5448,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1750 100),Z6584,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2782 u126 126),Z7517,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z5521,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u100 Z1854 100),Z6660,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2846,(R Z7622 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z244,Z4855,Z244,Z244⟩,⟨(R u24 Z1211 24),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2158,Z6910,Z2158,Z2158⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z372 24),(R Z5025 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1407,Z6120,Z1407,Z1407⟩,⟨(R u45 Z2338 45),Z7272,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3647⟩,⟨⟨(R Z590 u16 16),Z5224,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1531 93),Z6406,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4067 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4738 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6753,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2927 113),Z7720,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z284,(R Z4915 u76 76),Z284,Z284⟩,⟨(R u93 Z1287 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z6952,Z2223,Z2223⟩,Z3352⟩,⟨⟨Z455,Z5062,Z455,Z455⟩,⟨Z1425,Z6238,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7314,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3735⟩,⟨⟨(R Z719 u80 80),(R Z5261 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z6440,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5639,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R Z6786 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7804 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z300,(R (R Z4959 u76 76) u106 106),Z300,Z300⟩,⟨Z1346,Z6012,Z1346,Z1346⟩,⟨(R u60 Z2252 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3458⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5115,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1468 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6542,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R (R Z7484 u16 16) u80 80),Z2734,Z2734⟩,Z4321⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,(R (R Z5703 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2050,(R Z6817 u64 64),Z2050,Z2050⟩,⟨(R u60 Z3061 60),(R Z7852 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4985 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,Z6062,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨(R Z560 u76 76),Z5159,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R (R Z7419 u16 16) u80 80),Z2522,Z2522⟩,Z3886⟩,⟨⟨Z934,(R Z5457 u106 106),Z934,Z934⟩,⟨Z1765,(R Z6608 u104 104),Z1765,Z1765⟩,⟨(R Z2786 u126 126),Z7536,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4687 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),(R Z5535 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1864 100),Z6680,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u24 Z2853 24),Z7698,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z262,(R (R Z4874 u62 62) u126 126),Z262,Z262⟩,⟨(R u24 Z1215 24),(R Z5838 u106 106),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2198,(R (R Z6933 u16 16) u80 80),Z2198,Z2198⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5038 u76 76) u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1411,Z6154,Z1411,Z1411⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7291 u64 64),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3671⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5233 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4744 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R (R Z6764 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2939 113),Z7730,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z288,(R Z4923 u76 76),Z288,Z288⟩,⟨Z1304,Z5980,Z1304,Z1304⟩,⟨Z2236,Z6989,Z2236,Z2236⟩,Z3382⟩,⟨⟨Z471,Z5069,Z471,Z471⟩,⟨(R u60 Z1429 60),Z6276,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7344,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3759⟩,⟨⟨Z724,(R Z5278 u106 106),Z724,Z724⟩,⟨Z1606,Z6496,Z1606,Z1606⟩,⟨Z2628,(R (R Z7469 u16 16) u80 80),Z2628,Z2628⟩,(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4777 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5654,Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z3018 63),(R Z7809 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z325 u39 39),(R (R (R Z4964 u62 62) u76 76) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,Z6022,Z1353,Z1353⟩,⟨(R u60 Z2261 60),Z7125,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3465⟩,⟨⟨Z519,Z5122,Z519,Z519⟩,⟨(R u29 Z1475 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2509 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5432,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2763,Z7494,Z2763,Z2763⟩,Z4334⟩⟩,⟨⟨⟨Z141,Z4827,Z141,Z141⟩,⟨(R Z1197 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6837,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u103 Z346 103),(R Z4991 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1389,Z6074,Z1389,Z1389⟩,⟨(R u109 Z2322 109),Z7212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z567,(R Z5174 u106 106),Z567,Z567⟩,⟨(R u93 Z1498 93),Z6362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3994⟩,⟨⟨Z979,(R Z5474 u106 106),Z979,Z979⟩,⟨(R Z1789 u36 36),(R Z6622 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2810 u39 39),Z7547,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4704 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),(R Z5552 u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6714,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2868,(R Z7707 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z267,(R (R Z4896 u62 62) u126 126),Z267,Z267⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2211,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2211,Z2211⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z5045 u62 62) u76 76) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1416,Z6178,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7297 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3706⟩,⟨⟨Z671,(R Z5240 u106 106),Z671,Z671⟩,⟨(R u29 Z1564 29),Z6422,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R (R Z4115 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4751,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z5603,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1967,Z6776,Z1967,Z1967⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7749,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z292,(R Z4931 u76 76),Z292,Z292⟩,⟨Z1327,Z5992,Z1327,Z1327⟩,⟨Z2240,Z7028,Z2240,Z2240⟩,Z3427⟩,⟨⟨Z478,Z5093,Z478,Z478⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6296 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2467,(R Z7352 u64 64),Z2467,Z2467⟩,Z3764⟩,⟨⟨Z750,(R (R (R Z5296 u62 62) u106 106) u126 126),Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),Z6510,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7474 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),(R Z5673 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6803,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7830,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z331,(R (R Z4972 u76 76) u106 106),Z331,Z331⟩,⟨Z1357,Z6032,Z1357,Z1357⟩,⟨(R u45 Z2298 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩,⟨⟨Z550,Z5132,Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3866⟩,⟨⟨(R u20 Z894 20),Z5439,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1734 u36 36),(R Z6566 u64 64),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2773,Z7499,Z2773,Z2773⟩,Z4370⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4838,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1203 24),Z5738,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),(R Z6859 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u24 Z356 24),(R Z5003 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,Z6082,Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z7245,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨Z574,(R (R Z5185 u62 62) u126 126),Z574,Z574⟩,⟨(R u29 Z1502 29),Z6380,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4042 u62 62) u126 126)⟩,⟨⟨(R Z985 u84 84),(R Z5488 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1799 100),Z6632,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2820,(R Z7556 u64 64),Z2820,Z2820⟩,(R (R Z4546 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4614 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z992 20),(R (R Z5501 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1848 100),Z6648,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2841,(R (R Z7611 u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),Z4850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5748 u62 62) u126 126),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2151,(R (R Z6886 u16 16) u80 80),Z2151,Z2151⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z365 24),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1403,(R Z6098 u64 64),Z1403,Z1403⟩,⟨(R u45 Z2333 45),(R Z7266 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3642⟩,⟨⟨Z585,Z5213,Z585,Z585⟩,⟨(R u93 Z1527 93),Z6396,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4055 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4734 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u109 Z1905 109),(R (R Z6733 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7716,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z281,(R Z4908 u76 76),Z281,Z281⟩,⟨Z1278,Z5954,Z1278,Z1278⟩,⟨Z2219,(R (R Z6944 u16 16) u80 80),Z2219,Z2219⟩,Z3337⟩,⟨⟨(R u65 Z441 65),Z5059,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1421 20),Z6212,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2412 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3719⟩,⟨⟨Z696,Z5252,Z696,Z696⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6432,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2612 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4766 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z5633 u106 106),Z1138,Z1138⟩,⟨(R Z1972 u104 104),(R (R Z6782 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7798 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z297,(R Z4954 u76 76),Z297,Z297⟩,⟨Z1336,Z6004,Z1336,Z1336⟩,⟨Z2246,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2246,Z2246⟩,Z3452⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5108 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z6309 u16 16) u80 80),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7398 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3817⟩,⟨⟨(R Z774 u80 80),Z5419,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6534,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4807,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,Z5694,Z1190,Z1190⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,⟨(R u60 Z3055 60),Z7840,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4980 u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1380,Z6050,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z557,Z5144,Z557,Z557⟩,⟨(R u93 Z1491 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3882⟩,⟨⟨(R Z931 u84 84),Z5450,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1751 100),(R Z6600 u64 64),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2783,Z7519,Z2783,Z2783⟩,(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5526,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u100 Z1858 100),Z6664,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u24 Z2847 24),(R Z7689 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z247,(R (R Z4857 u62 62) u126 126),Z247,Z247⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5805 u62 62) u126 126),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2159,(R (R Z6917 u16 16) u80 80),Z2159,Z2159⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5027 u62 62) u76 76) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1408,Z6130,Z1408,Z1408⟩,⟨(R u109 Z2357 109),Z7275,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3651⟩,⟨⟨(R Z591 u16 16),Z5226,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1532 93),Z6408,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4073 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z6756 u104 104),Z1924,Z1924⟩,⟨(R u113 Z2928 113),Z7721,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z285,(R Z4916 u76 76),Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z6982,Z2224,Z2224⟩,Z3353⟩,⟨⟨Z459,Z5064,Z459,Z459⟩,⟨(R u60 Z1426 60),Z6242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z7317,Z2435,Z2435⟩,Z3737⟩,⟨⟨(R Z720 u80 80),Z5262,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z6444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4772,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z5641 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z6787 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7805 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z302,(R Z4960 u76 76),Z302,Z302⟩,⟨Z1347,Z6014,Z1347,Z1347⟩,⟨(R u60 Z2254 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3460⟩,⟨⟨Z512,Z5118,Z512,Z512⟩,⟨(R u29 Z1469 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R Z7486 u16 16) u80 80),Z2750,Z2750⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4815,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,(R Z5718 u106 106),Z1194,Z1194⟩,⟨(R (R Z2051 u36 36) u39 39),(R Z6831 u104 104),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,(R u60 Z3062 60)⟩,⟨⟨Z343,(R Z4986 u76 76),Z343,Z343⟩,⟨Z1384,Z6064,Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨(R Z561 u76 76),(R (R Z5163 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3976 u76 76)⟩,⟨⟨Z936,Z5458,Z936,Z936⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z6610 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2787,Z7537,Z2787,Z2787⟩,(R (R Z4463 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4688 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5536,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6694,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u24 Z2856 24),Z7700,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z263,(R (R (R Z4887 u62 62) u106 106) u126 126),Z263,Z263⟩,⟨(R u24 Z1216 24),(R Z5839 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,(R (R Z6935 u16 16) u80 80),Z2199,Z2199⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1412,Z6156,Z1412,Z1412⟩,⟨(R u45 Z2383 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3689⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5235,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6416,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4099 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4745 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z5599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6768,Z1943,Z1943⟩,⟨Z2942,(R Z7731 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z289,(R Z4924 u76 76),Z289,Z289⟩,⟨Z1307,Z5986,Z1307,Z1307⟩,⟨Z2237,Z6994,Z2237,Z2237⟩,Z3385⟩,⟨⟨Z472,(R (R Z5071 u62 62) u126 126),Z472,Z472⟩,⟨(R u20 Z1430 20),Z6286,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7346,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3760⟩,⟨⟨(R Z746 u16 16),(R (R Z5283 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6500,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7471 u16 16) u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4780,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z5657,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2022 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3041,(R (R Z7811 u64 64) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z328,(R Z4966 u76 76),Z328,Z328⟩,⟨Z1354,Z6024,Z1354,Z1354⟩,⟨(R u100 Z2273 100),(R (R Z7151 u64 64) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3467⟩,⟨⟨Z522,Z5123,Z522,Z522⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6322 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2510 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6560,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,Z7495,Z2764,Z2764⟩,Z4336⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4829,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1198 u88 88),(R Z5732 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2056 u36 36),(R Z6838 u64 64),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u60 Z3072 60)⟩,⟨⟨Z347,(R (R Z4995 u76 76) u106 106),Z347,Z347⟩,⟨Z1390,Z6076,Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R Z7219 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨Z568,(R (R (R Z5176 u62 62) u106 106) u126 126),Z568,Z568⟩,⟨(R u93 Z1499 93),Z6366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4016⟩,⟨⟨Z980,Z5475,Z980,Z980⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6624 u104 104),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u103 Z2816 103),Z7549,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4714 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1004 20),Z5553,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6715,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2871,(R Z7709 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z270,(R (R Z4899 u62 62) u126 126),Z270,Z270⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2212,(R (R Z6940 u16 16) u80 80),Z2212,Z2212⟩,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z5047 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z6182,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2395 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3707⟩,⟨⟨(R Z692 u16 16),Z5243,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z6424,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R (R Z4116 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z5606 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1968,Z6777,Z1968,Z1968⟩,⟨(R (R Z2994 u124 124) u126 126),Z7760,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z293,(R Z4933 u76 76),Z293,Z293⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨Z2241,(R (R Z7068 u16 16) u80 80),Z2241,Z2241⟩,Z3433⟩,⟨⟨Z491,Z5096,Z491,Z491⟩,⟨Z1440,(R (R Z6298 u16 16) u80 80),Z1440,Z1440⟩,⟨Z2473,(R Z7370 u104 104),Z2473,Z2473⟩,Z3810⟩,⟨⟨Z767,Z5299,Z767,Z767⟩,⟨(R Z1654 u88 88),Z6512,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2682 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4801,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z5674,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6805 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7831 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z332,(R Z4973 u76 76),Z332,Z332⟩,⟨Z1358,Z6034,Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z7177,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3506⟩,⟨⟨Z551,(R (R Z5136 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1487 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3868⟩,⟨⟨Z908,(R (R Z5441 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1735 u36 36),(R Z6572 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2776,(R Z7500 u64 64),Z2776,Z2776⟩,Z4374⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4840,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1204 24),Z5739,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z357,(R (R Z5005 u76 76) u106 106),Z357,Z357⟩,⟨Z1395,Z6086,Z1395,Z1395⟩,⟨(R u109 Z2328 109),(R Z7247 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3632⟩,⟨⟨Z575,(R (R Z5188 u62 62) u126 126),Z575,Z575⟩,⟨(R u29 Z1503 29),Z6382,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2550 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4043 u62 62) u126 126)⟩,⟨⟨(R Z986 u84 84),(R Z5490 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),Z6636,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2823 103),Z7582,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z4547 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4615 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z993 20),(R (R Z5504 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1852 100),Z6656,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2843,Z7612,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R Z4852 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1209 24),(R Z5796 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2152,Z6901,Z2152,Z2152⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z366,(R (R Z5022 u76 76) u106 106),Z366,Z366⟩,⟨Z1404,(R (R Z6110 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u45 Z2334 45),(R Z7269 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3644⟩,⟨⟨(R Z587 u16 16),(R (R Z5220 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6398 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4736 u76 76),Z35,Z35⟩,⟨(R u20 Z1009 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),Z6748,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7717 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z282,(R Z4909 u76 76),Z282,Z282⟩,⟨(R u93 Z1281 93),Z5962,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2220,Z2220⟩,Z3339⟩,⟨⟨(R u65 Z446 65),Z5060,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6226,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3722⟩,⟨⟨Z714,(R (R Z5256 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1580 93),Z6434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R Z5634 u106 106),Z1139,Z1139⟩,⟨(R Z1973 u104 104),(R (R Z6783 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2999,(R Z7800 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z298,(R Z4955 u76 76),Z298,Z298⟩,⟨Z1344,Z6006,Z1344,Z1344⟩,⟨(R u60 Z2248 60),(R (R Z7076 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3454⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5109,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z6310 u16 16) u80 80),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7400 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3818⟩,⟨⟨Z776,Z5420,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4809,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,(R (R Z5696 u62 62) u126 126),Z1191,Z1191⟩,⟨Z2045,Z6813,Z2045,Z2045⟩,⟨(R u60 Z3056 60),(R Z7841 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z340,(R Z4982 u76 76),Z340,Z340⟩,⟨Z1381,Z6052,Z1381,Z1381⟩,⟨(R u109 Z2316 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩,⟨⟨Z558,(R (R Z5146 u62 62) u126 126),Z558,Z558⟩,⟨(R u93 Z1492 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3883⟩,⟨⟨(R Z932 u84 84),(R (R Z5452 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1754 100),(R Z6604 u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2784 u126 126),Z7532,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R (R Z4415 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),(R (R Z5530 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1859 100),Z6668,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u24 Z2850 24),Z7692,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z255,(R Z4869 u106 106),Z255,Z255⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5809 u62 62) u126 126),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,Z3310⟩,⟨⟨Z380,(R (R Z5036 u76 76) u106 106),Z380,Z380⟩,⟨Z1409,Z6146,Z1409,Z1409⟩,⟨(R u109 Z2359 109),(R Z7277 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3666⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5228 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z6410,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,(R (R Z7449 u16 16) u80 80),Z2575,Z2575⟩,(R Z4075 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4740 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z6757,Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R Z7722 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z286,(R Z4917 u76 76),Z286,Z286⟩,⟨(R u93 Z1293 93),Z5974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,(R Z6984 u104 104),Z2225,Z2225⟩,Z3373⟩,⟨⟨Z465,(R Z5066 u106 106),Z465,Z465⟩,⟨(R u20 Z1427 20),Z6254,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2456 u64 64),Z7318,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3756⟩,⟨⟨(R Z721 u80 80),Z5264,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6448 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R (R Z5645 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3009 60),(R (R Z7807 u64 64) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z308,(R Z4961 u76 76),Z308,Z308⟩,⟨Z1348,Z6016,Z1348,Z1348⟩,⟨Z2255,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2255,Z2255⟩,Z3462⟩,⟨⟨Z513,(R Z5120 u106 106),Z513,Z513⟩,⟨(R u29 Z1471 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2507 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5427,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2755 u62 62),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z4325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4822,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5719,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6832,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u103 Z344 103),(R Z4987 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1385,Z6066,Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨(R Z562 u76 76),(R Z5172 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),Z6352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3984⟩,⟨⟨(R u20 Z941 20),Z5460,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6618 u104 104),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u63 Z2796 63),(R Z7538 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4464 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4702 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5538,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6704,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u24 Z2859 24),Z7702,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z264,Z4890,Z264,Z264⟩,⟨(R u24 Z1217 24),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2209,(R (R Z6936 u16 16) u80 80),Z2209,Z2209⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5042 u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z6168 u64 64),Z1413,Z1413⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7294 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3690⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5236,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z6418 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z5601 u106 106),Z1091,Z1091⟩,⟨Z1946,(R Z6771 u104 104),Z1946,Z1946⟩,⟨Z2946,(R Z7732 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z290,(R Z4925 u76 76),Z290,Z290⟩,⟨Z1316,Z5988,Z1316,Z1316⟩,⟨Z2238,(R Z7009 u104 104),Z2238,Z2238⟩,Z3399⟩,⟨⟨Z475,Z5090,Z475,Z475⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6288,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7350,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3762⟩,⟨⟨(R Z747 u16 16),(R Z5292 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z6502 u104 104),Z1639,Z1639⟩,⟨(R u100 Z2660 100),(R (R Z7472 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4782 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5659,Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z6799,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3045,Z7820,Z3045,Z3045⟩⟩,⟨⟨Z329,(R Z4968 u76 76),Z329,Z329⟩,⟨Z1355,(R Z6026 u64 64),Z1355,Z1355⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7158,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3489⟩,⟨⟨Z531,(R (R Z5125 u62 62) u126 126),Z531,Z531⟩,⟨(R u93 Z1484 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,⟨Z2770,Z7496,Z2770,Z2770⟩,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4831 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1199 u88 88),(R Z5734 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6856 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z353,(R Z4996 u76 76),Z353,Z353⟩,⟨Z1391,Z6078,Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z7224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3618⟩,⟨⟨Z569,Z5179,Z569,Z569⟩,⟨Z1500,Z6368,Z1500,Z1500⟩,⟨(R u49 Z2531 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4028⟩,⟨⟨(R Z983 u84 84),Z5477,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z6626 u64 64) u104 104),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2817,Z7552,Z2817,Z2817⟩,(R (R Z4507 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4715 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),Z5555,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1871,(R (R Z6716 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2877,(R (R Z7711 u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z275,(R Z4904 u76 76),Z275,Z275⟩,⟨(R u24 Z1221 24),(R (R Z5855 u62 62) u126 126),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2214,(R (R Z6941 u16 16) u80 80),Z2214,Z2214⟩,Z3323⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5049 u62 62) u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1418 20),Z6184,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3708⟩,⟨⟨(R Z693 u16 16),(R (R Z5245 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6426,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2603 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4755,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R Z5618 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1969,(R Z6778 u64 64),Z1969,Z1969⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7782,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z294,(R (R (R Z4935 u62 62) u76 76) u126 126),Z294,Z294⟩,⟨Z1331,(R Z5998 u104 104),Z1331,Z1331⟩,⟨Z2242,(R (R Z7069 u16 16) u80 80),Z2242,Z2242⟩,Z3434⟩,⟨⟨Z502,Z5098,Z502,Z502⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z6300 u16 16) u80 80),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2482 u104 104),(R Z7382 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3811⟩,⟨⟨(R Z771 u80 80),(R (R Z5301 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z6518,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2693 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4802,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5678 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),Z6808,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z3049 u124 124),Z7833,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4975 u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1359,Z6038,Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7180 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3559⟩,⟨⟨Z554,Z5139,Z554,Z554⟩,⟨(R u93 Z1488 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3875⟩,⟨⟨Z926,Z5443,Z926,Z926⟩,⟨(R Z1736 u36 36),Z6578,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2779,Z7513,Z2779,Z2779⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4842 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1205 24),(R (R Z5741 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2128 109),Z6863,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z359 24),(R Z5006 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1396,Z6092,Z1396,Z1396⟩,⟨Z2329,Z7254,Z2329,Z2329⟩,Z3633⟩,⟨⟨Z579,Z5209,Z579,Z579⟩,⟨(R u29 Z1505 29),Z6386,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4044 u62 62) u126 126)⟩,⟨⟨Z988,(R (R (R Z5492 u62 62) u106 106) u126 126),Z988,Z988⟩,⟨(R u103 Z1809 103),Z6640,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2832 103),Z7583,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4548 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26812 ok26812)
