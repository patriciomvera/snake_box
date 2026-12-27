import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 135253889826904) (lf 57349)) (node (lf 11068316684945203691532) (lf 136354475212896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082829) (lf 675614716802023432) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598572) (lf 11812388886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9150485876150976970798) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 91268860657676) (lf 48934106587207) (lf 48934106587207)) (node (lf 65427854778423) (lf 8707745998485074772004) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013723795) (lf 1135043458626453624) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 1062934733338279944) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 8707610878401625505806) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1107976775717814310) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 117659019165736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713432342661) (lf 91269867700262) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 747678907909849108) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 108857557303352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 95668450738192) (lf 15972810840) (lf 1204363)) (node (lf 8707709976289488486564) (lf 9150395800859894513704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 8707610875103090622472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 8707754997987748134934) (lf 7986913395) (lf 7986913395))) (node (node (lf 11342520453) (lf 900827139401121836) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574676) (lf 9298059832039456702516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951382) (lf 114358605250572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 127554355527716) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252030384766599174) (lf 810740295393411088) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 499757) (lf 10403020812) (lf 499757) (lf 499757)) (node (lf 193520556818520) (lf 114358739206158) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522833) (lf 130853695766584) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 13959651384) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1044916484390191124) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 1099005860212703288) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 11543085091) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 9298077839840896450600) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097864) (lf 936856483759947784) (lf 15034097864) (lf 15034097864)) (node (lf 66528305913909) (lf 127553416003606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5167521805) (lf 954870335466537012) (lf 5167521805) (lf 5167521805)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498056) (lf 666610816082149390) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712122612) (lf 114360349818918) (lf 16712122612) (lf 16712122612))) (node (node (lf 1269907) (lf 810743593928343568) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 738675560972320788) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 9076689875064563744782) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1098987172541661254) (lf 3178789) (lf 3178789))) (node (node (lf 57727112224777) (lf 105565330604086) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1044943975603830854) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 9932832788) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440993) (lf 13960249412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783081) (lf 7822284272944942678060) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762089264516544363790356) (lf 9127526408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 96768029556772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9961448974183116652550) (lf 1117002671837872200) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524816023593) (lf 8265096220299510841420) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 792723703900438542) (lf 1728667) (lf 1728667)) (node (lf 16510730462) (lf 891803991590617126) (lf 16510730462) (lf 16510730462))) (node (node (lf 1400995) (lf 1008916274136809488) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 10403102742) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 7305586274501646270484) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 1108013063494090856) (lf 3359023) (lf 3359023))) (node (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747592) (lf 1071986464089030764) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 1107999870830952518) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 1099005866386817128) (lf 548871)) (node (lf 11068532865973856010252) (lf 7527046293573482151976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510062301381) (lf 6125057697579801018376) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 82469278122006) (lf 1957999) (lf 1957999))) (node (node (lf 40133315338247) (lf 774711505823563816) (lf 40133315338247) (lf 40133315338247)) (node (lf 64325255864357) (lf 9298167915131978907694) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 114361021595660) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 8560181053094384680996) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3556941843) (lf 12080021520) (lf 3556941843) (lf 3556941843)) (node (lf 1466539) (lf 698139315498287116) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 96766553161742) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 9076843010646034153510) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 11141341222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 96766955814932) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 13288128568) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 109955995164688) (lf 9003074085033454960744) (lf 1597587)) (node (lf 8707709976289488437388) (lf 9150404808059149271080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449698319) (lf 891809492369981448) (lf 7449698319) (lf 7449698319)) (node (lf 16577896691) (lf 108861718052886) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 1008900885470511148) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 9150539922645040398388) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1062926485121859596) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393817) (lf 96768163774502) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429642899) (lf 1008898681950502928) (lf 14429642899) (lf 14429642899)) (node (lf 12953559213) (lf 96767426281486) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 9529917454) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293461) (lf 891820490170613828) (lf 3293461) (lf 3293461))) (node (node (lf 8486285992611741450374) (lf 116559910174766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 130852286480440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 936857584076898324) (lf 16577781959) (lf 16577781959)) (node (lf 3178841) (lf 15972810808) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 9298122875837170237480) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 9076680864566774104072) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582258228) (lf 135249997512726) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112711552835723) (lf 1135006073083625524) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161190) (lf 7527172407557188288576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 792716007318929422) (lf 1007709) (lf 1007709)) (node (lf 1007731) (lf 1071947978161717286) (lf 1007731) (lf 1007731))) (node (node (lf 156134677839884) (lf 954862082686615568) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 891797948303196180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1071971070053826574) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 127557308907624) (lf 3309861) (lf 3309861))) (node (node (lf 97318121824421) (lf 117659958689846) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 13288562758) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 134150351650836) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539297) (lf 13154058308) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 13691805772) (lf 2617434119) (lf 2617434119)) (node (lf 105564995961000) (lf 8265042159511796252716) (lf 105564995961000) (lf 105564995961000)) (node (lf 117112149942421) (lf 9003074032256896827400) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1044931881579905060) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11678113930) (lf 1008918479804039244) (lf 11678113930) (lf 11678113930)) (node (lf 11511308769138242388008) (lf 129752774959212) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510321749) (lf 936838891976294414) (lf 6510321749) (lf 6510321749)) (node (lf 135255903944894) (lf 9002902911963730853926) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 24741763391493) (lf 1135023662652096528) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663171) (lf 882795697320525860) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 82473304375316) (lf 7852564549) (lf 7852564549)) (node (lf 3211577) (lf 15973351534) (lf 3211577) (lf 3211577))) (node (node (lf 3154485291) (lf 116561923440716) (lf 3154485291) (lf 3154485291)) (node (lf 876619) (lf 16375832692) (lf 876619) (lf 876619)) (node (lf 8389500973) (lf 8781397859094644441110) (lf 8389500973) (lf 8389500973)) (node (lf 3506545) (lf 13288276038) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 16376266868) (lf 1138821)) (node (lf 97318390243469) (lf 7084333443002902364200) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 8560027915313891016712) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 7305793441184017317910) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205138888510980100) (lf 918841537642201128) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593337364) (lf 8264961099116549947444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 882782497342423052) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 13959987236) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645083369476) (lf 13690830864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 882790748511567884) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 96766553423886) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 109962706092076) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 13960085659) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 1044931880506163220) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 1703992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 123156241842192) (lf 134156257230956) (lf 1409359877)) (node (lf 61026049777679) (lf 7527172394363048755240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262753647902734) (lf 1062946278210371592) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577880243) (lf 1044917583902081046) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 1135001675037114412) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 7822284278442500816950) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882121) (lf 130851279847436) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440164409) (lf 96768164036646) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 118209782145171) (lf 864785690750451728) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 891790799799894030) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 8781532962685419290638) (lf 942183) (lf 942183)) (node (lf 3293463) (lf 1062957276011003972) (lf 3293463) (lf 3293463))) (node (node (lf 31338833174565) (lf 138550143057966) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 114362363895876) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 108861583835156) (lf 8121032807) (lf 8121032807)) (node (lf 3342681) (lf 891820484265033796) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 7084360466799689891884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 8560181037701221892104) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 7305658340891777351716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 918828891447050372) (lf 1008913531129298998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558581) (lf 7822338327135587500096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 936831195394785294) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 7305793449980110340134) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1279072875734794252) (lf 963870381587218448) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223028280) (lf 738675561106538518) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 9530179598) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 135253890302070) (lf 3260711) (lf 3260711))) (node (node (lf 128104984289447) (lf 109964048269376) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 1704091) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 7305649325995941199894) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342691) (lf 129755526299716) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (node (lf 3691405331) (lf 9150503889449974857772) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 135249057988616) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 882795691481956388) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 963886881576763476) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1007677) (lf 747682759421771784) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1062963872409681958) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 1062939682415673380) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 8560027921910960783380) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 891820483057057848) (lf 3506491) (lf 3506491))) (node (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 639585917635510280) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 891809493309505558) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277173) (lf 129755660517446) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 1335312) (lf 1099005860212703320) (lf 1138823)) (node (lf 130304007577741) (lf 7084360464600666636328) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 747672308692598792) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522370664) (lf 107762206408726) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9740205152083120300036) (lf 783720904101576748) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702859460757) (lf 7822284277342989189172) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068439) (lf 9395699724) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880279) (lf 11006574628) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408773) (lf 16643981328) (lf 14295408773) (lf 14295408773)) (node (lf 8389140541) (lf 1044920335097200652) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 1107982274886811662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 13960085560) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 123156845821996) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839052807) (lf 1441947) (lf 5839052807) (lf 5839052807)) (node (lf 6912794663) (lf 882786895388934164) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 135247849783352) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 138551552344080) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510351) (lf 7822338313941447966760) (lf 97318524510351) (lf 97318524510351)) (node (lf 123159329734856) (lf 1044909887320424456) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415253) (lf 10067050518) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 7896107283534492270646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 792714907807285262) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 1098975077242667046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659209) (lf 963864884028997648) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 1071941932995690510) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 891790797451083790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 108863463030854) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999399) (lf 117659824472116) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 1071964473856475204) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 1098992668220751892) (lf 7047028777) (lf 7047028777)) (node (lf 3539291) (lf 1044949475913433156) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 7896017206044386557996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1062963870396416008) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 8707610890496253411364) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 9150539929242110165056) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827027) (lf 8781325797102559870990) (lf 1827027) (lf 1827027)) (node (lf 139104060407996) (lf 8707745999584586399782) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 319523) (lf 918839882200645648) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 882790749182656534) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 130853695766616) (lf 3162411) (lf 3162411))) (node (node (lf 128104447385737) (lf 123158187999296) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747652) (lf 1269848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091)) (node (lf 3309929) (lf 114362497564742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 6715425586424339398702) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 82472767504396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 1098968476816965668) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1543675923) (lf 1135023665269669972) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 891797947497889800) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1024093) (lf 7305658328797149446158) (lf 1024093) (lf 1024093)) (node (lf 3318163) (lf 13960003622) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 105564391079976) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 91269867438118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 747678905762365460) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 1071964470836232248) (lf 3408193) (lf 3408193))) (node (node (lf 15771984011) (lf 138552693194836) (lf 15771984011) (lf 15771984011)) (node (lf 12249052438445024641036) (lf 8707529810309797806088) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 1062946279149895702) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277175) (lf 127557308317784) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 1704024) (lf 155653)) (node (lf 11068532865973856059428) (lf 138553498501216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871749) (lf 8559964864919107715080) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 882787994900561942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 8265060175009817395246) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 96766418944012) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798705064518622167094) (lf 107763145932836) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 14161207443) (lf 11274616848) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 1071941932593037320) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 8781397854696597929998) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 11140792358) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 1044926383417786406) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8560036929110215540756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 1044943972181000248) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 107214061027344) (lf 1108019656671527000) (lf 1335435)) (node (lf 8707655931444491223180) (lf 7379517376979811090472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 91268592222216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679251) (lf 8781541974282720559126) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490004101) (lf 918828892922937388) (lf 13490004101) (lf 13490004101)) (node (lf 1098977826827436180) (lf 7822338320538517733428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 1044949472155336716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 129753378816036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1252047976952643590) (lf 819747494782369808) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8389107757) (lf 698139315632504846) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802136) (lf 78071231610894) (lf 193520556802136) (lf 193520556802136)) (node (lf 3358995) (lf 134152230699064) (lf 3358995) (lf 3358995))) (node (node (lf 127005338427527) (lf 105564793733166) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 10402594872) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 9932570644) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 1108013059601662008) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 11544059948) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155279) (lf 7896161319033439420456) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159329734856) (lf 882780299661443080) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329169461) (lf 129752439291926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217707533) (lf 963877534721294388) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322663) (lf 8265096208204882935862) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987481672) (lf 8559955861018387841038) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712122600) (lf 91265371144230) (lf 16712122600) (lf 16712122600))) (node (node (lf 1269899) (lf 819750793317302288) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 747682760227078164) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1107994371796418630) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 109963377180726) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 1062958374113345606) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 8707908119275567382548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473761) (lf 1044942872669519940) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 8707908112678497615880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 891809494249029668) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95667109314694) (lf 1135017070347386952) (lf 95667109314694) (lf 95667109314694)) (node (lf 11511308769138242404404) (lf 9150539935839179931724) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1663131) (lf 738668407972724750) (lf 1663131) (lf 1663131)) (node (lf 16510730430) (lf 8560181054193896308774) (lf 16510730430) (lf 16510730430))) (node (node (lf 1466531) (lf 1117002666804314128) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 747687708499165220) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 936831195797438484) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 15570698344) (lf 3424565) (lf 3424565))) (node (node (lf 1044928033423917192) (lf 117661166649416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 1099008061853302892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501035) (lf 936839992024809494) (lf 8389501035) (lf 8389501035)) (node (lf 3408241) (lf 13960265798) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 15570960488) (lf 155659)) (node (lf 97318390292645) (lf 7822194198753371848744) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 792723703497785352) (lf 130306155323589) (lf 130306155323589)) (node (lf 909415) (lf 1044917583901818902) (lf 909415) (lf 909415))) (node (node (lf 40133315338245) (lf 783718705078321192) (lf 40133315338245) (lf 40133315338245)) (node (lf 64325255864341) (lf 7379517383576880857140) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 96766419206156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 9002902910864219226148) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5704425491) (lf 12214255632) (lf 5704425491) (lf 5704425491)) (node (lf 1466523) (lf 738675560435449868) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 882802293517877262) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 11812429880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 891809493175287828) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 13959364664) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 109964249595920) (lf 9076897090125446414440) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9297978760649094119464) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 114361021562888) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 114359276339222) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 1008913530458210348) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 9298113875234985246772) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 9395961868) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440393785) (lf 882802295128490022) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 1116985074618007568) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 85221681070094) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 7305793436785970806798) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 114362364067908) (lf 3162391) (lf 3162391))) (node (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 135250333057080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 891794095985967124) (lf 16577781927) (lf 16577781927)) (node (lf 3211609) (lf 1108019656671526968) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10000375941) (lf 11677491246) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 9150593959243499175976) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 107761266884616) (lf 16309199059) (lf 16309199059)) (node (lf 112434528969722038816768052) (lf 792724804888477732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112711552835717) (lf 954870335600754742) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 7822320312737077985344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778315) (lf 675618013189423118) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1098969576328593446) (lf 2072701) (lf 2072701))) (node (node (lf 156136825323532) (lf 1116991671687872528) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702584) (lf 1044920335634071572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 13959806990) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 129756332163180) (lf 3326245) (lf 3326245))) (node (node (lf 92919941079177) (lf 123157516910646) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 13959913560) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 6125057705276382412822) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162467) (lf 8707908145663846449220) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (node (lf 105564995944616) (lf 7822338316140471222316) (lf 105564995944616) (lf 105564995944616)) (node (lf 134704470319253) (lf 129751499767816) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 1062946280089419812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11678113926) (lf 1117004870861127756) (lf 11678113926) (lf 11678113926)) (node (lf 516157) (lf 698136016694919176) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 738668410120208398) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371))) (node (node (lf 29139809902597) (lf 1135024762163740688) (lf 29139809902597) (lf 29139809902597)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 6125057704176870785044) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 1108019660563857524) (lf 3277113) (lf 3277113))) (node (node (lf 7181033515) (lf 117661435084876) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 76974940848136) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 91269531746326) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 9003056051943247773766) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 16510484598) (lf 1204357)) (node (lf 130304007577765) (lf 7527055300772736909352) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8707601867903835865096) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 936856484699471894) (lf 16040911023) (lf 16040911023))) (node (node (lf 79791760605864921497911300) (lf 954870334661230632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 891789696731381772) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 1044925280483475492) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12147925139) (lf 14227767312) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 891797947766325260) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1044931880103510030) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 135251071254566) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 11812429912) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1071953478270435348) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 127550328864824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 123151745310736) (lf 135255768875116) (lf 2483101701)) (node (lf 11142328842320922066958) (lf 7822320299542938452008) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1504262754990112782) (lf 1098975075229401096) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1108019665060905138) (lf 1062931982679998486) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13624254603) (lf 954858784151683107) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 8265006136212335362102) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 134149814779916) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077785) (lf 1044931881714122790) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 118209782145159) (lf 900814488306286608) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 114359612325902) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9076680867865308987406) (lf 843843) (lf 843843)) (node (lf 3326231) (lf 1071964475265761348) (lf 3326231) (lf 3326231))) (node (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 107762542116932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 114359142121492) (lf 7047274537) (lf 7047274537)) (node (lf 3359067) (lf 8560181070686570725444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 7379508371979579588652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8929188018558074372242) (lf 108860778528776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 936839992964333604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112161729912970) (lf 900827140743299136) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339772813353) (lf 8265060184905422045248) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 675618015336906766) (lf 1810643) (lf 1810643)) (node (lf 139104597410012) (lf 936856485773213734) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1843393) (lf 1116992771199516688) (lf 1843393) (lf 1843393)) (node (lf 175926223011896) (lf 747682760361295894) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 127552879132686) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 1704112) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402121) (lf 112163071557696) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 127553751547992) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 738672808166719510) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178857) (lf 130855037943876) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (node (lf 7717937171) (lf 7896161321232462676012) (lf 7717937171) (lf 7717937171)) (node (lf 1098999269653364932) (lf 792711609138135052) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 891802890870915108) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 149534722342924) (lf 1008922877850550356) (lf 149534722342924) (lf 149534722342924)) (node (lf 516147) (lf 96767426232328) (lf 516147) (lf 516147)) (node (lf 761941) (lf 792724803412082702) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 1071971071664439334) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 95668786282536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 1071946881670430756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 8707601874500905631764) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 114362363183160) (lf 3522875) (lf 3522875))) (node (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 8559928836122088685576) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 114361021677590) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309941) (lf 130855172161606) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 548880) (lf 1108013059601662040) (lf 1204359)) (node (lf 130304812884133) (lf 7379508369780556333096) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 936839991085285384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 24696963180) (lf 936857584211116054) (lf 24696963180) (lf 24696963180))) (node (node (lf 11342520455) (lf 810742501865848876) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 8265006135112823734324) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 936856484028383244) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295670933) (lf 16912449552) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 1062934733606715404) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 11812323342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 11811881016) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 136350985551916) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912794631) (lf 107762541953080) (lf 6912794631) (lf 6912794631)) (node (lf 16040927463) (lf 891794094777892884) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 720952) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 11275624488) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221931) (lf 7896125290236420390952) (lf 131403519221931) (lf 131403519221931)) (node (lf 123159329734856) (lf 1062924286098341896) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415221) (lf 8707908120375079010326) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140957195) (lf 900818892459933748) (lf 1140957195) (lf 1140957195)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 7231790287708884205582) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13872496543862660726840) (lf 11812519974) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237129) (lf 1008900880973791248) (lf 1237129) (lf 1237129)) (node (lf 12953575607) (lf 1107970730014720014) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 8560181040999756775438) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1044943977013116998) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241161) (lf 123157382692916) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 13154607172) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 13959856148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 1062963874422947908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 8264952087519248678956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 13959757832) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 8781397866791225835556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973579) (lf 918844288233209928) (lf 1140973579) (lf 1140973579)) (node (lf 35737953542185) (lf 7822338331533634011208) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 9002686725987477143566) (lf 1827019) (lf 1827019)) (node (lf 1139544861982818492) (lf 8781532975879558823974) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 352291) (lf 954868679756480528) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 85222218203158) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 134149948997646) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 134152230699096) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289417) (lf 136352327729216) (lf 128104984289417) (lf 128104984289417)) (node (lf 936859236700815496) (lf 1007704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 792724803948953622) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 1044949476047650886) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 7527091332868290822190) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 738667308461096972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 11006312484) (lf 2023543) (lf 2023543))) (node (node (lf 10109185075051545919507) (lf 1135023667417153620) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1564861) (lf 114359612276744) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 936839991487938574) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1044926379995103270) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 109962437656616) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 882796796832153638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7231871355800711905300) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 1107993268392067128) (lf 3473729) (lf 3473729))) (node (node (lf 8633859947400709554314) (lf 123159664394326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 81372987424776) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307497500845) (lf 1071953478404653078) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309943) (lf 129756331606104) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 1062977069367787624) (lf 155655)) (node (lf 11068532857727317475340) (lf 138555109113976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 8707538817509052563464) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 891795194289520662) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 8265096203806836424750) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 882802293383659532) (lf 48934106488855) (lf 48934106488855)) (node (lf 113038991888536552793096246) (lf 936857585150640164) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 11543085072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 10402988040) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9076545759876487626766) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 8707908129171172032550) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 136350717116456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 1062940781927301158) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8781397857995132813332) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1098987168514752568) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 109955994902544) (lf 16375513176) (lf 1597579)) (node (lf 8707709976289488486540) (lf 7527091329569755938856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 96766150508552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 9002902903167637831702) (lf 7852679219) (lf 7852679219))) (node (node (lf 13490266249) (lf 918841537910636588) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 8265060178308352278580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1062963870664851468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 130852890460196) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 900812289282998288) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1024061) (lf 738675560569667598) (lf 1024061) (lf 1024061)) (node (lf 15101321425) (lf 1044913185855307790) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 135251742343224) (lf 3195157) (lf 3195157))) (node (node (lf 6715398561535624495238) (lf 109962840309806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 127553751547960) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 936856484565254164) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 15570108472) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 131404458762415) (lf 9150539916047970631720) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 8560172030501967134728) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 130851950936086) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5167751181) (lf 1008913530995081268) (lf 5167751181) (lf 5167751181)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 6051207674188580175886) (lf 778333) (lf 778333)) (node (lf 16712106216) (lf 1044926379994841126) (lf 16712106216) (lf 16712106216))) (node (node (lf 4093812749) (lf 819754091852234768) (lf 4093812749) (lf 4093812749)) (node (lf 1564847) (lf 96767426330644) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 114358739468302) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 13288996934) (lf 3227941) (lf 3227941))) (node (node (lf 10920940896786378440712) (lf 112162400469046) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455614661) (lf 1071965573368102982) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 9003056024455457079316) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490145) (lf 1062957271447437380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 13691543628) (lf 2617368583) (lf 2617368583)) (node (lf 97318457409704) (lf 7822320301741961707564) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974726246480931749908) (lf 9076842994153359736840) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641074869) (lf 114361021792292) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9597698182) (lf 954875284275494988) (lf 9597698182) (lf 9597698182)) (node (lf 11511308765289750364200) (lf 9150593979034708475980) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 999920077649821850) (lf 7231862345302922264590) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 16510599358) (lf 8707755006783841157158) (lf 16510599358) (lf 16510599358))) (node (node (lf 1351717) (lf 1117004865827602448) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 96768030367780) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 675621313871790100) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 15839133804) (lf 3359031) (lf 3359031))) (node (node (lf 1044931881915957384) (lf 136352864600136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663051) (lf 1108015261108060268) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 8560036930209727168534) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 1044943972181147718) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 15839395948) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 9150359772062875484200) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 738665109437841416) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 1107967979624529942) (lf 7449927727) (lf 7449927727))) (node (node (lf 40134926016521) (lf 810740302842593320) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 7527091336166825705524) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1098975075497836556) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130791) (lf 9076689887159191650340) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556941829) (lf 12885426192) (lf 3556941829) (lf 3556941829)) (node (lf 1400987) (lf 96767426265100) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 891809492772634638) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 129753513033766) (lf 3260681) (lf 3260681))) (node (node (lf 56628540153895) (lf 100067101294636) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 107763951951940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 114361021661204) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 127557308317752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 112163272884240) (lf 134155988795496) (lf 1089541)) (node (lf 25841409253391) (lf 7379562412976084877352) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262754990112838) (lf 96766150770696) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16443662515) (lf 1107999867609726998) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 1116987276527599660) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930791) (lf 9298122882434240004148) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 127552744914956) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 891809494383247398) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642887) (lf 1134999473395925008) (lf 14429642887) (lf 14429642887)) (node (lf 12685058221) (lf 882790748645785614) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 882783598196326414) (lf 942181) (lf 942181)) (node (lf 3211543) (lf 107763951403076) (lf 3211543) (lf 3211543))) (node (node (lf 8486322024707295297670) (lf 123156980039726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1269816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 16375513144) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 105015105872015) (lf 9298167911833444024360) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 936857583271591944) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187076642734132) (lf 747687701855387684) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94567463469188) (lf 963870386754863158) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107986125593821334) (lf 7896107289032050409536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 7231799294908138962958) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 1107976775717552166) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 156136825651220) (lf 1135006070465789968) (lf 156136825651220) (lf 156136825651220)) (node (lf 1441187619047702584) (lf 1062934734143586324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1044913185855569934) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 130855843790958) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402149) (lf 136351656640566) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 127557308735592) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 792723704437309462) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195235) (lf 127556503011396) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 130851011411976) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1098975077108449316) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95667109314694) (lf 1135019269370642508) (lf 95667109314694) (lf 95667109314694)) (node (lf 499763) (lf 698139315229851656) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 8560027918612425900046) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 114360350081062) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044227608610) (lf 1135030259721961488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 90170356072484) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 738671706507608084) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 16376004724) (lf 3359035) (lf 3359035))) (node (node (lf 90068884478223274941366282) (lf 123158993305676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 6051171642093026263048) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 96767090032662) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506547) (lf 9076843028238220197958) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1062977062656868440) (lf 1335429)) (node (lf 103915728511117) (lf 7822203205952626606120) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 90169080578056) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 8707745990788493377558) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9740205152082650513412) (lf 1008898686447255592) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322573477) (lf 7379562419573154644020) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 114358604988428) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 1062939679261392932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295408787) (lf 14362001424) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 114359612309516) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1062946278613024782) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 107763951239224) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839069255) (lf 127555161251944) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 1107982275289464852) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 129749620555832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 123158389325840) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 7896107275837910876200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1504262754990080014) (lf 1107982274484158472) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 2007157) (lf 1098960780235833366) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 954870335063883822) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 9298023804341949300790) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 5534689832924518449166) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 1062946280223637542) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 918828887084204048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 85221681332238) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 107761669537806) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 13154779204) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 112162266251316) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1044942876092203076) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 1044949472692207636) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 108864805060676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 7527082324569524437036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 114358336815112) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 747687704002871332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828891447050372) (lf 954870336271843392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558569) (lf 9150503900445091135552) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 8559964868217642598414) (lf 1810635) (lf 1810635)) (node (lf 139104597409980) (lf 882796792335859750) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1835200) (lf 1135007169977434128) (lf 1835200) (lf 1835200)) (node (lf 12953575601) (lf 96767426347030) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 129751902421006) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 127555160834136) (lf 3326247) (lf 3326247))) (node (node (lf 97318121808009) (lf 116561118134336) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 129752774836312) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 8560027923010472411158) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 134153572876356) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 666609714423037964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 90165859516452) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 149534722342920) (lf 1117009266760155220) (lf 149534722342920) (lf 149534722342920)) (node (lf 516139) (lf 85221278416904) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 747675607227482126) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 1098992669428711462) (lf 3285391) (lf 3285391))) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 11007123492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 107758045659192) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 123159530176596) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 78074452492296) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 96767090294806) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342709) (lf 134153707094086) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 1597456) (lf 15570108504) (lf 1335431)) (node (lf 130303739076749) (lf 7527082322370501181480) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 747672310840082440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696963176) (lf 891795195497594902) (lf 24696963176) (lf 24696963176))) (node (node (lf 13490004103) (lf 819749701120606252) (lf 13490004103) (lf 13490004103)) (node (lf 846776247694688404) (lf 7527172400960118521908) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951430) (lf 107761535320076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 9003056033251550101540) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 774711497837576208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499765) (lf 1071941932861472780) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 882783596854050830) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 127555160834104) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 108862053597240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 114359141859348) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 1062977062656868408) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155303) (lf 8265060171711282511912) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027423944) (lf 9127264264) (lf 14027423944) (lf 14027423944)) (node (lf 68727597867093) (lf 9003056025554968707094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957189) (lf 900827139937992756) (lf 1140957189) (lf 1140957189)) (node (lf 135801968418983) (lf 9298059833138968330294) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 7305577264003856629774) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554793) (lf 882796790993584166) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220745) (lf 1116987273641295888) (lf 1220745) (lf 1220745)) (node (lf 12953575599) (lf 10403037198) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 8707754993589701623822) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1062958375522631750) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 136351522422836) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 13154345028) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 1044916484390453268) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 1071971073677705284) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 12885450816) (lf 1543577607) (lf 1543577607)) (node (lf 97318524526761) (lf 7379562415175108132908) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 1044909887320686600) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 9002758795676143108132) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1140973575) (lf 954873085252239432) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023605) (lf 7896161336625625464904) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 9076473702282449567758) (lf 1826971) (lf 1826971)) (node (lf 16577847519) (lf 107763280150566) (lf 16577847519) (lf 16577847519))) (node (node (lf 1351843) (lf 918844280247222288) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1044920335768289302) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 6124994653782087483412) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 135251742343256) (lf 3457325) (lf 3457325))) (node (node (lf 792726454291169416) (lf 138551351017536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560226109437932765320) (lf 1062977065811017832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 747680005273993238) (lf 16040943787) (lf 16040943787)) (node (lf 3195245) (lf 1062963874557165638) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7896026214343152943150) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 8707601870102859120652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440377431) (lf 882795692824231972) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12013707411) (lf 1117015865977405536) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 85221278679048) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 747675609374965774) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1062940778773020710) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 112161460944936) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 891803996086911014) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 7305658332095684329492) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 13153894456) (lf 3506497) (lf 3506497))) (node (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 792716006916276232) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1098975076168925206) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342711) (lf 130855843250264) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 1071984268622545000) (lf 286727)) (node (lf 11068532865973856059404) (lf 7379472340983537303592) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 114359276077078) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 22541129293831) (lf 16913031292) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339638464533) (lf 9150593962542034059310) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 891809492638416908) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130803) (lf 891802892078989348) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 11677319184) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 9127813128) (lf 1564827) (lf 1564827)) (node (lf 1135030266232471756) (lf 91268994875406) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3547567) (lf 9003056034351061729318) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1071947981182058534) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 91269397528596) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 1107994367903711288) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 109962102112272) (lf 16509747288) (lf 1335443)) (node (lf 8707709974640019669132) (lf 7822239234749645635624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5033746447) (lf 882802293115224072) (lf 5033746447) (lf 5033746447)) (node (lf 111830139851395719213236274) (lf 9076689879462610255894) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 900812293645844612) (lf 954870334929666092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319459988) (lf 9150503893848021368884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 13959790604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 134151425392676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 918826688060915728) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 747682759824424974) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 1107963581578018830) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 1441848) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707362447522) (lf 112161863598126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 129752774836280) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 15838576696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 11677319203) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 9298113868637915480104) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 8707745983091911983112) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582389300) (lf 134150485868566) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000834017446539126980612) (lf 1116991674574110772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855784546461073558) (lf 9298122883533751631926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 6124994650483552600078) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1062940778772758566) (lf 1024123) (lf 1024123))) (node (node (lf 6241296397) (lf 900818886352863248) (lf 6241296397) (lf 6241296397)) (node (lf 1581121) (lf 85222083723284) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1044949472289554446) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 13960085592) (lf 3260709) (lf 3260709))) (node (node (lf 10920940896786378424328) (lf 116560447045686) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147973) (lf 13288824902) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 127553281785876) (lf 128108474212521) (lf 128108474212521)) (node (lf 3514795) (lf 1098986069003272260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 13690830915) (lf 4764852231) (lf 4764852231)) (node (lf 105564995961004) (lf 7896107278036934131756) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470319301) (lf 127552476479496) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 96768029818916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95667109314694) (lf 1008918477656555596) (lf 95667109314694) (lf 95667109314694)) (node (lf 11511308769138242404392) (lf 9298122900026426048596) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810525) (lf 7305649321597894688782) (lf 1810525) (lf 1810525)) (node (lf 15973728446) (lf 8781541983078813581350) (lf 15973728446) (lf 15973728446))) (node (node (lf 29140078370853) (lf 1117009263874179088) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 90170355810340) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8559964871516177481748) (lf 7315693605) (lf 7315693605)) (node (lf 3178809) (lf 1108016362028974190) (lf 3178809) (lf 3178809))) (node (node (lf 1044931881915941000) (lf 138551887888456) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 630859) (lf 1108016360619688046) (lf 630859) (lf 630859)) (node (lf 8389501005) (lf 8707610882799672016918) (lf 8389501005) (lf 8389501005)) (node (lf 3482023) (lf 1098987168514900038) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 15973613678) (lf 1106053)) (node (lf 103915728511141) (lf 9297933724652820332584) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 738665111585325064) (lf 130306960662733) (lf 130306960662733)) (node (lf 909359) (lf 10066788374) (lf 909359) (lf 909359))) (node (node (lf 9740061023700435124228) (lf 918826693899681832) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93089501971846011145191444) (lf 7822239241346715402292) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 11812306956) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 108862657576996) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704687637) (lf 13422362640) (lf 5704687637) (lf 5704687637)) (node (lf 855787295240175770) (lf 85221546852364) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778327) (lf 114361021612046) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 130853024677926) (lf 3293449) (lf 3293449))) (node (node (lf 30239724199943) (lf 105564659515436) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 108863463579718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 96766956077076) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 134154378182712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 116561319460880) (lf 135255500439656) (lf 872488965)) (node (lf 34637770711055) (lf 7822284270745919422504) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504253957554880526) (lf 1044931879700856840) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16577880275) (lf 13959872534) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1116999921515298860) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 7527136373262611120182) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 129751768203276) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 114361021808678) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 810742494416699408) (lf 14429905047) (lf 14429905047)) (node (lf 16980091061) (lf 891797947900542990) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 8560172033800502018062) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 1044942877501489220) (lf 3277079) (lf 3277079))) (node (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 891820488761327684) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9002902902068126203924) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 936857587298123844) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 8264925065921484406828) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 891787498916200456) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 7231871364596804927524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112159649513604) (lf 963877534855512118) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220062870) (lf 9298059838636526469184) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844770111562) (lf 7305586271203111387150) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14020088513050138345532) (lf 11140530214) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 156136825651212) (lf 954863182198259728) (lf 156136825651212) (lf 156136825651212)) (node (lf 175926223028284) (lf 1071941933398343700) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 1062927584633487374) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 134154378674292) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824393) (lf 138550679928886) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 129756331991148) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 738672806019235862) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309923) (lf 9003074065242245660740) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 134149546344456) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 11812503588) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9346855575561) (lf 963886879429279828) (lf 9346855575561) (lf 9346855575561)) (node (lf 499755) (lf 738675560167014408) (lf 499755) (lf 499755)) (node (lf 794717) (lf 9076536752677232869390) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 1044949473900167206) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 1135043453861691408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 1044925283906158628) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7305649324896429572116) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 16510222454) (lf 3391803) (lf 3391803))) (node (node (lf 11745468587) (lf 136353133035596) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 792711608869699592) (lf 15772246155) (lf 15772246155)) (node (lf 110016824868412175078228012) (lf 882802294054748182) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3195253) (lf 127556637229126) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597573) (lf 116561319460899) (lf 1071984262045827160) (lf 1597573)) (node (lf 130304812916909) (lf 6715425583125804515368) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 792724803009429512) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976937) (lf 8781532967083465801750) (lf 7449976937) (lf 7449976937))) (node (node (lf 9740205152083120300038) (lf 1008913530189774888) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 134702322573461) (lf 7527136372163099492404) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609976533143) (lf 1044912086343680012) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775308983) (lf 1107975676206186532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147925125) (lf 15033171984) (lf 12147925125) (lf 12147925125)) (node (lf 532541) (lf 85221547114508) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1071953477867782158) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 108863462883384) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 117659287601196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 129754184507500) (lf 6912925767) (lf 6912925767)) (node (lf 7986798631) (lf 11812372500) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 134148203937848) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 136352529055760) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 9298059825442386935848) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 11812274184) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867123) (lf 1107967979624792086) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 1008913530592428078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7822320307239519846454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 6124985643284297842702) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305946681) (lf 1071953479478394918) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237141) (lf 954857684640038928) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 1062934733740933134) (lf 4362592303) (lf 4362592303)) (node (lf 942147) (lf 936857583674245134) (lf 942147) (lf 942147)) (node (lf 3391773) (lf 114362498285638) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 116560312827956) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 1062957274601717828) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032745) (lf 1062963871201722388) (lf 8121032745) (lf 8121032745)) (node (lf 3490139) (lf 114362363347012) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651726) (lf 7822230229749414133804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 1044949471886901256) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 8560036937906308562980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112161729912964) (lf 963877535526600768) (lf 112161729912964) (lf 112161729912964)) (node (lf 66524816023607) (lf 7896161332227578953792) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 8707538820807587446798) (lf 1810587) (lf 1810587)) (node (lf 139104597278908) (lf 8560172046994641551398) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 303139) (lf 900825483422728208) (lf 303139) (lf 303139)) (node (lf 12953559217) (lf 85222217941014) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 9076870019049658892302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 129754184122456) (lf 3457321) (lf 3457321))) (node (node (lf 128104984289445) (lf 117660629778496) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 130852286480472) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 9076536757075279380502) (lf 16040960235) (lf 16040960235)) (node (lf 3260777) (lf 135253084520516) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 9150593961442522431532) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 936830095748923404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 1044925280483213348) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 149534722326536) (lf 1117009268907638868) (lf 149534722326536) (lf 149534722326536)) (node (lf 1007679) (lf 882790748243132424) (lf 1007679) (lf 1007679)) (node (lf 761933) (lf 7231871352502177021966) (lf 761933) (lf 761933)) (node (lf 3293443) (lf 1107999868683468838) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 96768164585510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 792724803814735892) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 1044942872669356088) (lf 3375425) (lf 3375425))) (node (node (lf 15772016811) (lf 136353669906516) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153092) (lf 792714907404632072) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 1044931880640380950) (lf 139104127590605) (lf 139104127590605)) (node (lf 3252619) (lf 135253218738246) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 107213658325008) (lf 15838576728) (lf 1597575)) (node (lf 6936768500368374268044) (lf 7822230227550390878248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 8560036922513145774088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 24696946792) (lf 8560181045397803286550) (lf 24696946792) (lf 24696946792))) (node (node (lf 110512261111943) (lf 900814494413422636) (lf 110512261111943) (lf 110512261111943)) (node (lf 1098981675319574692) (lf 7822320306140008218676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 999917328870719638) (lf 108861046964236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 9076843009546522525732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 783718697226534928) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1107970729880502284) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818524) (lf 891790796243009550) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490065) (lf 129754184122424) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 13959913528) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 81369766494228) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 1071984262045827128) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 9150503887250951602216) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097868) (lf 7305793433487435923464) (lf 15034097868) (lf 15034097868)) (node (lf 68727597867061) (lf 9076843001849941131286) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020038157) (lf 954862087988478004) (lf 3020038157) (lf 3020038157)) (node (lf 135801968418967) (lf 7822338321638029361206) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900403601495457864) (lf 936830095883141134) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905708437736) (lf 891803990382542886) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10067542152) (lf 1135001672419213328) (lf 10067542152) (lf 10067542152)) (node (lf 1581247) (lf 698140415546802196) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 8781541969884674048014) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1071965574777389126) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999397) (lf 138550545711156) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 108862053744710) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915945) (lf 1062930883168370708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408225) (lf 1098992671441977412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783085) (lf 7527136367765052981292) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 1062924286098604040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028021) (lf 91270471270436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 963880284506996808) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 8265096218100487585864) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728715) (lf 82472901722126) (lf 1728715) (lf 1728715)) (node (lf 16577847487) (lf 936857585284857894) (lf 16577847487) (lf 16577847487))) (node (node (lf 1368227) (lf 954873077803057168) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1062934734277804054) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 792716007721582612) (lf 7047258181) (lf 7047258181)) (node (lf 3506477) (lf 1441880) (lf 3506477) (lf 3506477))) (node (node (lf 1044931881915957412) (lf 112163608428616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044945627757707400) (lf 15570526312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071986469458493610) (lf 7231871356900223533078) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3244397) (lf 1071971073811923014) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 9297978763947629002798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 8560172045895129923620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161191059) (lf 1135043456478969976) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 1044920334828765192) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 8560036925811680657422) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 1071947978161979430) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 116559507521576) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 114360350629926) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 936839991890591764) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 114362497417272) (lf 3522881) (lf 3522881))) (node (node (lf 59926403915789) (lf 138552827412566) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 7231799291609604079624) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 1107982275423682582) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424633) (lf 134154378182744) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p28170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c22c8d6ea1e7021c044805f00c2016c02c8cf91a7232f468f815f035a11642d385a11a7e330c69d50dd80b242d41b380870112017c02d80590012000486980e919fa32dc67a8cff08b2157c35c8cc306f2340c3c285a50de20eb43d5847f097d434e1e590c38b3e437a85cc459198637b2850c6b919a51d2e2c3855f000e000485085bb01861f6c0b786fd8dfa1d2a856c0870112018402d805902be090411f8d3f197a347c69c8459198634ec2d081d1035502de0a180b6a133340c849c4591985355e11e8237061d349e2b68287215a0de2661c0090002157c2c386b91aad0ffe15483ff010e022402e805f00c2016c66190e5026e349c8498d37047e3b7a849c059001200041b383a721be126c2c285ad0b3e35fc77b8eed1dde11643568e658abe355e2dd908506f1349e1b6808900be021402c83e307b6167c1b383ad08fe126c8618d7f1d823bdc7768ced88b21ac4675c0c12125330e1b6805d00be018404280590012000479b8df31d5e0d9c09b815f0b5a363478c8f4721be0eb40d5845907c611fc24d81cd1ea23994358856d097e423c1bc43ffa1720ffc02d805d19be017402f823f1bd50ffe85c83ff026e10fc2938525087a0db4154805f00c2016c042805919860f7c67590c319f133ae02f8061047e3baa661c2a900b20d9c1e58cc3026a0eb40108141020615141f884e49987016402f82a921e6021c044805b0936330c67e8cff1a0a03048674cc386da0aa4043808900b6021402c90dd198303040e482411986349c6918cc1213233aa661cced1a4a42646614d27a19e355c8698d26a1e7420c07290ed0042438409a50b987fe021c044805d00be018402d8059217210ec6ed85270a4a04dc7a2805906ce0e9c86f859f21a942e602e90b91c0143c63eb90ef8fc21eb2874c62d04fd42e61548061026e42e429385251e8a021c044805f00b601641b383cb21aa04d41d680210b5a039467950d588fe126c24880c100b2434487484e521aa43b605a80e4a1d70a2c55450d5a1aa3442874cd911e3a3d547b084590d62424a873c367074d4396668823f1bc5438e35c8dec87ff02fc1ff50df86ce0ea21ffc2a901720ffc85c50c383a243721ffc4fd06da021c044805f00c2016c042805907fe430c20e836907da039469b8cfb02be16b40d583a903a20f8a861c437132209744bd43ff86da017c030805b00b2430c1ff8f3721963aba1ffc05900c2017c02e805b06da430c6ed90d109fa14944c890e303de0ffc86f906e9bb737c41b38ddaa1c7018402c8f4506ce0e9c870c49109c9437e030805905f641847a283a90b4a16b412950b9a172055286ec15f21b9432e1b390ca99db08fc0e481d119d942e604380bf217142661439098a1a3420c59450b9a1720cf484a90d0a1bb06ac2d085ad07bd434602d806100ba42e419e805f00b243446878f371be63abc12783670b5a436e1d6849709361ba2868c05d217238040a990d1088143660108134a1a30aa402f806100b243444448ebb21463d12868c33d00be0184042805921a206747a28367075a125c24d86e4a1af0cf41ac50c3a16210dc86150d5a19e3462869c6b9214143460f283cb1d59433e3568589210d433611f8ccc9bb737c46ed90cb8b5a0ea2864c5ab0355431e0af81aca18b0ca41318358a187343c1f680e48f3f1e7c40a87bc822b045408c802aa183140423a50bf8b5242f61b383aca177427428f50b984be09844b850b786ce16b41d650b582be16b40d650b38f0a201c3b450b189fa10dc20e509586520d623fbc5fd21291c563fb8714a15f20543cf50ad82221e24393c7e10e4d1f7e3fb87dea15718a433750a989fa1072853d08f097542368468724a14b201c3c250a38b5a06aa850c60b210d1e9e40a87a6a13f1c7c3df475b90161d6a84ed0470f7d426e1308358a133002400380010ada0ddc0b890978f161eec3a450958a0a108a849c00900020dd4848c4bf211f1e14846c8070f55422e3b188010e711cde37f8737029942262e486c2a10f0024000855f06ee16ec842c785100e1f52841c14301c9420631f831f0d9941fe2eb8600a0fb1d8c400880ca0f707bc12950798b3a172a2e9c1ef0bf605dc11045d18ba214ec2e950778e7a204283ac0b90bc241ba3f2c61b0e071c0c3f2505986424162832c31d20c941ce184825aa0e305840b1830ea0df07bc112506d8e9a20143c1506b87da1392834c5b70c3941463639050a0cf01bc053801101c9419636384f90c7e1b323acc7790e3f202c39b4705898e0d2a376c7050e3d07b6376875903d9418e0ba832d043d41861b4836b09c9209e41588270055417e065817b044d1f8e3f1861ea0bb041c31a8476a0b717a4103505989f217a4367505784ea41560f7832d061d414e27c814c898f411c3bc44c5898a131a828c4f90d99413e2be838ea09b1d043bfc8050e9903a6074801901d51c1e383877e8f971bb43e585388ec320543b0504b889211da824c61b0d9e1f8e3f1904790162022822c06f01c9131e2638432a0870cb41105041866e40fe18b834f017e1df40a7873d8e0a1cf281ec0bf029e40ee07990398e6e202c38d4a718a9e153429e846708a6004c1c8496592ca29c4060893c92cb02fc062896486a7143428f435186a60bac1a8503789de0c5c0a650358c1e1872291c3eb0835148629184c50a41) (ReplayFast.packedGroup 6 0x16b4594840f00b6343c2d68059216a093c126836721b51eb637a87ad097d103e2078cb8997707f41334cb98b5a016485a8b2986ce0164594440f80b2103c2d68367165304bc1d6440f881e16b402c815f035607240e8824119722ca4043808900b604dc02c90df197634b265cc5ad06ce016465c83ac998315b4004800108b20a1c1bc90b305c932e624d840f165216b402c90d3197204bc85a4cb9810e022402d812f02be01640d5813719812ca611f80e8881f016c02c840f165232e46728d0a9973016c20785ad01120d9c02c90d3075a344c688847f09363464356813719d632e2207c5ad06ce016c02c80e921da434486f83ad049e0f1424b8491081e3ccc272852721a643cc7974ccf868e05522c2c7e10ed5103e02c85ad06ce0eb4074824f0936125c23f805921a6021c044805b026e43542938585081e3c847ac8d931ece1abc67545859b223c747aa8ced1ec1103e2c3840f1e363d743578585210d103e20790cf0b0b0fcc21f440f9e4a424c6ca43ff8552021c044805d00be018402d8059000e00041ff840f19f2386c6678e111be2378411f815f035a069429d85450b0a16ac2d081c91c4e387c6e88e050ac21abc2dd87d50de21d0c0b781fd03fe440c7104cf98552017402f805b00b233e46f98de321ca42d267cc2a900ba017c02c843b1bbe0f1486f85a51bd243f46f3805f00ba016486986171bc910ee02e805b00b216b485a90ff219a37ba207c2a9010e022402f806100b60164207843b1a6e3cdc76f823f02be06b40d285a70b42072409b8fdf1fb63a147bf8da91e7e3f6221dc40f00be018402d8d3d19f203a402f8061081e34f475683ff08763b42681c36502ba0154015443b80be018402d8cf9048e3b9c21d8525220e3b9430b8ee307a2110221dc2a900b2017c030805b19f203940108135002243b41238ee706ca2df421d8ee31a06112430b8ef11dc910ee1b283d10ae610ec1c78e638892139269ec40f07fe0aa4043808900c2016c02c80070002057c73181ad034a14ec2a285850b5616840748d2b1a1a350469d81c919ce347c2b086af0b761f54378874302de07f40ff8d3d2207102c3014e63881e0ffc030805b1cc634ac686805b00c209048818d3ea213021c044806100b601540298ce71e7e32f2881c15f0552021c044806100b6016409b8cbd1a3e34e488281ab0a7615142d08d3b0c2e34f420586030426440a882c0870112018402d81d1039234ec881cce71e7f0a1c79f4e63847e093c1248e629e7f001c00085870d7215848814e6380c2103c78b81371b160ffc79483651e7e057c15480890172016407290ed0022008409a910507a215cc2d0843b071a0e3c0d5840b089211dc0e68f3d0bbe398c1118557050e07fc32c8a52a20b01845c78f3b220a340c29286171e7a441e205843e9a07340c272510586ca112430b8f3d1de315e420583909a07149c204843e881f0ffc154805f00b6016420790b51a0603a467d4d03855242d40748cf7164e33961e2836721be0e9c29d8545092e124421d84e507fa0fc4008838c8877149c204843a881f33941ff808900be016c09b840f1da63abc67d8d7f1d823bb41238ef316fe0d9c154805901ca43b40088021026a11fc24b849b09223bdc27286b11a0334046818ef10c2e3bbc87ac3c72185340e2bc84150721340622a846d21ea0a2c77a440f80be016c02c8d2f081e33dc1e2805f00b6016486990df19fe169468186171a0243f6205843c881f0d9c1548059048e039487690d3210600440108135092e124420783c521be14ec1c6840909c9103e76d8ed709ca185c293840f1db134be1b38eab16ee33cc1e280e521da437c1d380110a76125c248838d071e14042724d2d878a34ba672c2a900b2057c2d681ab07fe021c044805b010a001c000813719ca34b46878cbf1a8a348412081d1039235246a38ce90d72161c8824d2d80b216b411f8f2b1b1a3d1c6968f49078e437a87ac005000243f2392c8070e4934b611f824f1e9a3c64154805902be16b40d585af03ce160402a8d2c9ea30c9c0aa4d2d8d722e441b38059075a43b423f8497093612447a884e50c2e3d2c20a839108aa11b425f8f4f0f5e0a2c2ae86210c961fce37c87f299cb0aa402c815f0b5a06ac1ff805b21ea08fc0e88ce521fe34ba672c2a900b2057c2d681ab0112021c1ff90f5039208fc120813700b632ea59ccb3909c932ee1b38059000e000486f83ad078a126c65d8d2d1a6234746728d330b1e1ae4882c561050e440e2dd8171220343e43ea50f580b216b402d90f51a1643fe1e290dea1ef160402a838ca1eb01642d6836700b6093c86890d321da437c1d683c5092e12447998f2f09ca149c879c6171e62103e207843ea1bb1eec3c54e238b4a0eb21ffc3ff0552017402f806100b2388c86e8e1b216a378a86ec0870112017c0308059026e437479b8edf1efe3f640af81ad034a169c2d081c91fbe43d47ed50dd8112017c02d8059216a33ec7768d7f1d82038c010813508fe126c67586b11ded388e1ff82a9010e022402e805f00c2016486e90f31be237840af81ad034a16ac2d385a10392389c7118e1f1ba243dc70250f385520ffc86e805d00be016c02c90b501d2331a86ec13721ba03a48794ceb88b233aa87ec111211a12fa87dc7ab21f3201c3a150f78d5e1d2a87ac6b91986)) (q (ReplayFast.packedGroup 6 0x55c0b74cd18b36172a666c62b09c933261438561007a05c2662c55f077a16ea3a6c2e50e9a20143b340d78cd61b5a069c0d30022035a3b5c76b0a39330e280837d0839330628a86a10dc92ca619b8b28997f199c32a8556997b0c8c2f686ce9453147c3b5c34f0e971f143e3877c8e530cfc28986e50b460cac27f86d90bae10ea37cc5130ddd1bd60f7825f04ad1bc627a85e720911bbe19f86e688db141436c443b8dae1b6431485770aad0ffe029838a875b1c2c1d3c00d0de21bba173c5db07e1092603f8248849b1a1c37284d90c6509261b3849b0b520eb2121c3450dd108f62ba81cd0b9d03f62b0816e800f08f402e800700c238a2075c3430dc5001e11e805d00be016c02c80071be6334487280ea81131be43944007847a017402f8deb000e16b41b3823d010e022402e805b00b203f412190b519da092466c8cd5075a437c30a86a1078a175c66e8cd3199a335c1fa90ce849303f411e800700b2016c02e80eb048708fc1208cd881fb001c11e805d1bf608f402e805b1992016412780ea800f16b411e805d00b203f412190b519da001c1b383ad0492382c71886b10d4238fa124c2491c121ab43508e0c84931ae435786a11c6d001e07e805902be16b412181a9039233b411e83ff010e022402e805b000e00041248cd5198a332c2c382e684930164075824381fa08f402e805b00b208fc12186a5049a066412483cb0ba109362d6815f03560744124ccd52142332a121c0fd047e090c0cc823d0b5a057c043808900ba016c042805921a6437c66a83c50b0e334c09f8ccd074e1d2c22b8cc519b601442bf829b0309090e07e85ad02be08f4043808900ba016c02c843b035607440e48cd50e96331207ec5ad06ce08f402e805f00c2016c02c8cc91bb6434c1d683c51bee11fc6fa8def01fa039c008802121c608f402e8089010e37dc85c8d5f0b0e0e9c3a5845508ae37346fe821b8536047207ec23d00ba016c66480870112092412690e30b0e2d540af9087074e1d2c67583f508ae37346af8df91bfa014414d8577030a061c0cc821b061e03f4874423d80be018402d8059048608f469b8f3719863b7a11ec24300be018411e8eea8583119c23684e48577145c0aa423d8486018402d805902be3394686823d1a7e09042d38ced035a06a469d82c51a3e35042c486af0de908f611e824300c2016c67282bb058a347c6a086b11a710aee11e824300c2016c6728d0d02be018402d8059026e32f468f8d390d6244148648d40847b090c030805b19ca34340af8059047a33b469d85870dea06a40d2853b05820aec68f806100b62cbc0438089026e32f469c9093197e3cfc695830f19ce442410581828deb018402d80591a1a33b469d83ff010e022400380010392339c68f82e78ac216ec3ea87d70de21bd43a1876b02de0b9c0fe834704cd08f6030824300b633945978d0d02be0ffc11e8a290576066468f8d5706ae018402d8b2f010e022409b8cbd1a7232fc69d826b20ae083c6738cc1050e33a46954cbf810e0224030805b21263cfc6958ce72212160465f4a298486018402d8ce51a1a0ffc0af80870112018402d8059026e32f48568d1f1a7244146958a23145206ac1e885ab0d8533b60af85a103a206a2674c3d11435339602c8cc3048601847a24cc3847e03aa24bc5250881103e01080e4874f00240008e648487103c1b380870112017c02d805900120014000813719860e9c67d8d7f1d823bb412186a50d621ae435b8ef71dde3bd424d85a90ae20eac2e683c703ae3b4c72984591a4d090e77681371afe125c1214cb784fa0c3a5bfc5010841090e760836700b203a41d680e50486091c29d854b0b52167c00880211de63bbc09a8f3f0592394c13a818504ba061a24bceed1d8204dc6bf847f19d63b4c248849708fe2dfc1b3805901d203948768247002213946808ef2874f103c02f805b00b20e9c67a8cfd196e1ac435c8d0519fe126c6764cb7881e016c02f83a719fa33d409b8cb719d23392676c3670796167c1d54ce580b6017c5938367010e022402c90d319ca0eb467f8cf70b4a4262674c40f00b6017c1d38cfd026e32dc593808900b211fc6758ce519ed0e9e661840f06ce0ffc043805f010a016407480e521da434c84182430022008401183a719d233b41d685a919f23b1476186ad1d9933e667c8efb0d623c2267cc6b90d5e3c02676c12f12ed33a6869836703c6098412e8ce919da0eb46968134874f016407280230042004466180e9048e090c8698137081e0d9c1ff80870112017c67c8d2f075a0e9c09a853b0b520f141648275030a34f475e8ec51d921d2c7264d3d9ad634f476b8efb1b06330472b4d6b9db63bfc6c28cc11cb534f66b58d3d1daa1d2c72a4d6b9af61d2c6b54d3d9e7e424c7274d2f80b2434c24d812f0d8628a267cc05901ca008c0088cc301d2090c869840f06ce02140f1826104ba33a467c812f075a34b629d85a9030e344e13a82c899f301640728021210643b409a8ced892e4382674c52702a9330e09b840f06ce021c044805f00b601647578ea91aee3ac4697845921a63acc35c8cc319d63adc23f8e2296530c641a7440f881e16b45944cbf841e060a65cd0f90ed1103e65c840f0b5a057c043808900b6016485a81ab047e09040e881c91a4235246a38ce9026e32fc79f8d449973) (ReplayFast.packedGroup 6 0x5c21b9c35d06e50dd61ae837486f70d741bd419782b2065a1cec35f0739064e0ac81928ba709742e947b98d8e41623dac6c721011b3636386cc8d9f1b1c3674781877a444a39fc7810e7d1c863c087208f3b1f1c3e247758f8e1e7237dc7750df51c463ba87108def1eec37b47af8f761eba398c7bb0e611e6e3f3879a8eaf1f9c3ab471d8fce1c723b1c8010ec51bce40586f285f3202c17c479990161e62391c8150e4503ee40a80fa8ecb20543b247b38fc21fe2389c8070e251bae40286ea8c4f1fb431345398fa214e23b7c7cf0a71133e3dc84ce8e471ecc26746f38f6a133a17cc76f05f103ee39180fa801b1bcc00646eb8dd6003237bc6f700191bee37d800ca24316941d24ed180da3b42167c367059d3c061dc8f00854f0d9c153416f8ace05ba6cac5131b290b9e1b482e6999306fc66443ff86ca0ffa11ec5a1047904160a0810483f705840fd41a982be06a20d3c15f034d0fc61b483f0830f05740c3418582ba06120c0c15d0301060e0ae8182834b057c0d2438b86ca0e2a1c8c36507210eae1b383aa84ff058c13f445386d6114a828c32520a10e361b2838c87130d941c442c580fa0b1224dc5a9093533b603c8cec99830d0c66050b5810242d287bc36521ed447e2c690c8a23b10341c6511b86120c141645119805615240d4511788921272884c1cf014d43261de9108832b16340ac90c903290a5e14b830e9bd31c94088422980e6057c0e7823f0351088e11182ff04511ede72d908f09851dc626782f90ee21eda6efc06902b23d646ef8de89c470ef4711511580ea437a889c03f1c45444603a910f8b4a437a886c5d70bfd415e1a090568ee31f1c3b847558eea1d527d5c1b91f55442e1f68420a21300fc66290851c4508560dc8214a1931f4c2dd42c582be0b148645107874e1e42399c73302491e8640587a09c470d742af8e22a20b00d404a51038eb20d2286cc35f21b111be07f84e488d311bc23450ff82b208c40c950fd80fe42f21bcc35d06f143ce0ac81949f5705642c68faaa1d30cbc18750e5848206b2871c0ef012506b603e815f058a06b2870c55d0d66361286dc03101294366242839ca1ab01ec85e50d1810242da3edc7db0e21123e24a848e89370d9c03f849b0755379e0348de6a19f140423b50cd83b6173a3eec8070fb9432e2b4845d0c9542e6158874d1a4d1c5e40287168edb20543b682f89de7167c77950b381f242b622c803f0221428e11d830e813315bc04c50a18a9a185284cc32f0539424e1578ed08f0b0d743c24ddb80d2165c6f343a986ce167c1e783a88ffb057c6ed447d8d0a1ff43aa447988f2134c23e478588b200fc25f87ab0f5e201c3dd87850ff60de429686848e671ccc3ba87b0a10f1a5c251438f86ca0e3a827c53d0c2941261158264a0470bfc128472b900a1caa804d0d901c53f7e025811c8a5f14bc2958fab855e06527c7c5a10b993d9e22d864a9a4f05646934f618f0a116440387ab09853d6607c812499db08fc6764ead8a92152c01547959d5a1e527a6c05f0129105e20b840509c93bce2b98ef2891f123c2724f3f8096033a790c6870aad3c0603085949dff0af4161830e9def0f1c2e747fd8eea1ff23e6c8070f9a14e23f9c59d0b9906ae0af81aa8f171fcc3c54ef580420352693c5971a4d02662eb8602812f025c00080989de70f1c2e54ef18bae1852773c59b0c29399673285fe99cb33943c24ee58502047276fc0351cb53b6e0ac8597056a065276ac1d10b993b460ac859903293b361af81590b3206541ce82a908fe1a8a2cac35f0b2a120c1ce4ec9848233b275bc053027d085615786b505161d346fd420d842a08341874ead8f761d4a742c4db083539962a6866e9cb70d742b4845706f1129630885568947128c26c84a49ca702048654e4f88921282713c6290afa155a711c45906f138461b2904e82470d7c1ce81230e5e1e4a6fecd8500c21f6404a870f8f761c3a167c5a900ea0eaa166c2cd06060b3a664c157199137ee0ac8de89bf305640db819319d602526f4c58d00d206521d2c3670749379e0ac80f9055e06540928ddf8ea21cbe3f0872e854f01ec1d442a3854e0bf41514ddb8102428a6e6c3d10ae6172a6d4c4d10cf30d0c37246738d2203aa303c6790a7e19ca302c6070a7a18126cac2fb0dcd364e21b84fd0849203e407875d8fce1d726c2c58b0b7511a623484e49af702bc0664d778c5219c2061c0c3194935ae1a082c69a7f34fc6bb8d6b1ff135de69f8f8c9ad71adc8044d4181be183c6a447db8eea1f6a0b7c157007207fc0b74d3f9a7e3ffc35a8f8a9a7f1ae43598f8e9a7b18a433a4d3b9e963d3430b8f48835b16ac0d646f5867a1bd269cc36509f613f41c8477385f21e043b94d37815e033a697c143019d1fbe40387ee9a5b02bc0724d2b82c207c40154d278562065268fc01d0aad340668086b50d663e62680cfab0d72408a67fc35f00da0e7267ec7470fe31f843f84cf984ea0c3a355c6ab0d523e4a67bc15f0b4e155a675c77f0e1133a618084e499cf339c4a6863d1291339e31f864112d11d0e3a18ce5900e1c2a3e9c77f0fa51e3e3c788050e111e8e40087a299b71b1c8244cd98aae18bc27248098b3617323ffc157212e05ca37fc8090dfe1efc28e47018e021ffa1bbc35d06ed335e402878e99ab135c271841c99a7))) (q (q (ReplayFast.packedGroup 6 0x138c0a084d702862e5c586925516ca07fc0f0842306ca210c01541e196ca07fc0a0814311460fd45c88b8d06ca00ac0af854316ee0e341e983d115e607840d98888a4ab2c345cb8301061a0894271814109ae050c0ae8d030056108c5c683f5114a02fc4164bb18282050c0c1815d0a8200aa451c1410286228c452802a8f5b2c541fa8bb081af140c19780d68b2b120c3d68594a36716b404091b2a4a703140a75251833207924b1c4b3096a258a924c36b06ce127a8e9c4eb018a053c8e99248a49f15e42bb8472a49b176c2725231853648c2925c36506d2106a924c4eb2419491e32b86690aad49161f183db0b3e42f2921c4ef247149062779239247f427c28e523d8a1a48ee27792390e43427c28f42ef8e421f22104c4df09b61282102c20905de081291cc321017e053a91bc441083d48d678a8f1b077e3092919c5d907e139666098e9b03763962918c57f030d48be1a2922d8d1e096628a86e484ab09641828254a43f1a8490f522b8a2648a61a286e6a44f16ac0d3522588a20412911c16724430b7c2db8e76901b0cac36c446388c6203290fc12f0595487628a86eea43715ec0c151e3820e478a90cc4f50d9d485e2bd8180a42b1a44372480f8bd20c8c3dc80bf101d484e27484b50a3148460c0857f0af61b6a907c1e9040d1ca627a8728901f203c104507d8c8641f2906c3e707f5482e32f86d688c71e8c231419f833e35aa904c6f70edd481e31a90509f3f16dc7cf52059026475a7cfc2a903160b6476291f31f3d480e18f86430d99200e28c879d100547c627f83310a260d0c36c86e50dce17cc8f8520182ea0a728ffc27505411dd632e8774a3fb136c210434b869647ee26386cea3f3137c2104775866213fc36b43f78eea0fda8fbc11b08ed41f618f907d0d9947d62be838ca3e7169c0d351f18b4610ea8f7c1b31d6547b62bd8184a3d70c9427c85e10d9d47a60ba829ea3cf1c0c30e51e58892127a8f1c635054147861f384328407203c10151df8b520e9283ed07d052147762248472a3b70c1411051d989e218f436651d78c7a41428eac3f923a71e6c39d51d18b5244523bac7751021473e2bf8180a39b066412851cb8aea06028e4c07f21cd1e3e02f83b90b3202543c7839ca123116401f909106f1471e2ba91c5808e060a403c3cf100d3bde2b98ef6a387464c1448cb8a38316640c950e98cea19bc13a90e8a01301dc80451bf8e921c3c8d1d1a3012946f628986e4a1b701ec8874ce58062436c6728e22a2571174895424f80f2093a8ddc58d0d723312850c547214146e601883bf22d546de3b68777069d46862c091a0a36b1d0c0b851b38b0201548b251b18352415c0d551af80a215fc14d8184a35b013c1c551ab8d6a00c43fc51a98b0201541c851a78ef20d3289dc275227503fe07f8452a34b08fc13250e3805e016c87151a3800e025a8d0c055071d467e1fe84e4a2ab45540b85199878a46628cec07701c9466e2b983d12331444e0299112a333013c3f051838ae6460a87ac08121e9464e1449192a32f01fc86151958ada0dda8c3c59f230d464e2b58170a3231c4404a518f87a2173a8c6c11b0541462e1f585dea31309d41654cb999720b928aad1550221461e1e582a6a30b167c2e75183878e0e328c0c5ad035145fe3c78090a2fb00fc1438170a2f701a415790f2a2f315fc0c2510180820ecc0b891011b0945de26884a0a2eb14ec86f51738236412a8b8c129020945be2ba8182a2db01042b6916b050e1e3437e8170a2d711641bc516999720ba28b3c56d19a6425c1bc5165835606a40c290570305458e2c08184a2c301241e980a6a2bf16040c1505981f24164092515d8422060a1d4c0750751456e86c84850f5b1eb43c9510781f202ac01b835f220e43628acc0752185455e03a83cf014d455639387469d2f01241ea80a6902b103469b442580be06ec86d441f883e1354212424f849e20526ebcdd7090a3a5a090c0f90241436603590d8a2a7193c2ab47858d621e126e7c4851b9d454619d8358a29f147437987bea29b09d414e514b8b5606a28a4c1f70aad1a162438684a28f19943318390a28b11c41c84e8d9d1a37428a1c4d908e945062cd913f8ade17326e5c4851b95048e2cc80f902450dd6261908f06e944f62b8859d0d7a173289dc343061d44e68778792a26b16542419134a26f13fc36951358f2643bc26051338b4a42f27d5c0691f553d867b08780a26313ec23a512fa11e0dca896c4fd083506562af86b9032944ae2b48378a2530124893c57307193a5e2448e969baf374c2418dd6a24b074c03980a69cc309ec0824df99bf23982891c47509be107288ec1cf00e632f2746c485090e3a32889c4711c21438603a90e6900f01d440350938b36173a840c3ed016d416e5b584e4a0b31cbc006503da14a0dd276ac56f0b9d3b3637587829c4f1b1431486c29bfb411c3dc4df99cd206e47254cbd848220562d381a890171c9c00643ab8b5a0eaa403c59f075520160368ecc894b168c252412380d6048a400c05f1bf11fe61dd8dfc8de31b1c37847ed864240f23f3c32320b51f861b2911c8fa30edc87047cf8b364332297c0690a5d1f1e2b78ed48f8b0d9471347bb80da424a355c6a70d5503f60ab80fc8e531b1c65e46f98e521be2368c6c70da105b60ab816c82e7055c0b9417182ae) (ReplayFast.packedGroup 6 0x2f3c0ca8b0100de01cc03a8071166e2e145e18b5f25062f5409e81590b322c6c8838b4c832b1c5c0ca8bdc8e2f070c5d34195835e048c5db8bcf0ae6463c2d0871682472e5c4128821032a2c04039807500e22e145e18b5f17aa1214091823d827a2d320cacba7032a2e1440281c3037a2f7411e8b70900b20840ca8b85006a209402c80950e12335c5ea882100fa2d7c0408bc309ba138424290d9093e162c51a81d117b9065601a8825104201645ea8ba7032a06dc7568b5f0e161c24387807f214a1dfc66b87d917863b7c69391bb17c62f945ee859d0c521af44024195823e20945ea88290312208402c830706162e9c16381b7055e288c0ca81d717b920a6412882116e206cc2b6803500b2003c0a08bd5012a1c2c85290f906f245ac0b884551dca2d32412c82516020efc5ea48278aea075c2e74825904201d492e8bc290434a045ee8829176e20841de8bd4904345f458d928117ba20a45db882121062cdc055855f00760d7426b84e308460c341808827160203bc4ae8825044e01440bd8b4d128e043c084837900b63b32413c82110522edc26b84e322fa108c58d830d06021384022804717aa11d45a6822708b22b6c0628a649043420c4148bb722fa2c6c9408bdd061a05041808143166e209c1d983c117862c041b3910f00562c4c1138820904f20a45db917d03c22c6c0a08143104e03bc58080a7035e075409e8bd5174e2dc48b68b4c905345f458d928117ba0c340a0830102860d946818227105200ac8418bd51042443c5e183b7104e02fc44f4821966e057c5c2830d060e2f8412d8231104202fc44c4829a2fa2c6c0a181411a062dc49408bdd0092014c5808b4d0382498c1c39083166e464402d80ef015600e40ab90e31052257c385810b074d498e0248b01061a45f418081430282340c1138b1b25022f748418b3701de25748c8c3c317a945f69408bdd179e4a0c5db9191005a010c026804b16022dc45a681c122fa388c5ea517d979e4a0c5db878d0dfa45f45d35191a5022f745e791911786443c5f0858706ce4a0c5db855f0282050c5a280cd24f600ac15381fd170a057459b8b7100ca08c402081b524c54a268268cd2a3234a045ee8bcf25062edc2af8143172e4a2494683f3232203340fe821116e201048ca878d0dfa334c0d781c124fe2c028c8d289179e4a0c5db855f005a010c026837716022dc43c6806103824642946d289179e4a0c5db8143019e010c026804b16022dc45a68061038233945ea5283809e4a0a944cbcf07760ecc5808bb700864a0e2068d2ea5032f3c869928317862c04940928923362edc1da8035087a0fcc5cb8bcf23362edc0d781d716e22e9c8ca909722f94a265e792831602434c5e18b1b21062cdc944928b81de243a940cbcf21a62f0c0a1928b25022edc2b9918f0b362f8421580e5166d4a065e784e309ae0db4940528b979e4a0c58090d31786135c270919b176e0ed48418b3708562f842cd85cf0ae215d45f18b7117aa11cc22b8ba7037a28ca8bec56d0286334c8be81fd169a012c0665289a50e2c0493e8e9724ba2eda943c3b917a94a1612d8264a507138c26b927d24fe3a5c940c423087949fe02180a6a4fb076c5cc527b8282050c0af80810055498e9318cd2a4f3091c074527783ae2e5a93ad083166d03b611f80ec962705040a18b128e2f2e140db8ba681c31c5c0705273970a06ec5ee40ed828601e4076527189f20c94367526f81024602599c4f90d9d0d2e27c834a962b2ccc58a80ef15f549b65bb81bb1729202e405811099ef175c183830b0ade450467b868b059549ae347849c8f1f12143c752698b32379a773c0df13552e2e5bb8b55060e0c2c5c582c7055e27225d9cbb31dce0ecc1de8bbe97672ebc5da83b717653b9e7738bc0a37315e402483d3237149961b384dd09ae138409e813b08ea2d1c24f8b5717362e745d18459239712144784ee787622f4a58fc5d71dcd2c5e0a0814306ca0124015495d92ba0314499491d924e031448e4b1382ba011c01541cd839a1732588cb1116262c5c58f8b0900c211642ca4bb186020c2c8e592651761499e180830b0b4207342e691cb1762197c932c0510541498e8268192a4c349841dc83b5176549865d783bf177d495e019802f161548c60289230a34700bc8d1525580c20e728dfc5792373102c1c6517f80c206f404a4ead836e02525c6c65d0dad2d961d785ce968b05040a18eac961b45fc78041e183c22e5c5868b45171a01245798b9316ca0ebc1dc83c324ad2d960248af300aa2d9401691b9237e05ba8dcc1bd17152d165868b9703c200b427184d709c20db42b283f5084649540ff8b65008e01445798b45172611d41df91b908b21e3456d8711017e468c04881af00c2017c02e8b8f16ee2d5485b839f025e06aa92bd2611729495626b84e306da108c5868b9707ea0784180830d044a495c0288b4506da135c27092551725495e26b84e306da108c5868b9707ea07840168301061a089492b8af316ca0fd42b28b8b037a05bc504874903ce43741bb83af076a49868618b8ea4af2d940228b4524ae0a1c5c5525786020c2c92b525f8ffe0dda92ec3b117a9496e02e808ea4b30ebc04b5257853a295292ac47508b229aa12bc0e504ad2e465c8805500922bba5c8caf7008e2da2451c05d1eb10786180830d044a)) (q (ReplayFast.packedGroup 6 0x11d4180830b008e0a7404281af09c6137418382c7028e2db45a88b4116c62e4422c82af014604e455b83b120b5051e27084d708ea06c45a18b7b050e2e0422c89b68113051c0238089032a08be5d28b6f03622e0a0cac195037e06e45b1419596ce06d45bc40898086011c024802d035e02240ca8b57168e2e8c0078b99223a2ea42c38049173600b471183bd0f06335c39590d9173a46043fe90b7047e0aa423f8b2b03c3018c7ac4195801e011c04281bf16a22d045c8855f16da1ae41de909108fe121485b8b6a81130c04185829d16ba2d2c5d28b6f163203e41438bb50ada2d2c26b84e108ea2f4c8568459011225243a480bf02e5051e0d781410602135c18584e10286051c5a58ba5172a051414e8b6f03620a1c5c1815f00e62c5c0158bb508ea2f4c22c88c0828f2e640d78141028605140a381bf036a2de40af8073162e4994015414789c6050426e84d709c2050c5a88b4116ce06e45b1815f00e62c5c015847516d20d9c9248b6d08b2472c82d4145808e025a09cc56f230903862d18614812f084c90d408b979e022c04b8b7102722c041eb8bdd01c206fc5d340e181162f3c09c8b01079a2f0c1eb8bdd17aa05145db809716e215b41d78147214a1f540708d84828f022c5e7813916020f345e183d717ba2f540a28bb7012e2dc42b68041075e05041bc916b08aa2d34022811d05022e9c35c910082732f5409c8bc3028a2edc04b8b710082022c1d7814722fe2e9a0a3c08b010a04e40a283df17862edc04b8b710ada01041d7830109ae1c2c38490a519ae3b7c1bc8f0117c611545f285710c521af436c866e827305145db809716e2010404583af179e0f2c5ee81c1027202540a38b4d012e2dc45e7808b07962f740e08145176e15b402083af02821c2c85290f906f20ddc0b880fd08aa0a047ef80c51635051e04b8b71179e022c1e58bdd03822f540a28bb7075e339409cc05900b649d204bc145176e022c1d78bcf0272003c016804d008e01440f08b01169a051c5e183cb17aa2f743c081950f1a1c442128091012e2e1402d81af230208fc59b4147828e2f520cac139008e2c04007804d032a2c6a0a3c139008e2c04030800f009a2c6c016808b075e051c048819581de49d20a3c139001e01340f0808b008e0e4c0a283df03ae15d45db8051169a11645808061005a0ebc3858709214a335c8958f0117c62f940ca87f2827304e45ee8147045e49dc8d7422f82722f7493b808b075e04e45ee8bcf17aa0f2c5e183d7160201840a38b4d028a2edc22c81950aea2e9c10d87f317c9086e3588594832b1a9435e85952065051e09c8bdd01162f3c5ea83cb17860f5c58083af028a2edc5f18edf0f06335c7808be50f1a1c443c490ef08ae018401a8ba70d6e3ab404a84bf170a06bc242821a827305740a28bb701162f3c0a084dd09ae13840a1814716020f345ea8bc3032a2f8c2398457045e027409c802b16be49248e5422f979e022c0a38b0117aa06545f186b3028a2edc1e68bc30b16157c0ae83af02820c041858143169a00fc8b590c90f0606bc66b90d916be01c40158541054206120cac08b179e051c58083cd1786162c5ea8145176e157c1d78ba70d7206545a690c9212206bc0dc8483090a2e145f2821b858a2d7a0cac0a5235d051e0a28bb70abe16bc0ae808b075e05040a18035028e2f0c1b3927b00562f54939805919ca2d3404a870b214a0de476f845504362f8a0a3c145010a16bc045839307bd05165e78829179e022c1e98b0107a22f7438b8bcf01160f4c5808bd5047a2d340ca8b7102860504681802f078a2f0c030835f07a22f742c583af15d2025438587090efe335c92a90d90a1e12045af807700fa2cdc5c280ab084e05647688193074e09c4117822d028e05143b8423d832a2dc402a8bcf01160f4c580802f078a2f0c0308bd507a22f741d78141047a025438787d90fa22f8c238821a847b2f3c04583d316020f4438b8bdc832b2f3c04583d3160200bc5e7808b07a62c041e88bdd038215841e28bc317aa1fe4070c6b9174d022e410819501162cdc03d806f01c1048e2b5828d22a9022e0ca882101162d7c038807f01c32c049438bc28117048c5db8821001e2f3c070808b160200cc0178b71163616043f0408b81c222640ca8123176e2f3c045928316022c6c01b823c81c306540918bb710422f3c41280e125062c6c5cc80ef160201d40ed8bc317aa0edc5ee40e1904a208404d8bcf02462edc9418b1b015620940d7811f01b21e3c5c281951042016426e84e11602020c44f870901c208c45f085a5074a2f5425083c30d1e37345ee489f904201640474899904201d43c78bc3023e2e1426e8307061613845ea849f174e0b1c24282af12a120964108825160201d45e1835f0f1e2e140ac8123176e01645e79283163602ac09e8bd5174e2d3424282af20b120960918bb7179e20940778829a5062c6a412c78f023e208406c80850106048c5db890324e620162cf8ef68f1f06540918bb710422f3c040807317862c041dd8bdd0ae616848c781d1172d0656410819500f2209459b4195900a2c040ca8123176e20845e78b85104a2cdc03d807725062f0c5af8b1b005e1e3c5ea4825900a2c040918bb7179e4a0c9458b1a900b208426e84e100ea01c45e18b5f17aa127c24289e2832b048c5db882100b2) (ReplayFast.packedGroup 6 0x7d412d4bab868a1a7c34d8ba9a0e24524187404d809a45ba5d3c07903552e7e13c830e95c329945704b9d8a7e14ec3514b9796aa0a925cac0df13592e4e1f183d9172301d485e4b8f80e606925c5c43f1ea52e1e3098556970b1a6c2ab4b8384ba066405281e4970307cc8c54b7d8f72296a5bdd051020e18d423c4b7781722ada5b9c61123152dc6383834e96df01348ae4b6d8bce1f8c5af4b6b89be106a5b4c10708f12d7e2f3921896bb0df408d847896b313e491c4b5786fa11e23dcc7b909f241dc91c4b558612089a34ac223044e07bc134468b8d161a542ab4b1b8a0a2c6a467c03d119d2d4e19091d2969f0ee48bf4b4d877a33925a5c3bd1ec11f862b587e096930d0c90f40318062496a5a0c1b923752cee19691e88d9315cc8c746278082459a0f6c6c90c4d056e0ad81ec833b09740ce4b3986422c62575c32f15d52ade1928ab6913f01d444f4b378082465259ac06d23812cbe2789202965b0efc76f4b2b807e44aa3e3c5a10f8d1abe68086a70d5e1ab47cb48998afa2262593c36724f52c9602a915e964707648e34b1d87aa44a21d5c08107552c6e20583fd19d21b620cec3450c26067483d44eb89d6147a58cc4f724a52c4627b834d0eb2494a586c32509f21c7c823814d23c64142581c1991ad519e6289867896030c541a44af589e648e2532c4f714c92bc628584ef0a39202e055803710152bbe1a091cc95db19948fb4aeb8cbe1b52574c30905fa05d41104add8632476255bc4f9029d17f62fe846c94cb03040a7495d8d1a3c824a8c07322111056201841509c9251e1a280e891df00cc2b087f8919f116c1468110919b012c77a8fde913f0f3493f489980a64512414c3d522b120966708cf303662fba410c5771cc91f8614681708f1f003c86f478580ee04d20a2cb990116012c0a2458f8ada163a3b8c13b0941163e020858e8e2f01042b68cd28b2b007c68f44a78bae0c0426b84a68b1f0ddc84b8cd28b0f137418386e6894f10ec26e83070dc9104e35084a686170f148df423d8b4a18520a3d0bb0d9d03b60768b988273013409c40ed811608f40768147043702242384147828e182407681af0426025c007830d060e420c942414781da02240d7814708e2166c2eb856f06020c2c0ae80970426014400b81810c02491c150414781da16545c381b7175103b62ca81af09c6135c0a3858f0f0a086c076836701020f1c1e5927b175206f45b9804d083a161a10dc1af0f0a163c2b785a10b9a165435e8771012e084c0078bb081db163c0d78785178a02240a3841317ae138c07684d709ba138459c83af0b2a086c92b87168f0b168465e8241003e01f467b81a68e2f016c58e8be701de2c3210dc147075e03b427184dd09ae138404b8051084e003c7648b3917ae2f145f38b4f17722ea402d84590435163e3f0856f035e16842e686a5028e0ebc07685950e2e025c1098051009a109c007802d0b0e0fcc66a8bb107961af4588878f16562cec59a8b2f165a2c8c2c784830f091e3e02d80ef085602445df8b49175e1c2c22c903c8e2f15bc0d785a10b9a03b42ca87170f1e02043fe869721791e3e27184dd09ae13843c7471796ea13740d785a109c21c5c04087fd217a1fce09784a08e2f16540de80ed0e2d104e10c814501a6013c20983da8fc316542d081af0552069c12081ab001e025c3b884dd09c21ff407684e309ae1e3e38b81bd164a10ac82d477196e606f45d44717973a10ac595459581122c12213c055012d08f604580890b2a087611e821d084d08f657a823d15fd16560448271035e059404b821300a2003c65e91a50b2a2e445758af515da2c0c57f8afd0abe1ae41de909108fe10ac85b8af88b2b2f7c0e18bac84e309c457f8af103722bd22c3c2130af6499c302447188e22bbc57881b115e905160a1814489031e2c86544258b4e0904778427184e21092238c471037a06dc5b1447196f206cc5b34427974a07045b3421d83860872212cba503762de2138c1c3036e2e0a11ec1bf03862bba10ecaff037a2dba0a3c5a11da9051610c80cc827315ec10e8182811304ec09e8089027206bc0a084dd09c2050c0a3842507ae0f541e7849f047a057c039802b04e2109c27084d708ea06bc59f8b5b16b211645aa830106160512138c4e109ae11d40d7830106162d245df8baf08b22e3c0a2c14504e20a7414388c0884f109c5c9911d19da2f5c2158b34884f050c0a0807302be00ac242887484e30514748423d89ba138424f81af060e0c2c1638271047a0abc0d884710902121404e84268903138c26e84d709c22e3c0a2905a88e32e4c0a28b6c884f05040a188cd119e00aa11ec4e109ae11d40a0814316862e045be823d16f510960d78139028e15bc89280a700de01d42128b2716fa2ddc3e7842b170d109613884dd09c2127c0d781b1084a2e4c5c78485171510962b781450f9e2dac592842b16e509c60d78b5303622d540a28b50828f051c5d18b4716ae050426e84d709c2050c1ea83cf08ea2e6c24f8b9d047b116424288f111de0274015414796ae2e8c26e84e1014e01d424f8b9d090a051c8dc8b9e828f2e8c5a384d709c211d45cd845907622b7209cc1af009208f40a38b57168e2e6c5bc8ba300d2116405181391daa17445ce859d0d4a0ec42ca8baa847b15bc2d080a30b9d051e27084d70092)))) (q (q (q (ReplayFast.packedGroup 6 0x44c0418baea4c7178426e80ed0b0e1b9444a88970949428e19e84d109ae428c377525d804a005c0665257865e19ac28186da9af7096c6bd8d2ca4ab04f490f525380862542262c4c501e54946280842309be11ea90fd1e9008e0a7290dc3af166d01f603e825a975f15242d18baf005548660dc8c22a42b0cd41a45209a11a48162ba857105453b368e58e4b1d991c662a685450d45131638c87ed215e1312901c44923fb0df486051f7a4521b8c28a85ab0d4547be28a86e8a3d30a745278182a3c701bc69651db889214041be84729cc70cbc9054bb58a02398a570cc2b1a1e03bc6444a8588a21392474c315069d239e47388e900552a0e1a19214949f0a742bf82a08fcf182437744e7843a139c6c3832f0fce035c36a86d70bc21414570899889cf087452780bf1b0e0cbc3f380d70daa1b5c54285e109ce141457a819115052b8619080bf03d22b84103cdcd040d06465da873a831f06440c79208a3a71a441654d879b0e1ee45014d7b801e35ea544c4c720a11f9e3f3866b1b0e2a244fa503d8bc211b2570c32115ea2b82544c0bf15ea1cec38e8b9501e51f9e31a821d1512361c0f48a0323963b346e687e69d9309d45a44d87843a26621d6c3ad0129307e0df8eb295132a245278ec909f20c942f4873f1b0d306681e8a0281e302fc0784c09983230240df8c1ea39702fc4cc475d8e761d741024bed8b362fb279fc1ef04ba0882734c0df01e5392e81c80f69817302c73491ef185d302e60581bb0382392a43bc06f00e609420cfc12b033d08760aa832d10ee098c86b832d043a21dc131835902ea098c1968303060a0cec14e90630bfa3cfc09e81dca28b476c1ac4f9f986e3aec0d98e6e9817302c0da8c1690ef0cb443b88d1867a451243bc983043a4734196833f06b217f443b88d1211a28042db80e9172a10fc6a34877843a4734196833f06b221dc43c89ad17ce472c8468f9f1401473619686690bf21b52468d1cd02c609d446891caa39b0cb432f8aeb04260a7a8e5c32d0cbe2bac2fc85f304260a7c13c86c50aae167436051c7864a299210ec21d067e05528e0c29d237f46bc39f8813240d46be0838cf5864a414a663ccf50566331a8d2c18b01be33ca79fcf3f0032431c09e85a103cd194e22786890ca618ca5f9c13b1c01087610e81548fcb17843f2421d843a097c5f9514584be0d62880c275058d3d8605c91ae9e030c9427c8f609b0f204c3684d09a28a30da10ec21d02a92fce196835897e319bc14f421d865a08741ac4bed8b3a1ba24eccbef036e3422149c63d204908764ec829302be361c13a898322020b2c2d581a9003e01e4039821c8d172fb45f881bf17e5087613a832d043a1a2c2e6817d0ae20a7a345c21d04ea0cb434586bd1e020a7c1088a87a34a2cf210ec275065a0874780868b061e280410585b718ce3e940de8ea08d1709d4345421d843a084454391a5960a03bc590510193b20a4c6c3827500fa06a41968137053a05ec1058b45061d361e4ec917f05252a1e5fa8d53038634a2149c9d9052646fc8ca8a869587440464c4a8784ea0b1c196813b026e0a740be820b211a09c41874293a37e0a4c4ec8a031396361c54382d90b6e0c947678b6d1f4a2a0c2e8908d0ae23eb45ae863d158542362e688090b3a1b8a6c3c18b1d9e0b645004b91864a414c39f92048f0b01bc053801101c50a4e8df89ad245a42343c289cb1bd62e241968f0317220a4c09f4b919d9e0acc789868d245a04f46c3848517223baa3c2cb89065a04ec6118785237542360c589ca81e32adc81c80f09017116c4054293852646ea6c3cb890d4a0cb41408d87234a03e4108820b19020c3c01b82951e22116c088908d09791e16108820b19020c3c07782770f0a341a8dfc9d913050a4e1058293061d46ee7678c23037a397a8d7c73d156d46967678e5f054606fc35e8f0a8d173bdc34549d9999e098c4ec519584ea1a4416451918b92078a8c7c0e919e946065cc9056a2ff47cc91386e2a2fb01cc8a5516d80e606aa8b5c33f06b1459e38f814aa2bf0ebc2dd50b588ae3df20d2d227216a069403e84a2a2bb33f4325515586321b328a4c99915ea27d28a2cc8f01de346a895c66519ed44a6332910982360a8a883c32d16aa0a72880c0ef1879438e04c86c4a1b3184c12150cb972a34a2864c317066e42ee6808a64a16f418421d4ac3950a062c5615091818240ea82dc305044d2c4618b8b10a0b30c5c532505583320b22827c135027d40f63dc89989fbf04ec9284f9789a6137c2114f618d9e41dc55b4f2189a247f2780c1f3061d3bde196817d0cc60a7a376c6ed01e91f9e3f389989deb0b5c7934ee59a02414a76fc13d05453b365ac89989d932d645274ead828209dc82a4e2389f20c94711814c9ccb3be471782af1f21388e83b90509b9b1d7439d4d8580fa06a268fc66f054134063ac834e99ef0a8c592847899cb099c68d4ce18b9245ba5f3c60f13592f9629d904e97c32f845f1c30916192f865bb822497bb09d4586419b86120bfc1868ba8813f066c04f81e297af0c2417f829e96571724362463384f218ca240c48116552f5619a834e979f1b3c5b8cb7110252f1613b802a9787479c3bd4bb98a020df45b58472976f062c6794bb58f3648325d8c32309ea17b436788110e7a2c625c2c69f17091bb6376877c975f) (ReplayFast.packedGroup 6 0x6bc194866104fe17f4102869f00f203a432d86dd0436135c83882df0daa21e494842df867e13140d780eb0652198434f827f04be17f4102807901d2196c36e821d05be18c210dc80d0436178407690708c6328042db8e771d8a2e940d99071216e30e43e28503027a3ddc7c9863108b227d232dc5fd06520cfc37384d109ba20348388b95087e4a446a4860f116d16562ca802501c5086e85b821b101901e626281af043a06a400c800f00e601e4067865b05bf280416f89ba8cb7196c50085b7192e03bc61c465b99c634940e0868a8c6335e46d081b51ad909fe0aa80eb06520cfc26281af043a198431885f90cb6084c1058185101a1b5400984d70c9e09fc1874999887e18b43af465b81d60cfc26281af0cc218c412f917f0bfa03a432d8b95087e18b232dc0eb098a06bc33085fd0ebd17e62fc865b0da91d7e5ca843f1a4118c62fe825f0d2219cc6d4880d172a03a421f842504263484316ce91036233ea0efc1df25060772164c26b1e4d03ae0aa833f18320cac0758358840b0cfc195908d0ae215bc36a40eb93320cfc5c380eb040a1b92075c4c5035e09945c3833f040a1b9c308833f098a03ac5c382050dce168c0b3821d18320cac0d791cf017e2b9416989ca840b134426281671832203419586d70aee178410e81af239e0cfc05f82050ebe1cf48a48b8d211a488450040eb867e30641958359098a06bc1328c1906560cfc31880eb0dca36a412084dd101a1b5c16490710aee18b443c84a48c63266426281af04ca08744dd833f0c621b9c308869f0d22306419584c502ce08740d791cf017e2b9416f8a0095cb2d9c63d907101a6141485b4631843a26ec19080bf067e13140d7869118321344406832b0dae15dc84685e109ba41c410e91cf02ce08143af873d14ca488434888fd15ca17c45c24101820218c413f52a38a0611ca950c08d038d4a7e0608e4b14c9485e0da8c56a39f473c90b86d4a53b09bc148529b86562e3294cc2311d754a5e10c8266863707a418d82f88da30c7c36845fd866217f2262c4c502a9463e198864f0dad433e86784df1305414e8c7905293071404211898308414a5610f85d70af617fa148c31d052143a62be90e885230a44851529380460074071460d8c1a16c62d8861ca52317cc2fc8b84a51f1a3c727498386fa1102262c33f098a43144c1516b8652098c8b5528d8bc2088a945c32904c64542943c6a11c9d41d6192907484fb09f4164528584ba06641a0907aa50702942e552819eca49ee7b186171ed100860108013019d49de3168282a1770c5c85d520fa14641dc597520d82ba057c0ef51538d2e1b0a5c6c50317190a460878290a237010c06742cb84f60b2a865c2dd0699426e052813e898b13140aa4801877216644005093875e11027efc023002a03325bec50516f93b36304825a898b131460c832b17ce260a6e6c4f72419361e2f0880c97cf0cf484d44c5898a26625bec5f70cb61b4a58cc50508da1b5c2f885f722a513165ca80bf17ce1312581c65d0da52c069078dcd16310a0e281867484030a0c1004a919fbe2c0a53bc3251b0d280e19b8b00935b075c36248ab8212043437d466193061984501480f846e446a330c66115220cec10e8ecd04be0d5c4558b7d02ce203a455ca5b115222ac86589ad212629da865c6910ce61b9411d84dd061e09f425286c10ae21b0a766ca9106760d641948f2713323b340de880e93db070478e49ad94b60b7c53b466194062a445c389ad0cc203a4865466186760b7c50086910ce61b9426c8b950c120c7c93b91c720a6428c4f681070cc227d293bc7350e761d8438e80f5046b06dc119c23505ea08ca849c63f0b6e3eb47d285712119198636086c323fa19848494b7d843a2df293ac575044549ce81d8ab69523260c5488154a4cf110474852658cc2194425252638ae219da548c9cb15220d5c5c382d31e4d472e8298e7b231f0a3482851638cc21b12851c31d09e6043c0a6507d89f2043c83e508b8ef248526bdc32509f21c7c8238d7aa0eb471c83b8b5e9af72adc83a86ce9523260c0aa8a91067a0d6412f8c18952308746bd82691521413e0e08fa48ec701548b1428f8e721d8c1474d7b9af6272a6c3c71f208e414c14590509af735ec793835522fe26b40c58b95231d35ee10e82d313752ebe0b38e7a956709047c48d2908563ea2544c31915120d22548cf27175e2a4416d8ab2975f0b4c16a8a9a8523422c1484b87843a26ea44ac6610aad19360118015019d192626d841c8a5b0dac1b2847289cf19342968648894b18445c3421d843a05521eecd2d00f601bc1ee40518542014414f421d89ce0cf46c3832f043a0d6413084a504ea428c40686d70cd222546ab9101059204dc5d5801723d122562f084dd01da161c3728895112e18445c244a59b0e0cbc10e8baf02c60c2413c84a51af61b5c26885050dde10fc04c86c51a7e28026bdc4e7067a361c1978359094a098410e865f0cd242348e5865f01a649742f892470c2647dc6bd44a589ce361c19e832f0daa203433484d10dde1b9443c84a4975f139c19e8d87065e0d6485186d7043a361c19784e7067a0d6413090a3101a495432f86570cd2498c838830f1aae08ec11c86ef0dc614543518baf0026003c08b904ea397272c4c18a0123960b642db8c96975f16a492a91e9026e)) (q (ReplayFast.packedGroup 6 0x3a9c7d68dc9037a04f46374a67a25e12fa49dc9290ae615d47418f7d036206f476e8a43189524e603c84a900f2142c4f0807909da147c3df871f235e11e2390c5e902a624ec27689390d1e299c285923701720c94390814e927317a449d83f3095a12cc49c916922561a3c539512b88f2046491b8c5d014d24e649b912b127124ee03c893aa31b140423951698bd202346258c15187a31bc3ffc04108ae0a243ff514ba2960efc8a4ce83037a3df2786c4630ae615d42e185590d7a4524786514b9896305461e83b10362314c9378c22a29317a42f38153088645167488fc12022425c02084570fff1ffc1bd50979d2240441448f909e1b170c786815308853c362b7900c9d473e9c75181b11e193e5675181bd1f4d29ae34b87fc8f6f115c3db4a499f36292474c446388c624a42ba8f9b1d3206f40d88c611e063d7c521c5730ade170c929841f02a61102231c9290aea290c2f385e91f363a640d88f031ebe118c524c1bd18c1118e2e285730b861af42ce8073224a06ac8a580450d2e097c902847914da29ac52a84f9088e043c2314a43925217142b785750b3a03b474a8f95148606c46308efd1eae01cc0d5914b06ae0af2521ce95037a3e52494c153125128ee1949144925316bc35e85c30aea15bc2b985c5149228ec2ac86a5212e24a452184550d1e28d2521c92909da48dc05c8a430a0211e4239810709b20c940a8873b0e061f9c30e4a4394661a3c521492980f224a284bc3f31f92409484b8fc90c863e6c74c8347008245a40b850979d3240947cd8041232628f684b837a9477054c51d85e7068e1a948188fa71d463f44144804122d2464a51dca31147a4524256868f147545e625991498886400a7ffd01f08ae3f42526c4b31f91292635e856f0b8a15cc2ba85c32292054c8818a37149a3ffc256868f14913ffe8818a41146e1a9421c8e911ff63ffc7db8f8b0bd60a241b7871722cf33f427351498b8a170c35e856f220628dc2b98153149a45248b38a470a0211e4239810709be11242118a490172142c277923f0295459e8818a4d09d228dc8a484410a1a107c7ff8fb70a3602e422e91670f7d45c627e8e850a51452625684b31492291c895c50123b9446674783b11d05440e19586d4a12b13ec8254b97865a05d45cb451989f2146484e9050a10f09d48c6507f863217a48fd88e89f870d4c7d8c61b0e061f0a7bbc3450dc53ace2cf83a49d6317c48c54e778a1612bc28e4463965e190c2314e67863a0532477c1c111dd2d3e0198b4e8bf30cc42fc4b7383ee2dca3f0c03d0fc1129e2a384a6828f13b40a34d6d862e35b272bc321029d393609790869b43046c8954ae7895a12cc5734d879b0e237c25488dc9b0f12b425988f09af3057c88c4d6da206053a606c113181934de2b98d36872315f41c84be397c608926aac7bf0a3d317600c800f0199313e0e081b31ddd07e60fc85de946b290c51984a91469290e25984ad1485310e68f8c43189e317236dc32f0db534f618182fb053d1fb627787ec9a6f013c1c74d25862e053a68fcd1f1f860ed47f24c4f8766313a68fc3bb07823ec2606c451181933ee097910099b315c42ba829e992f15cc1c74c7b9c123e6415a8ec2987330e425784b513e530e64fb84a913f9307619792470db530667338eb1036630b260bc15d02be078a608cc1112092e1e0ae8b8698232ce4488417982f2015a607c9d31672263a2bdc57b2389303613b917081c7004400780e298130cb41504bf185460a841968182978b196423b4b95889e1a642504b8782be0772500cfd91ff20eec62a49cb8af20e2234dc9cb1402261416b897684fb0d0c34d827c96e301d402380a696cf2e143744b3396662dc45b381b5038230225b8cb33038606e46044b67981a06ec7264b3396662d9c0d881bd18112d9e76281b318712cce73b8e57036e3042581cb03166606d40e08c1c9667303c0dd8e5496073a4c62e81b31df52c065808ea91d66070c60b4b01960230bc0dc8c24960306ec0db8f1c92c741c45e2830e898f131c1a8495f92c6259c25c895e9537151c29d866e80ef05740b18a9a80df01dc037813e95cb18d45614add940a12d44fc4ac386322dc48aa4a9b8aaa150c5f8470595ba0c643824a0185c20b544e649cb92f2276c16c89c093773ac41578df493330cd44d048b7854218a444aca4f1a3d21e63ce85208ebf1bb41a8448b8a16122a3aec5530a921a8a328c65111291d6659c875911d11b762818b028d3f03142f5875d16711a2e06285eb1601198626b8d8701d9196e192871f208e2adc59980b925190a4632082908c63059c54d42bd857a355a316c56f20fd16566a88d530d7234a215fd2930b2a155a080c2bf0201131665780ef1aa910965618d2880f301e40aa440f80ee103c09a42dfa2f206142bd86d481d7010c69b407980f203ac141c33f212909fe008800f01c9086e2ba908c841f14543734205a0c2336203cc27f01d601e4107821302aa13140d7821d067e198440686d509a2140c2bf8d3d0dc901e60aa84c5035e03ac19f825f0cc217f403c86e50dc613444068b9524f210fc3af84250c5901e619f80eb098a06bc33085fd04be01e48bf8205172a2662102c0eb04be03a203cc27f098a06bc07583290cc2097c10e869b01d2196c03c853d0bae203414186d480f303ac12f833f098a) (ReplayFast.packedGroup 6 0x3a9401d82af0462164c1bd906d032d10a61d88559100e24ec3ff8ff4831b05442e285730ade15d42ce8fd11d460ec403981ab1fe21a5c403416b929a0542022c04502d6062c4ee4167851230ca022c6bd0b8615d42b9815102d6059c40581a91aea0b2416d82d503620634022912515ce3c0a0c6c1510ae61af49028a930d2e2ab42558fc9204a05a622e8dc082cf1af42ba857302a2059c2ac86a5031a1af42e1815102d6059c35281a90ae615d42ac8169223210a4022912514ce2b9c1d881b11ef910a62ba85732232481423c8aab05b625047be41a98b8645620b4ce991f9240947cd8041051205a20c6c72114920efc60a8c3d18de010416d816989ce33f40b94167831617142ba81fd031a10a413581510b8a15cc2b785750b86156435e86a502ce3d5c7988f1f03520ec40d88c311e7a3ad4535880682cf05a40b385eb03fe14d421c8f4f09663caa29ad235037a309c61984b386f61e2c273443989660dec21c87891eb61fc427344b39e2a32140d88043224a3aaa21cc3b106f61e243f884e71e82227c646442984d639ba1b9c07521a50b267418ea708ae3a620c6c18b0b8a15cc35e818d1ebe3db422b8f34831b07f4135416b82a2062c2e285730ade15d42e186bd15d61b742fc8b7d0da613fc0b5818d059245e41b982db08510dce552836f0bd609ac79842c985922a8c2f5826b1ec90b2616d8bae831b063452b82db059106360c68a6f14aa12cc16d8f9a831b0dbc0c682db149a296a0c6c36f08723dca0b5c16b14a229845318a5f09660dbc7e38f75051239f20b5c16b15322b440b3869e82d705ac2f58a9702ce10e4748416b82d60dbc54b8ad302ce12cc74a416b9f8a3a04259863082a3062c2e2856f0aea170c0a8816b159e28b457586dd0bf22df454a8acb14ba2b240878167018a17ac6b988cd18f905ae0a885c50ae615bc2e186bd02d628dc36e85f916fa28cc5038373146105ae35e85c30aea15bc2b981510b8a063416d8e7b0d4a1af42ac85c30aea15bc2b981510b8a063429a82db1f3605ac2b986bd0d4a3eb43db8f7c8a6b0b6c28b8f9b1f5a3df47d38e7b12d601040b383790f0e1e243ef87f10c8a14d42f783f30886425a214c1671cf239c422b8e74831b1564352842915d6163c51b82d50d2206322c7cf9b1f5a3df473d896b0082139c3c5837888532a8436e85f916fa2a7c5298a9d06e717ac1b9418d957a2bac5454151831617142b9856f0aea170c2ac86bd0b5e05444e88691031a286c76f82d51515063634885c30aea15bc2b985c5031627440c68a2305a23df47d38e7b0bce17a42c7418d8d22167435e85c30aea15bc2b985c5031627442ac82db1e4e3df47d68fa71cf60d7431d85e70bc6055c59b87830f96255c767818d085211fc55c4957974e1ff45599226885306cc2cc8c3d100e3e220a8ca690546041c5eb86c722522b2c27c832506e617a452e832d044e02e40a889570e6a1cec38e87030d1e2b34223850f0c3a1c8c21480f29dbf3df47d38e7b0bce17a4020925e94d30a8c0838d3d225229a419a83191dc935d64b58f9a94d335d453484ed206e39ae38f8adf8f7e0d4a55cc6910d1e2ae255dc4a915e129a655d8adf04ea0dcc77b85e914d135d628986e70c1233d48f3873a947745b4781496d9fd2126c3fe8e39055e3c0a4b5d0b51f5925362e185731299255638f8cf4929b3e6c2ce89391ef924ee2b985751d323a0c88c83bf100e305249cc3b1077e30f488a8f88925313ec239418b8316170c0a9893a831728ec35e85c30aea15bc494818b1272440c6ba894d02a625b24a6c4b3095a25a44b591290d2e253416989549aeb28ec35e85c30aea15bc494818b2206054c93381bd18c23b7c8128289129928ee0a98a3a92830ec47c28d9b08ae2502573ceeb07623b72563cc27076230a251dc6bd0b8615d42b78929031624e488180790d221a3c51d8a43095a2b9c563912905a62ab2521c441200528ee2e1893a92830a34555493b88823e4249cd10313cd202e524872108ae31bc75381bd1f591c868a48c4a89ab135460a81b1187913568dd8c4b07560ec4629446389be135423943739ffe40c2171cc5d24fd06a60de8e6a831715bc0c58f650aea15bc494818b1f2a31ac7868a431d45062e40585750ade167435e85590b8615cc2e2892908c63c342f487211476097c1f983470d4a24ec0c5914b05c639ec61e8041166e06cc3c681a91d9d0b8e1b98a73166e06f4913878918de0aa42c2828905c50dce60a8ea7165a00d40db878d1cbe06a638881a900b202420c5cf0d0d7a15642e185750ade15cc2e2892908c617a43908a3b1276202c12f83f31dbe290c49c8a731cbe3a9c22b818b06e60dec88c802d22ad062e1a386a50f1216140c5828b027a35d20c5c94103160b8a539c041036229cc788874908ae44ae86e837a927339ec7d6804108ae0dec3c686fd02e60a3409e8da290173c3435e85590b8615d42b785730b8a24a423185e90e4228ec0a9825f07e601e449c84b3229624ec8a28a4306ba0ec409e813b14ce461c44f9157005a0dec3c686fd101639ec7d68da3051a05ca405ca731bb233c472f8c7f1d4e35d40348159051603e44054a7382e606c41448f1094cf446477581b11f1124e62e186bd0ab215d42b785730b8a24a42318f0d0e4228ec1f986a5127224ec533845708b2))) (q (q (ReplayFast.packedGroup 6 0x14c2c8869f051215ac8c987470e921fc4387808f01de038c1158193166a14c47b38fe881c703ec1dc80e31a8503ee0718d50815b002c8cd84990d4a1af40188439035e1914063822d0812191c2ce84550dda041c017805f02b20ebc31888270b220a242b5919323861d043a382ab055a0abc2c287f105d2139c32586c7063214dc311834f0eee03ec37580ad0ed91bb622a802f0d7a191c21c81af00621a94825869f05161c4c29585310c961fd437e86ec8e2700bc02f81af22f6064c1158715077238a4389808f01de40246a14715805e06bc71c8713011e03bc8048d508e2700bc0d7870b0e1343e4376d1930b22075c318469f9b820ee46d8449999560ee464f422d875e10f2063cf0307723baa005c6bd0c8e1a940228031087219148cd81af075e16746308beb1846314c61b88270b220a242b580390d2e05c415482ab055a0abc3a087450e8e301c3bf87150e4e16143f88b3505d210f4583800b045a0c5c8db400b881631ac0ff83fd07e608ac5828bf500162fec029838f08d21264804400b8072116c46784e700162ca437680c68d2f1d34768464583a607443224647a04a31bc1dc8ff48c8b30dc318cf4507723d7a313cc5b20060ee47f14591982a3a641dc8e8e8b1f46ec0db81b11829062e0c58fe289ab0a1c1448dc8897f0a24259c45b143d0b267af82c91e8910e6022859d16c910ae1df8f5e86eb3ed41df8fe886170c2c63083b51f910c2e1d883b918950b261d88f348317400c1c984d482d7446474c415187d61082048c1b11d7501766a5842b201d00c60a880310b3a0dd2018c05d075e054435e8fad1f3601140d7816b00a6015402780491b4639ec61e87e107721d247c4870f093602440188e0e82d706bc1d7859d02d630f41dc8f911f1246641859187193202447d38d29005e016c047870b21f205bc2c7416b83b63c9a02ec05d187a05ac0a8805d187a20a47c480451f361af47d683d50592167435285cf03a63b3c2cc915a80bb05442ce84b31932017421c91a280bb3e6c0c58e0f00ba3e2424281510d7a3eb402286a50e1a43bc25f82c907a23e42259c4b302a101760a8805d096602460428425230e3e4202ec151010a062c70783c71d6e460c1f9805d008a16747c891990616461c64c8fa71a5200bc05580910e161c4c06381ff0b1f39ec4138f268a6b412c1d242c988aa116c1c780531b45062e0a8818b1f120f1c24d418b8592062c76742c9858a0744793418b82a21674164870b0e1243e43bf8cd703163264259d19b1f21062e79381510b3a062c21cc1af06eb1b247c8418b831611fc7688b35055208ac8048d2908563e447d483d1163e209c7d3816f1cf50b260308f912336326401786c9035e0252026c1d7009906a61088b2482a33c9c0a88f90809b084402641519efa3e6c35e8fad035230f4596878d0e2200d40a880450b3a0b242e781af03a23d3476742c99efa3e6c35e8fad035230f4596878921de05444b580450d4a0f2c2e48f89097e30f40308b2d0f1a1c443c490ef0f061dfc2428e0f058a3b3c2cc82c91cf610e461e803506ea024428b84b3009a060c2128011233912ce108842501d2097c0aa443987e6130c28b843e859306cc313819303fa41220d4c0450b3a3c9c7c8818d87ae43320c5c59919fd05ae09d8e0e82a33df47cd859d075e24e2022c57302a205ac0c680451f120ec47be4045831a06a421c816b010201140a8818b0b8a15cc2ba85590d7a1674352911904d209ac11581fd09660ec4020871705923fd2259cfb51faa0a240b687410e8e1dfc2c28b3505ca12cc76e44d59f820ec47f144b3855245b20d4c16b010205442b9856f035212ca21cc16b02a215cc2b7818d087212ce7e883b11fe110e60c6816b008a05442b985750ab21af435291191e6a0ec40208f891fea464c164c2c908ae1d242f3912a8853192c298917a831b167404085c3222905ae04081a91fd23e6c35e90250aea17140c58045010216742b98fc902d61d043bf86a51ebe3a6402082690456470c59a82a9147505ae35e85750ae601147e4816b1d32010479391931eb505ae2ba85730b8a062c0228fc904d607f438b8e98810315cc0408fc9010231842e1815101023e6c02285c50aea1af401a83b50d4a3a6481291c3055225b2040c04502a217142b9856f0aea170c2ac86bd0d4a02040b5818d18de305461e82c98082115c14491672325063635e85590b8615d42b985c502a201142b78081189605ae1dc83bf1d063f547be86a500660a240b891c30e821d1c154877f0fe2191c2988fb509361ff476e917b1c3102060408c6b077e3f42040c6a501020ee41df8f7d1f6a3f54741849b006638648e182a9055e1ff476e40818bd2179c60a8c6f1896115c38b8041147901160a885c50ae615d42e1859d02d601143908a49077e0ec426a8c150d2e06c48dd8c53010206aa022c6bd0ade15cc022818d1f920d740b585c50aea15642ce8e99204a407c0ab81b100820a242f385e30bd23d7c7818173223a45b43a0874920421a5c86e880706f63fa431c85910f9506360b585c50ae615d42ce818d1d0606c479a8edd19da44748b68d351fa61a5c403842b1f690636022818d0bd2179c0b581510b8a15cc2ba85c30ab21af42ce83b1228a10a434b916d14ce29cc72f849b00ea227c8c3910f059231fc6788dd900d2) (ReplayFast.packedGroup 6 0x191c0ad803b0a0211ea0adc36506d611ca06ec36706d649aa01dc4f906a6192c43482e506b60da41b287bd0f7e1f0c3e48761215e1c7c823869f0e3a1c0c67a8ab720a249c408380b9007618d42b485e10f061e349288423102e135c41787b90bc602ec28688a70b62037431d862511822e5c449815b01be183c11980f5037618720adc8a7064a1b1c45a815b045a415c3b988d5066a232a06ec56909021f2c455860b01ba0e6c21a45b1902e0d6c31b87cb0c1616c2325c2e50c961efc389c71f208e2adc1fa92708c9713e41a9452d86ce0dac935887488f700a400f8017004a1c4c47342e58b760c9427c8029003e005c1b2802508f60b9432587bf06a6239c41a83e714ca132e06091d485cb11ec26585bb05ca23ca23dc4cb0b76218c27c836b08f64144408873d0f3a33d408391fd06a623ca23dc74d10c6132c23d85bb064a13e42a48541003e0da41b286350a5a23cc417850d06a61ee40a387bf114e1c7c55b80b90bc2108c26b86fd11263cd47be86c514ee06344608c4b236206dc76e452d8a0214b237ec36706ca172405283de899716ec27c920f0e12143428f87bf0e3e411c67a905108b60d947e442e585ca239223dc5bb09f21c9c26585bb0e4e11ec05c87670dfa0d9419284f90a1a147c3df904724e247642f0841f0c96239237ec4f906ca23ac37e841e8ecf16ec1728726899739ac55b42e5864a13e41728b5f0bce132c1fb45198c7a146237ec5e124e220443ce83528a0f183c834447b8b761c9c19284f906d20d945dd850720c2142428f87bf0e3e411c23d8ab724e202e42f084230dfa47644178a6511c9141e2dd872709f21b2c2a0855306ca3f2428386fd0a0219bc47b8fd508b60d4c84f8cf48dfb20dc00b8365004a033c47580c11939141e1b285bb0e4e13e436585070c962b7a283c3651f9212d426885410aa6009433785070dfa20bc7ea841124921adc09d919d084916ee3a685270b751d361b28fc08e4f23f427c86cb0a82154c1b288350e12087490787b50ce223cc40884790e7a46ba318c4370c611c86286851c8e2b02942e6463189fa18c2389d07510691c2641a821d11891bf647884af11ed192e38f904716f633d2239c64b08e51bb683b92708d3f1c7c8238cf508ba4142323c36506d613ec323864ba37e11d2323c36506d624a2322c51320c111ee1b2836b0e3e411c67a9051020e18d423d463186d20d94925841d0bc2189e05c8f008c47115c22c8e228b770d945dd852520c116461b3836507723eba2c2c45d06f514d67ae84891be914c61eb85d0811f03bc047452f864617a427686ce845b097c116403b8aca00ea23bc47523ea11da273c6b5238512667a481bf1e3112561ea85730f9d110e2d487c486970c941a5443987924382215c13b020910a672d9085085500ee01d842888571acc662414b8e7e052a214c3f506ed10261e0910486eb468421b91a886e7413438b430b80e6011c0e580a685d315f484a42e58bce051a164c58d0b750ab62ba81d704260602155c3230bd2051a116c3291af5064e1a08b6682e70cbc27f920a818f0b5c90a40ad807a15ac0b9400b80621af435283af087206bc00580ad018e07640e98ef91dba3c447818e5f0ad2115c57380412326201c3a3874908fe43bc86e84bd06f6145c1f98442818f002c11680ad0872031c0c981d11e060efc611422d86160dd4629419388720ebc00580ad018e10ac0b5ce531845031e76e81d11e6902b635286bd006210e400581af075e16740568fd51e6a076c413830b18963a0c7da80330936470c1578e18815b1a9435e80310872002c05683af077e0ec4063849b18a6076c16440c78d4a1af40188439001602b41df816b018e07640eb8c3682d71a9435e80310872002c05683b1077e3fd4808837318dd031e35286bd006210e400580ad076206bc22b80c702d638a407dc28901c5031e35286bd006210e400580ad08ae0efc0d780c70512038c60381db1c01031e1d7859d222a3052056c1af075e16747e49025015a0c2c6308fe9006a126c71c82af0856470c4138e98815b076c7af400b8872002c0568ef903a643d431340ad801610e40d783af0062011435e80ad0c4e01240ec838f212e404422a86a501c604ec71740ad80162f4435e800b202202b41d7849b1c5e10e40d78031008a16743528e9102ba468487b845501c60a2c6dd83a506ca1a2424a80c70aad038e15782e50ece038c3bf852e815b00c400583af093638bc1578439035e011435282890ad602b41c7845505ca038e3b487670fde1dfc21440c787d611a2056c02d2385002e063800b075e126c21c81af00621af42ce86a5015a2fa45b090f51712038c93e8b0481c70abc01791c31732209c5ba40ad875e002c056800b075e16743c740c78016466c06390f51901031e8cd8031075e002c24d8c7916421af46598439035e1a9415780ad005a01548e18c7e815b00e402286bd0b3a0e3c1c6840907fa11a429a4039892a477a005d19b0872002c0ed8c8f001610e40ed86451d76002c21c81d903b602b401c8e6e815b002c21c81db0d7a00c40d780ad1eda1a948e182af17e502b621c81d903b639ba005c6bd006210e48cd81af0c8e002c24c802f015a1c243a740ad8016466c24c86a50d7a01140188439035e191406386910159031e01780c700be191c1d7838f2342)) (q (ReplayFast.packedGroup 6 0x17606181530f6e17f421f805c8317030c239801f004a039437a40c3903a030c41f818b02a611ec0fd85b7247a22ba0fdc18b0a92150406185cd24ba32b405f88448317054c06e847a830f070c0df8c1481ab37e43f681b1183d030e0618153083a1da419580250a9e062c0fd80c302a611ec2398541002e0cfc37380d101aa134426e8509092e3bfc89d86d9014a061c2f081e30b5e187c3f4879d04ad107637e844084af13bc28f418b803e098419e8473004a2f9c17f825681ab11cc19f86e70eba034619f86e28187107406a85490a8203442e7818b0fe2034406181db1e95030e1b2818b0fe23eec1b38fdd01aa31641da80c28fe3153c2a0860281a3153c2a08603031603541b383651fba3eec80283b30187236c4508017004a0344061882a831703540c588a10bd6236a06ac36506ce0f641b2836707b62c8c748854f0a82180c06a471383fe3d2a06ac01706ca009480680d50e261fc465340e78182322202ec025003e039c239836700ba3f8a3facc5b03663be23f8c1ff11491fbe42680df10391fb675481b51e39191627f86448fcf07bc1a2854f0a820ca412f82250fc217fa3e7cfb10a4111ce239808902a911ce3b4808908f613bc2398609065611b42f08fc28d170c843454473811210fc044847b01ba11cc3e747e186560d623e7c08908f603740c588e10f9e00ec4718bd12006418425a850311b91f3e044847b01ba062c470851511be1c5625790028c3313bc1a9447386ce0d94239451b8bd62d4a20ec54f0a820da41b2925d083a107c282860088e70f6c2a4854106ce0d9438a83d8845b0c645af40dd81ba1da4116847309de18643e1851b095221ba30cc0dd0ed21f3c116847309de1c0c30c865f10de214c254923f2145037606e88748c330cac36291030dae16bc2f084d10fce18623e7c76908e621bc3b4847309de062c06e83650f9e237c6c388d30a16147c7e487bf0e3e428c81b87e111791f3e3b484ef01ba1fb446b87cf0fde1c7c3df822d0a3d1fbe1b290a3206e230c22d84590cbe3f523f6c4a90f9d1f8622e865f20491f3e37e87690a2e3d7c13585fd087e400a3dbc03b11711d2e3a5834c8f1b0cdc1a7478b86621b62209c51506ce0dac209478785ae0d42209c12f08251dce01d89008edb037c3f6475d8a2a1d723b4c03b110d1d9e19391fe8e9b1414731473d84ea0d0c8e9473586ca0dac28184748e4f2ba459d47139f820fd465346ed86760b1a34fc1750545182e84f85208a5b4784857873487ef1efc8238b2e845b1424285852c81db0d0c8ca40898dda062c34f860b045a13fc044854f0a820fdc1808b990db2178430180ed103e097458f858687ef0fdc34f46ed8d3e022437683d70d3e1bb421b801f0e260fdc8418a868e27005c69783f68ddb1a7c11684ff0112062c2a485410052005c21e85cb08e605cc2fe88dd117a2284322811d24ba043c05f8b088d3f08b4325c4ff0c8f144c294422d8c8e062c11688388c8f062c04486470a26153c2a08017004a14a427e85ff019e192c47188db0bce0304652464b802e00940c580890c8e144c29484fd019e13ec1b3836507b608b447688fb0182326c6508459027a31da323c01f07ee420c4318017004a0f5c21b80cf150d02261b283670c8e0f6429383df0c960fdc18086d90112029441f464b86ca0d9c32383d9086e0f7c012911b007623b441c80c116420fda323c18b10c5182e21b882a8a6b14d479c45b18a22127a240c03b11b1062e2d884810dda191c1b283af0316192c79544818b620ebc2a4854106ce0ec41de86ed0c161202325c5490a824332323c36706ca3ebc1db8fb88b63062c1b2864b0d3e1bb42d886468e13144429446ed8c961c241d786ec8e13062c1b3836524fa2eca34fc3670316192c34f8ee1039e3ce234fc3671f020d9c34f8e870c96062c79c81db1fca04ec09e8e1d1b563eac8268cc88ddb0fdc220469f86ce192c0c581d51e71192e00b801f075e029c0c546479f6e0ecc7fc463190f22042172cf2d076a3ce20c5c3af03160b92312cd1f07720f0c1df8fb28c47145427245bb87620edc62244738cba16ea172c47305c916ee1b2836b2545037628a80dc8317062c220447b80f220d20c5c365031611cc23d83b107722bdc1fb4591877a314223dc18b08e60d9c23d8af907ed11ee0c5847306ca0d9c93083f68317062c17283f786d20dac1fb42e598aa0d9c1b28fb7076a3f620c5c36706ca498457e403b80760b942dd836703162f641d88bc683170d9c1b4836506d6062c1fbc5270a4a1392172c2e507ee164423d803b0c1711cc1b383651f5e0ef47ed81db1e6d11ee01d847306ca0ec41db8fb903b63caa239c47b06ce0d9423945918b220fdc172803b06ce3f641da83b318aa3fe42d8c1db1e8d16461b282e51f6d0fde01d83af003e005c05383f68903173c7ed43f785ca00ec1b3836507ee3154239cc41076231321fbc2e5007611cc1fb87bf0a4211ee1df859087ef00ec1b2871f208e0fdc55b92710172178420f8891011a20b2239c03b112e023441a43f780760d9438985911f6d0e6e3768cf486b709d4196920085cb424c01d415b89f20fdc938403b8076056c11688f3241e1c22116c8630c62056c172835b0736188c116439b8a4e400a1adc2e506b6188c5ec864486b7218c318815b045b239483a882e82b7) (ReplayFast.packedGroup 6 0x5cc18f407782c20574195821f0315009e148871f05e6469a00ec02700ee00740b1888303be2d2442a429f82be058c19982c710a9077e27c85430aaa19c418b834f15861de4450871f115101de0af801d004e01dc17d8cfb10aa057444184f9062e0d3c3fb8ac2804f0074288868f07f5007600e8883004e21ec27c831706a21de482391d70cb61b32013c87b09f20b8416e8027053e07f40ef888b111b0cdc83f41df868e152c2a1815f02ba099c0ef429f90860a7c4274027804e210c455888d053f0cb414f48ab8a96150c0af815d04ba077a013c7b9103100762898883063e009c00e8a83026a215418b88ab027e041c77248ab89f2057409e8ae505451fde31a87790fee0a8a39bc1070e6d196e31a815d10d6442432d4855866a2152454ccf5020e425244dcd651c6a0a346e9483190ca20c442f48698a96150c0af815d03be48342e48b87035e04f409d815f10d21af47938e011ebe3aec7b78d97090e376a434c15d05461b040ae8031001622ec26a8e6e8123057c0ae8e6f01223c9a0c5c33f0315196e43d863f109d01de0b1815d053a046c03b429f82c605748e0829e831705840b1865b0656062a32dc8ab0cb622c427c83271136057443488ad063e22a44528ade90d322c419385430aaa1a944348671064e226c0ae8e231f5a3a9c08384d48cb7196c7ef8c8f02ba07fc73748ab82c2058c0c548a1914223fc464864111f1228645088bf0c7a231a453ce6d1d7206cc61948a18c7e190c47a465b8aa2150c3008f6487f715442a586e511421b8218fc15307f60c7c441436985a2196c845431f909e216c18f815d0cf2229442a877906d12296823871f063e29dc8e546ed82be058c37648a1868a1852448c4fb0a5121c621b852887f7213c40c815310b6227c448854b003a0fec43285fd108602fc6418c9504ce10dc1a2922d10be437c438839519250fee00a80270182416427b83e70e761e6c1fd85e10dba21ac08e810f18e9227e00a8023019a17f432648979bae3a3474348919122213a449c0a52321224633c815310aa0b4442d488796120a1c585487f8cba412a43cc515251d21d60af815d10ea0a1c5a882af16c521d65a182af167d07ee12e81fa90df0a1c65c8cc890d3226c31f88b090c70bec1634859817e2222429c69d0f592136168929c908b19ac8b9483f8332344a28cc4b50a3120e607a82ef0a3d20de2dd8c3e906b006400780ce906313ec1be90b109be11d2417c11b212920b619b87588a5b14b4532482b872a10d2414cd8f1abe12146c5482383ee3ac240fc5712155207617780f4902f10ec37246998d3a1a6423d480b817e081c92147ff86322f3a3fbc10712a91eb628a86e089c71c7c8238cf520ba1b3220dc51309fe1b9421d86e6848b00cc0d9805f251243ca106c217092a166c0ed85af0046058c00a8543031a091420d820d06ae107c188826b0662138a106c301041a0332271c86516da220a20dc16102c6008c18784d709c6022c20d911b0f5a2192324c0791061085e24a859b03b615bc0c68216848b091419f82688813028c04e802a842f175c58f8345228215bc10b84090bfe1af432786e5094a137483845ff8dae134426b86e520e2165210bc5ff0c02085c10c8cd520e2165437284d10c91102610b832b04d50b262af805f037610243ed82c88fe30a8c59292508fdf0cc48c785f90db217cc23d443b8b461b642eb843a8cf31a4433c47ed8b363b523f4c07b21cd1f9e2eb85a508f519de66682c10ced023e02d802f011d1f8634886c28f6f13a428e47738a22445a0c9c5d901660fc200bc01703251dae00b8c1c8ed3005c4b14651802e19423aec0171631129600b84a48e6b005c93246f9802e2ea20cdc01703351bd600b8b848c8b005c5d54595802e2572253c017094d155e00b8b12822b005c08a4553802e491a2a7c01723e1152600b8d2a8a83005c65f4481802e1be221dc017087511ee00b85568057005c0154473a1be15141f8441d8a2a1a3c3704413839246ca1b5c04907150da6168921486cf16346f3436593ce26cc90789e0869b16840e9916c85db01841dc913485d70c6c3bc427d942e286416b8a2083f707bc1a0818b97320c3a06ec33f23dd030e18482ff053902062e8859d0102173a044ca4b141a146c51f405d802e09f4252403b9ff632841fa8fb6802f2074044847b09de00ec00b82eb0f7e1c7c0a780b90ed20da41b280c1247221a43fb88448077030c43a805d01122bc423d4017802e022423d80c310ea142c02e84ef0075030e28a841300ba022423d80dd002e0d9c1b5849d093e19ec08f887f10b20cd416b85210f7a1f243b28707056e0bb41a6405d811211ec06e836706d621fc25784b510ea21bc28a849f0ed204dc39a403b862e1daa014c2e106a1005e00b81550052005c240402988e6161c32240258a261b8200fc3430dcd005e0a98025003e039400b847301861bd43f788230c1e352421f803b0bfa20e200bc15308f603740a980290ee6030c239801f002e00942fe80cf01ca10fc3f38d4100b900a606185490052007c00b802503f6062c863928b1af107ee23980c303f61a942a785490a82154c15f841d04c617343f78594883b11cc06181fb083a017237ec33f0fc110762a4854f0aa6150423980c303f60afc30787ef1a2d095e68d92991ed107ee19e825f20f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1b088730a162f6c8a747ad8de6221441987ad05e64a6c43f47ad8de62214419887d0f3e12bc28183fb10e51e8e286914e8de71b1c32ac83309de143437943f98f320fe22a8c4490a061454443924f0f461b5c32a88890f5a214c2a848898876192424e47a38a2a1e8a443c5150892140c36986d90cce1e8e17d83010c06493437346f38de63552240c57d071110be94d842f02a90ae628184810da50ade15b81b905711ce62a786e488c320cc851810f0e721e8c23048838d261a2415f47e586561b5a319c7e50ef5176622786328aa31b9c2c382fb0aa213942ec86d8906710bc03c8832847b186430187ad068a08f23cfc88310d910b61a9879f0859220e25a887c90ff21cc254886c88c30d741b184e908c110b61af83610a1a10b2178c319018d0a7e1b183610a3a0a7c3de82f10e450a7e1b18361053e0bdc8a743698a060da242ac3d51fc910be217885487f30d741b080c109ee0fe243dc2b51bbd187e1f582be89972fb42e544758c3a187c30485e11b2a11b2217c4cb10c210bc35285b508ea12dc258886d10e6205c42b8317018e1dec381861d206a1824915884a88eb0d741af901d1fd23bcc7e444318a22393a08ac11500560e1c23a442f90fa206c1af83610a262a0c42b831717aa1ddc857842f0a1e21cc20e922d0c120d1421880df109510be1af8361085e10b406f86092452212a438c3a521ce14ec007838c90d30e34298485b87160e24007917490b30e244e5857d0da520ee183830108351bc61a2841a8c4f0c6430786f0898f419416e84c68997189c21b881b10ce132c42a46278c4e192c442477d8e3e2dda313c62709fa191a313c83b10cd118e1be877d0c6a2ee423185e10c4e330a382c2d70e0921560a9885c90770d741b0815a89970d741b0905909ee132a418cc5d2489206627e88708fdf1a8425147e78bce49c20adc5e702b5091615a82448f8b3e9463381b71e151ed684f82c68de70d841b186f2828f0c940a3477d8a02388c828810710223d84891455d8aba20c23b5c25d15dd1d7620589ca802b0cfc195850500291cd661b81b71d751ca624384831c091bfe13a8c088deb07bc12d46a9860641ca0aec5e702b91a667028e0d09063822328c59d031a0114203428d851a1942342c6210d521a12328d15d02e10c7e2bb85d9057d005600a831e86d300541b443fb802a0fea301c0150c05193600a864c881300542044649802a1f9a30cc0150d3110ee00a843a8c0300543f7441b802a106a02ec01500b9110e00a8442802f005400b45ed802a1daa102c0150409165600a86508b1f00543ae44a5802a12922aac0150e69154e00a86f48aa3005485b454f802a16522a5c015162d045600a81148a8700542a94541802a153a27ac0150f89120600a854088f7005424042bf802a11ea015c015005502460348eda802b0afc00a809088e3116c1abc03d10a90afe00a886910750a4627684b90a1a1bfc3da42619cb2098478281b318c509860e081b5184108be2f48202841b1df43ce8618840713b466d41959f82402c1e08c5a8317163c7678e7b036630f20b0c1b11e15057e7d28ecf036a39ea0aec4f50ffd01de19187290bda080a011cbeb03fe31aa00ac01500ee220a00ec50d0555005640c820d03160054130885a802b007428b8155031601dc2a8854302be00540ae802306ae058412f819516ea2e2430080cd03622162106c01d068e0aea00ec64902a601dc00e885a832b2eb443d418b80ee062c00e8290831705540c5815f02ba0d541ab826302c21374373883b08e20654106822e831720642aa85430aa2152c15f826706aa0d5c0c58b3d20e121ee1aa835720e1216644488590bd232ba03bc077103121d60bb8f3e90d747cc91386e090cb01cc023857f22c9018e07c80630dd509ee13d922490bf15ac0198b4f051206f48da485581f2048a427c04522c5002e360800b0d89212628188438ae215bc36948178a2a205a389c713191120c60e191aa8b0b00fc2c245bb877216ea40bc12f250d1c2627d87088fef140c43f474b86522342376c33b1a2514c627d91dc880f076c29840ad851a02b20cdc3050335064e20381928ceb17d45c04671879a44420c7c159031d198618e90528cb70d148fb44a78aaa129a326c5150486208c34c46038a2a1a6437243fb8a2a0da6195833f063f205c37742f3867e48b214fc74b0a39058e13d81271ad505860b08163067e0c3a132c0c11e01077e18b83688317037c424407780ee0cc40ef833f0bfa4314838864d0cc22c84060888e80ef005401180cd03be0cac03b835520e219840c582611075062e03b8355065641c4330818b0a0a1b5c2a1815f002a0994179813d0276076c052829f0dda0c7c1fd86a525360e3c301865b10ea213a32dcb79168e2e945cd911f1745180e05f889c87f70a7c26e84e10a86155433a90c116362f4218fc15d161e221c42742f3a5262a1a0c5c5510a86062c0ef832b06aa41c426b860310190b1e18e8a64853f058c0ae90988317062c0efc15503be0a460a9885a843f424482c41df83be144c10f83330dce21ec304829106a21dec381861d0b5e16dc2da883b10be029460b429182c6057416e829f109e04dc84c421f913e077c2a5854310f60c5c85d834f10ca1de42fe871f108602fc57a8ca7029221ac21b81071062172c2da8cac83bf) (ReplayFast.packedGroup 6 0x221c1414603867e180a19dc33b196d221e2a382bb0a2e098c21f833f1982037412c853d10123be48058f910372261435c900280af04dc09d805707c9096607082588c8319044fc488588a2214243fd26f034a1fbe09787ee90fb15bc93a487389a23a12436c1c31855219e4c285b512f52186038807523c9217628a91e490af16840ee48538742020a428c515093d213e36283d902c20f823fac7f51d211f163e2845708b204f46dc47c59f7e04f422d8da48d271a4c02285ce82c301241c8415f82be05840dc81bf1cbd17a63e285e9187a06ec767484b909606fc0d88eee90973e340da8ec0852b0a54187416182c23a82422d1970939151e17982ba8a7f14fc2a385ce907b46142514833999a498a40dc5031089205e06f89a28ff70cb482f47f789a62daa3e6c11b24051f2e19a833712851ede02286c48f5b145c4af8a428d0f19b434347a38892127403f8e4e8f43167c25145ed8a0a17b23cfc63d15851dbe73590a28eb712943264739a3ae12d43184723a3b646fc901471189421274096910e8c87339c32189668a93050454243438a92032401542db85b60d0c49042db85b60b544a246338c6627da0f1c1e323520f7a099c0e10dcd04c6099813100551bee26991768c8725bc321894a8bbf177c15f46f9922612d448c46f78bf617d415f45498a9200aa32ad1ed0ca917a62f487c48de716f42e182be8dd7113c25042ef8a420bbc07b46d198b6352c0778ca68d93493433a4687870a46322a4c54921011a0e0c48ecc87cb04b41f2467b8606489206ed1f3244e0372319c6430c7a26f21f2c12900550d0e168892284bf145c00585fd05660d0c12f8b8a8687145c00585fd087e245477380e91a95009e16e802715e90ace4eb89150686055400585130bfa0acc1f2867b2452184c06b86090c221a0c15cc633057119ee48a89d70686002c0aa85fd05660f94378832f0cf61a0e1a889b905ba27f21f2c3e512290ace2fe851302e62df433c831705661a0c1a4867b171a1b7417d85f10e711a0e4dc82d1139119ee3bc871f132e2bd44f943e581d23b9c672434393d6002c0aa851313ae24541f286f124520cc430490590e761c0c1a189968c5f068437c43e5922a275c1f290ba8a7317e42a745378cea0afa18dc54f1eed08063ad8313066e07a4100831a801b03e400643ad800e0eb2006c1250e5e0032230c6870949114e317810308a50e1e30791e086c7213c2a743438bd6186a101c31d029d002e4ff820302a6002a150c6c10d8a194404041fb906a34b2090c38708f1002e101800b122a04844eb83630f72265c0f789fd098e0a8415989b904ea0cb458681fb0ef200a44c042a193fa131c27c831915861ffc1a786350c7a17843bc877b0e3e411c3ab8ab719ea02e408389b913e62d741968b9713c619ec113869b130216d40b292a082430d1433c922b237a18442a7804513ae0acc27c8ac30c6a1b12005c20313ae002c48a87b906320f941a789fd0ef2411c828863f0e3e13e40a681071a4a02e44dc8997208e49c42f090510c6a0482005c67905421a9418c8517122a0d3c3bc877b0e3e411c38e80e91dce49cc07a8d511a3633d482880bd000e116c25e82690c6a1ec40d7871100160252101c155068e080a150c3370685080e1018155122a01e43a582a087f30fe423042f78a6e147a106c71f17c1080e10689d70a7227ec48a8ee724e602e419284ed135627f428683530c1e080c08f87bd0bc227cc85782f68cf741448eb90650c6a27cc84389b88cab1d8c2114539922a0cfc03c82a122d603a47739273017226046a584410a7245fc3f08a830ce616f436484d109b63bc421145399a0e34a429c81b707ae2fd22f4c1c3243114e66948d070372354a29bc7bf0e3e471a106c3631229018e106838e8013002403143ad80120eb20c7c009031d0036004800c8a67002437d448d80121baa230c0090edd117e00487cc885f002429c442d80121f2a1fcc0090ded0e9e00483a687cb0cdc4d54363a0ea27aa1b0c4f10c861b421afc4fd086e191a1aec3d90b522e4a1a1c33514f908be191822e85ef260c1f2843285670cd44e442a189da0a844cb8509064617a4377860919b50a861558996853f0cc420d420d8026114a090c32d172e09a45f1411fa3b242749094009906613bc1b183610012047c439887f0a1612bc43e81210eee1c8c363842f110904864198009023e21cc2568861095e21f443f83f910ba0c5c0908857242a0b4416a8851107a199459541219066002408f8873095a2184257887d0d22048432a411f80120fe442e8833023e083443e845f0f3d083628a868f106613bc21686090c1e090c425412186ba0d7c5e48bbd078e1b0a08fc20d1065002641984ef06c60d8400488730542221436387a280130fe442e8317106613bc29b800906c614cc1af83610a162bc48a7829f0f7a1efc3e482f70f4e1c7c383848d091640dc08f867b0566215c090834323121cc442887fb21961a0a150c83309de0a8439083f910ba20cc3df87c90e3e1c1c81b81070fee21f422fc787102e215a150c86d08c221441978833054214343db42a187f22174660885708c2214441984ef06ba0d8c3df87c90e3e1e84383903708be1e1c083863510fa0a84181922c87f320cc37988850f5a214c28a801510ce14843df83f91035214e3d6883309de)) (q (ReplayFast.packedGroup 6 0x14e626991f88a6738ac2448fd8831717a48b7818a8a370c84277814c8a33145c1d78a42899b2c34496871f24862c3450744b5948e00745054433864e2f9a214c4ed0b6e12bc285867f05b2200c35d41e78b92079a00ac399057600541938323922a002c12f89970d1610a481e89ea802b005404e822f87e6034c28b843f194e030428d8904802b0aec1cc82f3002905fe48c8905122614341914015813a0054488876d1325005628a8015086613bc04e850d045e05fc28f448b89c61efa0bfc7bf089205fa22fc91b0c162672117c50d045e266c28c89948867027448d923d133910be2978986875b266c25a8994873303b44cf417f8a02138a076c2bb064e05fc1d6916b01da10cc276825f0a16145c4238907134241d428f8147134e1ef43df85e10bca178c3d3871f208e2c3455b8cf520a20c2413b80b9006e02ec08386350ff603a41a180590732433c4d443998952111c0858639073214cc2458681085d10ce0bf83ad0a7226c21d6c2bb075a05fa1f4d23b120d0eb6179898913561764483420b89da0eb20bfc9af02fe082c15d43ad8a3a0e1e36b87be8417241c19384ed0f72262412f84af1cee1efc3e0870104162c34131827512e62684139c5b70cfe0b6435d420f8f3a13aa0bfc2bb136209cc10789ab0a1626bc193833f0dfa135c4839241131217f413191cd02fe269c4b9908d018216dc7d28ea1037a0bba107c33f0a2a083c00a8609134e02743e785eb131109ce4d789b1095e12d44d5881b135107b6277850b0a3e1f0c381860d095e1c743de90af0f3a037c30783871cd21974834861d0c3610cc41580bb017a001c04a83ad0ab613341f4870b0fba117c2f786370cfa09cc0f642338466187430d8435017a156c0dd87f88abb157430e466989da051c28f85e10f7e1df47cb465d81be2074390464da08e1c7c1928ab719ea1b3c05c81070bc21fc230fc60f0f9d182e30592428be30b5c54641f183e242022f6c4a9247d1766285923a885307a421442538336094a08ac50102290b2e09382ca8b1f107c5bf83850c3d004e009800f026906de2c781b70372070c61041b79e0a06dc631458f9f3a30ec0dd8ec68aaf315c50083b71899154e029838c8a87317c80a81bb1df914162d182be89af135c26e876b0b0d132617e8862840f0c84103424d84ea33642e68f8f0b3a1bb20d0c5050aae1e9436d832f068a19a40d0420196fa2e3432e86dd05fa0bec12685f10a9e0afc371859b0d7d052638f8e5702921324100443b887617c42fb875b0c32195c2ec443b8a0a1b6c5b985ed0cd2184c32641a18cae10ec2528d13104606842a1443b8a0a10ec411855286370d145be831b0b1e0bf43d684a510460afa3d6c64f04990c6e2a2861306351e962f885f70aa51dae21d86e48be717140bb81e68227044c08b802a8a732bac32f85f30a721b0227bc4f920fd05ee0bd802a88370cbc20d44e3864a138a175c33705a209bc1758a02832313dc2f580c503222ce23b4c4f71a491d661c68011001e11ca39ecc430c4a20da152c5750549169e31f82dd151115ae347802487f30b546b6428d8ad60a321ccc39707320fe2076c67301da169c39e414b82961e922ffc60f0c3517e6196865f15d617e42f985fe8d2707d43494735866a271236bd0470a5d1ad62f586b48dab0c54189892e8d6b0c543ac82f5040d1a4e1a08cf88cf72ec448d4677818a2412117c60f045d15262a4802a840f2ce406282068c6318c429743238646047a2d3c5a71b0913ae28684ea82431a4c2e841198232048232ac3c910a9072e0e5886488a31ae4228425f813a097a311c1ef0ed5161635e881e8aaf0d0441f45478ad21612273c57d0ced11460df886e824700f409144298642202a208c1bf09cd10061de842887df0cdc19a8a7a86cf0cdc4d342cd865e150c36b42c9854a17845aa4283866e23a213dc335066e29fa0fcc3ef03f109661e082c8813b0aec19488d1013901ee1f2807b093d082e823820a8437167c24e40dd8d5e406205bc5e712d1027610d82bb0506027419482f30a2a0cfc43f86e701d2096429e81f30bb642341ac890301ba057c43080470422155c0c280b70ed1086e141887f0435091639a8f2684370aec194833f0506145437382590a7a07cc1ac82f3211a176c074809d120603740af8211008e1eb405b8185181a1022106cdbd03723602105d1eb041906968518908825f1a8409782cc81c3165c122409d85761d2c074820b06ce0aec07081a50652028c04e813b027a0d0c33d8358834b03a4070828304160aec19485171a123d4c06580c9080210448a883e50882069442983430282114431140e186ce0aec141820b0bfa151c10d80e9014602741a18c0d0252038409e8451010a480c13d84ef06a6181c5c787c30e3a03dc05c86b5079a101c24f815f09a2136c32a46b59b76400c7c88e6520220d56145845b151d086e1b382bb0506082c2fe854701c20d5406eccc101ba17a410d818a81c3261428a833f0dca1b9c070853d10121ad43e68d7723b51ad64bf90ab096a409480e86b51f350d9e28b84410a8e0a0c2e8900b01d2352c43385b70b72037c540429583720d9a141d16b0575082e15d8283243905fe13183290426082c14a880d0daa0c3c0bf817b24ed0b7e06f89ae852b084c105829505bd221e0c38c66852b0a5436a42838576) (ReplayFast.packedGroup 6 0x6ac285800b247a246c391810a835748ec155891a8347047c0c782bb09de0da426c8509045e48ec28f89110f7e47f438f81a2831f06ac15d818f00160bcc0e481eb13ce082e3dc890e83d712e4318845e831f142c91d890f095a063a0e4c9190f7228120d5c2bb0656047c2818369092e14241fd929b002a06ac0e48be707d21c5419141c98656174490881c90b6a402a0e4c9b312f6488c4f2411f839226540e48015023e262a0e4d23d122648f400a81c883d31a3436141c989d239ac0d2418f8416246a0c5c3371361061e1fb8aba82ab0d143489054823f13bc3b74113a00a3ee41fa8ca2821719ec4884077828601da072cad1021e2a5a068c11d028211ba04cc0d32006329c257896480ef140427283ed022901462d490d4803b37cc7a384851e6d005e7169001090a3f8200ac4ef0502005c00a80ed0132039402880d10952042c1408017002a0344256805101ca03b404c81e9003a142c08d86652252059403b8337022501de4ee89d100ee2d5c4e9410b93f222344ea40d180a20394140801701da026400a850b0a3a1efc3e490470e0e0a0c068405181ca0264140801d002e005428580ed0e9a042c28e8abb095a0142085c7bf0f921c7c3838283181d039619380990502007400b8015067e0d6407284a9030e48f448940e58502005c00a801d01ca0264285851d070e490448d40998a2e05541408017120a007400a8327067e0d64072899d021612b4254899101322652085c281002e0c94363801d002a142c076851d0f7e1c7c8239051161a2f7455b8cf524e218d42b1826d131a02f405d810706720a8c17c81eb0316047c4ca86390216063c781418b839245fa0c3c6652252047e4d68da0813319945958da080a3197c19785bb0e9a398c57586c509a2026437383031a7a01446708acb105a2b6a072ce6309a21d34575865f0d8a026437740d18a5e277200ec281002e034400a818b0039034606b8281002e0054285847f01a230e4072832124822464489811f123503461978281002e0054285847f01da30e457887bf0e3e00749208c1108da178430f401d8502005c00a80ed1082266c0f68904802f145c667851701a2005c0c38da1086600720c5c50b031606ae91d8918831713bc2578e7708be37f43df4187a53605520bfc335139d00764c7801d13b9044e18a8a2881a303440898017802e0aea089c3450cbe398c18d8aeb09a2438c37340d181a2044c48241178052261a089c01d123603460688113247a0aec4ca84a905e6265a089c2bb08be48f44ca85210f7e1c7c8238cf520a2041c22e8635054610cc5928fc881a3034491e83ac802f10cc00b40e5932a267439c899a802f005c08b80e50236495c335857b0545039607286f901ca005c08b832f0226240c48c817f121503960728017010a0eb405f8e4b248503960728017022e0214177843b011105fe16c8f9a81cb005c04284ef01ca02fc17740e5932e25c44cd8e770f821f2438087070052263c07282731319045e08b817f030e062c0d5800b123624645d884b912221f3448741ab822e05fc25789188317061c08d811709de05fc49f893d064a12bc25c8cf7001624cc31a87cd0d9a24d41078810822f48f40c384ef133a045c56f40e5864e039400b418782fe2b7400e83ac82ff061c0bf84ef123624145d8891103161efc390418ba08e481c326417f82fe061e22f84ef01a2045c3df8520822f1c7c8238ab720a2022431a864c822709d4037921e81a3034422f40e584ea4952068c63113361ce44ca4089818202fc4c940838ffa18340d5407d80fa221c61e407d80fa413c73d407d837a061c750406f84ea067c33e8112802f0d1428b8f51002e01f40aa86fd046e01bc08b81370316020c21d921d01a610fc93c86d11cca248a041c137068a135c0688b9d0e3208ec37784d10fca0b3414b85a903ea08e4041406f80fa145c00b8155068a3d4426b86fd01a204fc12a920900de10ec21f80892016400c35c8f9080df0d140098b9d23d208ec184827700de04d203ec0e5022e046c00b85171ea20d1403e824d046e062a03ec65d096a1ce403e40e58576005c28b8f5101ca093412ac3450679093615d85171ea2435a072c5170cba01f439c84b501ca002c224824d243a1844301424d8cda4814343843f1a7d0396257842e80fb1434495923b141901be037807c802f145c7a88275033e19f408991ff149e005c32b84a502aa1bbc06884dd0c89005e28b8275033e3d4433e8113149e47fc764800b0a160aec12680170cb21294072829904aa161c32d4255894a0d145cc862f04a90a6627784cd1aa9005e1268ec90016142c13a819f0cfa044c8a68b2523fe005c54d90bd07be164414c851706750cf611b92090bd1034619e80d10dca184c30884d1059908de12082370c16161c5cf433b88820cea217c50b09de14743df9047085d0cee31b8f90802f09d41938a4f068222dc44a8d13101e153419d824109ba005a33ec1430d251976507923d12590a6651a89252482281a14bc299052d196e6ab85e88c6f21b47a4451b9c5e404c2439002810704f404181128347041c28d40838346020a312c7fd22da18362d584a284770d14252823b173d182e120865a8bb33c5c61481c31e7505fe0bf891a885f10bc4b845bb865e2e322c8cc430e7a18942dd85908b6f400c71784851fc5))) (q (q (ReplayFast.packedGroup 6 0x428c83b836084a70d14252825282930c4c05f814885f33c5c2428dec85df0bbc43442f78b2643fa177c53100a64252176cc6b0c2e31b2172caa705a22b02136c45904d90b6e0248eb685930cb456187ff0c6a0b22169ce91189e485c60d42cd8aae28041e183b91fb508f6926823c85971ca47c342c78906121471f42bd9d9606d410142bb85f6416a0d1c1a303e7134c32341338a260c140f781f3026646f2155c3a523be169401242998cca425214bc297158e30b214bc2e5077e0ee47944291886e069a0b1c14102c60af4165428f8fc649c20bdc6b9047104c60bd8130851b3bac6f584891e250a169368af280f7050426e84e1028601ec015427b8cc61edc360427787aa01241c742298b5a08a2139c6b904bd02b622d80ad21f60912091c45b024509b61de8781211e095200ac01505d9097e00a8b4a84ab005425d4245802a12f211dc015098108e600a84c2846b00544fa4233802a245a0fdc01512c106662f981a482ab05540cc81fb036a382c2428f82843b06fc0dc8e5c84073c1c74e81b11f4107ee75f84851bb906667c981b51d85055673a8dcf1ce501760cc81fb250a09740aa8b8310fa01720aac25d03f64a1410e887d04060bf42cd81550b9508760fd928504ba080c17e8a9083f707ec311420383de4a5483740f38d4203ca0e6c6092455071e34e90d8834f13fc2944181834e06042e1835f038e244448d862702a624320e3c1a5120d069e0c086790b7a17242e181a506be05cc0e3847b04761b5416d87cb06921de438f8c10830319e42de85c90b8606940d3835f039a080c0b981c708f6192c13580d303020f5c40b80e918e620940f642038406073433c85bd0b92170c0d281a702a603a42e482691422205c6798d0f07ae2762101c203039a19e42de85c90b8606940d3815301d209a44bc8817176d080e2e181a50cf226840e6835f0b8617240d280e90cf2080c19f89c08407037c0d286790a261b9c886815304d22ad455785e71a2907b605f80c11411073633c85bd0b92170c0d281a7068e09a40e68f5307ae09120e6c5c3034a17241a382690cf20d7c2de81cd191e034c0e381ed217641d413d41ed862e29041f78d01156d07362e181a50cf20d7c2de85c903da03041f781cc83db170c0d2867906be0c5c2e485af03da03041f78a13069e1dec381903483db0d7c2e489270b8606942e487e710261c1c594891e834b06940d541cda17602fc5208a09038f13fc30041ab868a46f20d2c4612455067e2ba81cc831f15d40ec85ce830f131c4f3417b82f626dc31e89be82f718fc32041659e461ac47b540dd82ca03743578fa10d6240aa0b2c6350d561abc80d86b71f45053620691ac828f3c6c78e8f15077a005478d8f1d1e2a36243c08459214d04c63198a0480f3005403c4109802a087448b4095875e0252079c131094103b61968175033a1bdc79f406f865a19f40378275229a067c0bd40bd8472244a04ec91b01be26c2043c3eb0c31005615d80150e9602f404e8399010e0cac19f835909de005413185f90a1a03a40f68908813b03b404e8517010e02f494d84ef050200548b581ab01d210fc10181a4817b02f4076c25f002902f604e851701d210fc6a5871501770b7c48c409d810e17f40c74087802a03cc0a6809d0016241c1cc818701da13b428582f722d6147c0a387bf0f86178c2f2871f208e29dc4528757156e33d482886610ec602f405d8107021218d431d8f7d08f20dec50a88b30f0610b424685b3010e071a0a6c01501e6059407484ed013a002c28583250a3e1efc38f9047029a414428f87c30e061ef485780df0c1e20e4694855d086907b628f87bd0ec225d406f860f107208d4694416589da0274005850b064a051c28f860f0bc21efc3e1871f208e1c0c55b814d20a202e4083863502ca24243b38b971216240c214861d123216bc3624165813a002c28584ed0a3e1efc82390510c6a0c9438f814d050229dc3308285034a45ac0b28e7a81e726c400a809d001607f4285891b01be13bc41c851f0f7a1f0c4408761215e1c74381860f03da08cc079424da46204fa11dc9310322256211cc0df1351080e28582031342269c4d48973058e0f9c22382d30e7e2e842674203863a08e406f82031a420304169897c8473271406f860f0a5906ae8b5867315061a4426881ab101a1fb43614203a076080a117c6110aaa0d8c36041a589de142c48985ed0349059618e828102ca1d8c5b4822e846f0c4c90a422f851e399a107c191131d07c686881e483d7003c8634127824e39820d5c6910fc236a42de860083471a3c388841c822b14542248879025204b403bc0770229047e06481f0804f0c5c013410b89e21e7a04cc03d051900560858015034626744c990751209005608f850303460aec085801507f602645368a59122a1ed427540998576047c94d81a30a2e10fc04c41a3831e068c277811f0a02042c4ce89910e460df4005850b0a3e19a4245418f8346047c08581ab09de00544c5899713220c741a9818f240506ae15d811f034613bc08580150a16147c3df871f0a02262c4c88e6706d20df408391428347042c0d581a3002a262c4ce82911335068e0d181ab023e140415d810b07f6146425c8a748357047c15d929b035507263898e9083570bcc00581a3895a14620c7c7370f7d042e08f81a3031e) (ReplayFast.packedGroup 6 0x3c61528474817f02fc078899509f20c5c04680f502c6066412e81ef033a053c052809b0172437c83189b7098e27dc04e8f45030e27ca07ac91313522ca43bd871d017a03d2078c91316b203c40b180bc817f244c27c8085033226a405f9041132902fe042819913520cdc18b8d01010a06644d48337122613e418b808d19ea053c08380b901de02fc4fb85a7136e05d416440bf833208d405f89e90cf202741af813f201227cc14e81871a850666489823509f20c5c04687b9132a09740f78163029e02e483189b7098e06644fb4163811a1b2c11a89130f72265412e84f9062e1c7c39f877910260d3c3679155066a178431a89c70e4e19e409840bf9226416439f881304590236489897f06de275418b808d253e27a405f899506d20d443bd87570e061d7c06c80bd03de0d140b183270c3a1a0c0e2416386be08d2046c97f046a244c046816313f241d41af89e882c708d428980bf132a0dbc4bf8913053e15041a28947138e21ac4d48269234902fe489897f06de275411a8369017e02341af89e90bd6058a05fc1fd06de275418a826b122608d405f851312fe0da461b8913046a021494f8c8313d22064171436f82a608d21b4c23505aa0b844e3867913ed01be1a0806e86cb0a947fc43638c5214121b0c5a309e90d662fb857f0da50d4e48990bb13d10d2e06089d2869324344e9907513b905060a1814108110cfe024838b09f611da19ece931d120adc73f433b9fee409c15b8fd681270ebc0494255875e095211dc3af04750ce61d78378865f0ebc1bb4239875e08e2195c3af073901e61df8078864f16e403c4325878201e2191c3bd00f102360468078864312dc03c431d86e201e218cc4b100f10c16255807885ff0eec03c42f7877201e217ac3b700f10bce1da8078859b0ecc03c42b7876201e2155c3c300f10a962da807884df0adc13740f38a2a03ca14ec09d055505ee1e1817a8537019417b419f8b42067a14bc49308a509de2b98276838f14540e34109883604220b9c173021108f627c84e2841715cc2a9409d862648b418382fb245e15ac04e85150d1e08f414b829b0b362c7c30a86d90bb6082a14dc68f0d850a5e189856b0a2a1a3c26986fb093a01fc88781810d8508f6189922d060e48bc2b585150d1e13ec3b9844917ca08f204ec09d0211068e72784491089027628a868f0d8606040d1868f052e1b0c0c0856b0b3648b417d830319b2173c917867902e610f427e8be507e6041c32982810d4a06bc36185bf0d822c7c15f86350536444c2ea85db084604dc2518e532186016462e81fd1c4603a44e7809d053a331c682429d854a0a7467190b919dd0a7638b829d0e82332c66e877f1a4d0a9668e90b91a650a762b687170e821d143bf87df012217bc819429997862ca214bd22d060e0bec181922f0ad6194c28a82f30d1e0b3414c84fd06be14a45f28079054a1b0c2df829d057e07640fd924d052e124409f42a58d1e48b418182fb0ad61b0c0c0859b0b9e198c15242998d1e0bcc917922d06060bec14c82cd84d21b0c0eb829c853348b417d8303053a0a6491682fb060615ac34791a9149e1b0c0c0859b0b9e076403c8297232e04fa005c2b3101a002a03bc4490f46393c0948076858f1a2437542b98a6a12142418dfe856f0b1c7188489203509d66f88535090e3d0a137ce1f1fca121c7f6423787be05f421b8898845f13ec189420780aa2c9c72983c508263d4a0cac19507c601e20fdd0f723420ff45da4187872a01e20bec3e1059a01e20a4c59100f104361b7807980f203b44e8410b81823732076c153062501e603c89e502fa0cdc0768317069e1de438f877b0e06411c0858187121e279c4d987b9156e4144938811b132202e431a85e10a0e2e5c4bd407981da05f4086807881db05f40768347121e43240a482670bfa277a0a4c14913ca0d1c03c80ed02fa0cdc18b834f0ef61c0c0fd8ef5138507ee289801f0a821824133861d1ebe073635c8f268293052403c417d81da2692085c9e7021627820b1cb1105ea081a076c0ed121e058c3dc89e682c703b403c83450a26106c37386e5136618242d186110d6a277c18d89e5004e0b744f082b906a103b64c88079068a0a7c0f7890f13ce41d44ef81fb065a058c4bd825d01da2e645cf416382c6279403c80290ef61c0c0e6906882c701e41a2829f121e279c83a89df03f60cb427c8347034a058c0be85fb0ba60cd434a897b01720fe20fdc9e700f226cc1b284c713ca08bc915407980f207ea105c6c110661b0a037cead00dd045627f91370db2193c17f85de8113022433b8910821b04344ef862713cd04360a4867913860ce408689b3022a279c27b8990822b08ac0748339068e08ac4f3890f01be0c141348d1a821b1a9416882370ef21c7c85189e1022a002c307822b01d20ce413782d1046e1ddc3bc877b13ce243c85787650e3e1c0c83e8cf506962a2406f850f086a0e5c3af861d021a158c6a8848322b60adc3fc41498c96052410589a4829311ec4e881731366243c33c89c305a208dc3bc871f214605244f087751321082e18d843c82c7270c10586cb02c626cc0c3831c82c70c6413a832d161a1de4594834f134a0ccc8c0816300dd082e1058990863b19e44f242e9871a0ba41c5431380f208ca182c4f9062e0d3c56187790c6a1c7c8d7869e85fb)) (q (ReplayFast.packedGroup 6 0x4ec1d4849e828f0e2c1fb81f3013a03b423f82fd073e105409e813b0ee202941e4846d0d421a6c37b826b028d10561fb819508320e0420a807b80f62c521c5c3f703e6027410d82fd08ee0e2c20a819488ef0fdc8e8877085fb214409d817c84370fdc00f83970435099623b82c904ca27c2164c0c105910996279839b04ca0bf43ff8107136a1bfc39a44779232246c1cd82fd05d6041c48486ff12150b263b48f010e760b2448d4475883a1812237c1a71041114e224845288db0fdc5ca446b803e0e5c3d0446181a602c4821445f87ee0b02189cfb71fb20b347fc42d995b228bc56b82d9025e2ac2057c0af06250bce1798312848f091c18941dd83ba0c4a22ed1370625058e0b18312867f0cfc1894453a2620c4a0ccc199062508de11b8312888f42a41894443a25a0c4a220c819062507ce0f9831285d30ba418942ef85de0c4a08ac115062510fe4488312853b0a74189429185220c4a099c133062506060c08312834f069c18941a5834a0c4a0d5c1ab06250a7e14f831286bf0d7c189443b90760c4a012c025062510de3788312886b191c189443188620c4a219d22b062510be3848312885b20bc18944298cf20c4a20ec64b0625106e8b8831286eb0dd418944138a820c4a203cd3906250fee6c9831287f342c418943f78a220c4a1fac51306250fc621b831287df14a418943e98a4e0c4a1f0c52506250f7e27f831287ab13f418943c395aa0c84568432587863cb41928c2c87870aac1918c2687830d1416f43bf8a760e3a1ded0f122bd0eee03a913282930f7c0a443b98fa6457a1dbc155037e06c46f243b59c1e12147c4401f8ba2007c2e54315808a15c436042fb862a0ed417d8f28876b0c5417d8079185107166158f47055607147598f4887673aac0d98c2685730aac79d421d8e860252057c0b5015e42c2101c2b9043a080a1d8c2ab18550ebe8128ff505ea40b21d6d0251fea0adc7ea43a585b6325a12ec25d074a3f24192901c874b0aac03c8fcc84bb0974630412f825e1fba1cec45b21d50e667c182771ee104be729812e872f174400f907887172f2c5e682ab15f50c2671484871fed0be67da8fe906463fbc2e8801f1f1241e4358833a85070b7c2e8801f068a41e414186e085e7108429c841f04120fac22185b085d70cd438242df8996007c2e8416d8ac205b215ecf2b06463d2215cc2bd1cf10a4e2e8801f19a10a0e2cd8be50b9503fe23580fe84eb0ae413a425185f23c6a125c3fd00a611a464b424789fa442a0eec59b0ba2173c022838a811b3a3c15b8e98803f007c2b985c7062602340e98e5306a5023600f85c7035e15d474885730ae214ec2ac8fc11df2425c02081710e821dfc0468be504562cd47f1911506d10236915900f01d20a6c6a5401f803e171c29d91150b8a101c2b98f351e8a0adc7af401f8b8e007c72981dc803f171c2b98105003e17142e384410ade15c489b85750ae63acc8cb8531011a092c0a986431a7a4404123807908ae30f435b8966848f3b747be86b7055e254a0a9cc6f00f23f52046c5710b8e15cc8cb801f0aea06bc7e48c611f36409474c8e39006a464c3a1925a803f15cc2e3801f011a054c729810482a7308c76e80791e0502362e3801f0ae614ec0e991151e063b7415b8eea803f02342e3801f0ae63df461e80791f35023600f85c70882054c2b78571226e15cc2e282471d66465c2988cc104a2023412bc2af1c7102364e689c1139e0a4c0464251888214c412582af139a0c8405e424b9c3201e460342478b8e007c0eec573020b041414182f700f23ed2082cc611f920bcc7f4401f83ba171c220818902a6125c2b8843d0aea15cc2e2853b080e4454123824b020a2f9400f86e705be205c69e82dd05ae095c53c41058ae6171420381890ade0d141758251061207d404d80a1027a04ec066802b1f2e0412125cf151e2e0adc78d42479a22342c15b8d0c83bb171c2208189092e15bc21e84fd0aea15cc4a386e717ca091c12581dd10ee34b4876842281e3165c078435386a63edc62082f71f5d0c5618a8f38872b123c8ef42eb85d621d21c5c02503562f92049c05b01250e1e2a9846906df14ec1b7801921bd0d662fb838506b2199c424858286fb375460181b31bc90de689091df0dd10dde675808e86e30dc47e282ab1f950dc6192807920290dbe29e838507e10da68018fc100f2316a19bc239066e0bdc17f901c86a7316c1798fe2866f314c7f782ab1fd10c6e61b8f4505ee3d7a18acc2d05e63cb217dc2f7056e309a175c2fb20450b8e70084851e890b2e3ed809485931e6c0854017802e14cc24384831c350a0e62582b718a509766338323189508e66308c6705ea314a11acc9b19460c8c65041eba342325c0f581dc8467013c40a41ef8eaa1ec20e2cc2b05ee3cda0d0c78921de09520cec733047506662888bb482e701241c6853b2229058e0f985b0829f1ae42c5823b22720caa07ac457165a423c11c40f181220ad423e40c78d32031c7c084891f31031e24282ca817f054c11940bd811a0dbc4ea408d817e27e411a808d13d21ad41a9899506660a7a046c235017e27e418b808d0bfa0d7c4ca80bd13ee03c43f5870705060d4406389a905ba271c0d089b6817b08d405f89f90bfa26541af8679013a05cc18d829d138e27cc4db89a9017a03a40c38b3105d5) (ReplayFast.packedGroup 6 0x3af402082b523a23dea020c06916e239c40ab80f900ea029c0218c91005a3d643968731074e1d4c0558d1d0f0a436c1158f790b26065a01dc0ed00120004097809d0d35000e000813d064600ec6e38001000a04f4004812f000600ec22980ed08fe116402091d10d85010616c804105c20b545624041944e0b5c522403b87520012001c00507520302000c005001204ec09e847f079e028c1e680570002000c01d8d9c8007000400283cd1ee5000600283cd00ae05041e78009027604f40018da51f9a0e7c03a847f0d7208ec3d587a90e4a43e43bf872b199201047408e1501f23eac76c808303960aa47e78f590516116c0008110808311fc35c823b0f521cac3bf83cd0c2e01047098fab1da5010603a847f01060aa402081e11c2e32f46f740418082342c1278f32808308a488e8d30800700141e680570282028c1e7839f00ea04f4004813b08fe00ec03386b90abe08ec3d587af214a43e43ec8b410082000c19c87c51d22072c6bf400388fe1ae411d87af0fb22d0400080031ac635fc0ce82a9010501062af81bf2436010466985eb1b6d019e23f813b00120f3c05183cd00ae00ec09e8db480771164136803f04aa1eac8528725067215642b685651c76039c74d4005801204ec09e80ed08fe00ec05180bb018a0394033845904da00fc12a87ab214a1c9419c85590ada001470f8e8901cf039c8594005807e116412a87ab214a0ce42b685590a561ea466b872504da0cac002806b215a3754073c2810309019e6e3847f0d7208ec3d487af19ae1f645a08db10b160cac033806b1abe32d46ae823f04d1039605d8fcd018a00ec23f86b904761ea466b8fb5027611fc2c5832b00d63862062c0bb018304f423f8fa51b4609b47be40bb80760f5c09d8162807704ec2518009024200ea050c0bb02263ee201dc03b009a02361918fee80f7004400c80a6801304ec09e80a500120fcc03d80a1094606bc06086a5018a07640e986bd00620eb405f8569011a135402081710e9243741bd854708ae3702062c03b009a36c47f7825f1fd10306235803b009a36c47f78fe905f2097a050c0a500f6030433891d1004901ee052809b014204ec03d91d121be10c41df407b81360284052807b00120fdc2a581fb23720f5409d813d10ba09dc70886d30d8a0a8c09883ae80f701ec00440c180ae0024052813b07ee1fdc23b849e817f1a940188da71c323f2476e845b016f0a2c07140b189be11da026c2cd056e407201dcfb500433f2417a8fcc80130024052843c801304f405280a105d2114c097813b01da015c04e8021001202c402680b7078602fc1908abf05ae00ec7b940bf8786021457184f3017e075415e40bf817e03dc81c8d24817f02e48838964816f0d944f740b188a602dc7c58db30162039205bc453078602c47b9846b007502c617282dd0be1008604e813d014a02841748911027a114c052812f027603b40108f731b4a384c7db80b112ce254c08782af12963b4c02681cf057902c6190894f05ae256a010c009014a0fcc1b5812f035e015c1fb847f021a253c01081db03aa00ec74880b103fa098c38b895b0e8e0b5c8778245034e02dc7fd40b187e6034c49b80c50469008600480a5021a0fcc1b580570042034c49b81c9018a2c8c11a4021814a04bc4a780570162088c010911a816307640ba894900760b4405f895a80773e341918f8a804302c402b846104422524194833112b6077c4b44009814a0fcc1b580a1035e015c01d81db03b23a440ab8f2b063a043406081fd04461c5c010911b01d602c423087410e8e02a4110811d21de0cc40738d211b3a04ec0048e0681cf3d1c23f82450d4a1adc303901081830fcc01d81db01a6039a01dc0a5013600ec1f9836b0182443c05d40c1814a0fcc1b5803b01363fe47dc82b7221e3f6a01dc0a507e60dac02b803b01d6030411a403b814a0fcc1b581af028e3a440a5803b1ca60c4c05d8113856e3f6a01dc3f300760c8c08990071dde056c6a3403b87e63ff401d8eed1a8a056e069829b03fa0dca0a5cfbd1f76185c7dc414783aa34ea05dc31305ea0c8c7d7404d809a021e2cf801e809b051c9028147181a10bc02b83f7083a021c251849d027604b4227866f054601342e891a1029501360cf841d07ee1274227866f07b646a468185391a5a03240268b250b82094c78c8f4701761adc0b240bb8176343468c801517dd021e20e8c0d0b3a0e5c2e6909b014a04b404383da8297075c17d408787ee124c2c282a32352021c6814147826e058a0a2c4f30296119203dc3f700f5021e1ea814320d501ee1ea83ee80af027407685e107ee015c03d890d122210741f384751236056c1cd836d020e114c05e846f04c901ee02b809d01da178420e834900f60b244f8407b80f60b2427c84c70ffe26d4764873480f741d44f7405781da178402b890d028e10742d7828f13b9015e1c5809d0bc2015c48c841d1236118c1cd80bd021e0bac4848ec91215015e1c583d503e6027407683f7028e15bc17e807b073e0e84779913f010e128402b84e5088e0c1c186908317321f1c94b821904b61924253862c80af04dc1f6819321da0f9402b8ae102f20ab2043c09d028e07cc1c5856f05fa01ec77983d50bc20fdc124813f028a021c2724145828a335203dc3d507ee0f6c2018419070201ec27242fd87ee)))) (q (q (q (ReplayFast.packedGroup 6 0x4643883f701d60ba4008800f21be11cc29d838905820bba07bc8430229039604c8c4718c615cc2cf80e50f1e0e32072c57301163acc861800f071e06641fe8c588133022c2d780e5188e317c62c809918d2444c5fc810f07aa0ff40868e532066308407b847f07ee07ec2728261092221ec602410f8afa12041c68011001e21c4239845e813331640458099206600e601c810d021d04461f4848e821f16a48ef80eb21be003c174410d87aa0ff41ca409998be31642d7808b0c4202641ea83fd1ca6308407b847f07ee07ec27282610922039c60240f7801647242438c048133317c35985af011643dc609885b08aa394c130809917f221c41fb80ea81cf1a9c05840e581ce0392075c38707fd039e15585af1ff6039c1d5854307563bf48e491df10e21fa47199033081a353c04883771951039e1558ffb01160fdc0fd8e950382039c117844909ca0ff41b7875881cf216c7298efd029a32a41fb847f01160f541fe84e5091e12448198e33056a02443a887530e5e1c3c451808f1b7e353c02983bf054d03962d7837081b7166c2b7803b1de103168018c5b05ee3f8a060c1990fd102c631080f080e302c403840bb8a76011400f40b181620bdc15c40b198520bd461740a98a9e0092050c2c10da5020e01281ab214101c67aa8c2d05fe3ce2036c3251e5e3d5403c8c2e80d7000c870406981420c4a009c0710026029a033c59b0b3a0092032c0ed056500fe09d80c680770fd40d283c080133bec80b82311a99001603290b8800704f409d80090002003442e84a310a22214270844f0006001401d806707a6102402b8069007e3a1c77086551b5618948be82c3007a0aa472681f5082243a47f3403f8012000409d800d10ba019c1e988850812015c034803b000a000c428844f09c209dc251813d08fe01ac312917d05860aa472681f521d20a8c01f8e891ade3a2c35c839c807f01b46d68feb050e00fa036c6b908a206fc6d78289144101ae7718d7d1ca21ae466490fb047501a659291a90192091a033c03b000a000c000813b0012003442e8277009204f409791a11c2218947288ee91bc23b847718d7d037e11c201dc0050006000409d8009001a217413b8049027a11fc01d806700d2468470882a300d60bd4783845b017901ae77d8e55050e06fc4ba406988fe04ec0008009001a217413b8003000a00ec1e98eed1dde1ae42c5823b0f52335c195806b1bc5019e6c08d5d1b0601ac0a782f4807f1adc22d8aa8800b04ec0048001001a00141e98162800b000c000813b0012003442e8277025e18947618ebf05ea3b12001c13b00120004006885d04ee000c002803f00ce0bd47d24067807e0014001813b00120004006885d110a03b41e9840900ae11fc2cc806d06561e4c877823b07a609dc03381611a7d019e12380c904d63c6201fc0050b3201b4001813b00120004006885109a6217413b8885027a03b423f803f07a6102419580570f261e5c39790ef0eaa08ec35b86b900ce0abc3dd8f59036236446e28d7102c206a4179406787a6003442884d310ba09dc71e816105e603241358df6807f0014001800102760024006885d04ee012409e812f05ea468470882a3007e359c6ea8e3d050e06c4259403f85460624157803f0362080c1aa8d70807f0abc4bb40058006000409d8009001a217413b8049027a001401f812f23423844151806700d236b47448feb036211c2034c2af037225da033cd611c3e374471281b9097d00fe0028003000204ec004800d10ba09dc442813d08fe0f4c2048057007e387c71086b90b1a06e42ad83bd047500fe05483d302b22144269885d04ee11fc03482af007e36b407c8f59033a1cb435b83a71fd600f40b082f31d120324592403f8d723eac0f7823a800b000c09d80090002003442e804906da04f46cd8e05073200141e98f7e800b46847088e731f0a06d4238400380120004006813b027a000c0028f80801b012403a83c9014d001602483f708fe0014053886100ea09dc7088e1d1b563f9410a8fe6800b0f2432a8e1d052a36aa001c0010092002409d813d0726217413b80031c1238c40dc800507a638aa002ce0907262174076812f2342384444d82a30d8a09f2001c00102760e4c42e82770b3201b40c48009027a11fc7cd82af000a0cac09791a1001a49a400181b11d2500361068976800b0abc0c487930f2e1cbc3aa812521e603e4106400182760004002803b008200340588067007e020c1668e39055e3e4c3288f1a810700fc09d8001007600340588067008202ec1578b5b0106387205dc03f0276000401d800d0162019c0208ba301063e0201fc0b1001a01040028001027604f423f83cd110a1024054803f1c3a0abc7c0403f82b201b42cc832b0f22095c6cf8e09007e03e41d340b180760004781408387d2020a006c03b00023c0c000813b001a38e2041c0b1091d00360ac8005000204f4004813b08fe01a4041812f1b8203e400681250e621d4c05590670176036c48540bb9a463eac6a640ab8ba2048418a883c810701a40ac8041000a000409d813d08fe0f341eb8885081202a40068d9f1b5636f42cc832b0f2a3eaa006c03f0019019e63d82af056238da020c001200500ee004813b19821892002c0011f91000e0dc92688003002409d813d08fe0014000812f0ffa000c01d8d991c06) (ReplayFast.packedGroup 6 0xfa02bc0ed00060acc09d826e808f06bc006801b00f604ec822804707c20c9c00e8057035e03b413585fd001a006c00182b304de04f41ea815500b646e41fe91070d2a0aec18084c901ca139c2d186c50d45016e19e81b11df63b8c15b8ed680af03b4134911d0865011e0348e91009212644a8884a803705f41f88336801b015c02385ad035e025c006801b00b6017c599405781da006c04b837f035e003402d805f008e0fc41ea82bf009a0fac06680570841025e00d805b07f2136c220405f8b3e0f1c1fc83fb07d61bcc89f405b812e011c02d80ed019206bc135805e819b06bc1358c0a819306bc135800321a2035204bc0ed00360f1c2cf805b008e0fc41ea81af012e0afc291826b0192015e02b90d081930ea47cf4097878e0ea41f8883107e215c42b783c710e6110c3fb809707520fb42ac80cd08fe0fcc0d7802d04d639bc60c88a70766115c0d0832e812f06bc86887fd0d421fca02dc04700360fc40d780cb0192025c02d859f0dee1fdc07e90d101e61ff207ec3a907e21fd203ac34501c9016e04b80c90196011c00d83f1035e016c03a802b01da04f400190d107760f7406a80e504320c0c3fb842a80b7025c02d801a812f06bc006804700360f1c1ea80cb0192101404b90d11665025e1fb83a10a9101361ea82bf0dee0542023c1af0036011c1f883d50b3e0f1c2ba82bf07d6148c09c8446808f006c1f881af012e01d41e48047000642f429d8183009a059204bc0ed00360fc41ea81af032a081c1bf8381164a09c45808b6f012e14e479086c9057e16942d4811c809b084c10883fa803706bc00d8b7101f9006e008801b009a000c07ec01100360972026ce5321c2477c8e480ed056601345818161090e0c8c1558c48803700440558eb2802306bc40281af0022006c2d280fd026a04342c091a116de163a09ad12107ee06bc0068e53026a09c40fd401b803604d672981af001a2cca00dc01b07fa00440d783750b0201543b181830cea0afc2d4813507ee06643d18b44826b03b43f481af1ca609a407286a9060e0f840d783fd08d20b045f8401b802206bc1ea801b021a16045b78f2107dd04767bb8268821b06bc0068e5305a5006e0d7800d1ca6109c5994011835e0034008840b01cd004600d81af001a0db493d80108037394c0d7800d00361604605401ba21e003c00d912107ee394c0d7800d071e04341428bb481fb15e432440e781ce3d2202fc05f1cde06f40df8c2e80bf39bc4f68c2480670f6c1a940078d4a16bc00e8007023a03f40b18167032a05b409a8e6f18161584019805f1d5d04d63b18055164a16048d49147065a101c08d842d15da11348ff8135027d05b600384290ff9059e2d7800701fa0f140b381630d4a3aec12c8f3482cf1ff48a990d082c7007461b411d86be03f614e800681cf0ec47a3405f8b1a017c165915e80b70fc40ca403d890e039a003c01d000e30dc7af8f270d72070c4c24007813a00742d7807102fa0fc40a4800700aa1d8c01e91470d8900f601e8f5f039a261201ec01d0b5e176400e85af029205f400383750ec603b4159803d03863d7c07682b3003a120c02d8f2502360b1409f405b803a2c0201ec01d185a12142418bfd186a0b14580400781da0acc2d7801d1cde058c0038c0b038230a4242848317fa0b1461a40079cde00742d78071029205f408e81fd007a30a401980fd0e921c3c92c8095000e016c64382331a1900f60b18561003a16bc038817102ea05b407e803d17ee08dc0b38c2482eb162c87c87d522be1ae461241718066018410e80fc823b00742d7807102fa0fc4069811d191d058e00e85af00e205f41f88c2d1e7207040198061012a1c2c87c80fd03fa034c08e8c8a824715dc1b1401d82e2048c09e801d02c60f34076813b00060acc128813b027a05c4091801d02c60f340768003056620a47af817504e63cec2428df6803b05c407683d3079204ec001801d056505c609180ed00060acc87081711eaa3cec242813b1bed05c67af800321c20bd47a2412381da05c40bc847f100e04f409d882904ea00742ce839702b21af40c786a5035e074c7378123030a0b8c4dd4185807a470c0c28f4082473c6c0918dec830b00f414391c30d2e3ae20bcc47f100e0f5c09d801c82eb3ca42428dee82e3000c1594165832a04f40b1cf471e563d2478c82731b1904d603f813482c32c0c1be848718ca3c240d98e9e82b70c247f4415987ae167405d85ce82af0e5c149802480130a9418c8008829f289483a8a2a82970fc41e98899027d051e12e81419d660412055c003035e09740558131a32e0412091c48501f2048c7a0412f845e046c5e24115845e08f2046c13b02a90136581811505560df2010c0211fd202347da4021809a008206fc0df134d049650e8a25109a28e208ec1ed123904566008bff0646300a089c19507e20972087c26700d904361f583ed057e0e8c01540e584d61bd4134408b811631ac7f882f7203d0266125820a811700446358079203d0046008809901ca394c7e8810f036e394c78283d50116405480283fd021a40cc08991c90016121c71d41138b2e022c23f83f709ca124471d82b501221d4439787b311461a146e191132051043e7e880110116167c75990c3232e003c64b81991de603ae1fb82c707d6082402282be8023022c008843d1f75)) (q (ReplayFast.packedGroup 6 0x2c1f0813d009200d400b8277224a1154017848500222f1c0218ff4805f2f6401180432049005e00b8485178e3a3c6d8804308e20eba011ce9906ae3702008c035060a0c6424283b51dd603ec7474005800a003e062836900b2400c80582ab18b5001601a800504ba003c5ec8c61203a0bfc7f48011204e10f41fe840b081a394c0458cab1e0606ec048874f0ea643e4387816f011e3a646a880c106e9004663082ff1fd22f6401c400f800a003c008823905560bdc7f74011802200e412e4011960a0aac5ef400f800a097401a802f090e01941fb84a30942393c22783750eba053404580111c22003c729910f00460bb4633402385563a846568f0b0ace07fc0704011805e121c12e80dd0022008a017cc71055640ba011c02f055631bc60a8bfb004602b2017d02d1d4232b46e381ff015900461ff80111ca600bc1558f0b016240b2017cc6718de00f46114005800a0e4c082919b006a017c029806500b6409c1cb859d01021af401886a5204a00bc74c88271ebd00be0d78c61195600bc8e182af0095017e0028393020a00d4242806500a721741d24005806a001402f8061020a014c02a8db11d1e01d407682b302b60e5c033808080eb00d423584a30242019e35e81af08e23fd2030c005001e434a02fc005001e434c7f44005800a3fa414e808680973c0c0e88f5e800b017c025807902820fdc23f8105230e2fd4043859f006a01842b886bd0b9e393c10486fb035e05ac6388c3d0d4a00142cb82811bce03445fd406180f205041fb8105010e0b1c23f8b050d4a167c01a815308ae09143d4877f087a394c1ea80eb001a308c247809118e1017e2b991270816101c02f808708d60e5c0ad800a80bf325c22a8573080e449c20580350d4a0a745e3885d0016056c04086bd006206bc7fa8f4503a2075c1f08eeb1d1e026426a80e2809710f408280870d4a461c69a80351896167c5dd83d51ca63acc76e847f07ee03ac24782c709ca3f5c006844501220ad407887510ea6188439790ef0e1e0784122808f028900d65b08e2f006a0fc40258e4100be38a42cf90d3010e0ea4759800f180e0fdc0758bb51c7201e464b8e1880bf38bc01a83f100be301c17b8e3880bf0e4c0258e411c5e03b402f86511c01012e71c8e2f006a0fc419182f5055638647148c07000610e201ac0671ad2012c60380351c8238e4717806107a638641398e0e80cf012c09e8c068097021409f80351c8238bc042804b1c52052471c88991c8e1acc03388ef1bb1019e01a8e411c5e021402581491132391c7148e3900ce01d43e84067806a39047178085009605241ba84551c721f5c877817b1c1d018671c80351c820c8c17a82ab1c3238a40b98c06806b38bc01a83d7087900d66038e2f087a380471783d11c3238e41e580ed006a017c89e8e4701ea1adc707405f80be38a201ace2f07a2386401a83cb1c52018471c81af03a2075c04a8deb1c1e376438588010ada43e41158cbb19a5017e72484a300b60aca02cd0c31d66003c2178c968097301c04b83e9078a386471c805908fe017c63c804b04da35a202fc05916c2019c724848f08fe301c1e28e19006a38e41f8805f016a01d466f80ef01261c34877807b047501660338e490b52301c1e28e19006a38e41f88b6121a242f46f5801900b216340dd8401169a391c6b4862901fe017c046c3f509c9012e717808d1bd643446038e3905560fc40338e4900962d8406780b302210236603808d012f0aac71c408d980e0f1471c8e1904b201ee35c8e0e80cf0f341e58e41180e019c03ac1c31c1d019e71c83cb1c821ab41e683c51c3216242af915f0fae43bc0338deb21a211fc11d4067980e38e4356825880bf0b9c9198e450c2e390a02dc489090638e202bc3f7088101363ae885908ba011e1fe8043999a15f427282c100c500fe021803f05ea0bfc57e404397a62bfc17b8bc0807f2efc1558af88067175c091400d86be0034009c3d50869003600981af001a16043b18b25081a102c196801b81da04cc1128269094a10ca006c013001a04140108067031d005e0c38fe8802706bc00d80130b42005c2e883150b9d005e019801b00260d340d780731d2e168409e80ed07e2028c00b803f04d61bdc1a187f7024d00fe00e8032802700cc009801c802f02bc82240138066006c00681af002e06bc1f89067035e0fc40ee815901da09a400182b301ca0d040098897018e06c41464017808600fc2ce80ed00060acc09d8016807f03b4135803f04d20afc37b8573083e478c03a4043842e125420d403f8a7a15141f586750bea063424a844280670d7c00d800d007e00cc2b981af0b9e16843fa403f803603b401f804305660fc4055404380360fc401f847f028d00fe0d783f10ae6019c2e7401b801a006c01f817d081a052201fc13b01da000c159801b008600340d7803f00e6029c1f883d91d220dfc20c8047018e16ac8be819b057e462c65e801c808f01cc0768003056600340d781bf003a09bc1358cbd0b5614da01fc15500ae011a00dc0ed001a006c00182b3007e013409d815500af06fc0dc8e551b963942026c01b000603b4159808d01da006c00182b30276011e02383b703623bec2428ee2808f3a4c74484851ba900fe006801b003a011c00683f107b20dfc00d80ed00060acc0d7826b009a3a442d58057037e) (ReplayFast.packedGroup 6 0x69436f830f06220d3c3c68998800f019424d86c2800b00241a3843d000a0f44009800724f2005413486c50afa069200ac3d307a20f14595908902960d8487285db1126078c02a805b1a5e00fa003c3d307a20f141f48b99000e005459581e706c246a4233803a802710f400283d307a20f140098b99000e00549408b2b03ce079471391a90b560c7c02d4013887a00141e983d10012006400986c50d86052c2be84290a9e161c2078a7103f2014c01082ed00d6185c6ac80311961004e0048005003210f41e983d1078a0fa436286c3029615f44418129025a124c0fc801307ca340c016804f00fa0084176806b0c2e156c3fc8ff2803310f41e886c50d86052c00c8433035900661a3843304ce09a41098892800b10f40048347003e1b0c04e8025003a00140a480a504d210cc1a382690d8a00cc120802f0d8a18d421481a5006e09ec2bf815f00e2049419a8016800b00241a3801f013a007421e86c3004a0fa485f83cd049201442d490d1106a00fc002826900321b1409f802308660b9c0464005804200fc01a83e91656224c713813f009a05dc1098023057e02342ed82ed00d6185c2ad80051e1d007600e800703e20522021c3f50085000e06f800280e3053c001406d8696000a035c4c5000501a6085800280cf0fd421f4027804e000a031c21f0005017e1fa84e680bb40fc001405b87ea0b0202cd0590005015e1fa8204809b109400140479cd2000a022d075000500fe5438002807b1ee4001403b87ea493201cc3f5199900c60778002804b000c0698025003a34240288148804b09ac13380a51656052485f8249049a027a010c00318ce354c0778cac803f060421e401387ea420c00940159ebe30dc7a280151edd0026076801f13b600841fa8031034e10f40c88009131d00861fa809d0876069c1ef820105220184008804d0276041200fc00313b6277483a89d307aa027421a842906be0184008813b00ca041420683fd07ea000c2b991c9081e34242128a8700860a840eb81a5102e2fd46788d511a86217c6ad4017a176000e0768003121900260c081e90071000e00b8009003e0cd4001891102ba246a00fc90b08522462004c009002f000c48886b5120a00bc19885e1053e0ccc21b8317069e1dec381861b0c1e241a004c91b0006244435a8905045a204c383802905e20024001890300ba242a004c003122208b440987071652241a001c3f50882002402d834707aa007c001809d053a005c010803f062a0692001c05b068e0024001801f07aa00942248453043604f412e4025802e0094759839705263ddc01f401f80060e1400f801100c9007e02d8009068e000c00f85af0076017a00fc3f507aa10ec20e801f08160ff4050401f87aa007c2a88016803f00f400f80251d6600ec01f402587ea0524087834506f1007e04e81570225000e0018000802f0fd48708021002e0b7c5f68435062a063400e4017868a099c00e40038012016c1a38003239204ec00b801f010600940d5803f84ce0bea012c3f507aa15cc01d806304ce2e648cf81c4803f000c8e4813b066d005e1fa83d5052e00941cb80450b3a020421481a504ce07ac17d400380060fd402d83470012027400b83d5003e0e5c249802580b205f200fc09d003e0a4c19b401f87ea016c00483470486099c03882fb0ba2007c8d08856802f0fd41ea824900fe465c24890df221e071c3748267060e000c07384e507fa01b2004c35f00120046030824900fe443c012400980120d7c1ea8017086a02740998011007e0c5402b81a500ce166c85082bf07d604141fa91a11a6e018c6748226807f0fd41ea80210d8a00fc023401186be0042033c6750151015e18a85f501b602a200bc3f506be0a0c033400987ea005c004835f0505005e1fa800906be015c0d183d5004a06ac37286c101b607742cd80e9060e165408f83eb0d920b0400b844d019600ac04d81468013015c36183f506be015c034806b066e394c3f4837922420d1448a89190012241a035d0e100c901a61fa807680af0d7c02b80670b5e0e5c05d81a500b617f402f405786be477c124805680cf0d7c032c011066d01861fa84410001017e48d89070c1e0a6202dc0ed121901660a4803f233d015e02b800080a70fd40278417019d012e1ef80f6800b06e4002404987b201a2020c44b025d00f6117835880730f7c30040378aaa10ca018c0ed13a500be1ef878a804718ac07f401787aa108a009d0ed09c9001e0038f62802304ec000400d82620002005c00300ca00041e683c9079e00041ae851a800b163415783b91bf50006002800b000201ac0104001800a0ea4006800b000a0004032801702b2074c005800d000a00040328017072e1af41d6815903b206bc0098035017e00440b48022802f002c19d805b02b5004e09e8004801b002c0028035001a01a4020900300ca0b3c2439012801b00141d4800b000a01042db806480170014005813d03e6004c19f400b800a012409e800b035e4584039801702be2c7429f800c802f06bc1ba90f70b021d8c00682790cb22fc2005c00523720fa4001800b07c204f401a843d07fa1034870801706ea0c2c22a802f17b23fa46e08f9b19563c0c02180f9006e1eec812874f051637a2017c035063212141da8bc71b623bac02180b71fe9005e0028003087a43841fe91b907d2))) (q (q (ReplayFast.packedGroup 4 0xa7c1a882dd1315001e0008009001602f48eb8b911026041c3838006801700040028067087a002427c8317007a011400584c713260e0c4da832d0082046c00387790e3e411c08a8ab70d9e119c05c85e1172e006a003c0010012011400284c7136a00f44c980290f0e25f41ad80068017000400484f9000a00f402284c7132626d408d84790c6a2b0c1b3806f0e690026002800113e21ad402c8063002e267438f80d9031605fc3bc8623022d001e4e28045139d001600386a500030004002800780c20d7c09d815700220cda002c00113de000400480170d6a0114199899b053e2812000c005000e0004006800f07c6002c024400f800e0604000400d800210d400685c305b6101a006c43507aa019c16d83910d89001e002813b013a10d41ea8067001e001c42786c30b5243f2003c181001d0016004800507e2018409d8007001a0fc41a380610276001c8cb831b062a04dc1f4840d08160ff40098019002a1b042ce80570cea462c0fb8266802b0ff4205840d07e20c5402d838f06ea09fc00a85a10b7e09ac15d80e4802b0c5402580148033050c8ce803e802b00e402f82bf0186462a009c061232e0c6c2d786091786077418a806124f200fc0eb80130d8202740214013811a040c2cd86bd052e015c08c82a30bba0404840802b0256) (ReplayFast.packedGroup 2 0x400580bd09e6001c0028003132601740138333021226d2001c001000e00141988413053e10dc4e2894700060b5c694400b8002001c00280d7001226d416e83510ef61c0c0058331005e10dc2f085ff134d002e000800701ae001400489b505ba034c0448c988013000400386b500b2005c38f83330ef2)) (q (ReplayFast.packedGroup 1 0x3b400183450002274c1a4829f041d000e0768001000a274c03689a30692011c345871b131e1e6401785e100d100060038001002e002419981088003) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28170 : (runProg 6 (evenMask 217) (s28170,get4 s28170 0) p28170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h40 h56 h64 h72 h76 h79 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R (R Z7801 u40 40) u108 108),(R u1 Z3 1)⟩,⟨(R Z1116 u24 24),(R (R Z5304 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1954,(R Z6772 u108 108),Z1954,Z1954⟩,⟨(R Z2782 u120 120),(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4245 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5548,Z1307,Z1307⟩,⟨Z2191,(R (R Z6970 u64 64) u128 128),Z2191,Z2191⟩,⟨Z3019,Z7526,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z446 65),Z4724,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z6010,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z7102,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R Z7616 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z931,(R (R Z5202 u15 15) u79 79),Z931,Z931⟩,⟨Z1751,(R Z6422 u108 108),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z7220 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R (R Z7698 u92 92) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u72 72),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u65 Z28 65)⟩,⟨Z1143,Z5349,Z1143,Z1143⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,⟨(R u49 Z2895 49),Z7365,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4332,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1356 u92 92),Z5615,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z7009 u40 40) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3044 127),(R (R Z7556 u64 64) u128 128),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4786 u72 72),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6098 u64 64) u128 128),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7120 u40 40) u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3399,(R (R Z7639 u24 24) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z980,(R (R Z5223 u15 15) u79 79),Z980,Z980⟩,⟨Z1800,(R (R Z6503 u40 40) u92 92),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z7242 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3708,(R Z7720 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4193 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6840 u40 40),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2962,(R (R Z7387 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u14 Z262 14),Z4444,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1403,Z5677,Z1403,Z1403⟩,⟨(R Z2267 u12 12),(R Z7046 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R Z7580 u40 40) u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4813 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z7143,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z7657 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z1005,(R (R Z5247 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1834,Z6578,Z1834,Z1834⟩,⟨Z2664,(R (R (R Z7277 u64 64) u108 108) u128 128),Z2664,Z2664⟩,⟨Z3760,(R (R (R Z7747 u40 40) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4215 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1232,Z5457,Z1232,Z1232⟩,⟨Z2158,(R (R (R Z6868 u64 64) u108 108) u128 128),Z2158,Z2158⟩,⟨Z2986,(R (R Z7501 u24 24) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z321 u15 15),Z4580,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1431,Z5797,Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R Z7083 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7598 u108 108),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6290 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7179,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,(R Z7676 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z1038,(R (R Z5270 u15 15) u79 79),Z1038,Z1038⟩,⟨(R Z1869 u108 108),Z6674,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z7323,Z2734,Z2734⟩,⟨Z3823,(R Z7774 u40 40),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R Z7805 u40 40),(R u1 Z11 1)⟩,⟨(R Z1121 u24 24),Z5318,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1961,Z6793,Z1961,Z1961⟩,⟨Z2787,(R (R Z7346 u92 92) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z148,Z4254,Z148,Z148⟩,⟨Z1322,Z5579,Z1322,Z1322⟩,⟨Z2209,(R (R Z6974 u24 24) u40 40),Z2209,Z2209⟩,⟨Z3028,Z7533,Z3028,Z3028⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1493 93),Z6034,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R (R Z7107 u24 24) u92 92),Z2382,Z2382⟩,⟨Z3351,Z7621,Z3351,Z3351⟩⟩,⟨⟨Z936,(R (R Z5208 u15 15) u79 79),Z936,Z936⟩,⟨Z1759,(R (R Z6446 u64 64) u128 128),Z1759,Z1759⟩,⟨(R u49 Z2577 49),(R (R Z7227 u24 24) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3637,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4011 u72 72),Z7834,(R u65 Z32 65)⟩,⟨Z1147,Z5360,Z1147,Z1147⟩,⟨(R u39 Z1993 39),(R Z6820 u24 24),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2921 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨Z1360,Z5635,Z1360,Z1360⟩,⟨Z2243,(R Z7017 u108 108),Z2243,Z2243⟩,⟨Z3055,(R (R Z7567 u24 24) u92 92),Z3055,Z3055⟩⟩,⟨⟨(R u76 Z542 76),(R Z4794 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1528 93),(R Z6122 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z7127 u64 64) u92 92) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3418,(R Z7643 u24 24),Z3418,Z3418⟩⟩,⟨⟨Z985,(R (R Z5228 u15 15) u79 79),Z985,Z985⟩,⟨(R Z1814 u103 103),(R Z6518 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7257 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3725,(R (R (R Z7729 u64 64) u92 92) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4198 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z5406,Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z6846,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2969,(R (R Z7397 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z283,Z4462,Z283,Z283⟩,⟨(R Z1408 u92 92),Z5708,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7056 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7584 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4831 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6198,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R Z7148 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R (R Z7661 u24 24) u40 40),Z3495,Z3495⟩⟩,⟨⟨Z1016,(R (R Z5252 u15 15) u79 79),Z1016,Z1016⟩,⟨Z1848,(R (R Z6599 u64 64) u128 128),Z1848,Z1848⟩,⟨Z2674,(R (R Z7291 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3764,(R (R (R Z7753 u64 64) u108 108) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4220 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5468,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2171,Z6875,Z2171,Z2171⟩,⟨Z2990,(R Z7506 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4604,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1439 u12 12),Z5935,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2330 45),(R Z7087 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7602,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z895,(R Z4887 u72 72),Z895,Z895⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7187 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3582,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6706 u64 64) u128 128),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2749 56),Z7328,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3831,(R (R (R Z7781 u64 64) u108 108) u128 128),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1133,Z5329,Z1133,Z1133⟩,⟨Z1965,Z6800,Z1965,Z1965⟩,⟨(R u127 Z2828 127),Z7353,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z163 u12 12),Z4280,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1330,Z5593,Z1330,Z1330⟩,⟨Z2230,(R Z6982 u92 92),Z2230,Z2230⟩,⟨(R u127 Z3032 127),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4775 u15 15) u72 72) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z7111 u24 24) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R (R Z7631 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z954,(R (R Z5212 u15 15) u79 79),Z954,Z954⟩,⟨Z1763,(R (R Z6462 u24 24) u40 40),Z1763,Z1763⟩,⟨(R u49 Z2587 49),(R Z7232 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,(R (R (R (R Z7711 u40 40) u64 64) u92 92) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u72 72),(R (R Z7847 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1167,Z5373,Z1167,Z1167⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6824 u24 24),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2934 113),(R Z7377 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4362,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨Z2250,(R (R Z7033 u64 64) u128 128),Z2250,Z2250⟩,⟨Z3062,(R (R Z7571 u24 24) u108 108),Z3062,Z3062⟩⟩,⟨⟨Z554,(R Z4802 u72 72),Z554,Z554⟩,⟨(R u93 Z1535 93),Z6135,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z7133,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3428,(R Z7647 u24 24),Z3428,Z3428⟩⟩,⟨⟨Z991,(R (R Z5233 u15 15) u79 79),Z991,Z991⟩,⟨Z1820,(R Z6538 u40 40),Z1820,Z1820⟩,⟨(R u56 Z2633 56),(R (R Z7264 u64 64) u128 128),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3732,(R Z7734 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4203 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,Z5432,Z1195,Z1195⟩,⟨(R u109 Z2122 109),Z6850,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,Z7492,Z2975,Z2975⟩⟩,⟨⟨(R Z296 u72 72),Z4496,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1414,Z5718,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z7060 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z7588,Z3183,Z3183⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4843 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6238,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7157 u64 64) u108 108) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R (R Z7665 u24 24) u40 40),Z3503,Z3503⟩⟩,⟨⟨Z1022,(R (R Z5258 u15 15) u79 79),Z1022,Z1022⟩,⟨Z1856,(R (R (R Z6626 u40 40) u64 64) u128 128),Z1856,Z1856⟩,⟨(R Z2679 u120 120),Z7311,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3774,(R (R Z7762 u64 64) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4230 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z5478,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,(R (R Z6883 u64 64) u128 128),Z2182,Z2182⟩,⟨Z2994,(R Z7512 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4652,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5978,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,(R Z7607 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z907,(R (R Z5193 u15 15) u79 79),Z907,Z907⟩,⟨Z1725,Z6382,Z1725,Z1725⟩,⟨(R u113 Z2550 113),Z7209,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,(R Z7688 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z6737 u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R Z7334 u24 24),Z2768,Z2768⟩,⟨Z3847,(R (R Z7790 u64 64) u128 128),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z7820 u108 108),(R u65 Z24 65)⟩,⟨Z1137,Z5341,Z1137,Z1137⟩,⟨Z1969,(R Z6807 u92 92),Z1969,Z1969⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R (R Z7361 u64 64) u128 128),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z167 u12 12),Z4314,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1352,Z5601,Z1352,Z1352⟩,⟨Z2234,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2234,Z2234⟩,⟨(R u127 Z3037 127),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1504 29),Z6078,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7116 u24 24),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3392,(R (R (R Z7635 u24 24) u40 40) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z967,(R (R Z5217 u15 15) u79 79),Z967,Z967⟩,⟨(R u39 Z1783 39),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2591 49),(R Z7238 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R (R Z7716 u92 92) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,Z5383,Z1177,Z1177⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6833 u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2952,(R (R (R Z7382 u64 64) u108 108) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z247,Z4416,Z247,Z247⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨Z2259,(R Z7041 u24 24),Z2259,Z2259⟩,⟨Z3072,(R Z7575 u24 24),Z3072,Z3072⟩⟩,⟨⟨(R u76 Z593 76),(R Z4807 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),Z6154,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z7138 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R (R Z7653 u24 24) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z998,(R (R Z5241 u15 15) u79 79),Z998,Z998⟩,⟨Z1827,Z6554,Z1827,Z1827⟩,⟨(R u56 Z2647 56),(R Z7269 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3741,(R Z7742 u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4208 u15 15) u79 79),Z88,Z88⟩,⟨Z1199,Z5437,Z1199,Z1199⟩,⟨Z2151,(R Z6858 u40 40),Z2151,Z2151⟩,⟨Z2982,Z7496,Z2982,Z2982⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨Z1422,Z5735,Z1422,Z1422⟩,⟨(R u109 Z2318 109),Z7064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7592,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4850 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u92 92) u128 128),Z6254,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2522,(R (R Z7169 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3517,(R (R Z7669 u24 24) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z1031,(R (R Z5263 u15 15) u79 79),Z1031,Z1031⟩,⟨(R Z1865 u108 108),(R (R (R Z6650 u64 64) u108 108) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3799,(R (R Z7769 u40 40) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4236 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5509,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R (R Z6931 u64 64) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,(R Z7519 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z408 1),Z4666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5994,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7098,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3326,(R (R (R Z7611 u40 40) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z923,(R (R Z5197 u15 15) u79 79),Z923,Z923⟩,⟨Z1736,(R Z6406 u92 92),Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z7216 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R Z7693 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u40 40),Z6759,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,(R Z7338 u24 24),Z2778,Z2778⟩,⟨Z3855,(R (R Z7797 u40 40) u108 108),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R (R (R (R Z7802 u40 40) u64 64) u108 108) u128 128),(R u1 Z5 1)⟩,⟨(R Z1117 u24 24),(R (R Z5305 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1956,Z6773,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z7343 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z139,(R (R Z4246 u15 15) u79 79),Z139,Z139⟩,⟨Z1315,Z5554,Z1315,Z1315⟩,⟨Z2197,(R (R Z6971 u24 24) u92 92),Z2197,Z2197⟩,⟨(R Z3021 u63 63),(R (R Z7530 u64 64) u128 128),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4768 u15 15) u72 72) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),Z6014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z7103,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,(R (R (R Z7617 u64 64) u108 108) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z932,(R (R Z5203 u15 15) u79 79),Z932,Z932⟩,⟨Z1752,Z6426,Z1752,Z1752⟩,⟨Z2574,Z7221,Z2574,Z2574⟩,⟨Z3632,(R Z7699 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u72 72),(R Z7830 u108 108),(R u65 Z29 65)⟩,⟨Z1144,Z5353,Z1144,Z1144⟩,⟨Z1975,(R (R Z6817 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u49 Z2901 49),Z7366,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4334,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1357 u92 92),Z5618,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2239 u108 108),(R Z7010 u40 40),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,(R (R Z7560 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4787 u72 72),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1509 29),Z6102,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7121 u92 92) u108 108),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3401,(R (R Z7640 u24 24) u92 92),Z3401,Z3401⟩⟩,⟨⟨Z981,(R (R Z5224 u15 15) u79 79),Z981,Z981⟩,⟨Z1811,(R (R Z6506 u92 92) u108 108),Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,(R Z7721 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4194 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6841 u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2965,(R (R Z7391 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z263,Z4448,Z263,Z263⟩,⟨Z1404,Z5688,Z1404,Z1404⟩,⟨(R Z2268 u12 12),Z7047,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7581 u92 92) u108 108),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4814 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6182,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2510 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,(R Z7658 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z1009,(R (R Z5248 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1838,Z6582,Z1838,Z1838⟩,⟨Z2668,Z7278,Z2668,Z2668⟩,⟨Z3761,(R Z7748 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4216 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1238,Z5459,Z1238,Z1238⟩,⟨Z2159,Z6869,Z2159,Z2159⟩,⟨Z2987,(R Z7503 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4584,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1436 u12 12),Z5799,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2326 109),(R Z7084 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7599,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7180 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5271 u15 15) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1870 u108 108),Z6678,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2736 56),(R Z7324 u40 40),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3827,(R (R (R Z7775 u40 40) u64 64) u128 128),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1122,Z5320,Z1122,Z1122⟩,⟨Z1962,(R Z6794 u24 24),Z1962,Z1962⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7347 u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z154,Z4258,Z154,Z154⟩,⟨Z1323,Z5588,Z1323,Z1323⟩,⟨Z2210,(R (R Z6975 u24 24) u108 108),Z2210,Z2210⟩,⟨Z3029,Z7536,Z3029,Z3029⟩⟩,⟨⟨(R u14 Z466 14),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1494 93),Z6046,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z7108 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R (R Z7622 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z941,(R (R Z5209 u15 15) u79 79),Z941,Z941⟩,⟨Z1760,(R (R Z6450 u24 24) u92 92),Z1760,Z1760⟩,⟨(R u49 Z2578 49),(R Z7229 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,(R (R (R Z7705 u40 40) u92 92) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u72 72),Z7840,(R u65 Z34 65)⟩,⟨Z1148,Z5361,Z1148,Z1148⟩,⟨(R u39 Z1996 39),(R (R Z6821 u24 24) u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R (R Z7370 u40 40) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4352,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z5636,Z1362,Z1362⟩,⟨Z2244,(R (R (R Z7021 u64 64) u108 108) u128 128),Z2244,Z2244⟩,⟨Z3056,(R Z7568 u24 24),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z546 76),(R Z4796 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1530 93),(R Z6126 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z7128,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,(R (R Z7644 u24 24) u40 40),Z3422,Z3422⟩⟩,⟨⟨Z986,(R (R Z5229 u15 15) u79 79),Z986,Z986⟩,⟨Z1815,(R Z6526 u92 92),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7258 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3726,(R Z7730 u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4199 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5409,Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2970,(R Z7489 u24 24),Z2970,Z2970⟩⟩,⟨⟨Z292,Z4488,Z292,Z292⟩,⟨(R Z1409 u92 92),Z5710,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2303 45),(R Z7057 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z7585 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4835 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6210,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,(R (R Z7662 u24 24) u40 40),Z3496,Z3496⟩⟩,⟨⟨Z1018,(R (R Z5253 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1850,(R (R Z6602 u40 40) u108 108),Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z7307,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3765,Z7754,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4226 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5474,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2172,(R (R Z6877 u64 64) u128 128),Z2172,Z2172⟩,⟨Z2991,(R Z7507 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4612,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1468 29),Z5958,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z7088 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R (R Z7604 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z897,(R Z4892 u72 72),Z897,Z897⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z7202,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3585,(R Z7685 u24 24),Z3585,Z3585⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),(R (R Z6730 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R (R Z7331 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3832,Z7784,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1134,Z5331,Z1134,Z1134⟩,⟨Z1966,Z6801,Z1966,Z1966⟩,⟨(R u127 Z2831 127),(R Z7354 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z164,Z4288,Z164,Z164⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨Z2231,(R Z6983 u92 92),Z2231,Z2231⟩,⟨Z3033,(R Z7546 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),Z6066,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7112 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3373,(R (R Z7632 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z959,(R (R Z5213 u15 15) u79 79),Z959,Z959⟩,⟨Z1765,(R (R Z6466 u24 24) u108 108),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z7234 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,(R (R Z7712 u92 92) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4031 u72 72),(R (R Z7848 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1171 u24 24),Z5375,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6826 u24 24),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2942 u125 125),(R Z7378 u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z227 65),Z4393,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5658,Z1370,Z1370⟩,⟨Z2253,(R (R Z7035 u64 64) u128 128),Z2253,Z2253⟩,⟨Z3066,(R Z7572 u24 24),Z3066,Z3066⟩⟩,⟨⟨Z558,(R Z4803 u72 72),Z558,Z558⟩,⟨Z1553,(R Z6138 u40 40),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z7135,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3430,(R Z7648 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z992,(R (R Z5237 u15 15) u79 79),Z992,Z992⟩,⟨Z1821,(R Z6542 u108 108),Z1821,Z1821⟩,⟨(R u56 Z2635 56),(R (R Z7265 u40 40) u108 108),(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3733,Z7735,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4204 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,Z5433,Z1196,Z1196⟩,⟨Z2133,(R (R Z6855 u64 64) u128 128),Z2133,Z2133⟩,⟨Z2976,(R Z7493 u40 40),Z2976,Z2976⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4516,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1415,Z5720,Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R Z7061 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7589 u40 40),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4846 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6242,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z1025,(R (R Z5259 u15 15) u79 79),Z1025,Z1025⟩,⟨Z1857,(R Z6630 u108 108),Z1857,Z1857⟩,⟨(R Z2680 u120 120),(R Z7313 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3793,(R (R Z7765 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4231 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1273 29),Z5488,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R Z2183 u108 108),(R Z6889 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,(R Z7513 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4656,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1473 29),(R Z5982 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7095 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3323,(R Z7608 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z908,(R (R Z5194 u15 15) u79 79),Z908,Z908⟩,⟨Z1733,Z6386,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z7210,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,(R (R Z7689 u40 40) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6742,Z1924,Z1924⟩,⟨Z2769,(R (R Z7335 u24 24) u40 40),Z2769,Z2769⟩,⟨Z3848,(R (R Z7793 u64 64) u128 128),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3983 u15 15) u72 72) u79 79),(R Z7821 u108 108),(R u65 Z25 65)⟩,⟨Z1139,Z5342,Z1139,Z1139⟩,⟨Z1971,(R Z6810 u40 40),Z1971,Z1971⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7362 u40 40),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z175 76),Z4318,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1353,Z5603,Z1353,Z1353⟩,⟨Z2235,(R Z6993 u40 40),Z2235,Z2235⟩,⟨(R u127 Z3038 127),Z7552,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1505 29),Z6082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3393,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z968,(R (R Z5219 u15 15) u79 79),Z968,Z968⟩,⟨(R u39 Z1784 39),(R Z6494 u92 92),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2602 113),(R Z7239 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R (R (R (R Z7717 u64 64) u92 92) u108 108) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4190 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1178,Z5384,Z1178,Z1178⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6834 u92 92),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2953,Z7383,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z249 14),Z4430,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1400,Z5667,Z1400,Z1400⟩,⟨(R Z2264 u12 12),Z7043,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3077 u64 64),(R (R (R Z7577 u24 24) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4808 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1580 93),Z6162,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z7139,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,(R Z7654 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z999,(R (R Z5242 u15 15) u79 79),Z999,Z999⟩,⟨Z1828,(R (R Z6566 u64 64) u128 128),Z1828,Z1828⟩,⟨Z2652,(R (R (R Z7271 u40 40) u64 64) u128 128),Z2652,Z2652⟩,⟨Z3756,(R Z7743 u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4210 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,Z5438,Z1200,Z1200⟩,⟨Z2152,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2152,Z2152⟩,⟨Z2983,Z7497,Z2983,Z2983⟩⟩,⟨⟨(R u39 Z304 39),Z4556,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1424,Z5754,Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z7065,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3209 u125 125),Z7593,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4852 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z6266 u108 108),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R (R Z7670 u24 24) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z1034,(R (R Z5265 u15 15) u79 79),Z1034,Z1034⟩,⟨(R Z1866 u108 108),(R (R (R Z6651 u64 64) u108 108) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7320 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3800,(R Z7770 u40 40),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4242 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5523,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R Z6948 u92 92),Z2187,Z2187⟩,⟨Z2999,(R (R (R Z7521 u64 64) u92 92) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z429 u13 13),Z4668,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1484 93),(R Z5998 u40 40),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z7099 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7612 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z926,(R (R Z5198 u15 15) u79 79),Z926,Z926⟩,⟨Z1737,Z6410,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z7217,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,(R Z7695 u92 92),Z3617,Z3617⟩⟩,⟨⟨Z1091,(R (R Z5298 u15 15) u79 79),Z1091,Z1091⟩,⟨(R Z1948 u40 40),(R (R Z6763 u64 64) u128 128),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2779,(R Z7339 u24 24),Z2779,Z2779⟩,⟨Z3856,(R (R Z7798 u40 40) u108 108),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7803 u40 40),(R u1 Z9 1)⟩,⟨(R Z1118 u24 24),(R (R Z5310 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1957,Z6774,Z1957,Z1957⟩,⟨(R Z2784 u120 120),(R Z7344 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z141,(R (R Z4247 u15 15) u79 79),Z141,Z141⟩,⟨Z1317,Z5567,Z1317,Z1317⟩,⟨Z2198,(R Z6972 u24 24),Z2198,Z2198⟩,⟨Z3023,(R Z7531 u40 40),Z3023,Z3023⟩⟩,⟨⟨Z455,(R (R (R Z4769 u15 15) u72 72) u79 79),Z455,Z455⟩,⟨(R u93 Z1490 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z7105,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z7618,Z3337,Z3337⟩⟩,⟨⟨Z933,(R (R Z5205 u15 15) u79 79),Z933,Z933⟩,⟨Z1755,Z6430,Z1755,Z1755⟩,⟨Z2575,Z7223,Z2575,Z2575⟩,⟨Z3633,(R Z7702 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4009 u72 72),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u65 Z30 65)⟩,⟨Z1145,Z5354,Z1145,Z1145⟩,⟨Z1976,(R (R Z6818 u24 24) u92 92),Z1976,Z1976⟩,⟨(R u49 Z2902 49),Z7367,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4336,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1358,Z5620,Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R Z7011 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3052,(R (R Z7563 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z536 u12 12),(R Z4789 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6114,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2470 80),(R Z7122 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,(R (R Z7641 u24 24) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z983,(R (R Z5225 u15 15) u79 79),Z983,Z983⟩,⟨(R Z1812 u103 103),(R Z6510 u92 92),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7249 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,(R (R (R Z7722 u64 64) u92 92) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4196 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1183,Z5400,Z1183,Z1183⟩,⟨Z2083,Z6842,Z2083,Z2083⟩,⟨Z2967,(R (R Z7394 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u14 Z267 14),Z4452,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1406,Z5690,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z7054,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z7582 u92 92),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4826 u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6186 u24 24),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2511 113),(R (R Z7145 u40 40) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z5249 u15 15) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1845,Z6586,Z1845,Z1845⟩,⟨Z2669,Z7280,Z2669,Z2669⟩,⟨Z3762,(R Z7749 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4218 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5466,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2161,Z6872,Z2161,Z2161⟩,⟨Z2988,(R (R Z7504 u24 24) u40 40),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4596,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1437 u12 12),Z5808,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7085,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7600,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z883,(R Z4873 u72 72),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6354 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7181 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5274 u15 15) u79 79),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1871,Z6682,Z1871,Z1871⟩,⟨(R u56 Z2745 56),Z7326,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3829,(R Z7776 u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1124,Z5324,Z1124,Z1124⟩,⟨Z1963,(R Z6795 u92 92),Z1963,Z1963⟩,⟨(R u56 Z2794 56),(R Z7351 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z160,Z4262,Z160,Z160⟩,⟨Z1327,Z5589,Z1327,Z1327⟩,⟨Z2211,(R Z6979 u24 24),Z2211,Z2211⟩,⟨(R u127 Z3030 127),Z7537,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u14 Z476 14),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),(R Z6054 u24 24),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7109 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3355,(R (R Z7626 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z945,(R (R Z5210 u15 15) u79 79),Z945,Z945⟩,⟨Z1761,(R Z6454 u24 24),Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R (R Z7230 u24 24) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,(R (R Z7706 u40 40) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,(R Z4016 u72 72),(R (R Z7841 u64 64) u128 128),Z35⟩,⟨Z1160,Z5363,Z1160,Z1160⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z6822 u24 24) u108 108),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z7375 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4358,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1365,Z5641,Z1365,Z1365⟩,⟨Z2247,(R (R Z7026 u64 64) u128 128),Z2247,Z2247⟩,⟨Z3060,(R Z7569 u24 24),Z3060,Z3060⟩⟩,⟨⟨(R u76 Z547 76),(R Z4797 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1531 93),Z6130,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R Z7130 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3424,(R (R Z7645 u24 24) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z988,(R (R Z5230 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1817 u103 103),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7259,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,(R (R (R Z7731 u64 64) u92 92) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4200 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,Z5410,Z1191,Z1191⟩,⟨(R u109 Z2116 109),(R Z6848 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2972,(R Z7490 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4490,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1410 u92 92),Z5711,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),Z7058,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),(R Z7586 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4836 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6214,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7152 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R (R Z7663 u24 24) u40 40),Z3498,Z3498⟩⟩,⟨⟨Z1019,(R (R Z5255 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1851,(R Z6606 u40 40),Z1851,Z1851⟩,⟨(R Z2676 u120 120),(R Z7308 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3767,(R (R Z7758 u64 64) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4227 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨Z2179,(R (R Z6880 u64 64) u128 128),Z2179,Z2179⟩,⟨Z2992,(R Z7509 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4616,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1469 29),Z5962,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z7089,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,(R (R Z7605 u40 40) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z905,(R Z4896 u72 72),Z905,Z905⟩,⟨Z1712,(R Z6374 u108 108),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z7204 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z1065,(R (R Z5280 u15 15) u79 79),Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z6734,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z7332 u24 24) u92 92),Z2754,Z2754⟩,⟨Z3840,Z7785,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7818 u108 108),(R u65 Z22 65)⟩,⟨Z1135,Z5333,Z1135,Z1135⟩,⟨Z1967,(R (R Z6805 u64 64) u128 128),Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),Z7357,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4294,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1342,Z5598,Z1342,Z1342⟩,⟨Z2232,(R (R Z6984 u40 40) u92 92),Z2232,Z2232⟩,⟨Z3034,(R Z7547 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),(R Z6070 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7113 u24 24),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3375,(R (R Z7633 u24 24) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z960,(R (R Z5215 u15 15) u79 79),Z960,Z960⟩,⟨(R u39 Z1770 39),(R Z6470 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R Z7236 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R (R Z7713 u92 92) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),Z5376,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6827 u24 24),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2946,(R Z7380 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4396,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z5661,Z1380,Z1380⟩,⟨Z2254,Z7037,Z2254,Z2254⟩,⟨Z3067,(R Z7573 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R Z564 u79 79),(R Z4804 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),(R Z6142 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3451,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z993,(R (R Z5238 u15 15) u79 79),Z993,Z993⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R u56 Z2645 56),(R Z7266 u40 40),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3735,(R (R Z7740 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4206 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,Z5434,Z1197,Z1197⟩,⟨Z2136,(R (R Z6856 u40 40) u108 108),Z2136,Z2136⟩,⟨Z2978,(R Z7494 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z298 u78 78),Z4528,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1418,Z5722,Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z7062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7590 u108 108),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R Z4847 u72 72),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80)⟩,⟨(R u80 Z1640 80),(R Z6246 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R (R Z7667 u24 24) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z1027,(R (R Z5261 u15 15) u79 79),Z1027,Z1027⟩,⟨Z1860,(R Z6634 u108 108),Z1860,Z1860⟩,⟨Z2681,Z7314,Z2681,Z2681⟩,⟨Z3794,(R (R Z7767 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4232 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z5496,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),(R Z6906 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,(R (R Z7515 u92 92) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4662,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1474 29),(R Z5986 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R Z7096 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,(R Z7609 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z920,(R (R Z5195 u15 15) u79 79),Z920,Z920⟩,⟨Z1734,(R (R Z6398 u64 64) u128 128),Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,(R (R Z7690 u92 92) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z6747 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2770,(R (R Z7336 u24 24) u108 108),Z2770,Z2770⟩,⟨Z3849,(R (R Z7795 u64 64) u128 128),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u65 Z26 65)⟩,⟨Z1140,Z5343,Z1140,Z1140⟩,⟨Z1972,(R Z6811 u108 108),Z1972,Z1972⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7363 u108 108),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z176 76),Z4322,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1354 u92 92),Z5608,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2236 u108 108),(R (R Z7000 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3042 127),Z7554,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4784 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6086,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7118 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R (R Z7637 u24 24) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z969,(R (R Z5220 u15 15) u79 79),Z969,Z969⟩,⟨Z1789,(R Z6498 u92 92),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R (R Z7240 u40 40) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,(R Z7718 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4191 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1179,Z5385,Z1179,Z1179⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z6838 u64 64) u92 92) u128 128),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2958,Z7385,Z2958,Z2958⟩⟩,⟨⟨(R u14 Z258 14),Z4432,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1401,Z5670,Z1401,Z1401⟩,⟨(R Z2265 u12 12),Z7044,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3080,(R Z7578 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4810 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z7140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7655 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z1003,(R (R Z5244 u15 15) u79 79),Z1003,Z1003⟩,⟨Z1832,(R (R Z6567 u64 64) u128 128),Z1832,Z1832⟩,⟨Z2662,(R Z7272 u108 108),Z2662,Z2662⟩,⟨Z3758,(R Z7744 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4211 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1228,Z5454,Z1228,Z1228⟩,⟨Z2156,(R Z6863 u108 108),Z2156,Z2156⟩,⟨Z2984,Z7498,Z2984,Z2984⟩⟩,⟨⟨(R u39 Z307 39),Z4564,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1426,Z5768,Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z7066,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3254 127),(R (R Z7596 u64 64) u128 128),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6270,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z7175,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R (R Z7671 u24 24) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5266 u15 15) u79 79),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1867,Z6654,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R Z7321 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3811,(R Z7771 u40 40),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4243 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5526,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z6954,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3002,(R Z7524 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4700,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z6002 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z7100 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z7613 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z927,(R (R Z5199 u15 15) u79 79),Z927,Z927⟩,⟨Z1749,Z6414,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z7218,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z1095,(R (R Z5300 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1951,(R Z6767 u24 24),Z1951,Z1951⟩,⟨Z2780,(R Z7340 u24 24),Z2780,Z2780⟩,⟨Z3857,(R (R Z7799 u40 40) u108 108),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7804 u40 40),(R u1 Z10 1)⟩,⟨(R Z1119 u24 24),Z5317,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1960,(R (R Z6778 u64 64) u128 128),Z1960,Z1960⟩,⟨(R Z2786 u120 120),(R (R Z7345 u40 40) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z147,(R (R Z4248 u15 15) u79 79),Z147,Z147⟩,⟨Z1321,Z5578,Z1321,Z1321⟩,⟨Z2199,(R Z6973 u24 24),Z2199,Z2199⟩,⟨(R u127 Z3026 127),(R Z7532 u108 108),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z459,(R (R (R Z4770 u15 15) u72 72) u79 79),Z459,Z459⟩,⟨(R u93 Z1491 93),(R (R Z6027 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u78 78),(R (R Z7106 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩,⟨⟨Z934,(R (R Z5206 u15 15) u79 79),Z934,Z934⟩,⟨Z1756,Z6434,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,(R Z7703 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4010 u72 72),(R (R (R Z7832 u64 64) u108 108) u128 128),(R u65 Z31 65)⟩,⟨Z1146,Z5356,Z1146,Z1146⟩,⟨(R u39 Z1990 39),(R Z6819 u24 24),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2916,Z7368,Z2916,Z2916⟩⟩,⟨⟨(R Z190 u72 72),Z4344,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1359 u92 92),Z5622,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2241,Z2241⟩,⟨Z3054,(R (R Z7565 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z541 76),(R Z4790 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1527 93),Z6118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),(R Z7126 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3417,(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z984,(R (R Z5226 u15 15) u79 79),Z984,Z984⟩,⟨(R Z1813 u103 103),(R Z6514 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4197 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z5401,Z1184,Z1184⟩,⟨(R u45 Z2084 45),Z6843,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2968,(R (R Z7396 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z270,Z4458,Z270,Z270⟩,⟨(R Z1407 u92 92),Z5696,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),Z7055,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7583 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4828 u72 72),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1606,(R Z6190 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z7146 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R (R (R Z7660 u24 24) u40 40) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z5251 u15 15) u79 79),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1847,(R (R Z6598 u64 64) u128 128),Z1847,Z1847⟩,⟨Z2670,(R (R Z7282 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3763,(R Z7751 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4219 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5467,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2170,(R (R Z6873 u64 64) u128 128),Z2170,Z2170⟩,⟨Z2989,(R (R Z7505 u24 24) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4602,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1438 u12 12),Z5841,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7601,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z894,(R Z4886 u72 72),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6358 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z7182,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3581,(R Z7683 u24 24),Z3581,Z3581⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z5275 u15 15) u79 79),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6694,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2748 56),Z7327,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3830,(R Z7779 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1132,Z5325,Z1132,Z1132⟩,⟨Z1964,(R Z6799 u108 108),Z1964,Z1964⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z162 u12 12),Z4278,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1328,Z5591,Z1328,Z1328⟩,⟨Z2229,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2229,Z2229⟩,⟨(R u127 Z3031 127),(R (R Z7538 u64 64) u128 128),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6058 u92 92),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7110 u24 24) u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3357,(R (R Z7629 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z953,(R (R Z5211 u15 15) u79 79),Z953,Z953⟩,⟨Z1762,(R Z6458 u24 24),Z1762,Z1762⟩,⟨(R u49 Z2586 49),(R (R Z7231 u24 24) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,(R (R Z7709 u40 40) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u72 72),(R (R Z7842 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1165,Z5366,Z1165,Z1165⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6823 u24 24),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2933 113),(R (R (R Z7376 u40 40) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4360,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,Z5654,Z1368,Z1368⟩,⟨Z2248,(R (R Z7030 u64 64) u128 128),Z2248,Z2248⟩,⟨Z3061,(R (R Z7570 u24 24) u40 40),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z548 76),(R Z4800 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1533 93),Z6134,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z7131,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,(R Z7646 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z989,(R (R Z5232 u15 15) u79 79),Z989,Z989⟩,⟨Z1818,Z6534,Z1818,Z1818⟩,⟨Z2628,Z7262,Z2628,Z2628⟩,⟨Z3730,(R Z7733 u40 40),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4202 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5426,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z6849 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z7491,Z2973,Z2973⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4492,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1411 u92 92),Z5715,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7059,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3182 u64 64),(R (R (R Z7587 u64 64) u92 92) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4842 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6218,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7153 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R (R Z7664 u24 24) u40 40),Z3500,Z3500⟩⟩,⟨⟨Z1021,(R (R Z5256 u15 15) u79 79),Z1021,Z1021⟩,⟨Z1854,(R Z6610 u40 40),Z1854,Z1854⟩,⟨(R Z2677 u120 120),(R Z7309 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3773,Z7760,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4228 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5476,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R Z6882 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2993,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z354,Z4650,Z354,Z354⟩,⟨(R u29 Z1470 29),Z5974,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7093,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3319,(R Z7606 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z906,(R Z4901 u72 72),Z906,Z906⟩,⟨Z1723,Z6378,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7206,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R Z6736 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2759,(R Z7333 u24 24),Z2759,Z2759⟩,⟨Z3843,(R (R Z7786 u64 64) u128 128),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R Z7819 u108 108),(R u65 Z23 65)⟩,⟨Z1136,Z5340,Z1136,Z1136⟩,⟨Z1968,(R Z6806 u24 24),Z1968,Z1968⟩,⟨(R u56 Z2841 56),Z7358,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z166 u12 12),Z4296,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1343,Z5599,Z1343,Z1343⟩,⟨Z2233,(R Z6986 u92 92),Z2233,Z2233⟩,⟨Z3035,(R Z7550 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6074 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2435,(R Z7114 u24 24),Z2435,Z2435⟩,⟨Z3382,(R (R Z7634 u24 24) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z962,(R (R Z5216 u15 15) u79 79),Z962,Z962⟩,⟨(R u39 Z1782 39),(R Z6474 u24 24),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,(R (R Z7715 u92 92) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4040 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,Z5380,Z1175,Z1175⟩,⟨Z2067,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2067,Z2067⟩,⟨Z2947,(R Z7381 u108 108),Z2947,Z2947⟩⟩,⟨⟨Z244,Z4404,Z244,Z244⟩,⟨Z1383,Z5665,Z1383,Z1383⟩,⟨Z2256,Z7040,Z2256,Z2256⟩,⟨Z3068,(R Z7574 u24 24),Z3068,Z3068⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4806 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z6150,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2502 49),(R Z7137 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3452,(R (R Z7652 u24 24) u40 40),Z3452,Z3452⟩⟩,⟨⟨Z997,(R (R Z5240 u15 15) u79 79),Z997,Z997⟩,⟨Z1826,Z6550,Z1826,Z1826⟩,⟨(R u56 Z2646 56),(R Z7267 u40 40),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3739,(R (R Z7741 u40 40) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4207 u15 15) u79 79),Z87,Z87⟩,⟨Z1198,Z5436,Z1198,Z1198⟩,⟨Z2150,(R Z6857 u40 40),Z2150,Z2150⟩,⟨Z2979,Z7495,Z2979,Z2979⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4532,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1420,Z5732,Z1420,Z1420⟩,⟨(R u109 Z2317 109),Z7063,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7591,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4849 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1646 80),(R Z6250 u92 92),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2521 113),Z7168,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,(R (R Z7668 u24 24) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z1028,(R (R Z5262 u15 15) u79 79),Z1028,Z1028⟩,⟨Z1863,(R Z6638 u108 108),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z7318,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3797,(R (R Z7768 u64 64) u128 128),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4234 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5500,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),(R Z6909 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z7516 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4664,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1476 29),Z5990,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7097,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3325,(R Z7610 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z922,(R (R Z5196 u15 15) u79 79),Z922,Z922⟩,⟨Z1735,(R Z6402 u24 24),Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z7215 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,(R Z7691 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u40 40),(R Z6752 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2777,(R Z7337 u24 24),Z2777,Z2777⟩,⟨Z3854,(R (R Z7796 u64 64) u128 128),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3988 u72 72),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u65 Z27 65)⟩,⟨Z1142,Z5345,Z1142,Z1142⟩,⟨Z1973,Z6812,Z1973,Z1973⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z7364,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z177,Z4330,Z177,Z177⟩,⟨(R Z1355 u92 92),Z5610,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2237 u108 108),(R (R Z7008 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3043 127),Z7555,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z512,(R Z4785 u72 72),Z512,Z512⟩,⟨(R u29 Z1507 29),Z6094,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7119 u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3397,(R (R Z7638 u24 24) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z979,(R (R Z5222 u15 15) u79 79),Z979,Z979⟩,⟨Z1799,(R (R Z6502 u40 40) u92 92),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z7241 u92 92) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R Z7719 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4192 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5387,Z1180,Z1180⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6839,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z7386,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z261 14),Z4442,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1402,Z5673,Z1402,Z1402⟩,⟨(R Z2266 u12 12),(R Z7045 u40 40),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7579 u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4811 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6170,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2508 113),Z7141,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7656 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z1004,(R (R Z5245 u15 15) u79 79),Z1004,Z1004⟩,⟨Z1833,(R Z6574 u108 108),Z1833,Z1833⟩,⟨Z2663,(R Z7273 u108 108),Z2663,Z2663⟩,⟨Z3759,(R Z7745 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4214 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1229,Z5455,Z1229,Z1229⟩,⟨Z2157,(R Z6864 u108 108),Z2157,Z2157⟩,⟨Z2985,(R (R Z7500 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u39 Z310 39),Z4568,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1428,Z5769,Z1428,Z1428⟩,⟨(R u109 Z2322 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3255 127),(R Z7597 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6274,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7176 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3533,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5268 u15 15) u79 79),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1868 u108 108),(R (R Z6670 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2731 u125 125),Z7322,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3813,(R Z7772 u40 40),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4244 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,Z5530,Z1304,Z1304⟩,⟨Z2189,(R (R Z6958 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3009,Z7525,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),Z4722,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z6006,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z7101,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,(R Z7614 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z928,(R (R Z5201 u15 15) u79 79),Z928,Z928⟩,⟨Z1750,(R Z6418 u40 40),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z7219 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,(R (R Z7697 u40 40) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z1114,(R (R Z5301 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1953,Z6769,Z1953,Z1953⟩,⟨(R Z2781 u120 120),(R Z7341 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3860,(R (R Z7800 u40 40) u108 108),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28170 ok28170)
