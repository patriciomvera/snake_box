import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 98966650126366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295867589) (lf 828747553654112278) (lf 14295867589) (lf 14295867589)) (node (lf 15638257863) (lf 7305739397988488773654) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907719) (lf 131952334995496) (lf 9731907719) (lf 9731907719)) (node (lf 34637770711055) (lf 1080981565829988392) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 972878684984377400) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896979) (lf 135253084520516) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731948684) (lf 15033172003) (lf 9731948684) (lf 9731948684)) (node (lf 65424633159703) (lf 112162266251316) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1153011673687425032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 8781478932684030279718) (lf 3449251) (lf 3449251))) (node (node (lf 5973155861) (lf 16107307120) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 698140414741495816) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 8781478919489890746382) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 972886377069412422) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 107214061830190) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 963857187447881758) (lf 31339370061863) (lf 31339370061863)) (node (lf 15637995717) (lf 13288562758) (lf 15637995717) (lf 15637995717)) (node (lf 1958123) (lf 9076870023447705403414) (lf 1958123) (lf 1958123))) (node (node (lf 9887797121271134789636) (lf 11543273516) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1071961176664227982) (lf 7527136367765052981292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 1071965573368102982) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 134154915053656) (lf 16443547861) (lf 16443547861))) (node (node (lf 3557007381) (lf 864777999537930270) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7305739390291907379208) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 1044936275599491120) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 7969669061156398088212) (lf 876645) (lf 876645)) (node (lf 3227975) (lf 1153056760107286632) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 85767142006812) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 95662746484776) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 882795697320525860) (lf 5302231115) (lf 5302231115)) (node (lf 1876173) (lf 108862791794726) (lf 1876173) (lf 1876173))) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 819750794927980590) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 140753461534830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 9076545771971115532324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822230220957683957892) (lf 783720902826508332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 666609716033650700) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 134148203872304) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399822) (lf 8855301932278463594524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 698139315632504846) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 7231952420594004721684) (lf 1990851) (lf 1990851)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 1080953531370700830) (lf 4764917767) (lf 4764917767)) (node (lf 11068262641749675245580) (lf 918839882200645672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738501) (lf 1098969578946330662) (lf 14832738501) (lf 14832738501)) (node (lf 131957436268718) (lf 2097200) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96216999387275) (lf 1080976068271767587) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025331) (lf 116559910174766) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 9127198728) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105589) (lf 9076680879959936892964) (lf 2105589) (lf 2105589))) (node (node (lf 118209782210711) (lf 100065222443062) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 8855401042256591503444) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 90169483231246) (lf 15101304989) (lf 15101304989)) (node (lf 3522863) (lf 1071957873766563896) (lf 3522863) (lf 3522863))) (node (node (lf 29140078370853) (lf 819741997224230942) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 10403086356) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 8264961087021922041886) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 1044920335768289302) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 1153022669743390742) (lf 16040911015) (lf 16040911015))) (node (node (lf 80396297311661228071944203) (lf 783720904101576748) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 16107044904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756686) (lf 1107986671658254392) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 127556637229126) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 16107044931) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 7969741112153366380552) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 1153030367398641702) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832359645192) (lf 8264852999531353325596) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1400987) (lf 85221278351368) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 7969885230639977381902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 1153049061244076102) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 13087408206) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 15637995657) (lf 14496784472) (lf 15637995657) (lf 15637995657)) (node (lf 1974507) (lf 101166076067876) (lf 1974507) (lf 1974507))) (node (node (lf 95118293049483) (lf 918829992434565166) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622121) (lf 7896125292435443646508) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327403610133) (lf 130852286480464) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 134155988795496) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 10604380190) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 918839882334961728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 8781478916191355863048) (lf 778323) (lf 778323)) (node (lf 3522841) (lf 107757508788272) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038606860) (lf 7527055294175667142684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548461) (lf 747682759690207244) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 107762072190996) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 1080949679992627228) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 819754091852234792) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1071946881670430756) (lf 15772262603) (lf 15772262603)) (node (lf 1080992568731861164) (lf 130853024677926) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 7527046286980976582794) (lf 107215269249088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 7822284274044454305838) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 5534689829625983565832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815065) (lf 972867685371478052) (lf 7986815065) (lf 7986815065))) (node (node (lf 2080563207) (lf 11543904300) (lf 2080563207) (lf 2080563207)) (node (lf 466997) (lf 13690847308) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 118756651761676) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 1071975465952673840) (lf 3326245) (lf 3326245))) (node (node (lf 855771350710796430) (lf 112160655638556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8560117993903508357140) (lf 7047258181) (lf 7047258181)) (lf 3539287))) (node (node (node (lf 11208302727) (lf 94568939094056) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 1080969471201902632) (lf 11611234469) (lf 11611234469)) (node (lf 990904631520952460) (lf 107762541953072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 118759604551736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911371) (lf 13690830915) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 9127460872) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952545) (lf 828753594659766310) (lf 17248952545) (lf 17248952545))) (node (node (lf 963870386419851410) (lf 12886081600) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 1810637) (lf 108861181181966) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 9076770962947600744504) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414894044026257412) (lf 963857187447570462) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 828747553519894548) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 738672805482364950) (lf 7449944167) (lf 7449944167)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 7896071241543333707806) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504854511682) (lf 11141341222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 9076680872263355498518) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 918841537910636588) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 7822203208151649861676) (lf 105015105872015) (lf 105015105872015)) (node (lf 102158438002440724053245970) (lf 972885282054144068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 14496235600) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 810733704497758236) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 828737101985349640) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 140748629082150) (lf 3326217) (lf 3326217))) (node (node (lf 237595) (lf 864776894657396764) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 85221278613512) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490649) (lf 140747018469390) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 1108004263508508752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 1179683) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 131951999451166) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143113) (lf 15972917358) (lf 15638143113) (lf 15638143113)) (node (lf 1925293) (lf 118758262374436) (lf 1925293) (lf 1925293))) (node (node (lf 95117487743109) (lf 11677319203) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 1008900880974069804) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 1044953871208480856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798700558169410289718) (lf 135255903092846) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626117) (lf 100065222246440) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 963875879145553984) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1153030365385375752) (lf 680011) (lf 680011)) (node (lf 3473693) (lf 140750642249776) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 7084360458003596869660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 891797947766325260) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 127553281785876) (lf 1876131) (lf 1876131)) (lf 3178833))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 954862082686615592) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 91269867372582) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 13153894448) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 25840603750411) (lf 12886237248) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 7822338317239982850094) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 7969660047360073564168) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 1107975676205858852) (lf 7852597305) (lf 7852597305))) (node (node (lf 30238650327059) (lf 954858788178526254) (lf 30238650327059) (lf 30238650327059)) (node (lf 466985) (lf 123158993305676) (lf 466985) (lf 466985)) (node (lf 6510321741) (lf 972854491232206860) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 140753058463792) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140077751713934) (lf 10469621788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 891797947900542990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 9076870022348193775636) (lf 6778560549) (lf 6778560549)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 100059182333987) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 13690830888) (lf 12684992653) (lf 12684992653)) (node (lf 61029271330887) (lf 127553751547952) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657386792661942320) (lf 135252279214136) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 783705509597364358) (lf 131954482479182) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 8264961099116549947444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 135249057988616) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303352131776) (lf 972868784883105830) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1543675913) (lf 13691387980) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 131956428636256) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 130851414065166) (lf 6510338135) (lf 6510338135)) (node (lf 3506485) (lf 9076870042139403075640) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 7527046288075924013086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 972862741596012564) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 747680004737122326) (lf 7986864231) (lf 7986864231)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 86871082819614) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 918821190637289502) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036103) (lf 12349038648) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 1107967979624726550) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 963877534184423468) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1107993270875504708) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 16509747280) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 10470162460) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 112162400469046) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1044909887320358920) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 1153056755678101542) (lf 3244301) (lf 3244301))) (node (node (lf 1286299) (lf 1008892084880736284) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 1098963530357309448) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1153056754067488782) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293509) (lf 1108016358136594512) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 107212853018652) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 94563234840616) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044953874094915720) (lf 2097307) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175112365) (lf 135250937036836) (lf 16175112365) (lf 16175112365))) (node (node (lf 112711552868493) (lf 819754091852234787) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333678120) (lf 117659287601196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134704738771141) (lf 1108013062084804712) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259766) (lf 747687701318516772) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 810733704834072708) (lf 116557896908840) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 116561118134336) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 8560262102494514708488) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 140750776483888) (lf 3440927) (lf 3440927))) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1071941932861472780) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 17181081620) (lf 1892515) (lf 1892515)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 819744752982736926) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 963870381587218472) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052438445024641036) (lf 91269867634726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507192058031) (lf 15570108464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879698046982) (lf 112163272900684) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 963865983540903982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 675614716265152520) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693418338057388088) (lf 8560118002699601379364) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532435) (lf 954862086713409588) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416630964) (lf 1080981565829988430) (lf 12416630964) (lf 12416630964)) (node (lf 6241755165) (lf 7305586271203111387150) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 8560181064089500958776) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 1071941932995690510) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 101165136543766) (lf 15638241445) (lf 15638241445)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 13086867496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 639016) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 17181138992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952559) (lf 118760409858116) (lf 17248952559) (lf 17248952559))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 6789140484234552836104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 1107976775717486630) (lf 3219847) (lf 3219847))) (node (node (lf 5972877321) (lf 14228258900) (lf 5972877321) (lf 5972877321)) (node (lf 1548467) (lf 130852286586990) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1153012773601722382) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 1098986069003206724) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 783713201815928862) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412128261) (lf 10067337238) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 82468741185558) (lf 7986798631) (lf 7986798631)) (lf 3244399))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 7084369466302363254814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 882790749182656534) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 7969822184643240591382) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 131954482479144) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 14362001448) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078771788) (lf 1044936279022436408) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577896691) (lf 17181474884) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948680) (lf 15033172035) (lf 9731948680) (lf 9731948680)) (node (lf 93694038668630720082395158) (lf 12080234548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 747672308155727880) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 9076626837863919976486) (lf 3482023) (lf 3482023))) (node (node (lf 5973155849) (lf 711654508266242076) (lf 5973155849) (lf 5973155849)) (node (lf 1564827) (lf 10402988040) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 9076626824669780443150) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1107994367903793222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 112163273441356) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1080950779504345118) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 655387) (lf 13356277897) (lf 13356277897)) (node (lf 1925323) (lf 1153056754604359702) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720907) (lf 13087637548) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365801) (lf 105564659515436) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158341) (lf 1098987171132375110) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 135254426697816) (lf 16443547829) (lf 16443547829))) (node (node (lf 5704491029) (lf 918821195066474526) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 828737103596027912) (lf 761939) (lf 761939)) (node (lf 3408153) (lf 1071957873766367280) (lf 3408153) (lf 3408153))) (node (node (lf 10478020865789331144716) (lf 8855211860285916020764) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 698140415009931276) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 90169885884436) (lf 827427) (lf 827427)) (node (lf 3293511) (lf 1153056760509939822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 107212853329948) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 963865983540641832) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 891802896575283236) (lf 7181279307) (lf 7181279307)) (node (lf 1876141) (lf 11140726822) (lf 1876141) (lf 1876141))) (node (node (lf 6346382602072256233604) (lf 12214362166) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 140753998405750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 1153012775078117412) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087519248516) (lf 864785696119324716) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543157) (lf 131954281152576) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 9395634188) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 135247849717808) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572064459407374) (lf 105563585773596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 698140415144149006) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 7305739396888977145876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (node (lf 11068316686594672508940) (lf 105558351282216) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 1107976778201088038) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 107764488110136) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 87420906365063) (lf 1080976071694614604) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 8855401021365870575662) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 101164197019656) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105565) (lf 8560262117887677497380) (lf 2105565) (lf 2105565))) (node (node (lf 118209782145159) (lf 12214992950) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 117661971955796) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 91268994875406) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 1107986671322398776) (lf 3178801) (lf 3178801))) (node (node (lf 88253503491431971867082756) (lf 864777994169024542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 738675560972320788) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 130851950936086) (lf 16443547813) (lf 16443547813)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 8855256897381701435422) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 1071941933532561430) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 7305793441184017317910) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 819749693805658147) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 6715398563727063498796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756684) (lf 140749837656120) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577880243) (lf 130855172161606) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 8560036922513145774088) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 972868784883367974) (lf 3211529) (lf 3211529))) (node (node (lf 1261056277933637640) (lf 8855148809891132719132) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 855787295240175770) (lf 828747552714588168) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348688) (lf 9076689875064563744782) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1153052359779008582) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 116557896908867) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 8855401012569777553438) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143173) (lf 14496522328) (lf 15638143173) (lf 15638143173)) (node (lf 16175161549) (lf 107763145932836) (lf 16175161549) (lf 16175161549))) (node (node (lf 112710479093899) (lf 918841538044854318) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695688745) (lf 112161729380396) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 134150821412944) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 135255500439656) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516339626131) (lf 94567664025640) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7822338327135587500096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9076626821371245559816) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 1044942872669356080) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 8264925057125391384604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548445) (lf 85221546786828) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 108861583835156) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 1080971123422527516) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 864790088797028392) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1098968479434702884) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 135251071254566) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 954868679756505152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 7896071250339426730030) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 81372987424776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1044925280483147812) (lf 7986815033) (lf 7986815033))) (node (node (lf 3691241495) (lf 864786795630952494) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 8855392030659290234956) (lf 4362543145) (lf 4362543145)) (node (lf 999920077649821850) (lf 130851279847436) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162407) (lf 1108004263508508720) (lf 3162407) (lf 3162407))) (node (node (lf 999886538786652302) (lf 954848888547295260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 85221681004558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1153022669609173012) (lf 7047258149) (lf 7047258149)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 107213926793256) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 12885426216) (lf 11611234445) (lf 11611234445)) (node (lf 61028331806791) (lf 108862053597232) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913457) (lf 127555697705016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952513) (lf 882796790993518630) (lf 17248952513) (lf 17248952513))) (node (node (lf 963870385950048390) (lf 112159850348620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 8855446079352376918102) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 9530114062) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 1153040264211398712) (lf 3375413) (lf 3375413))) (node (node (lf 99517413499013) (lf 10603528222) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 882790749048438804) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 6789140491931134230550) (lf 7986815079) (lf 7986815079)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 8265006123018195828766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 1269808) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 891795194960723990) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 94568939372588) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 95669054717996) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (node (lf 7852679253) (lf 15570108496) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161207443) (lf 864776900026302492) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 729173) (lf 882780298319101960) (lf 729173) (lf 729173)) (node (lf 3522827) (lf 8560262118987189125158) (lf 3522827) (lf 3522827))) (node (node (lf 253979) (lf 918820090991149084) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 972862740790706184) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 9076770939857856561166) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178821) (lf 140751984590928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 1335440) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 783720896249823272) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557845958852) (lf 16509747227) (lf 127557845958852) (lf 127557845958852)) (node (lf 15772262573) (lf 127554355527716) (lf 15772262573) (lf 15772262573))) (node (node (lf 112709673787525) (lf 11678277678) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446957) (lf 1080958476085739564) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 1071975468972752984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805995245751) (lf 17181818990) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670533) (lf 105562780467240) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 1080969471202017344) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 972852292208951304) (lf 679963) (lf 679963)) (node (lf 3522845) (lf 972886377069330480) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 85221547048972) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 130851816718356) (lf 1925351) (lf 1925351)) (lf 3211601))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 12080021544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 828753601303609382) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 13288128560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794827) (lf 12885450816) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 8855355985369596788782) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 82472499068936) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 140748494602276) (lf 7852466233) (lf 7852466233))) (node (node (lf 47830836371475) (lf 963865987433283630) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 131955086458956) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 140746884251660) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 140753461166128) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 85221681266702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1908965) (lf 90170020102166) (lf 1908965) (lf 1908965)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 100066497314856) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 116553870327848) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 130852286480432) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488242360368) (lf 17181376568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 783713206245908618) (lf 639043) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 100067638165556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 17180983304) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 1044926379994775590) (lf 3162371) (lf 3162371))) (node (node (lf 3825393685) (lf 117657408553038) (lf 3825393685) (lf 3825393685)) (node (lf 1007667) (lf 90170356359204) (lf 1007667) (lf 1007667)) (node (lf 6510338127) (lf 135249460641806) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 7969885260326791331908) (lf 3522869) (lf 3522869))) (node (node (lf 1026919682161262724) (lf 8855211861385427648542) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 1044920335634071572) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 7305658333195195957270) (lf 7449927751) (lf 7449927751)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 13087408168) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 8855355976573503766558) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 13154607172) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 8560262110191096102934) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 1008913530458210348) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 7527091331768779194412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 140750642962500) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 2097232) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329107) (lf 86871082598430) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669463) (lf 963870381587415094) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 1071931485487235080) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 891813885987192880) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 1080949679992406044) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 82473304375316) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342661) (lf 140753998102608) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 783715955829489692) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 11543085096) (lf 57728186064937) (lf 57728186064937)) (node (lf 127557845958792) (lf 747687708499165220) (lf 127557845958792) (lf 127557845958792)) (node (lf 1974477) (lf 17181212708) (lf 1974477) (lf 1974477))) (node (node (lf 95118293049477) (lf 1080962874132160564) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 140753058881640) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805928128694) (lf 6789149506826970382372) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 954848892909928580) (lf 117657408553000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 8855401031261475225664) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 1153049057083326472) (lf 1810635) (lf 1810635)) (node (lf 3473695) (lf 118753162035248) (lf 3473695) (lf 3473695))) (node (node (lf 10551816850382935736334) (lf 7822284264148849655836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 1098963530625744908) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 738671705970737172) (lf 1990891) (lf 1990891)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 864777994370547742) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 1008906378532012072) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 972868789379727398) (lf 13758980293) (lf 13758980293)) (node (lf 131957436268774) (lf 15972810800) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9961593105863866925062) (lf 954875276826345507) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593222676) (lf 11677581358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 7969669054559328321544) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 8781478931584518651940) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782145171) (lf 12080775220) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886417590) (lf 14362001486) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 675618014800035854) (lf 15101305045) (lf 15101305045)) (node (lf 3359023) (lf 9076689898154307928120) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 123155772080156) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1098963530759962638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269)) (lf 3473761))) (node (node (node (lf 1122313) (lf 116561319460904) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 1008922871206674472) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 882806692436803640) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 127556503011396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 1080981569252753494) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 105565196386356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 7969732104954111623176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 140748628820006) (lf 3293443) (lf 3293443))) (node (node (lf 5973155863) (lf 14362476630) (lf 5973155863) (lf 5973155863)) (node (lf 1548459) (lf 698134917183275016) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 140747018207246) (lf 6375989279) (lf 6375989279)) (node (lf 3522871) (lf 1107993268392165444) (lf 3522871) (lf 3522871))) (node (node (lf 56628540203047) (lf 8264925058224903012382) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918561476612) (lf 738675561106538518) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6912794663) (lf 972859988790083606) (lf 6912794663) (lf 6912794663)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3211639) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 7527091324072197799966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 891797948437413910) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 8560117995003019984918) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174032212100) (lf 1335336) (lf 79174032212100) (lf 79174032212100)) (node (lf 91276186993368266130636814) (lf 1080987063388209192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791076940) (lf 1071957876786708536) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662547) (lf 13288210502) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731932296) (lf 15033983072) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 6789149491433807593480) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 1153022670817132582) (lf 3547567) (lf 3547567))) (node (node (lf 1261038683465875464) (lf 7822131141761518780444) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 738675560167014408) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1153029266276384782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 8560262136579375169606) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 10939924558) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 10603839518) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143175) (lf 1269840) (lf 15638143175) (lf 15638143175)) (node (lf 1925291) (lf 91270471270436) (lf 1925291) (lf 1925291))) (node (node (lf 95117487743115) (lf 819750800632234030) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622125) (lf 918828887218683948) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 118757658394704) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443416757) (lf 17181638744) (lf 16443416757) (lf 16443416757))) (node (node (lf 3556941829) (lf 86871082909726) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 7969822176946659196936) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 1107986671322202160) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 94568469331996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548469) (lf 10403020812) (lf 1548469) (lf 1548469)) (node (lf 843843) (lf 9932505108) (lf 843843) (lf 843843)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 3154468875) (lf 1008901980485435432) (lf 3154468875) (lf 3154468875)) (node (lf 5167996939) (lf 972867689868099620) (lf 5167996939) (lf 5167996939)) (node (lf 15369609389) (lf 118758396592166) (lf 15369609389) (lf 15369609389))) (node (node (lf 7526974222789667537028) (lf 13087719478) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 8855256906177794457646) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 630578719991365640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913369) (lf 828752495148138532) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 918828891647868972) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 954875276826361932) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 101164465455116) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 17180524592) (lf 3227941) (lf 3227941))) (node (node (lf 105014031999119) (lf 918820091125661724) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 10403037198) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 828743700665794580) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (node (lf 11068316686594672459788) (lf 963875879145439272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758931085) (lf 140748629696550) (lf 13758931085) (lf 13758931085)) (node (lf 131407344877742) (lf 108863999754296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387271) (lf 1080976073842098252) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447573) (lf 117659421818926) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 107761266884616) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105533) (lf 8781695104366632828964) (lf 2105533) (lf 2105533))) (node (node (lf 819742003734659206) (lf 918839886764146752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 8855446078252865290324) (lf 499739) (lf 499739)) (node (lf 1810645) (lf 9529851918) (lf 1810645) (lf 1810645)) (node (lf 3211569) (lf 140749837041720) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 918821190502776862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 747682760227078164) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 100066161770526) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 1098963531296833558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 882787995705966614) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 891820488761327684) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 135253218738246) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 85771570970652) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7527136373262611120182) (lf 101717107957911) (lf 101717107957911)) (node (lf 729175) (lf 9076545756577952743432) (lf 729175) (lf 729175)) (node (lf 3227913) (lf 1044926379995037734) (lf 3227913) (lf 3227913))) (node (node (lf 1261056277933621256) (lf 86871887822876) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362575925) (lf 882790748243132424) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 972855590743834638) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 1153056757825585222) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 131952335257712) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 117658348077086) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564237449) (lf 15570526312) (lf 14564237449) (lf 14564237449)) (node (lf 16175161517) (lf 108862657576996) (lf 16175161517) (lf 16175161517))) (node (node (lf 112711552835723) (lf 107214061289518) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446959) (lf 954857684640317484) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 135250333057104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 17181769832) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 95667175669800) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 8855355995265201438784) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 1153022668803866632) (lf 1007711) (lf 1007711)) (node (lf 3391773) (lf 1071964470836232240) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 8855220867485170778140) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 828747552983023628) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 9932767252) (lf 1990885) (lf 1990885)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 10469269532) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 918833285130780712) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1107975678689460260) (lf 15772246155) (lf 15772246155)) (node (lf 62129856929871) (lf 17181229094) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046286980976582788) (lf 1008913531800387648) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 8265006131814288850990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 1071946878650023972) (lf 7986683961) (lf 7986683961))) (node (node (lf 5838725143) (lf 918829991159496750) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 116561923440716) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 135249326424076) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 140751984590896) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 963856087936253980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 828747553117241358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 972858889278717972) (lf 7852564549) (lf 7852564549)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 95668450738216) (lf 10134610055) (lf 10134610055)) (node (lf 12684992677) (lf 112155421147176) (lf 12684992677) (lf 12684992677)) (node (lf 44535523106831) (lf 10402529328) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856716849) (lf 130854232637496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6420178585566483398790) (lf 117653516173379) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 7084369478396991160372) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 891803990382477350) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870386419851398) (lf 954875280852942924) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 123159664394326) (lf 516123) (lf 516123)) (node (lf 1810589) (lf 118756785979406) (lf 1810589) (lf 1810589)) (node (lf 3391797) (lf 8781695115361749106744) (lf 3391797) (lf 3391797))) (node (node (lf 810742502000967812) (lf 6420241643651337650206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 891797948303196180) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 7231862349700968775702) (lf 7047274567) (lf 7047274567)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 8855301933377975222302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 1007664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161833) (lf 8560181045397803286550) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 107213927071788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1071964473856475204) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 15972810832) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161436819) (lf 918820095554846748) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 918834384776822838) (lf 135802505339063) (lf 135802505339063)) (node (lf 794713) (lf 891787497708060680) (lf 794713) (lf 794713)) (node (lf 3178765) (lf 1153049059096592422) (lf 3178765) (lf 3178765))) (node (node (lf 221203) (lf 85767141785628) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 1044920334828765192) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 1153049057485979662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 1099005860212703312) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 1179715) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 864785690750451752) (lf 57728185999397) (lf 57728185999397)) (node (lf 118760544960648) (lf 16510050422) (lf 118760544960648) (lf 118760544960648)) (node (lf 1974501) (lf 130852890460196) (lf 1974501) (lf 1974501))) (node (node (lf 95118293082253) (lf 11677491246) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446953) (lf 11543363628) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400518164) (lf 1071984265065775208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805189939383) (lf 135256305746036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136348821) (lf 112159850332200) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 12885540928) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1044909887320621064) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359007) (lf 1044943972181000240) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873420) (lf 8264961085922410414108) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 972862741059141644) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3244369))) (node (node (node (lf 1543577607) (lf 107212987236382) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 864791188308672552) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 882796796832153638) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110620845065368920025317422) (lf 655408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 25840603750407) (lf 112161125417036) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 6051207670890045292552) (lf 65426781003847) (lf 65426781003847)) (node (lf 7047159865) (lf 7305739405685070168100) (lf 7047159865) (lf 7047159865))) (node (node (lf 47832447049751) (lf 1080959577745129518) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 1080980466318344270) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 6789068429939049660430) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 140753998102576) (lf 3375405) (lf 3375405))) (node (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 972862741193359374) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 91269531746326) (lf 16443580645) (lf 16443580645)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 112163272884264) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 117653516173352) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 134150821412912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792259289136) (lf 108864805060676) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 783713206245908614) (lf 1597518) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 6125057697579801018376) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1071947978161651750) (lf 3187075) (lf 3187075))) (node (node (lf 5972877333) (lf 131951059927118) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 10402881584) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 17181032462) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 9076689904751377694788) (lf 3359031) (lf 3359031))) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1071941933398343700) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 747680006884605974) (lf 7449927719) (lf 7449927719)) (lf 3359083)))) (node (node (node (node (lf 1335435) (lf 107213927612460) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 13154345028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582820) (lf 9076843001849941131286) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887652997285959254020) (lf 1080958479508570156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071952929991475342) (lf 819749695416352812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 108862053679174) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 127557845188696) (lf 16443662517) (lf 16443662517))) (node (node (lf 3556941843) (lf 783713206245113886) (lf 3556941843) (lf 3556941843)) (node (lf 135801968418967) (lf 12214452278) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 1107960283043069960) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 101160438923312) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 10469310492) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 140747891343368) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 6789077440436839301140) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162439) (lf 9076843038133824847960) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 918820090991370268) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 864786790262095912) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557845942408) (lf 90170355744804) (lf 127557845942408) (lf 127557845942408)) (node (lf 1974445) (lf 11140464678) (lf 1974445) (lf 1974445))) (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1099009161364930670) (lf 134704738771093) (lf 134704738771093)) (node (lf 1112522164304265398) (lf 7969741127546529169444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954862087519248530) (lf 131951059927080) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 466999) (lf 117660629778496) (lf 466999) (lf 466999)) (node (lf 1810587) (lf 1153052355618258952) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 127550328799280) (lf 3490079) (lf 3490079))) (node (node (lf 10551960965571011592206) (lf 7896071240443822080028) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 1107970729880502284) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 81369229557780) (lf 1925315) (lf 1925315)) (lf 3490133))) (node (node (node (lf 4764852231) (lf 918821190502998046) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 1080963973643681832) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1044926383417786406) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 16375513136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105864873598982) (lf 954875276826345539) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 8265096203806836424750) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 90169080578056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007731) (lf 8560172045895129923620) (lf 1007731) (lf 1007731))) (node (node (lf 100615985488007) (lf 864791193677463606) (lf 100615985488007) (lf 100615985488007)) (node (lf 12886417588) (lf 15033172046) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 7969669057857863204878) (lf 15101305037) (lf 15101305037)) (node (lf 3457327) (lf 972878680488017976) (lf 3457327) (lf 3457327))) (node (node (lf 1466531) (lf 131951865233436) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 1107970730014720014) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 10066984982) (lf 1876165) (lf 1876165)) (lf 3490145))) (node (node (node (lf 2751537159) (lf 117660831105064) (lf 2751537159) (lf 2751537159)) (node (lf 25841409253391) (lf 1080980466318344232) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 891813891691561016) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952553) (lf 130855037943876) (lf 17248952553) (lf 17248952553))) (node (node (lf 79724123619464) (lf 14362001475) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 918833285265195060) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 8560027915313891016712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 7305739406784581795878) (lf 3326211) (lf 3326211))) (node (node (lf 3825377289) (lf 1080987065535823968) (lf 3825377289) (lf 3825377289)) (node (lf 1548443) (lf 698136016694919176) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 828740402130911246) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 9076770969544670511172) (lf 3359035) (lf 3359035))) (node (node (lf 88858040197222780681601030) (lf 8855220868584682405918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 747682760361295894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 1107967979624464406) (lf 16040927463) (lf 16040927463)) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 819741998834958366) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 85222218137622) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 9076626829067826954262) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 1597480) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 15033172008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884099148) (lf 1098979474550980664) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16443662515) (lf 118760544075846) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 747672310303211528) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 8560172046994641551398) (lf 3383707) (lf 3383707))) (node (node (lf 1261056277933637652) (lf 7895918118056491204636) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466523) (lf 747682759421771784) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 891790796914212878) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 9076843028238220197958) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 9664315459) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 8855392005370522796062) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564253833) (lf 1007696) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 11006246948) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 864786796906020910) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 7822338316140471222316) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 127553751547984) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 130857453863016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5704687637) (lf 1080950781652107294) (lf 5704687637) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 131953610063926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 8560117987306438590472) (lf 1007709) (lf 1007709)) (node (lf 3490073) (lf 140749836845104) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020038606868) (lf 7084333436405832597532) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 738675560435449868) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 1080953531236483100) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 11677319208) (lf 7181033515) (lf 7181033515)) (node (lf 5302214667) (lf 1044925283906158628) (lf 5302214667) (lf 5302214667)) (node (lf 1679533) (lf 127554489745446) (lf 1679533) (lf 1679533))) (node (node (lf 7527046280383705464964) (lf 918841539252813888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 6789041405042750504968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 882795691481890852) (lf 7986913337) (lf 7986913337))) (node (node (lf 2080563219) (lf 1080958478233501740) (lf 2080563219) (lf 2080563219)) (node (lf 3825639465) (lf 1080976068271784012) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 108861046964236) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 1044953867785797680) (lf 3309861) (lf 3309861))) (node (node (lf 122606218043535) (lf 8855355975473992138780) (lf 122606218043535) (lf 122606218043535)) (node (lf 864796144030826654) (lf 738675560569667598) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 7969822183543728963604) (lf 7852597349) (lf 7852597349)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1008911876090232872) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 101165472088112) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 12348686392) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 13691543628) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859493557) (lf 8855446057362144362542) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653084887) (lf 108860778528776) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753864720572) (lf 1153049058962374692) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 963857191810515078) (lf 1080969473349779520) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 123159530176596) (lf 1007677) (lf 1007677)) (node (lf 14832803997) (lf 101164599672846) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 8560262128882793775160) (lf 3244337) (lf 3244337))) (node (node (lf 88255274414891845003001860) (lf 86866653413406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 85222083657748) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 864777995108745246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 7969876227838769135638) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 783720898397323308) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718215763) (lf 107762542051396) (lf 7718215763) (lf 7718215763)) (node (lf 1108019665060905138) (lf 17181491270) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14161191059) (lf 783712106733486108) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 7896071254737473241142) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 1153012773199069192) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 1107976775717748774) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 810733698323644444) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 891797947497889800) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 1107963581578215438) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 1071975465952673872) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 131954482741360) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 123155906297886) (lf 26940786647049) (lf 26940786647049)) (node (lf 15637979273) (lf 15973179502) (lf 15637979273) (lf 15637979273)) (node (lf 1925325) (lf 11006509092) (lf 1925325) (lf 1925325))) (node (node (lf 86321394720901) (lf 1080959579020197934) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605737) (lf 963864884029276204) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 17181139024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 134156391448686) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 98965710602280) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 112163071557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 882780299124572168) (lf 778267) (lf 778267)) (node (lf 3440925) (lf 1107993268392067120) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 118757188632596) (lf 1876163) (lf 1876163)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 98961281417256) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 140748495478820) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856929839) (lf 12348489776) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 666607517010395144) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 1098968476816900132) (lf 7852597337) (lf 7852597337))) (node (node (lf 5838921751) (lf 95667175931950) (lf 5838921751) (lf 5838921751)) (node (lf 532537) (lf 117661435084876) (lf 532537) (lf 532537)) (node (lf 6510321749) (lf 17181016076) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1071984262045827120) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459918) (lf 1080949679992717340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 882790748645785614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1153040261795479572) (lf 7852564517) (lf 7852564517)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 107214061027368) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 954875276826345512) (lf 11611185293) (lf 11611185293)) (node (lf 61028331806735) (lf 118757658394672) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129454063665) (lf 134152767569976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 711647915559436422) (lf 117660831105102) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 819754093462863924) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 130851011411976) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419248833) (lf 91264834207782) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7896026205551422750854) (lf 1080976070419546188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 131955757547606) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 127552879132686) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 1153049060304551992) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049378) (lf 7084324430306089467934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 85222083919892) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7969732112650693017622) (lf 7047274535) (lf 7047274535)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 105563719991326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 12349300792) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040680) (lf 972859988790345750) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155085) (lf 954857689941966892) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 7822230229749414133804) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1098986071620747332) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 16375513168) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 954848892573876252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 74772159791112) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 1153052357631524902) (lf 3195149) (lf 3195149))) (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 1153052356020912142) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 140753058463824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 1597584) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 918828887084204072) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556637982856) (lf 16509788278) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175112397) (lf 134151425392676) (lf 16175112397) (lf 16175112397))) (node (node (lf 112710479126669) (lf 13087653934) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126824) (lf 116559775957036) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307530437) (lf 1099005862830047336) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259798) (lf 17181884534) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136283269) (lf 9664315432) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 8855392024062220468288) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1071931485487497224) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 1107994367903711280) (lf 3408159) (lf 3408159))) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1044920335097200652) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 135249863294996) (lf 1892547) (lf 1892547)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 100060793061416) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458444) (lf 891803996086911014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090799) (lf 14496235568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863667727) (lf 112155421147203) (lf 43433863667727) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 954858784151945262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 6789077433839769534472) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862694456) (lf 7969822192339821985828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100615985488019) (lf 11678122030) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 14227767374) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 1153002877996924942) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 7969885253729721565240) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 8855401011470265925660) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 1044920335231418382) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 10066722838) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 10939383848) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 131948912164904) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 135250333057072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194345) (lf 13153992772) (lf 16175194345) (lf 16175194345))) (node (node (lf 783713206178758790) (lf 14228414548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 738665108900970504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 1098969576328527910) (lf 3195139) (lf 3195139))) (node (node (lf 3825393673) (lf 1179726) (lf 3825393673) (lf 3825393673)) (node (lf 1564861) (lf 10402881616) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 6125057700878335901710) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 972885277557784644) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 7084333437505344225310) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 10403102742) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 891795194289455126) (lf 7986798663) (lf 7986798663)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 95668451541038) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 954849988058923038) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564253893) (lf 13288824902) (lf 14564253893) (lf 14564253893)) (node (lf 13355992209000575352874) (lf 1153049058022850582) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260750) (lf 100067101294636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 1044943975603830854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 130856380121176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509587) (lf 819742003264143390) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 140746615554056) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391763) (lf 972878680487821360) (lf 3391763) (lf 3391763))) (node (node (lf 1269899) (lf 6420241642551826022428) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 698136016963354636) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 675621313334919188) (lf 843877) (lf 843877)) (node (lf 3211591) (lf 9076870059731589120088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 918841536836894748) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 918829986595848232) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 828752501791981604) (lf 1663051) (lf 1663051)) (node (lf 16174915757) (lf 101166210285606) (lf 16174915757) (lf 16174915757))) (node (node (lf 112711552835717) (lf 13087703092) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405331) (lf 98967723868206) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 1108016360619688046) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805122822326) (lf 8560036937906308562980) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 954862087049461892) (lf 1179688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 8855446067257749012544) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 6789068428839538032652) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 130849266335792) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399830) (lf 8265006121918684200988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 140747891376140) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 140747420860436) (lf 1925283) (lf 1925283)) (lf 3539285))) (node (node (node (lf 2617434119) (lf 107212987547678) (lf 2617434119) (lf 2617434119)) (node (lf 11068316686594672508964) (lf 12214255656) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 13758980237) (lf 1071947981182058534) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317913796782) (lf 16509747248) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365067) (lf 954875284275494988) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 8855392014166615818286) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 91268592222216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007723) (lf 9002893903664964468772) (lf 1007723) (lf 1007723))) (node (node (lf 118208171532423) (lf 918834389206007862) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 16107044942) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 9076473702282449567758) (lf 1843421) (lf 1843421)) (node (lf 3506479) (lf 1044936275599687736) (lf 3506479) (lf 3506479))) (node (node (lf 1351717) (lf 774706000279437342) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 698140415546802196) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876133) (lf 118757322850326) (lf 1876133) (lf 1876133)) (lf 3514795))) (node (node (node (lf 1188972292462395396) (lf 123158389325864) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049810471) (lf 14227767336) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 101165472284728) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 134153572876356) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 14362894422) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 8855355988668131672116) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 9076536749378697986056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935))) (node (node (lf 5972860937) (lf 15033565280) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 698139315229851656) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 7969822180245194080270) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 8781695121958818873412) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952419553314) (lf 95668115193886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 85222217875478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 140747555078166) (lf 16577798375) (lf 16577798375)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p32385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1414c51118c3a170c1288657053d443e10082b90ec71d8c3a5510d86f60a62885c31b02d54426277831b02d1441e17684bd0d4d0b96176835c85bf0b9416f838aa20b16dc2dc8024a2070c341c5510184ea03c287fc3e70602430c87290d3a1a61e8a231c46308ba152a87ec05921b143ee343838aa1f319dc85247e590261f942d350f783b2085287ac319042943ce1f2802f07fd43c633b85fd0cbd43be33b9010a1db19dc32f507184a20e2a3cad0710f2943ae01790ca8bf307542fc8301040543a634186b6a1cf199c30e50e583aa17ec10150e38c0640ea870c2770401437e13a80f6a1bb1e8c8698200a1b7011406650d987ce17dc2678414a1af3fdc3cf50d585da04fa869c7d30ea143462dd866489d313a4271854aa19f41643f550cd84f20802865c3e50b9a12941ff44ff8dca0e2a27ec4fd0a7e13fa864c6830bc2170a863c4a707fd431618082faa18717dc26d841486531f4c3874327864e0dfc19450c1807a03e435f504d83a6413217dc1d505f51c76403871ca17f00340048164a17b00240b342fb8bde017c10142f785f60de417b50bb8ab642e62be85969feb01dc7fa50b7807a021400980c682db05b46d3817f1cd105b60be81831b5d05a60b6801502d142d685a90b71c6608cc73550b7846e08fc71450b599da338c11a8cdca167075c02381eca163042c09c50af8ab614742cb50ad803602ac7dc50ab8abe1ba42cc475990061d62854c1b102163ee2853c5e503e94296310865ca147022c06141cf86fa0ddc2bf81ce861f0c54187838a842f0f0c1e28216a1430f04190509f8216059a3f9c7830fe54276085813e8d7f022c06346bb8d7616d435f4fc983363f242a55097825a425a84dc1d92133183410b459d87da156c2ae840c8b37167429b859a8eef20343bb50978ace06ca0dac199036942562bf8596a127067c0cc80c4a1231254347508f811603ba846c2df0271422e0ed824b004942263618caaa0d301648345087877a0f62842c5fb0825420e304865e88270f9c209508187ce018c20a507f85820e2a83ec37d071209ca83dc1d90c12170a83cc6630e1141de08984e3093d41d6384807ea0e7182403482128e8701fc3a1907190261c2a3b3c8070ecd41be30b820120db198c3f5476390221d8a835d0590f6141a61f384130f3b01fc3ce88110e11419e00a801b01dd41961248298a0c711fc49b47bb901a1eea830ce990d863a5a72ece5f0d86397282fc5fd0c3941760e98fef03d1416e1d883cc90171f5c2c447018e02202a1fec3e507f910461f38410a0b320443ce5057a0ae416472382191c65416611882251c49415e7138e59043e38f282ac53d0a9211a20f2c1d303c9414e14c865ea0a30f942e483fca09f3a6474986c91d211a16342854aa09b0b4c2e5803703cd412e35286e6819b042c09d40c98192002c0665041a0821622824c563080211a2823c193076e052c0df504583260ee406b81c0a087162c820c3d1207f1f743ef878c839b066c0e6503d89be1be67f9873882871b9c34185db0b8504f609e800d02850f8e0eb80410bc60bac0f943e187c60ddc1f046f7800e1be437b4725901a1c9281dc1d9062e085281cc5cb03c940de25e851ea06b180c10a503381220a2c07650318baa187235ec60b0d060c6c35e502f85920e2a816c2c1064540ae00d8166a053042c0b5502787da075c0278024a04b124c2a550238bba11842065021849209ca3fbc8110fed407e5ec854a8f331f4c3cc501d90261d0a80dc6830d7940661678356a02f04341c5474980960bbc09f46ff8dfe1d2204ac19f01294026303860f05351cd680487348e071c0c39d50158bbe1922809c01b02c94046310865aa01f183410a500d83b2085a805c10b02c93e9e2b08fa6a013205c3ea4133826604b4012500784920a7a802c5630985400e305841d87de1072800c3ef0c1e10727f8c1991fe13ffe0ec860f042d3ff61ce83de9ff7124c2644719900e1c627fcc39f07bd1eae40b87aa8ee7157423447058e0a1dca7fbc8130f293fd630782148f83205c3e047ad8e5a1f5a381c7030f591d5e40a87568f8f1f7c3e34ff38e021f123bcc7c70fbe1de27f3c1991fcd3fc62b5839d03693fbe3cc87d30e8d3ea62b58fa89fdb1dbc406872e9fcf15b47f34feb8f2a204c3f64fe98336067c0774fe7875606d27f2c6050cb53f8e124829a9fc316a435c4fdf9fbe1b3c3688e689fbf39ac3698e9c9cdf39bc75086d51d513f760f08e289fb716d42dd865a8b5716a42d5865a9fb3181435c4fd78ce2200638188009fab0e6c1ec4fd3817a06d27e8c1db03ba0e2a7e7c6150ce53f3636286c31d393ede1d78fb69f971e1c396c8150e593f2608981cc8edb20543b64fc787e20fcc2a54fc5857a0b627e1c505091a12c27e0c2dd1f793efe1608fbd84920e841c54fbb8232061a383c7070f82137a7dcc1b503620e8c09f4fb7857a0c123f1c7410cc720443a546618ca6396a07ac6610b66198a079c0f3002603d23c7c7050f1d1d8638287608deb1bd43f185a68ebb200c3ae475b902e1d6a7dac10b00493ece0cd81ce9f6301940774faf8f0a3eb640b87348e7b1f7c39e4fab87320f627d4c19901823e9e1d381b487ab11fc2b9858a836706640d943d387aa0d7c1e94fa58322154c1c881a68b1f064c2ba83b3037d16362c785210b19) (ReplayFast.packedGroup 6 0x38cc36586d11c7244cc71b50cba0d6104a6f6c4bf0819374e13d894e811b0234129471d8e3a38b217dc2fb1c651c7606e806920010bee8ce86c922b638e20dcc3bf07bd03766b08e251c5e0bec0dc8431085e389c7158e3100ba45a43d287530bf609dc10282fd08da1e8438e80dd01b6000c3cf8ff72196374c180912083730bec7178e2700b6089471940dd8372037235ed17b21190bee71282fb085238b217dc2fb1c62109c71642fb9c5e140c8ce9197086601ac82b8e330bde1b2436786bd1bda0bec86e86630fd6432471541b98372201c102519f8bfa43ba890ce39224238da8cece330daa38a28cbc4231c5945ae842906b090943fe25383faa037174c30e4b1b9442052c58d4fdf86f606d2770c5dd08193b7e033909e9da30c340b54ecf85da1302766c60708393b1e18084d314b11a2634491569bd3156c261405b80b63f7a17dc5ef1d8e3b4476790c90c16406c3f582fd05f536ee86e866f22d51af62f7805b0d921b3c35e85c91bda185c3f687eb1fee198c83790dd040636ec87f8de89bdb19a43378ecd1da2465c76746bd9bda3b8435e8edea33718843e85199825e045a846c0352119465e3419156a32b17341ff51938406434e8698414a32309dc100518f8a8216628c6c39d0365462e1df81c8a31308ec7135187878607228bbd1771c594616161811695832b640aa8ac09d8b17fc874481190223b6475d82251d89460e2cf83fca30300d42f6908d21ae10528bfc54508d145f62a08596a2f71ed43cb51798afe072a8bbce3109a2374a8bac44b012945ce621854aa2e3114c1fe516f87fa167c209516d9fd643228b5d06d219144e686485c900721fb47fb83fea1ff0bf481450e18bda104a86ec05b04ee17bc10050c98b92185a861c5ed0cde104c854d06b09113b96337866d1dc9423622990509027204c8425039814600927efd1690bf609dc4094fd39fb6455a7dfc6ef07c13ee61e18fb78afe3eca737c5fd2021205e2b083a3036920562b081b090271e943a982009023204476582211d7d2046114823b1d7120363048212900f0bf40b44803833242a23fac1991f711fa62f78fbe8fcf17cc86e47df9fbe39ba3eec05322711f4e02b90e08fa30fb486447cf80c643fa3e6c3e721851f2e086908c8f7b074c81c41a78322069a0ddc193037507060c981c08f2315ac7e941e983a607a20f1c1d303c5079e0e981e6835306440d441ab832206aa0d1c191034506960c881a487f70f941fd432f865e3eda0e1c193038506fe0c981be837b064c0de420583aa08120fec1d503f910561f384148403075410041ff83aa07fa044c79101111dee3c8877a8e7f1e4439f47338f221cca394c7910e511ede3ef87dc8f071f7c3de47278fbe1c9a37ec7830df91c463c187108df71f4c37d47a38fa61e8a3d4c8030f511dbe406876e8e27205438946f3902a1bca084c81502111e9e40a87a68c3f205c30f471f902e1c7a3bac8170ee91ed640387b48923204c248471790261c5a003c811000d187e3fa861e8b4f1fa42d347818fce169a29ac7cf0a691dfe3e885348e3f1f2c29a47138f9a14d2248c7b709210dd63c083748de71dfc1ba41098e3e0422044c7130111001e37980068df71bec00346fd8dfa001a8b4c5fb00c611b4209511b8332446a892c05d2249459e2b09094a177145c85d50e580c6439210bc1d9042d429e0eb90a6a0ef0fcc83b508580c64212822c57b2089413611a904c9fab0ef47ea502387da408a819c06f20653e9e0cc8fa6822f067408b425383b6094a109c1d9042508460ec8210889f0fc422741af833206ba0d8c199036106de0cc81b683eb075c0fa41f383ae07ca0f7c1d703dd07c60eb81f0841f0764107440d87da1032166c1dd0599127e1f9849e83db075c0f641cb8336072a0e8c19b03a107260cd81c8a01f01cc80750e380e6438a7ffc0771ffd35de02e80631aed45961c283810645458e1ac839906b5458624984f6a2bf037c01250d58b421952863c10b21a941ce035841ca0df00e48634fbf844a41ba149c3c11f7d085603481d920e61824146829304294576167813ea2b701a487a47538f061d4a10ac21522b30c2c1c54fd98c0a43447ec51578c0a1ada837c1d504f219ac8375155803603c28a9c085001603c2807c1d9063e403a8a8d0cf0c2d453e18c835aa29b076418c860d042142b62b590aca1eb076487a514b8fae1ee640a87b8a18f0f942e490c6a2933f2c1e5513b87ce44ea8a3c60d0632406a8a2c0752001450e03b900087ff0f941ff420383aa080a8a0c3a5071543760ea91250506437284cc07303b20c7c84c513f809a00927fac1d91fe944f62818613087544ee2688414a19b075486647c58a6a1f1440687ce9feb0c5c7fa51398bde438289bc08f0a9544d6038841c8e9717242f4866b0c2d0bee408874b05f543d630690f4a2671a0c30686b6a2631fc4387c7d30e1e01fa3f9c7110fe6185a897c7f30e2144b638782b70fa61da238dc8110e351fe640387f88ec71d8c15b512b81ee09d415b510f83aa443a3bec8170efa0dd2870c1d504464382894c3190d75449e2e986210cee1922892c5f308e6104a891c1d91fe940d60ec9034899700fc04244c7898e14e426551218bfe406a88fc413223b036c38e87a0a237159c0d851198baa445e2ff861ca22b15142a084f6a227)) (q (ReplayFast.packedGroup 6 0x4bf65f6817d18f94bee0ce819b02fa05c461f8bfb062e059297cc57525594bde0268be2a5eb2e1496e823d0426180c62352f384f60ada978c0f7203d4bbe3018212a5db1e641fe52eba5d609ec13b8c5ea5d715242a1853d0a8e2f2413c901ea5d3067c0cd80f6a5cf315413b8bcea5c706740cf92e2a5cb2ea410c8225174e46cc5db51c1833e066c07b827523814b8e0f881d70b5e0092448c3b3079d223e0ce819f111e224401252e1833a067c434886b00494b7e96d842f25bb4b7410c822f170d4b7661d822317094b6e96d8231044a30ea96dcc470432317296cc14d0379412e2b283a520954b5e307807723e54b5617581eea5a7026c0d446378c5618dc2e152d188f6154404d81a924624b0a967c1db03b20a62966c553248d4b2e7f3804525354b260ac815f00494b1e249851909850a8617782a0a58b093c14f52c38aa249fa960c6350c52170a95fc69d0d46170a349c6ab0d261b5a95ec3c30b0205840e652bb8ae22cf295cc5b50b521a9a95bc43d086a180420e52b5878605740e452b38f5a1622958c7350b1902f605e81b6a55f15142a084faa55b0704132c7350b110986132836304c14aae2ba8a16a553188c22752a786ba0c92952c3ab0dcd4a6e2b6929a8543178c0fa429d85420e0414e52a3856219d2950d16505354a7e2ec81f4a53b02dc7f3529b875606ca94cc0b703614a5e3068210a52b126c08b529380de083a948c6150db51c1638286daa51f0e4c0f0834705b51d862ef81f085130a243b08478a51b095c16b500b862e01cc805473d8e7a0a223afc36106051cf639e875ea517181432e52898bbe07ba3b5c0b71fe114ce16c876b0ee21df43c1853309614a1e28784b0a50b090c1538262a5070da416c5281823212ba93fc44108ad49f6246850509bd49ee2be85988e0b1c144075279840e428293bc6390c5b18b42e146758c2a19d293ac55d0b2d49ce05880a5004949c616082f4a4df1abc197526d8abe1b9a935c0b9020949a62208454a4cf1ddc39c52658ac206ca931c06f053d496e1d3925aa4c3125c08b47bf843a3bca399c7330f7d497e3c7880ea4bb1ba42cd525b8ac248a292cc27324af177c0f952558736490a929c49309f1494605a8fe6a49f110423c524d8e0611e2925c39f248548de1e29236a49314242c652478242069a922c1350365490e1de83dea4830ef414f523f8ac2463291ec14f060948ee29f84c0a47304a40d5523781ce3eda91ac0e7053d48ce30182108ec31d843d752318f521cc2917c349161548b6227854aa4570fd422a5229816a06d2913c72d0e453eae1dd83531f55489602581eca44705143548324a4432acc5a3809b139d487e2b081b49be7015402b80591be500ce2e88032a43b176490dc04103e13ed60368fb4a43317ec10051418d4e0b048a052178f3a105290ac7430065484e08682cca42307d4060813ca41f01bc8af4749897a1d22906d027086d482e016874323d948262c081cc86eb17bc02b916f04060af41da82890eba0dd2903c5ef0b9646e2902c3330609480e0828934a403011c082519589564652406c06f10191d561ce83d88503172c01685ef00a61c2c384901d0cc61ef40f387dd22de080c15e839304fa0a043be875504c547fe01591a8a3fb011c0f851fba1ba1c3e3878750a39f012c8e7515d8ba245728fcc5811f6547de2ec905ea3eb040c06451f38bca013c8d351f184260a4c87b503b80e640ea8f7c04b0bc60bbc0f944f589ea10728f6c5cb006547ae2f2804f081947a680e876703ce0ae416791e787920d728f2c767056d478e2f6802d23c3172c27251df84a60e2a8eec62704a5476e2e585e90cd646c401951d980521fce029807e89cb1fcc03f44e189ca13842a551d788a20ff28a8c5e90cd211ac8a851d58ba20ff40f2845104aa1afa8e9c3ff07fa1554246877f88ae1ea43bf51d184ba0ada866c5f52199473e2ec91cd85d207ca8e5c451239317441fe51718ba245c28e3c5f3005211ac83451c585820c928e1c5f500ae0a0c8e0c07f20f208028dfc31306b546f63078212a37717b489951b98cde185a8a8d15108253fae1fe8feb0c2d440603280f901164402019c03304ba079229ac7bb0a6946de2f181f2a36b16a40f851b38bb207c28d8d01d0fda185a861c46d218546be29f8596a35b1e6c37f81e6a3573fd48718432a353129c1ff51a7a1ee084c0f9829303e146962f281f2a34717940f851a180ce02128cec04103d9465e80e81e6a2ef00ec2e586170fda3fdc80e83fd03ca114412a90c0a2bb00ec1ff81e7094245726ddc5ef1b7545be2f7822b040145b62fd806304f211ac40950ff807243fa880c5fb00c6198c8808200a2bf0a54304900ca277042c8af909e901b0a544065133a2da42326b0c0612275037606e8d60811b09ac312808ca2430eec1ed511d806a114c71b51118b121c4c3eb4e37890e1ecc3d88ff720b245ba715c05d224a09ec88e471d8c1a084a17dc2510b85037606e8e2f0e3a44448ad8e3905f610c43018e310d8a38dc71d85d51b4719f430e42fb88da01748ad8e390bee104c3cf8ff71c660bec3618e311c6e10b471585c91c4e430c2c1851f094212f41ff80391b45444638e8e2f08da103c06e806903b238a489084310c0638c410990f70da61b341e08e371c721754341900f222245dc47751219c52) (ReplayFast.packedGroup 6 0x4d1c33b86210ba615241c4837d0a7a09cc2109310a68f2b440198b8723b6304c1c4838305362e5c13c842117222dec2a4853d08d22e342298a3e95a300cc5c38b9116f6476c6098549071206741c1853d0a8e067c11092dd1716409c8e7842508d22e345bf84c31726114c253919f05362e5c13c8ad08067476c6098549033a14f42a3819f0066088c11c92dd175231646299027239e10942348c5509862f9462d8453094e04144b640339826476c0198ba900ae4d1c994807f0e12198c866919f17714d3e0b88c0aa3a3323c620866d23a100ce60991db268e467c01483ef033a067c01981d7004a012c9a7805700fe1c2c3848ff70cc643346548c9517ea114c87f842519654d3e019819f033a0fbc0eb802500964d265f2817f084a316a019c0292692316462a8c3b006645c67f79170a69300a402b807f0e161c2480e8663219a31240198c94a68f10848edc14318260e240ce837d033e2edc5ca8ca718ba00a4111805723b6324c8138273188e097449580ff242a167c8e051db80ae088c014845300fe1c2c3848ff70cc60ff42cf87d30402476c5eb534380ae088c0149342a68b088c02b93438e1e43329a0c23919054cde5d48c5f18ae4cf45e4533385364ba2994c029005e2eba90bc6030c39251e90b894712860a9c4b34947854a0ab44a3521792822554159894aa3db17cc8345131845e08e461f50fd805a00a45d34caf845e00ca652c04b0541326e33187d317ad1e7602c879d21f92f56659874b192113ae33187dc87eb016490b414398264ca411e83f502862ed45d9866f22624d045d385cb005a4cdc19487f10c2e179c2f584eb2665050e5ea93510a9214f40cf819d17aa409c23485df265200a46098143047a0fbc64d86210c92095465293450e161c347fb8767268e47b43378c8f195e46543708caaa3db304c49e82b701fe476e13a92e8994b184c21e4c9b833e06745ea90270c2610f460983f526522f5464d866f269d326e0cf819d204e32946548c8f0cd64d225eacc13265208f41fa8c9b26b24d4c8f691db17aa1d1c9a183290cde4d14654535398264ca464d9359047a0fd46228e2f0cde4d4c9aa8c48a6a7304c71783f5188a4ca464d9359047a4d143858ff7211a4d4a64dc029047a067c0cd85ed00b241a49058e2f238e4d6a0a1cc13265208f41fa819f0336199c0a1802919364d449ac85ed00b2478c8348e2f08d64d6e2368c49178e470407b829518754d6611e85490a8614f42a391732416476c02b80531942315c4068bd0a6af32348f18c40a6a3184c0ce819f2419326e9948c1307ea050c309819d033e326c5ea8c45204e10f25eac23d2416476c02b80531966316c9818bd49937304c1fa93290286199c11e934319364d446248e2f26ab17a48999353883e31029a8cc1326520fd40a18c9b0cce4d3e1f7819d033e075c813802500964d245f5934da6424d2e0b88c02a6930fbc11e93490fda3fdc9a3908d02e24c8460353498e9643242f385eb09d632fa64dc66726860fbc014823d033a067c31086790c0e4d1438583291fee1fc462781d70bbe409c9a385c31936423486491950bd632ac3418caca68f06740cf81d7204e00940258bef211a2faa9a2c02923b201fc02b805526422ff49818bc2a68708f412e91ed24161d1402980550ece0adc13a932125d22f0a0a1c667047a2ed45d9913107de4d045d3802d266e0ca43f89207175207640a1841f175d050e333823d06fa14f43a590c91772179c2f586210cf2050c999533780fe015499b5341847a44c41f7819d033e075c012804b174205c499bd321174544c60ce819f17624cdc2f68059204e2ebc017913121914cde5d38bb123c701648f15329a66e2e5c609866b26522e345bd8b91211a114c3cb87b5090e11bc5be933f820a3fa299ec0871c5711cc7155337982618845ce8679266e08945c386090cb54cde9948b8d07ea2e4c5bd8c13172219bc99b9132a67719e43029010a673017488f53378bce17ac2f68b9b171e13ae275841ca66b08c48f6532996f6304c1c4819d06fa067c8138273170a097411891db172e188499493318cf22e728a3c4eb228d4ca62ee83ed033a067c3248b910cde2274643c40500490fd61fa8c870d9e2e665cc86e11739457e3039010990f304c11e819d033e1b5436786c92662409c99993291776321c625920b23b6015c0298cbd18c22f6c18c915ea66708f45de8c4d2416476c02b8053197e318c9818bdca653067c0ce902707da08f43708bbf189e482c8ed805726514cc664b86e119354cbe99786090c0a318a997ccbf0c1a317a1fac3f50c26140c21e532d80b21052995c19d0332012c09d4cc39986404465e4cc3a6521b8466153298bb61a0c3708cc118ca4c9e310907aa64b087c61e53238a063b3c0ba8be69d9f06740cc853d0a8e04ec7678138a64306740cd84ed02cd4c7e2e485cb18d2013c61e531d83d609ca98dc23f046e319c8e68c3ca20b06740cf9104a6330a0c62853178ba64c26984861ca62b180421a531387120e0c0cf819b0bfa180c14d80f694df129c537531188d21922984c67d18f14bb69768746a0bb4c2482e83fc928b114c4a2530f810e027a986c059033e066c07b829517524c2e11185fb23814c260cc812113414c1e1fe93058f2a01fa981c19f03360a5407b5301a03a1d9297fc317217d))) (q (q (ReplayFast.packedGroup 6 0x2e5c336846b0be64cf46008b7d0f661ec407b8ff70fee09d486a83fc856f304c04c8b7b00662e3c0a18c8b07120df42a1854703be097413982b7045a4b745c590e321ea2e042808b9b09b6467c557846b172d0ade1be838903be09cc04c8b7b182609740a18033191615240ce8199056e2dfc1ed912720aa0134824813a87b72e3c0ce819f172e11ac5528893112a44fc82a42b786fa0e240ef827316f6304c12e8033171e0adc5cb846b14710ade1be838903be09cc5bd8c1304ba050c0198c8b0a9206740cf912720aa0fb4824842b080a2e4c012889709522e62050c19f033619b497982b721be2f4204ccc13028600cc64585d3033a067c04c8bb100b20284111822f17522e9c813921726522ebc33386771c6e047e2358bb881430164609819d033e02845d3902726522ebc03f870b0e1a3fdc3da83fd1802167c5dc9069023711b49868b9e81430164609838906fa077c016827300fe1c2c384870d1fee41643da91c9175e30045dc91270b462ea48b485fb23822e7a04cc09918260284117837d0712077c139819d033e21a451b886b190e4152050c0991826050c0198c8b0a920e240ce837d0a8614f42a3819f014209cc8b9811b25ba44c40ec90e321ea2fec2808c4d09b6226455492fb004a4bdc82a411b80b200a48e3807f18921c24893905920aa168c08f40a18132304c0a18033191615240ce853d033e409c23480a1033e06740eb8199023628dc4c98875004a012c0f58bed0242293208dc2230472236c62b40a18a9214f40cf819d204e11a404c80291826050c0198c8b00b2046c3cf87a10f4a3fdc38b87b50e224c3c050807f044608e4470846b0e320fec250812326560f6a38ccc950e322f3a1edc3db17ca20345e048e1833e067481381d7033612142a98aa51432236421a8575004a140c2c481eb255a1f5c57e835f0e5a491a08dc0590a9214f40cf819d204e11a404c80291826050c0198c8b023608e403f870d0ece152429e84691826050c0198c8b0ba6067c0cd893501fe4c4c07b827521ce0ada38cc80d18a9046e02c819f033a409c014811b0e32238462990850826460c62a4c5388d611b48cf8bcd8a920e242a183830a7a151c0cf819b05364bc2470d1cf00b2067c0ce90270ba6438c90b86670cee26a488e846b11c126a69a58bea8e33473c02c819f033a409c3cd871100fe088c4d490e321ea1c6460187cd193126a60ce819b17ca05c40bf8bfd18b644240b38c63099a17dc996471980b2174c30190e30e3211ac90b867711c34d3c1ed4719a1ce38da08dc059033e0674813802918f6046c1118c5311c21ecc4d487970e324c3c5e6880d190a3006336846b090d26a60cf819d204e31ec0cd83fd07f6167c250932d265613345f4816702e23002470cff70e2e0ff4987859f179a104c406846b1909046e0cf819d204e31ec0eb819900fe28dc4c988750e1600947fb804b03d60fec5f48129149902660148c13028600cc64585d30a92067429e819f04aa097408d870b0e121c347fb90590f6a0264470902708d2449c0cf819d204e4b8c02589a90cda121c2358c7d191a2fb496a9195194526a664a83db190a465496a8cbc91c315242a1853d0a8e45cc61f8059023e438c87a8bfb0f9a313208fc05925ba26a204cc11b0e1241643858c1304ba095401481430066322c11c88e1023e471c04c8c49224e41542d189a9987645a42fd91c1178d168e1f6819d033e07646434099a38e0f9c7fb8255005215240ce81990a7a067c8138469224e32541fe85a30b9a32f4652809917e9047e7fb825d04aa15240ce81990a7a067c621902708d232341f283fd0b4617346518ca517da02664c98099023d23866098239006615240ce853d033e0164621902708d2480a08dcc1304ba09540a180331916046c02c805700aa315c6218c0525c6438c02592fc8237304c12e8029028600cc645807f044608e408d8c571886236e63e90e3239e30140b88bec8237304c15882af054608e412e81430066322c0ce819f07ce236c24387b120b2104c2f9811b204e467c62448db87ce304c15882af054608e4111825d033a067c235846d0236409c61d8c4925ea0a545e3411b9826097412a81430066322c2a4853d08d2449c64a811b07b7312464291cf17e9046e014838906fa06641c18171086a046c4d489b9138e19f433b83db0536438c605411b833a066c04c812302360fec3c9800711b6238428c867702ce302a645c19d033e2edc645825d195d047e7fb86f7023e0fea645cbb7172a329c64f819d033e322c657d20d188d322e64580590052067c0cd822f238e01fc90a8cb50e16167c38b930f17ae470407b829518b9322e02c8029033a067c0cd84531926409c623822f04ba01fc90a870d0b3e1d9c834846d08fa44ac5eb4033828606740cf83ef006607640128c8b172a32bc0268bf3083e05fc6584caf9826050c0198c8b176e2e546538c93033e06741f781d9004a009c6578c4700962fcc21e900109da05c46044cafa2e232ba645c0330a86151c2108c8b1fea109487a84fb256d322e21291db262219f4645818318514c46019860f2035476e2e980330c1e29bc30e4ad197e2060c5f44a6f8cfa2e72019cad100662e445bd91db07de15240ce853d0a8e067c98881d7204e00942348b8d0096114c5bf84251726130c5375311a3b6) (ReplayFast.packedGroup 6 0x9541ed81e30f310f6e02092e283c707642d181e3033a150c2a3819f07b6046c1f7860f004a00fc1fd825d188e3b9462485e9226608ec61f8ff521ea107421384fa87f72e9c5db8bb9174208c433785e92272129c2138bb487b7168c0f1819d033e103c1ed8ba7176e2ee408f85d1046221e48a8802500ba020c7f48b9e87b709742298c4718921af460040a18a9214f4002803303b2168c2348c1307120e0c0cf819b0c06084c14f80ef07f60f6c05047999766097471741e383c62eba1edc19d0a8614f40cf8083086200942cb83db0f320e5c157887910ea4b4443f40a187120e0c0198603000a084c14f819f033615242a180ef0a7a07642d18469033a1ecc0418431004a165c43c8875014221fa3d9c389070600cc301800504260a7c2a4853d03b2168c2348c13033a150c0cf819b085203bc0418431004a165c1fd8799013f0ad46128ba5183e30bc60d846b08a6027a3ccc8c71192028446643fb8ba60df41c18da307bd0f6e0cc883f108a210c050c47b18490266607822d182d00ce01982b70142001404c8423183d0266609800501320df41c4827307b6152429e846907f62e9208dc5490a8614f42a38bb104ba45ca019c37d071202641398c25000a304c1c18299023600cc975870d25b61c5c12e8765266a1d1c3cc87b3211a4b9a3d9c04325c11d965eb827718b91c5e61d8277178d1c3631090f08067304c08d838307120a64050837d013209cc00281990066222441d825d0136310c454842320a900ce00280330b4706740cf83ed00860092019cc1302360e24050837d013209cc0028549033a06642a1853d0a8e067c2348033004a197c96d842918ae08648b9411b87060e2414c80a1013200146098bb117522e7c5d3821904ee0fbc0ce819f023621b4012411b810624b2050c099184a304c1c4838302360a640508ba9173e2e9c10c846d04ee2902050c3830712046c14c854901420df404c8273184a0014609853d0e1a11a42d184530e2e1d9412e8769810625123b2cc3b1aee2f1c2fd846d010e09dc88f4717833a067c012888f0e2e2352386c38307120a640ce819f0086441401285bf0e1a1994975471784ba11b45e3470da5be21b22d1cc41179e315412e846d04ee2a3a08dc0a106fa0e2404c8273184a001460985490a7a046c15b83db0b4611a41fdd2db03320fec32fc083121a24d404d892a87f74b6c1fd45a3a5b6010c1fdcc0f04ba4b821edc37d071202641398005224e10bc82a42b787120e0c999411b97522e9c10c82b720aa046c2178bb6823708642fd8063033e066c08d9206856f06740cf82b7175e177402180250b7e45b43248bb90cf22efa15bc5fb00c6067c0cd916d1772449c5db866f2192046e3f5866321be0802050c37d071202641398c25182615242a183830a7a0fb400885af0b7a11a4324866701422ebc5d48ba725ca018c2fd803b22da2ee48938679176e43243f687eb1fee4074331905920a21ef41009085054a11ec1ef859911990286050837d0712026413985490a7a0fb42348011184a304c1c192e90536449c96d92e10236078e12e8c408237114c43a40a18b7a0df41c4809904e616bc2a4853d07da11a43248667184a304c1c182990142046c975912725b6078c62e91bb18a9078e2fd8277179e2f5c0a1c2252265046e45588ad08a611b45e740a197522e7c236827711590266612819f033a409c2a4853d08d200146098ba5033e06740eb8041004a409c60d853d0a8e114c43a8c11044a08846168c170862473c2618c2917c2129c46f403387de307a002cc1307120e0c0cf819b0066001464e80991952028414d8c5901ee09e407f8bd308e6253a050cc13028600cc645860301320e241c18213267e0a7a04ccc13028600cc8cf8c8a800b0adc1fd80991826050c0198c8b07b6001405084531762046c08f40a1991a0164235846d192a2f3c31086770bfa197c14a930b18a9001604c82b707f60f6c23e8c1308a2050c0198c8b0a920e240ce837d0a860e0c29e8547033e066c1f6902704e6449c08f85a322e63284117825d014211bc3b2876917a21c5c80e832901ee078c03f829b000a076404e8025024201345f645a38a92150c29e8547033e066c02c846b08da312480f822f04ba03dc03f82752259047e08f8bb087f706740cf90fd204e4ca21edc2b700660f6c5d88c130286322c1fd85e70be643bc5dc43fba0d2088c117823917522e9c5d691cf21c62e840b88ba287b70adc04c84511826050c0198c8b08a60f6c64683fb224e32548e38223045e08e462a870d18810fee60981430066322c04c845307b60fec15b8c8d07120df413985a30cee32548e3822304723154386cc7b239e438c4d445a39826050c0198c8b0ba625d407f93130c390fee60986670cda39bc64a43db856e00a4609809908a2050c0198c8b071206741be8199033e409c139912707b648843368c49194208bc02c90690b3e48521edc67d033e067481383db04ba313a1edc19f033a409c1f685430a7a224c012842b081228e42ca8aad045e2ac42878c44856f02642288c13028600cc6458389033a0df40cf8b7b171e114c5c6902704e62e14893825d172e19b42358a6f1565026660981430066322c0ce819f01322dec15b8b85204e2e348cf83da813f00d4243911d0f66001438b809e87b72e3c01a819f0336)) (q (ReplayFast.packedGroup 6 0xe0c0cd82110c02180c2fe807905362152108c8df07b6001400491b30ba607cc00c809917060e0c1c3862d064a084430e867d10fd08461c4838300de08448cf829e8c5b075c2e983870a8e0bac347862d0c390f6e02383da91bf026446f8603125e24d45ce492f8132237c4978603189e24d62e98da2925f180c2e9822f261123861c48383229a498c87a48dfa5ba314461e821d1711236e25f86cf189512ae46d84ab1729236e46d8c5d043a311a46dc22b046e30ea255cb87043e2e121edc5df04de07c204cc8db182201a42558c13000a0f6c04c48db8956305c1108c12919b3fa43b4c0f90009168e1418473158227e2255c389070614f42a385a30ed20194034806b00ce0a645fe8bff17863014112821904ee30245fd919f239e0f8c605842f17be30342648473180612ac56b47698b4606740cd8005007a44141ed876917ee059c0b2831b11991da63b4903b17f62ffc1188c0887b709bc1ed48cd8a86151c214843109ed168e2d18799801200f4002437d86fa14f432485db0dcd1d160ce819f0b7a16fc01245a38e8a168c3cc806500d201ac3b488db086205142a1854709f23b3c466821901b9236e8cf85d300d601a40328199033e07f446d85ff01021874849863f01851e662d18745028a150c2a38085000a03e43cc8769085210c427c8ecf119a037410c932318dd1e668828145071206742a183830a8e067c0ec90f50426009414f83ef0a0203746098231233e30b22d1c74511be168c0ec879891bf01a43cc48db8a8605142a3850107060e2414c8c6d179631ac6288c7318ee20ec14188d589b62b623b4d2db0ed11e6621792df0ed331c49928c508e8b177c0f981f104de00140348745085e1da23a2c26f000a01940358383071201a414c82e907c6066429e8547099207f43cc919f25d602044878951129e21143a247998f3200120fec5490a7a11a4002806500d631b45e58bab18d231ac23681fc919b316c0ba8be491934bfc8d048c780524764043815182a21c22456c7e303c922ae0ce819f03b201dc01247438ba200ec3a181e48b4b087403f41fd88a602044b5415183aa1c6c331820103fa03642d28151000d226e10e85ef23c1226603892e8912f002407b487580de03da019c0330cbe21d244acc6d1952433462c4893911e088c62c846b18ad223e636846b18d521fe63c822318c921f6639822318bd21ee7d783ce90eb0e241c1800500de0a6c032886b8336215608280f2908b1fdc41dc46f08da328241cc0772379208e3ac878a8fef15242a1853d0a8e2f4c80f846b17a100ce32f83890706001414f803300d201cc03b914d01fe047c3fb882312960abc31e894090470aa44b447f78a86151c2808bcb18da31cc5ff8c6b18ee11bc26d897280670e2432f8383053e00143fb8b8301fe047c0198bcb18da31cc628846f0506253a019c22325d62f2462f803318b11fde080800500ce150c2a3806b0fee13e432f838306fa14f41c3811f0f3219f41ad832b1d8a1b9a3fbc0050cbe040408f84310f3301a43b4cc13185a089460847638ec6314411e8c5c8ec7088c1158c708cbf19e461c411f8336246c2a483890a860e0c29e8547053e24dc49680d717962f4c80f92eb08d601dc5e8409f84f21d8c866403388de253a002c09f023e00148cf8ca6800b001401981d90b46047c609819d033e184c32f8041004a1da411d8c7f21ea0f8c8448cac8ed30fbc0ce8199033620e442a84330e8a21ec28c816710fa053460347458942048c9958bee8cbf047c5d98c13006600140ec85a30a9214f4234838906fa066413987991c5e08c432f92e08e33114c01a825d0d7b17441fdd2ed03c90b4e99a85cb2361047e35e82d30066027c304821304ea047c325800503b2168c0fb83fb191a1c642f6805d010e11b488f43fb833e067401981d907f6009404f880d023e152429e80050b4611a4229810110450fee35e8c1305a619bc01985490a7a00140ec85a308d2027c8cf880d023e0e241be804104e60fec229908d0f2e1e6c3da86ff090e4cd45e3846d18851af660982d30066152429e800503b2168c234809f233e047c1c4819d06fa067c1f78025008209cc1fd908d0f361bfc99a8c0e87f701040cc87f70cbd0b4e01985490a7a00140ec85a308d2027c8cf880d1826047c1c4819d06fa067c6498453006a0b4c1f78025008200fc1398c4717e609742e8905c85a72f5c0ce819f193e11b446c896b0106009208fc09f023e467c5db411f982600cc04f880d173e18241098275000a07640ce819f023e010401283ef176211b40808828823f07643378b9f033a067c5d38231023e00941f78bb103c711b443c411f974e08c40ec85a3175e00ec2e4811f21ea2ef42f590c90fda47a43f7411f807e2e845d3837d070e2eb417882d3010624ba050d33523ca1d1204fcc251826001401980a103c607642d1819d033e047c2ef804103e6441401290f71f56027c60d84531749027e1f785490a7a11a443a809f118d047e6098005006602840f185490a7a07642d1846907120df413986bd007e047c8de827507f61da46498c41192a1fdc8e8930126690fee1fd8bae823f152429e8469023e2a9451c87f708a62e9c1188bb68fef324c1188c40823f047c3b487b3991a11ac64a46bd833a067c012888f0b5e16f432488950cfe11ec374889a83c7) (q (ReplayFast.packedGroup 6 0x1ef461e40d98332067c08d400180f21d8c0ce81990336036c0ec80d90002195465085e90cd613ac3a585c90fda1fc47fb832907fe01fc250805100aa30140b2831718fa05f486d8bec89d71d8c0ce819f191a0fb4024802509d601448f04655812e1d8c0c78199033e01642f6906900fe1c2c38483291fee407482c87f1082a1f445bc87f90fd2325432a84650f7a201e12a80ca8fd315dc2f685c923721fa41fe47f996f215dc2f680970ec6063c0248047192a31242e491c923721fa622091d28fa31d8c335846b0e96478c3d98049008e4d5a3d9c2a10332067c38dc0cb04de38ba150c465191d00060ec8763033a067c0008027000600bc016802b0caa19ac2758e2b0b4201bc01283ed26ae2fac13782a1192e171c8a88c8e89d715240cc85430a7a151c0cf917309d6323232ac199033e32542758c488b4306640cf8bcf09d62f1a06cc0db00f21d8c0cc819f18d631cc2f680d9125e046e01385a081b331ac0ec806f01b206740cf8027005e00941f68c6881b701e43b18199033e036c02b85ef023631ac63987e717960e1c44790690b4300bc0168c69187a13ae232826f01950e1e02b8009004e470208dc0db00ae01e404b8763031e046c5bc83870012009c023807f18920a045e643878236328403d87630332067c654866f23c6312413780cb02a7119421b411b8bde015c3b18199033e09e433590cd0fd2027c3a787510b42172412a87f90652195403f8027019611943d98c8e81b701e43b18c5118ae317c33591e307b630ea06cc88f20d1021e0028389070601bc14d808680f3001403c80d901ca1d8c49f40d980f2021e03d886a80f313ac002805100f61d8c03c8c9f18d62f445d8808723b21c2438d80d901b609ec08d8ca081b301ec06c811b98d61d8c07f8c9d0cde197c49e40d997a220ec64e407981b213ac00280510ec6046c2f6807902a600a403f90690e120ca482c87f10fa21fdc028807317861f345ee8bcb0bda177c00c87630c9618841c3907b11aa46e23e8c00500e611b42398c07070f17b40288415099a005c3e6838703ee4cbc6478ca9195a18843e88cab0da244a463f438783ee4cbc2f685df001200643b183870a8e43243338871100e07cc175887d0d1e4c9c65f487d9fa62382438d32f0da2330a403c667202232120a9c5ed0ec62e7c43f870920b2104c2368bb280f31d8c03c802917562e7c5d4805b176501e603d800500f217b40288763033601fc384866320b2105426681531792201c87241538bda0014028876300fe1c24331906908da31b42f6876320d211b486e8c5882370014028876318e22edc5eb802900fe1c24331811b181201cc62e85fb0fa5046e6388bd7176e001499e8cb509d601ec0a280790c12046c13a8cbb0c4219e432e411b80a21d8c014807f0e121c6c04388df01b50366275800500a21d8c1c48383033641f487e807f0e161c2480e905902360f9c43e82750532081c03980d918e2311c5db8bd71812074c90a825d010e1bdc2cf89df02a6105206cc3e7000a01443b190fd00fe1c2438d90590bda10544a88bc7174e2fec04380d902a60554438800692a30014028876300fe1c2482c85ed082a0f9c38d870b03a625445e58bab17fe021c37b815301b125463b191e3241619bc5d9411b993e31ac08d87bd188525168cd8cb6926f2f1c8928c48925f31ac5e58c7118e617a4463c47320d121f603d80050ec6066c07f8937023e246c496865f01ae24f45e58bd70cde2f4a275c00500f61d8c1c4838300ee01c414c84eb20fa03fc43e811f125a197c449c92b054e24f23b2cc5d18be1d2c62a44eb80f6001403b838300e20e2414c80ff10fa01c403a807700a21d8c2758bb718122f5c62e8765118d13ae3b1805100ee01d403881510336224c975891d129e10644a984eb029a2f0a275c87f08de1c242758c5e82a32f4c6038bb318b221fc014808704ee0542449c0170c42177c00c86070b8601c403a807700a21d8c337889317922f0c5cf85ef005201fc38483290cc61fc4862861717ba23562e3868317b5224e03b876310fe1c2433190dd182121fe8ec8ba490fb0e0c0028071071201dc14c8075002e1d8c6288bcb18e22eac5ff8c6d0bde00a48e191d918e61c2c38483290c42181c7fb86630fe242348628c6918ee1f4463a85c70c2e199c32e485598b209dc5e94763806621fc3b1889307b6001403b8211806621fc44983db000a08443b1806f00e60e242a183830a8e215411e8c9f18122f5c497887d11c20a7c65a8501197209ec46a492f993e237e2368ca690ab00cc43f876311260f6c002807310a9224e4498c71046e30f2449c23d045e311a43fc099170521f601987630c12084481d8855047a08bc6048c470bbe0f6c002800903e60ba40b88bf290ab00cc5ff8c71046e30f42ef83db000a002498d817117cd0846108823f047a319a108d34118e100ce0198351182d00ce10888550ba6237c1ed8005001207cc02880991706150c2a3919f222e238443e866700660d4c35d841909f2224c215887f04462eac6358c6d223a31a243fcba918b2315c88e8c548423084442ac09911be0f6c5c1800500e601d4036919f10fa21fc42a8c6b0446315a43fcbcb04462f2242ac00500da0e0c0398389053211cc42a92eb2631215607d894e8c5b4cdc628421191be0f6c00280990712) (ReplayFast.packedGroup 6 0x1c2412a8ff70cc647248668451224e2fd208dc057008e009c3b1807f0e161c247fb8663219a046c8ff83fd188a32cc2288743063f0954893411b808e1d8c2cf85d10402312406dc27521f101e603c8bea81b3000406c84250236036c0bf817d19010a0609381231221036e2a380090a86036a08dc0010012001406c8045084a150c2a38bf103062fa406dd0e3233e238427d900081b300040048005008a4d2203cc17f269a3242000c0790ec6000463880d9192600bc08d8c5d0502327c06d85fb00ae01fc1c38c9b0e11036e000811b18ba015c03c8c7101b60f6c62342818002046c62e805700f231c406c8c93005e1d8c0cc819f0502002403880db17ae01fc623870b0e1209bc7fb866301964644228918285030fbc0008079033a067c1408c470543075c0238024850301e408d800118ba31c43b1805701b2324c017807f0e1640747fb85d101b60ffc0f38045024e2fca08dc00100f231c40cd811b07de22ac0228bf302fa0a04641805525fe3022140c00100f231c406c8c9302360fbc4558047188e17440228bf3005e1d8c0cc807f0e861c2c12a8ff7203a0ff41ff919503ce11442508cb7059e03242ed86a70b761b84324807700f619fc98181028237036427540ed88da41a206dc0d91926174401787630332067c03f87430e1609547fb91d7019503663b1819d0332067c1f685dd0092119420680cb04aa09bc623802d01b231740ec88ab004a327c028806f00e601fc5eb8c090e161c2480e905903ca44943e685cf196a32e4997894481b300b403d805700fe1c2c384901d0cc607942cf85cf0fa6080465b8bd704ea12e444c843a800301e40cc819f01b20004013802f005a03b2000c0d9000201e406d811b05020fbc4558049191d046e3b1805100ee046a06dc0d900021d8c06d82a100a2046e0388c6d02363162150c0db01b20a0662c805718da1d8c2f791c1023747ec5e940db8ec600041f788ab00f2011402385c9063e01dc06c807b0332036c3858ff7203a1bd408d93031c5e1ef412a91f481b70fbc4558045008e172418f807700fe036c981811b99521d2c60940db80a62f4a06cc00100f21d8c06c80db0012012402280470236304c337828126060a842e4831f0e9643246248bf50bd605f465f8c850632426c13a83750f2e1e6c3b386ff0572079c1e4901886eb1d2c8ca906f197a451c5ea431f8012066c3f687f11fee407419483ff00fe015418f8bdf25fe4c84568431f86fa4bea150c19b18822fac2e58c950bd2185c3f6901d209a05c463d92ff18050a063378049008e01141f78763054231045f58bcf0b96014c03f870b065240743f881e70c2e0b542f585e9192e32641408c94854319bc023804507de01ec3b18199063e41442288103019209541ba870b065240743f887bd0e9643245f185eb232a0a821bac07f00a62f1218fc19b0f363fdc38887ed00fe432402980550bd62f0c5ee831f217d0a866248c4d18960a0631086830bb641ea08dc07901b6011400480d900021d8c08d807f00ae01545f28bfd264205fc62d411b80f2036c02380450092003c06c8001012e1d8c19487f102360a8402b828085430ca43f8870b1fee0fbc3b18c5118aa1d945f2866f0c42181c8ca90c918c217ac2ed8c630d06170a140c5cb0ec61c2c80e81e70f7a0e4c19487f10e12198c0c79207113645bc5ba866904860a041ba411b988230f461d85c90cde17bc30b40db81b200041f780790ec606740cf88ab01b6114423282a10dba01fc38587091fee198c08d9051188231540eb87dd004a01c42d046dd833a067c0288057004a075c61d42a180f2036406d800107de22ac3b182a108ca11443b1870b06523fdc3f8811b20a2481c62a40db80020fbc45580d900f21d8c0cc819f0196095406d87bd0e8e0ca4150c07f02a7015c60840db833e0664065826f07de22ac3b18c3d187619bc02b85ef00fe1c2419486630fe21f748b790c901b5036600080790332067c013802f005a00ac06c85dd08ca1034065841f04de311446d8be281b7168413a889881b30f6c620400180f201ec000862101b2036c013802f005a00ac0a98199033e032c1378c4117c6177420684bb087503b6150871a81b71b7407680970ec606640cf8c9d00b201fc3858ff7203a1bd4065825504de1ef406d87b28deb114482882a08dbb03b43b186dd0e1601fc02c8c1e8dbb4074275807b0ec615240cc85430a7a151c0cf85dd08ca1034065843b0972095413787bd22e6312c02c85ed0b8e01fc89791b889d701ec21b40ed8c421d8c0048049008e1b742758451016603b47fb9051191a0a84620866f23c51b7602380490012025c3b185490a8614f42a38255016203b47fb901d0f7a45cc06d8c4081db03b432ac70b00fd03b60cf819b00b2015c0298c5717a20a5407644eb808e011402480970ec6066c275870b00fe016402b805517da315c602817d25fe31f2275c763203a13ac5f593571882199c2e581e70c920b542ed8c9689d740747fb87630b920ffc06d8bed18860df609381e681b717241f28763031e01642f6807f20d21c2419490590fe210543f486dd0dbe2dcc0e986f481b31d8c0cc819f18d601642f680d900fe1c2c1948ff7203a1fc406d811b01960124022931f18d22f9c30b91950cce31d4370837c82371144232905118d1036e3b1825504de))))) (q (q (q (ReplayFast.packedGroup 6 0x52c2c7462d8ae2154c2c444fb869e0f4a275d03d037d121e2bc814d037d11c63758ff888c315fc3778598881f133c6ae43fb8ad606d21c3c04704de07d2184c45b08c2152a183c5db264d0b561848369060d0ade10b81cc8543015c8b741fd8bbe09b40f841e59fee40748ae41e3809a37b20c7c03b0ba20ffa0a9c067205105460ce819f0541047e16a81e6810f01b407b4079809210f2000c001170601e404380c380ca1da2043c0790ec602043cc819d033e021c01283ef08e1021e1c181d9259e21b46088bc504ee304a03cc7990ec606740cf8079010e076440d8024810f01e4002819b211e01e4002879903fa424c2328087033e0e240ce83830532030c38b881f10420092061c7630f3201e400281fd21261144232819f0332030c12a808702a606740a8811f07de10a46498c8f004a19bc416407980f21d8c2a1854700d601a4032806709f20e0c1c48299033624b448d893b029a2ffc5fe8277178505460cf819901860954849845103fa1d8c04383fb023f17441c34079856e109c0c78763033a067c08f82b7085a1e6403c8c71193e329c0a881e518ba076401288cd03c62f5a0f2c15100b623345eb415180d2019462e805b17ad01e63b18389070601e40f281fd000a01a4032829902a107f60cc819f03f905463b18199033e05440fec26f0185054600281fd00ca24f4496866f09d501e63b18389070601e400281fd20fa0204034806511260a6449640798ec60e240cc85430706151c0cf81e50186031412a84510c66021c03c806900ca019c0a882992516140406e85cb070e0fee6468c8f18aa016c5e740798332067c0628451018609540ce910500f2009420785c9070e0fec717440f991e0fee337882e80f33fa403c411b80c6046a1c3c03b07f5021e61e8c6900760e1a03cc1d900f2209442287f7010e327465480630fcd079604081e5182619bc61241e5833a067c44188810049047e2438001023e2e1c5c78b890ec62e448b69331172d047e243818f0ec610b408f803d03ca054c64f8c6b18ae323464e80f91b762f4208fc763000a0204032865f023d07963b18389033a0e0c0cf803d02a603e4040829903ca13ac207887710f20092275c85518d9121e3b1819d033e076415b8069000a00f40a980250ed211c643c8c25183e103e2368bc4856f00045c1418f800210c4537800108622e243b180d91cde063a0a8c76302a215242a1853d0a8e317c6548ca100b6407a0a8d2eb07120e0c14d815083cb06740cf886d10de00920c7cb8f17222e5c8b68b8682a706640cf80c30c7e03120a8c19b01e6253c42287f708e63272043cc59179211bc62f4001810e000460f407987120e0c829400182a201e4000876307de22ac210840f031e054c60d83ef1156067c0ce802503ae07940cc802f00fe1c2c7fb91c10b3e0ff422880cb04aa1d0c60741e583ca31520c7c3ef00f222ac0c7805700a62f220c7c38307de01e445583890532304c0cf819d081e00940eb874502a2000421086010ec643b40c741e58332067c61d81e5056e1d0a207c151000210841f780791156304c3b18389070601440388299081e0f6c0c7440f8c0243e20c7c40f031e323c44a802f0e1d103e0cc819f18923254016874300fe095438580cb1fee472a0c7c199033e19b40c78255019611440f290cd0e9e1d443da8329090e01fc237802f179d079661d8c55005a4c148e4418f813e30ec3a18c5482a3063c3b180791826021c002815100a2000403d8bb1005201fc384866303ca01bc62b90cd233e32820f2c38907062f4407f919f1942211414f8dd2831f0014000807b00e203fc0028763233e047a0a8c05100323274455807500e20542043c079000206740cc8087005200ac0c7932921fa2e8421591cf176a2eb4207814105de0792207c001031e021c014802b17424ca42158bb521fa473c5d684bf03cb1b4c5dd418f810e00b41ed8c0e810f13ec0438059081e304c03c876309d60f6c0c7807f0e12416449b81e50fee21148928ca883cb01643b1807f0e163fdc0cc819f20d207942f982550196114423291c91929063e1ed81d9012e1d8c0ce819f00de00941f6818f0c5a41a42f98c2e831f01643b1807f0e1241643858ff7031e32a45bb8c8f1c5e17cc8e485d120d21054220847123a518b62358c2e89d7016403f87090cc613aa27dd19f0001021e000919f00b21d8c03f87090cc6304c00085d3010e13ec301862d0be6187433e8cc08c5b15242a1853d0a8e41a4316901f08da32a2316c46b08e62f4a2d0c07b020913ee207862d25d64862275cc2f219a30421c3c7630332067c06280c308a2095413786bd18790ade228880680f301e4000838700f20adc6358009000a01246348047187a17440228be7004e00043b18c5100ae01fc3858ff7084a47fc63742b7801201e4000876300b20e1c8cf8c5118e60adc3f38bca870f180c98b41e58e161c2480e90590826167c2f981e5189101e6000807901b219f461c437588d647b206cc603203501e606c807900021d8c8cf800918ae009c62f82b70be6231c5e440d980f200043b1919f01b1046e2fd881281b307dc0138009056e03645e88bd322da2f6206cc05703ee01fc384866320b2433444a9169194101e600480050002036421280570c02011c0228049004e00243b1807902362f8c03f87430e16) (ReplayFast.packedGroup 6 0x6e2168c7570de60b4412f4cb187520e2a642c395190a32521c4c50d0711322e1ca81211916204a509c68d09360b324dfc9bf142604846ec8da7217e42c2657c11905ad127624e868e995b0d045f18812990b04a46424cab827a048c6d34ca9877e329e1cd83de8d2f0ebc5924695829a061a2d3c6950d2e169a651c12919431a6416c47598ca611e20b0c3c302c11c6e94287590e35327e1df8470993b302c397477186860f3a048c28f01211c9e3938770992f177c64b4c9b858e0e2a64cc0470fa1325e02081f2928b180c4a24c95872a155c09481a699270ebc1e74c918e5a069a646c04f2349322e397876f05ad321e0aa8579060a499c0df4c859fda0b62641c00d002a0212640c047236d31fe31d86f098fb15042344c7b808e01141784c79874a2fa41ee4c7789d2395a63ac3c507b131ce3578b6c9427284c0a58b1098e30ef42384b9b98c22e6c0634c6fa11e31ae0388065086d31a6004813a98cf0e946014c6585ea012c1794c63853e0a6c037908e98c3004c00480c698bf178c02082f098bb16d430e4c5b8732421a62cc4170875315e06381b698ab14642498c5388024012628c0730539313e0ed81d90535178e17885e303e1313614590a09897124c28c8c498ac61004260415d82ba055c0124c4798863116039829898870a7c14c8c418c1243da61fc563204930f66768cdf043e337261dc00901e130a65928a8703f22ba260fc00b01092fa65f4874e812302448ee40bd8ad60e8c05e4c1b8d5e48f260bc493182714642624c118936152a607c38f07a1303639c8c0b8e4a061a4efc7d3074606642b58791104a277c4374109857e04222f1c2f10bc60bd2604c07502d521f6160887c8e7b090c39e4c078e4a30160c3811925352f262bc85071791300e17985df14dd30064b9838a84c71d641314bff80ca02125fec58103a12fee2ab81230a2612d25fac3bf1f6505862c0816103a12fce1da8b248e7b194c39e45058d5e1234282815509bd2fc611a8ef297db341467a82351a152fae289818c97d30bb494d4be78de2412a5f1cfcb079d13ae2bc84ea97b7489c0c64bd58aae2f8a3dfcbd51d961efc68c4bd597aa08ac11b8eb895872b0c5ed4be58aae0e445f1c123034d2f7e032806905312f761a78bdb86a2299a5ecc3a105de09bc0db4bd79a3e3bec10e8ed2977b0e8416e8bbc97ab33dc10f8d0297a710348f5804904e52e3e1d081eb171d2f462db85bd0cb52e7e1d081eb173d296e19e8a5a979f0efc1ee4bcd8026083a5d4c5ff17521ae25e5c239047a088c77f4bbf977e1ce25e4c48d09d52f1e69d82311a012f1681d894503912f0e6878d1f044a34ea5e0c2c106412efe392818a977b09a41c54bbb843233725dcc1cd00da3eca5dbc085176600fc0d742839c7a35941418e5a976b09e47584bb3807a02125d8c06702c92e165c28d0e975f42fc8d04bad893e152a5d5cbab0466089c7124bab99be086c66e4ba98b5a18725d3c65316b92e963ba872a974701948a94ba180ce05aa5cfc03d04e52e763dc8722973700340b54b9984120a6a38ec0690e392e5e14f82990c122e5603490f697270f147de4b8f817609ca5c6c14b06092e2e0a281cc9127159c4494b898012083a5c3d2971ffe083c03984fc970b340410f8d3a97030ebc19a83ce96ff0d6c7394b7d8586042c1784b7b8de23982360c6050d810a161b1828496f31b8412f81df05e52dde30a8e5896eb07745204b7384123f8a51bc24d071503060608a3695b306741618fbc954b03ac55240bd826202f23acc7590e6126664d581f913312b46095813100492b0e1a6833714b52b067e583d095673ebc1e84ab187660d3c43d8486955f3ebc0e04aada59207321c4c14f030d0bee1c2837b07120bea554c38506f60bca552c0e900492a3e162868e94df0bcc17a804b03e129360c387270f192906161802494730e847de8fd1058a170a39ed04507721cf235ec0690d7928de2b581b694130f6c17c49df825600924d4c29b128a0a7a4b9c4490896094a4a9ce931c5e087c721493b836624ec0da42fb9fa20bec1c5495187660ebc504494f808e46ca488c3b11221251603790f6927701140634937836a06cc02286be925f3f2c1e94911875e2b0a470c2c50715237e43d904691b7021421b48d580921032466c01b02d5231e21e9073086522ae034820e913709241d080011f8209ca44cc09104a5225616e838a912704d40db46dd8ace1b7224ac4950981223e3c783ce91070ecc0e0487f8f1e0f4243ec3c3071521de1a783ce8fa70e8c3e9487186960f4a437c3a30365195e32b86590b8521b6022921090d70e5c96848558a9e4a1a41dc231241520b62f691b8904b002c856411f8b9e047a410c0590825207e23d92c2903715e496c4813872a491a36fc23723c5187e01c91a88923044476841978dbe187a0cac3eb092104260ca81088113065c0444807872e1c6a3fcc03b23911fde03192188fd3178c96a47e78072465227ac60709e91f761d392288fa7159c92247d18bb207ca3d9c22521b91e661df8fb68f2306643c843878bbe0e1a0f1c5e103c51da61f788aa8ecb013c8d1474f8ada4a923a3c04f214d1d162a884810b151c6e2ac92d28e2f15648a492d28dff15641e78fcb25a51bd62a983950a2a16243d692cc8dbb06cc0da808b02651af6032829c8cbf)) (q (ReplayFast.packedGroup 6 0x5344775037a53640dc7525229871a049c34c9283079d489e81f83ce9d773aec3eb522188f6162a90cc5730aea217a90ac12722a148462c387ad093948360908186a417154c2a8883e8e6b1cd489652078dd611c41f083bb17d20d62901c557192b1a647e144b1992a1ccc25851ff87e20fb42b580b708d147ee23e927e895312a46d751f98dd6412a0dbc56b016e06da8fad25f0db544861a99120a3cb0e648f251ed8ad64a628f4c3a505e9321e15e83330d5e321a8f2c2c106a60bd28f1c2c106a60eec190513f900e212e3d6858c9087210c4254bab975644fa8ecc7d70b093d2e92e8f4a87e7157c1f883f323b113de2be84f6a3b3066c8ec51e19b52377a789c23104323c4a6fdcdfb1e6513e62be84f8a3bb0efc8fc51db870209ca832c3bd20c947662bf854aa3af452c25751d58c3a10ca8e9c3c51f65210e23f8842a3a319b472951cd87de0fb48e5c67d0865472661291c11d35470e3298fcf85563f3a8e0c5930b223f1a8dec72f0f7612ba8ddc39907bd3d2e1f683ef086616dc2d7861c91cb14542c448d991ca236424088f091cb11ec23f88e480f300f403c409f8cd6027a6fdcf4b09b637ea8acc31122b146e62d485b30c9129460938121132d263e5288123131d39fe2e586169b6b0e749214da99b52376c2698e8c9b5313442678de4895312a46d484a51b6912a625484a71cfd46c62ad8596a3530e7c1ec4235a352396411a8e4ea35308c41168e6aa34b172c118882ca34700ec1ff51298abe44a23b4c04f0ed24b5a8cdc0b9020144be11585ef0cde44ba8ccc0f91765438602e846d21c114d624685351f85465602591cca2930bbc1c3512f8c2e44bc8a451918ea20ca48a451838b521ada08dc279023544a61cf9128856f0c5c15b517f873a06ba8b9c56322e345fc264516f987a08dc1158e24a2d3048c64e8bd48e7b035c39e51538afe0efc0e651518296411c1988c0c99030bac640514d84363bea8a3c029228d169601685a4a293015c8a3c22300fd42062fd9080a27f38a471f821d19c507a601d81e895832b047d2513b873a350289cc57d24a544c6034821298d30054634512d8a2a1632556c3bf155944ae0a583b704c944a637686e6a23f0e7c37683dea23b0acc607510f8ce2442640087daa1fb0acc1e650f9879e40fc2c650f58aa62462878c5830de11dc61c68770a1df035c92650ed8ae214242c450e7872a069a86fc06f25dd14162bc8504a18701748614dbb844a36ea412c1991049070e1db81c2979f0e745e7411f806e047a24ec39525990b2e165849c89eb01d427a50dd805a38ba86dc03b23a94356036913a8e2f0e5c38b44098812400401250a78722429a786c23104323c32868d04714bd43261d883af158d40f61f781d9207943161cb81a8a17f15d44f550ad8026002406550a797c606a2850cd17043a3bba84dc5750ae228b2849c575125142461d98486a04f01cc84f48d588ca2352807d00f09ed34e611b821d1e1934268138d39044a3422844c397034d41f61bf837705e541ee2c6903f07a541ce00d800d018d41be087813aa0bb08641178d06a0ab47ac21b5053870a0b044d448938746224a44cc89910f9400624b9000a09b338472c822b1c791a7e162869e90fb066c43e46ff872e1bfa5e5cad1036529065e58a40a07b183c31b496d8aa2153c4b645d58baa17641795027844608f478945f580ae09e411185f5221d40967d78c0e8f071e0c3c6501f8aa6153c4cb4bcb9796407c112823b1a09407e5e58d0b0442349a63dcc7b019540660598024a0030b0c8cc4fc18bbe486a76cc169022d1a7e34f90909cf3395c7488e451d3a35b46dd8e789d771cb44034d1985521efa46ac5dd11a9280e01f82f893c3280c1a6833713c12fb61bb82f084cb15d413281be912b0ecc55742e385c62252114cd1904523aec10f823717d908a668c823f04522fb275dccf904563aea68ccd191db2086c1198bec9db33bfc10e8d269a333b6475f822719f92f061c2837b05f129065208ee91de608fc6814a41948234641148d10948308ac1138f20928301b40378bc09243250449049439fa229041c5427b84f609dc72449219296250c7e08a34923b247449082a912350fee05b83fa9ff315d41d98fe98b161cd40e04fcb90f60702501c9e30676280a297c7850a5a14bc3be4fc1854624ca772c57507664ab2767c34b066a24c24a0cecf12820abc4964ed18a2a1b62466c01311993b3e15282a91255250e15189429d970054004814084fb0ee40c9827c838715e40aa81c29d73201c7e58c0e9c6f17042d786a69c570ecc517471b81361c6a143c2a3050d37b60259256850f090c1434c858d323212181c50d029a3034243427d9f5a1dd43be81bb04fa0c0a6e9d0b3244a06ba6bbc38b06160a626a8c81b0a1a2efe0a68bbe8eef0edc3bb4d418ace06d262bc06d02cd0c7600d800d18ad0b3618e82cc998b33146a8817f1a81307e0328c1f01dd30ee0058c3a9abb002c00480ee9a77320c5d04cf780820212166c1110d160b32643c3b7190d33d61ca8557247126260c8819313112ab62c08aac81830e9c0604cc384563bea660c21f1a6932fe0f08e26997b35148598e2899770e3416c4b8d824e3f0a3bbc7390eee2e3265cc3b716492e3615e8331171932de03d818a996b16d48684cb3a5364b2c09f41b98756) (ReplayFast.packedGroup 6 0x313c55240c5802600240625263877e447a43dc87b037d491e7388e690d9239aa77fc57f1dfd48f61d882a51d7148d61e28fb6a43305342858264a4170f1407381c8a40f0f148e04faf9f5e411282dc2a520b547561ce8561243e47540d951ff8a1618b281fd03f0b1147568a9904d0f3142867e190a1090d1c461248710a39b09248e5d0070e230a643888272a393144c1a7916888ab48f422a51c18afe3edc00881cca2c30ecc606cc0d037d44961d286e6a1df3eb482250d5a1de411285ec391069e42a65f18bd48963155c09484b0979305345e450a18f761ce2456c3171155080e016821d00ae22b4101426d84d209b41c5508b84464332834c02f00ae4c1a826c08b008a004281ccfb320330ddc0da4fc78d4a305a7dac55f0afe0eac0d9921f25963edc0e6808b00210c1e34d83069f47174425391a29f27188430385c29f1b153c2c44f4b8afa458277fc55d0b313ba6311808f089d00460088fb4955b00445564409802210225e5c01117952dd60088b74928700444a14ad180222b420aec01102b9277e00889de954b00445524a39802228e217dc01105f51b7600886dc9c6f0044993430780220c1a617c01124ed195e0088656985b00449644bf180224b0231bc0110c6d2f4600892be826700440994a51802249ca525c01121a9263e008908a8b8700442e1402580220092119c5ef00ae08cc4c7833d0405263e2e58233005a1d3480e834903cd242e85490e0920b3a1c36a8e8891ff042c01f81e491eb00fc033810b02d642ec09f48f18c062e522d2c0570b4923be2b986f491b32d6c572865316dd23160878fc906ee06ca45fc341248d22de000829290f30e141bd82f0814308c412e80a084c3078413048678022029c80c485f802202bc81c48459bb2338c0b88da6906f0d241a78a4a8f3729444c747118022177c9934151802205440024003a672000c83445c1801a42f22dbd04d0b5e33b41118e468b5f08f41128cde867f0cfc2d1c2af07a50fce26d8e8687df3a543888e8487db412c0a1c63d0de1004600888368187039c1e2900680470e3c448401f878a48d200cc58123a5004600c85b700223d2c21881430dd219fa00cc5b700223d2c218814307de00648e491c1018630bc61688450cd223c200cc0111e96146c1f980188023007c01186f10b6e24140118011239a140c31d920b0dc618f40008fc70ade168c2c4401187de0fb47f3925101f2472c00885af03e210c43cd85c111e91e6e0a183ef1d2a3a147498d6b1caa38bc118879a90a733a441fce6702fa36b22dec1771ccd16de1f783ed0b6e10dc33e80239d3616f447a4019804600640b38e9b1bce16f4477885e8b6f16dc2d783ef07da187421b43dd805e0dd213dc5151d4905be067827a803f007c41b925110a60f744338879107e05bc48283dd2432162c3eb872d0faa3eb4823849d118a3eac45f483f906e007c0b789050a9a154c2a887dd0c8e20fa443c4db1ca521e643c801f02de241432388d887bb21e448588370b6e16bc30e83dd110e22dc30a82ab1cb120761dd881c91d70d4c81648db8a2a212a13dc27b0505228e05a827290f318f400f48438e5a1f5c8964829872e2f522d1c7d70e5a168a40ec353238920465c2821d046e3c5210dc811043608b411882191dfd086e774821b17e11e6e2398878803f007c45143dd877e050c2db80e7053e462c14e837b07b90fc62b48468803f0fc4485863b003d1c462398d6a8b83050c7c68fa28b7b050c1f78e8f08d63aca1f8c01f0cce05bc48285bd07e247fc41443f18b7a007c33383f1012e199c2db85af07de0fb48ea850302de241433388430aa60e5c0d4872d0fae4a942c445bd8cce236c00f866707e211440a185af07de00441f68e771d0a3a542de87f900761e4c3cd90590e2244946b580f919d2395402c82b100fd0fc61f883ed24c611a22dec1f11c5d007e2de85af003e19222d1c85311d6201c451401f8b4619f440e85a30b8200440b78905240e007c0658bd10a2a3e4a40ec6eb240e00442e085af03e238bc008801f0196354c7a2825d103917060b792ad1209168e0a186eb0cfd0f7681d83d882df1bb42af85990afa0f7447f802307e600640b785b70b821adc92585a287bb3d2c894839f07760f741a9851d1c6d3e8e0a183ef1d0a35a42378e8a9f1b11b42358d709e3302e423445a3803216dc806801f01ee050c1f78fa31f1a388c6cc85a31e314176717905d214149fe1e181cc9a1708bc10c82311a152f4621881048f8b1f1493e4143a4fe24147a591c9106e49fc48292cd1e9616dc2e0851b0d6e2f4493f866707de0fb47418e8f1d6e17dc33b8e611d5a10dc8618d7501f220346a781431c994b3693f89050dd22f42774cee9043e3c82961c0e702c149fe5e8867924fd4ab695688eaa4ff49fc4758e9b255b11ec47a52a58ae623d2890c39922414a66769928b9dce0894761484b90961272943c5c9007608c47f55283846238ba8e9c0e723a549fe31d8bd0a4cf0ecc88e52638b7a16bc2b48648a4bf1d3c25e929a91b716dc2d783ef003200441f688daa21f443c2c648ff918a1abc47f48db8c3a236a38dc3970e3549367428e9109a237726d0c17d1b4148462a99210a48f42447d78890905f05346f34829905e11fc41452458582178a5edcbd502462f6a91ec7a90fb548e63d3881e91df))) (q (q (ReplayFast.packedGroup 6 0xc471c830707c6036a183cb931d55036e3678eb4800733c40018e4b0da23aac6db802b1d3244bc2e3811e80071b44755800301b63ac2001c003101a35ca08fceb70dc23ad206dc23d1b6e00ac0188e39186a3a641ba8bca8063000c6b986d11d5636dc01b805b0b9608c472580db19e200c43f6901d266a047c6a68eb511aa0c1c74c8b9b1d6100c675580311d1a469474c403180b6392c75582310062183c14a86210cc9036e7558719203a1fb411885cb1d3220b406d471984624cd43de8d4d04aa119486040038da23aac0018e390b9608c438c8cf108463a3474c90e1219e20b238cc0031c72016c72586d11d5608c46db803700a61fcc41d870b0652353480e87f111aa047c75a830700633ac42f4866b1cfd000e6db80030062306a001c5e5009e30d40018cf10e3201a43b491a71d1a1824758933d18370f6c6a64719800633c43688eab1c961ecc3a887a308461c6474640038da23aac6db823d02fa05c47388de50006392c8c887b280070c5c7fa8073041e43dc74682750bce182400184731d612f2e96b8e8c97272e4c7514719a1c23a62368c6d108563a8a368cdb7085e05fc67845a580b6397a18fc6d11d69036e2118e8c80b7036c678805b1d1a0c7c2118e80863f3a6418f8d7301b633c402d8e8d043210a438c8eab1a9a17bc3379176863f036c678805b1d1a3a646dd84291d55036e2d28eab01b63a042e8805704322f2c83487431d62114418f45a581b63a042e88c1a81b700b406d8eab0b96305206dc05b08423a3202dc0db00b633c206dce99193617ec031821922da3ac42d285fd0e12198c06d820099373aac2e5805b19e2306e0168c15a25e3a6202dc05b1d311d0633191010f6635ca02dc5fb0432016c6b987411d56172c41682d30fd644046a647418432016c6b98c1b1a9a00f488080f90e821e4c86d8c149837086438c8c15885e3a02169c66f05a52f2e2d2907911452e6e33585e903b20dd42728e8d00aa37948268db702fe45142768ea28dab1b547514b938daa39c252ec1cb039214dc80c490785d646da475c00d001205aa169c23105a5239e529899d150e2a0c471c49d0f5a47fa460c3c104920a6410383a9118229440ce8c9a91830ea41e08249000222fe81791cc8d1f0e4482044bd9b8e05c46924363897a0d8a32ec47f225912f62a78553097a265c94e8938897b0f2432e868f0d4a20dc1ae8515253612f473448b38aca3f1a454c38d117d04a60949202914f066c5c9473d854e1cf2452c057228d228e02b908a913f00fc8d048898a2e3d2a43fd2d11f6921ce1dd88ea83d317440f442fb87020bea434c45f1dd10b461c982d090b30f046bb4857919a2e6a427c3a31795211e1bf905290670cf460d4389867a0e22347c65d0e9e160c63f465d8aa626722dfc3bb08e10b26164868e890f19ac52e43638aa229c2144c3b10a42149423c82890f5e0d8c43f42ffa44e1622141d0ef0fa907761dd81db86b20f8200ec89f03b60774000863d003a32c213fc3a71145007645283ad06ee215c41985bf0b72007445383c30cba121c0c888e310e60e441e78787108e22cc72d8c1503b238f41e183ad04fe0a0c37981c51bae0bfc460484783420eb41bb81db03ae22243238273012e211c4544487909e20cc2df85b124a20fec324401d803a16fc2dc865b120e396c2dc85b11caa19a430e8e58803b20cc42b8377114a4a64471801d078221cc1d6886907f6191c42783910de20f3c3c28fad10b242ec24382b3113d21a641988a511c600741e0887311ce429c427925110d1429e1d6837703b6075c85386ff012e09cc44f401d8b7e16e432d81d9002e007407b88b31ac705bc6b148e390ae2342440c5d120d121a644082b310d1211e1568847214e238a454d0a711514a6645292991cc1429e2ac90a6a53316fc2dc85b111021874756866b0cb63aca8b7c1d9253223ec77d821f1ea123ee10c82311e2922960eb81d90b7216c430e905690af16e42d881d903ae215c442861d22de0f5c10d4857873e0f7c92585bf0b7219741dd88fb03b23934759885704f2398242bc0170042215c452816525a5358e6b18d7104f23592560c39115814b66176835690e70cdc4394fd187820caa47dc19b1fa121861c88559034d121e430848711f5242e236890aa5ab15fc0e6523b8a36166a854d1b10ab648ea771c575208d23de1c890a890b321644278391079e1e1c3968be511ed37c60a5916890b30ecc1d788588e2f0a9438b48cf8a1a4582457c51322d1229e0ec81db078a3b8a44ec5111f1922362b681b09113223444488a7056622ba446c8cf111a0ab444e48cf854a0a9c4674863a5aa45bc1de83bb077e005c010889f10c622cc96c816503b237c444252d9854622126f8c1f9029637c296ad2d522dd45360ec81d71da6453479352d587762302969c14b1bcd45be0ed81dd073e45ba771c0e705313af675e82251dc54a660ec81d7253145be000838a9fa30efc1cf8fd0987b45bc61e8e47043a38ca8b0c579029a4582656c39519594b460cc83ab1fa14b3e36a8e9ea07f40fc1e952cd8aea15ec5ae4895912a0f4a964c17b19d54b067148e3f0432393a902c2bd24094afe1e08249053e06641d3838b058e0b2438880a901760092956c47d249d4a963009134a4ef0a7c71b8298a4e70314621497d92fa11ec4ba4c4f853e) (ReplayFast.packedGroup 6 0x102600784088b87003c42745b9801e2b420aec00f02b916c600789de8b4b003c552459f801e1b7227ac00f185d12fe00786568947003c6164467801e2fc222dc00f0c6d0ca60078bd08267003c0994325801e294218fc00f14950c1e00785c2804b003c01242d384da07c20ecc18f0ba246b20ebc05f0bf1008687d86e6803b013c483400f801e22140eb81d920ad003e00785b90b62368a00bc5370399003e94c863d10c62344442863d10c6003c010801d229a005c1ae904b05da1d3c09d401d910a0abc00e42b9845e343a150c2231a01005e6df888503b2075c5eb914d22de3bec7698017004210bc21884291e623d3479c8fa300c617ec3c990591ac2105486c8dff099a442c7aa4289805a0dd2119c6af0005085e2bf90aa842b0e8c1fd420188fe194c06b82891ff107f64088b851d8608ac77341eba0ee152a08dd123201d036e310867e80b7146c85c405583d62dd2018c1d7004a093c4c791b50425000e72f80db1c96046c02d8cf100063a0401780550fe20ca43f98d7300de00c421b843d0c1e07f208fc609052a429202ac0311d56080408f8ea301b6392c08d80311d56000c740874b1d62182402d8cf1005e172430b85ed1d1a01dc74c805500fe1c2c7fb908d1a9a085408180311d56000c7408e9900b633c408d802f00aa01fc3858ff720a2107428d897d0cf23ada10ac0770c120a54907808b083a4af407b41fd80fe015602a841d09da379206dc0311d56016c67880031d0200bc2e48c1480b73a6472f81fd1c96016c71c804103ae00c475585ef0236000c740866f2266036c6dd8d4d1d1a35cc07c808b070e09bc03590c12146119c42741fd80623aac0fe85ed1d1a109c751811f80623aac367811e83fb397c0188eab03fa08063378e9883fb07f408d80031d0200c475585c90c2e3fac3f5845120b23a648998d4d0402109c74690e11ae645dc860826f1c7108060018e81023600c475581fd0b92185c74c91331a9a1fb47fb87ef0ece407472f8ea308661b3c30f8eb51b6e0c1c71c81e711fe0b3c01e915d021a448c41c83c104ea0c948f382b883fb000c7408035007635341ed8e38823707f408d8cf083fb00c427a8eaa823700c475582010236392c03482151d6200c47558c3507b6177c0208fc11cbe35340f991a703fa09a411d860f1ce23a345de9159267a22ac1488d72823700c408d8eaa842b397c0188eab186a08f41128231047633c47258e391ce201040fe8214840338e41188e5e83c70b1c94a411b844a397a06dc0311d5617bc0018e810b9220b433787eb22661d046a640578b761922018c0db1c9608cc0188cf103c6046c6db91cf00ad046e74c811b0bfa3ac40188cf108523a3406d8e4b00063a0423590850f3e3fdc87f84531835046e0188cf108523a3406d8e4b00063a0408d91cf07c636dc75a87e70f2641642869080823739c40188cf11d3210a474685d901b6392c30e8eb70cf63ac472f846b0442046a02bce7123de0a82018c0db1c9600c472f88a3233e3ac2018c0db1c9608cc3a883290e9a3fdc06d8e4b006239c40018e81239e36dc3f38eb5190235344528e5e8063036c72580031d0200bc6198c37006238e402b874d0ea23fdc3d181831d4605f40bb8db71bca042c21287491d1a3ad484090850b9a15dc1fe90f30882155425187c480af036c725822700ae000c740802f260a00c471c80db1c96089c02b80031d0200bc1698e8d084a3a8c8758e991d6a0c1c2cf821704010c1e0018e8107fa187c2298db722923532169c0db1c96089c3fb82750e1a3ac44518e5e842f09d406d8e4b0e1a2ed472f403181b600c20f1c4311d45036e30189351d6d000e0018eab01b610bc67840ed85da0d62001c1e31c72036c6788e99085a3a8c0768e8d0bda000c10b87eb20b235848708de51ae6169472581d9209a397c1698d4c842f078c71c8e9901da3a348d28e5e83c7000c10b8eb5097e078c65282ef1f5204f210bc0db19e210b418340ed81b6108c67840db8006036c755842b1d4603b471c91cf042d0a863698eb4842f060c73840ed8062036c755842b1d46060c73890e302f2379206dc2a101da392c06d861300f6000c74c843b042e12ec8f58e38854303b4725800308063a6410b8e3908b6465403985c71ce1085e0768e4b01b63a3472f866f0dbd03b618f8401042e1c2433182a104ea03b403d8003009a169471c82e90e8e397c7d4926b0f66050476591551ae50c7e00181e31d6a1b3c75184bb23d608ca10bc2170467169471c421781da000c2f282e91cbe22946a68217080221b210bc00303c647ac3328eb481db397c001821701da036e03b80da842f39c472582331c7247bc18f40ed9ce203b422d80730b8d03b67468e71042e3ac42f6823f1c7200b44068d7301da3a6222dc0db03b2000c2f291951ce2116c2e3c1771bc9116e001804d0216009422d8ea30976171c8f5445b80f644f210bc23d0daa000c25d8e99238e23546a640db81b6107c751860f03b2000c026818302f239c46f2810b20160c5c0128217201a2a9496240db883e3a8c001845b097e036a27ac23d1cbd116e20f8ea301b6397c001804d186a17840f18e3708ca408c22d86851a9a13d46f280551076457c71c863f1949199625d83068b8f209406643078d9e3a8a018c5a51c95000e72f8003085a1b4475580031d46)) (q (ReplayFast.packedGroup 6 0xe6c12491031fa923e61cc924291d30e8c41e48df87622b92469c249074e0f140cd863911c22e3c25f8ad9189d231656c829302d521762b9851510b9230e35d88bd98e6000a39fcff10f22425c055815d0e7d22d647086b6914315cc5ad4865866a237a431c5150a3e395a428c5152255212628a92f890834a4c107807323151c1630a928f068e1c1241ec561243e06cc022877787861f140458fb68e634a6c3678fe68e072fa41f0452b8af6194c06b90450e064ab2263c777208d12ee290852b0d4a48ac26344b18a3e3a92256c55d08c111661a7886287cf04441f3445586ba0c9a1f5c34f05fd0fa615683b120850f9e039816a84030ab41004337866e0bfa1f2c3b3054a409482243739ba6389a1b3c12d18a50d963768c7884cb3aec3a24193916a20f4132884106e6234c47c84b1117a064c45a855307ca0fac44e84bb06ca1f5c08c832d066e1ee4461883b0959099645a851507d223f424982650b020f9c1b343e987ce064c1b988d3116a154c284834f06c90f9e41e88b484cb0994432437390a2064c45a837311f2048c41e84ba86e7099443288b506e61604249883d06cf159413288650336064c45a855303220fac1f4858922221bd43eb8367117a1cb40d386a502321154264830911d10dce0c988b50aa606441f583e90e6223f42c491110dea1f543eb836f06ce0dcc45e87750e5a069c352883302322312132c8b50aea064c2a983e710a221242c4836f06ce1f543eb82651f5a1cb40d381191026411c0b988bd11860d9435291e511a5115645a845908aa2422428c51511690f9e42088b50326154c1f3484190a222d241dc69110750f9e1f388488e63210445a4459832622d42a983e507d218f4450809b100e1164398490386a6316a258c19307d612c2479c80b1f651e0e09083491f89064e3c18193120523b608c888c91af0efc2c088d723b9232e2698f7483a3160425181d091770e345c0445587ca0fa42a8848108aa1d120c9c5150325214628788f8908315c4420482b8b02124c2b38199039640e489b84a28f87160440581cb117640e225dc3e507d6153c8eb8f8c83271e0c48181930aa223a44158850832712ec42883eb07d2232c46e8865032615d488883e787ca0f9c3e148dd8b0247741df8fe72536235e36781cc9197232c46948d18ada124c35281351825232e1a7883d06c922ee05184a2897712ec47e485d867a216e1d782fe90930fac1f481930aea4442420c57311d920f62b988f2906b126c0ac812b230920ae94e8834904f1e9c8ec481994ba202e07180df00491f0e60e8c21083e30aa39fc3c50b4a072238fc4dd0786159c0e48fb302ae15042f287ed1549137607192b4897712ec428436587d60fa42c4873f0faa0d9c1b2871e897713740a6880b11f221940a781451186461c1d5929b0b3e01c425d473f87d60fa417f836d06de444225dc3e507ce39d425d8e868cbb054c08144dd901622d4428865d0e7e0f9c1f5857109ba3fcc3ec85890aa21f0c40c88cb11ba1dac41548198ae20f9c1f584dd1fe61f642c485510b1a1f2439488d30fa64a6c08c8187065a2f3c375881908fe235c3b5882690330d2445d47c390ba216c3b588188e7f22d42b883e707d613747f987d90b12154442887c90e520eac1a78187023223a40db88348cbb0f9c1f5857109ba3fcc3ec87c90e7e064c0df836f0f861544468883d0c76212432e884091a32344474876b10692a96099911a910b038c4424a4b91aa2234026c04d1dc1202e405885093bf07e416a480b87ca0fac2b683ab116a15c42a78aa50f72202a45ac783120512ce09384b28f870fac1f387c289671a64259488581be04cc8f647b38dd2412a3d4c3a71f4e02a40d980bb0cad1c5e1d887168ecf21a43b3478395a223f441a89df0afe42bc8e987a9110a0f941f5850d116a23e41d8834f1496214492d929d2536228447481190f6615543c184ae95a3157c02d47c78f8e1e32556c33511ed2a9694081b2910b22144328217121129462b083a71f4e1b3c0d944b18d3212c2525c3e507d6155c09191bd17c928261b0883290231aec11947c390221f0c26e47a991a6498c4ef44598f5211624efc88510c922962bf85610b31221644288a512fa234a442c55f00b6221447e497d8dda166a442c5792122143439c8ff3110923fe2b0805a91a306fc1d988d2918b479446148c18ac2165a452c51b0a0622943dc88fd0af222143e4873f212223041f288d322521a442598bfb023248fc42848c18a3a23e2452c51b114a15ec2bc88ec914b1f0c28188fd110b0fac1f3814d09b912d61cc907e896712cc29184b490db0d3c0c392230dad219e7898ebc84cf099c17148638a2a41ea42fc6a51411213e16091fd05f120ee16091e8905b204c5d2920490230fa41f587128fe70e340908be303451fc631783068fdb17947ef80948fcf018c86c90d7031d1f162bf87bd82ba07323d9c38f21f9076601d81d88ecf0664462854a8e97347c1138efa8e93088c1178ec08e8f134c2678e008e83009409c813f0152350238cc3a703691b7e74584cf1d3d1b76073829c8dab380470384cf1c051b4e2ed8623060d1b4611881e6801f003c46046cf801e4132332c00f1f25195e00792068c6f003c8e0461f801e4afa2fcc00f23a91796007885e8bc3003c4334011801e00422e3c00f1559) (q (ReplayFast.packedGroup 6 0xec422c8515069e0ab42c689cf0fc20e4444748518ca619c22c3c5870ece171a41ad2510329161e5978acf1056270c28a8551166a15cc2c387d70e5a201c31e8aa2905703d42c186f11d662cd43298b429033048c57b47c3871e416a2b3c5670b0220ac057903889e3160441a84f1015e028c40581cb8946072a278c581106a1f0c40c84a3101613c23e1c3a3026206ba338c2a70ce11d9e2c0856d1fce4b2c3a5c7670f85171e0628c2112d2248422c44f19f660e04652903889c716e4446404b83ea012c023888c866700f464d42818d4a1322062c1950b8e49540ca86eb032a171c1de839b05020ccc62d83530fa6138c323824912de30941718273018a49ca199c1950b8e0ef4124839b06664af47ea864712de3954612885922b235747218ccb1c7224fa199c1950b8e0d647ea4281832a171c1408c5b06a60ccc323896d0e950cce0ca85c70502316c1a984e28503191c4b78333050204f46d64333832a171c199885109e2419c6594851a12614544284333832a237495e833289c7066c0ca85c7077a0e6c73f84e2970f255c49480d712ed171e31e85c692ab24a48958962866725e44ad89190666258a428c92912f2256c90a896283a34a4c0e8474b90a224a2110c2211e4e3c141118d2c84431d2c11c8220846f08dc7694661808610322e3c1950b8e2e8c8ee86608b8f2f342e38519170e4af4330c6471d31171e0ca8bcd127e20e428a8db70b8e3a8c74c90df23b9171e0ca8fa90ad243d433085c723b9198607a909312ae16243ea8fad12aa0aac33089769d4725bc82a8e93250639526dbc6471b6d2f3649f8bcd17463a8a5e6cde50c8e25ba4bace931c86089472a41d182c22f340e8495592ea2554822892690a321444b14ea381ea358c4ab4e9992ae26044bb89290a5625c2746c23d04463c52740c23d045e3b9a704c603086d304e6098e089cbf052c5934bd3880a10da5cfce5f0c39284e2b9924e8c3f3c34777821f1e7913c683282070c3d138e0ca91dd01d230cc2c083bd039a09241cd8cb10dc6190c24984f11426138c5e98b9f08691b8e3718631245939fe124819b186602fc73883589bab334c6eb82231ba939c617182729cbf105c2ff84fc9c9701a40424e39984a08641128e2f1d26176413381f29c0310ec21a85d720bd37966748e550446390a6e9c3bf257a0d641ec4dcb8b5a3f825c4c66b1d2907460b08b8903a1371e11d823f1a2d36fe021803f09850b2624c82c883c7056c0f142c98d660b226d1c5530a9e2752433c8671d923bc410f8f469a673a7472282251cad30ee77d8f51043e3b4a2e3cc3b077e16040cd81cd0b8e024c2744ccb84920e6c92c416d82da332c671818119d5089e7338ce9044e390a687c19d202d30466e68d3302e2385a110c2211a1d243e2ef82728e33124c38c4195832a25a2141c28307a909ee219804308750656608819504f630e41498dbe866f186433f427b8c7a43c20cac19521ea09ec2818337121d24761548956921f424c2c487e1127e1e3c1a683d3123a0aa44488391121d09ee6d1863f04f50cde28a8195257a432419b427ba1e209ea6dfc35b1d9e39ca6d1c63d0b061bc46d14bdb87220d3c5ed4db792de3a426d1c96f1d350cde87a891912ee258c1c88573066d35de1d78a0c9ae70ec456d4d4d82462d32608cc1112b623bc4bb4c11832a2462576c72d0fae22724acc3b90d61245e0ce8c1085030a0448b812112b125be576847f08f625ba576c975090225aa469c3b30ee120161d381b28d6315d47f44681869e0d0e19e834286db058c0ad802486870d2457642e1867a29520cac96905c23ea44b8858302861454468895b06860e342a88195212624a41d982fe832b23444ad8691092612842b68199099a16042a5843f12ee0d0c1c685510ae6488417f87d70fb20da41b6836f075e1db438082d90e261b5c36d811d0d0206542f588050d610b864bc8fa912e215444b4819912ee15cc91087d50fc23eb43c782e112520ecc822877112ae256c149865f12c50b867d489770ae625c42a892210fc21e3c3eb876d12d20d3c170922912b50b864b8897708f625a422c834f0b06050c17088d312ae0aa449f42e192d21bc44c08f65055a0b8445389569a8315cc4bb4d2585820caa322c6450c660c1a65dc0a9197533c619a834115e532ee05d84a2994b14ec04a4c9b807e223263cc01b093648b25cdc0a91735314e32186a6985f153c6174c4f858e32c238cc3a70a72126c38c81b3017604fa35cc44f0b7616cc35c414382861d3a61bc3410a220bfa61ac3811772263a619c581078a3ecc0e681590b4930be2a88b4c985b11fc4924c2b883210d2610c97108f625da413c827103d0ae615c8ec2983b484c02bc5ad00ad306e25f829c982b0054004813e982705c46e54bfb803604348ef4bf18a2a2db25f1c5151d212f461048fd0925f0d3c4978be4979f100428e843497970f1443f43e787ce0a625dac51509612e96163832a973702ec0124367892e0d9a42ac699024e21525c9c6430c620c1a3c0c699024e32ea199c2bd06663212062c0c5211d1bee37d8780868f18541a386da971f0cf47034b85875e2c8a52ec04b03e51ea61d98a2c8b4f15843d441938326169a37ec1930df9001e0c980068f03064c3c047e583261f9237dc1930df51bde0c986f692130e9c41e48fd877a) (ReplayFast.packedGroup 6 0x11dc2408842800b3b4c00280310aea26944ee84810e8a1f6c400815ba5462672018c5750aa20654018851512b100c6124839b077a003c4ee80cf0e8a274400087d5205e1eac5098b930c962e62002c5751da606542a88d6b000a145489585890fae1cb438d40058aea15441cf85150b121f5c3ec872d0e02201c7608abd05820d4c01884b5033e31ec002816324f100c61cf8353058214541de8a3b06a2185476886db0d521a44816881d15523194103815b006135ae2ba8195077a15441cd82491ad614542c48ebd1dd3316c44dcad90c86000444d88e1064a039493b4d6b84920e6c1de85511206003c0678001205e2e4c104829b0c963ba45818b0b1ad60f52774c5750de93b9e2ba8ec29da731c40ca4ecb9d821bac8904ec38aa22392760c813100e2a6275ec7d50fae3eb4396904715e7204c5794e39812e38e233ad1090b090ed61558674850f0ed40fc82869d77245c0124eb7a5360e740cc83bb096a343c6594eb5873a13c46e94eb188f62892755c57315693a8e46e8a3084c7201c04d82629bdb02d413f8ded22fd2b4e0ee8ffc837b154c4e44195837a2b540de819516922b4c23f8b5295a706f40ca8b4916a603d450dc6531d29286650d847f143106560de8ad5032a06f47518c9f15a53a8e37585530a2a30bc4e4925f1d492b4e0de8b49143a0ee456946b1818a1ac26c8c5730f5a39fa6b5c7d50f56284a5f1c4311bc92a768958a9c92b344ac4db494d9caa3a5413c8e4291db3384458cda502e2375a3f2c98d1096280238dc9b7100e2a7a247cfab157d11de4fa8807131906f60ca81bd08ee11ec2a888ed0dd6123a389c329151d123e51285150aea44ac2c48b1d0fae0eec890872d1ffa2c0c40989d088ef120423d8c9f16bd06f60ca81bd08ee123c46e80f3170e3642247c1bd08ee0314064848f1a9d1ac648c89490a2a44fa247c9190136252223bc47701e62e1c6b54477832a1bac06288dd08ee24644a4871b130106f60de8e9a88ef2b6c4a689ae87ef048c57041bd8a2a06f21fac5731cfd06f60de85191d2106f60ca86eb07ea16343ea87ab1f5a1f5c07a84cd1d2a3a8c0678be3184e308c396855112b227fc2ba86b1037a2b6c4588ae106be0524220864d0ca211dc5ea8713082a26bc247879f14961f941fb8e769d471bac5f18e910dd603d474a8e55020619ac2188e9292b3194c4ac8a2497c716343ea8fad15d628c48228b5e8be32b1c89589fe87eb065437580f5077e160474a91dd039a4af406f84a3004e020c6748ea317c6133427784ed00063a142f883f49d474a4c6f24e998aea0bfa428c47d10a11e061a787808fe70d043f9485f874a217a440c21d11010b4e2ef82d29cff15449104a1388f6284a3c1c3950f051b462e586d0896b0eec25a47c587861f126bbc3b31aed39e6062897a9ce301948cc4e399faa09241de8001073639c26b9cd331cf121ee1d9887a813f089404f4ccb985e0fac1c7863d155530961d883b313fd2256058810490db0e3c17f45c78762255a2c3c3af164d06566658b490ae60654665886d0b8e161c31e8ad515560d3c06b82a511292b4e4248ad48b0f0ecc2b9847f15a6309428a904501ae4be47d685870f0a23443b88afe8b8f332c2e38a1c999721b40ca847b0b8e35cc2a888ed0c7a332a6dbc55107d5332e5128ab50aea326e1c783ea965b15d45964b298ae60faa3b3c39107d5171e2e38b2916921d9c4368c9b194b0ec456a4c9b939215cc1c8855307d714541f54c2595a6271c28a834f07622d2e2a98b2d87220bfa594c19518420654436876708f623b456d89d1247a18f455a48ed890211ec5af484981ae2122436c86d165d21c61d283290dcd21b60ca847b16691bee37d8b2d08f62cca37dc47f09022ca22c3c5510a9e2d2a259c2b510e1065643683ab0df6161c1d984b30b062b5428a88590aa21634895838f071a1f645638a93157e1c94380819490db12cc37d8587076630922c3c4b30b0e27fa0cac2c1032a02d40a1888d0d22046417682ef23b621b237dc4b3159d17ae2b98a2489cb0e447d28173112112ce25983b109ca15442a98c2f13922164468838d16011396259858709ca11641548a7889cb15cc2c587d50fc23eb43c79045106a27aa259c8ed0aa22cba1fcc3f907ee1bea16dc39306921a6409384b30dae1b6c16d818d251e00ec1fb85eb09c923b647685872556162c3ea8fad208a2cd2476c587142d1cd60a2815b030e179447647158aea1cd4823424d84960934227409d8e2a0272612c88f135d303e4038aa2979b1c943ec858c92db0e3c5c0494d8aa215cc91087d70e5a2f32447c39110b314541a790f8906b0aa443845878b0e216441a8767111e25344b68aaa911f21643b3895710b21d9c41a8587111e2ad44b6c2a508b1223e2a8857324421f843c7894910ef0ec44b648598b0e21dc56a885913922d241c88553076215cc82182a5155521664e488590722154c2b983e90c7a2d4a43bc587111e154443b8adb0ae648843eb872d135e2f364038a9290ef21dc4e8923d156921de1d885510ae648843f0878f10ee26944b6c2a5181d21de1d88876911f161c4478adb10b318f442c488f8b0e18f44474877872221da447c5510ae648842c186f1111e26bc3eb872d11b62f9455f904b15c1223e2a885730762116428a834f055a0bfc1c889dc90b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21744b542ef86d6057c00289648273343c09c415f832a00141b58713109e039c0b0815f05de0d3c45c86fb0f1a1edc4598553225a271c23f89c491670654002836b109e1c4c073816102be0bbc1a788b90df61e343db87870e5a236c1ea8b15138a0ebc85e88131f4a04640ca80e702c2001446d83d5168a22cc57e48db968e161c59448b9871e0e444d046fb9926098c54d42ef878a2ff40a281610b02066c55089b9161a14541cb8553067a45a459584930aca152c177872d0fae1bec2c642ef8aca2a841cb8813034e2bd408c86a505de13220afc19502be213a131c3cf04c60f4a0afc3c501ce2ff40af81610492310a445c47f10b1213e1b58005165e272450e88378a2a0ecc1a7855316591c4e0ca8019000a0dac31e8b2f1392287428a8aab07660e3c1a785531d310dae0ca800506d600144b88ed3000a1c4c41b8b528e271c4c7699251000a28742ba884f0a2a16343ea8fad208e2c62427c39d1f562d4c5808735955629c41b9c1e105620dca389c7131da614540028a19037a44ac3588ed3000a28642ba81950e6a20de23f8b488e6b271c37a890315fd1c4e0028a1d000a06542ba81bd0b161f547d690471632240c4e488db16011ac6593847f1629188e1588cbe896b046435291e486d700644b84337800a25c212ec2b304b9098e1598586800b001419b8c20800b001419b80c506d625244b1838f04c5126625a828b23c5001619b8c2109320cdc00288dd12d114ce19e8393057a049c65044f58cf221c224cc3370d61119e2b98b3486d74af40024337800a16048e9819485df1774311864884ff0cd437f4263875e216212ec38f1d720dac1314031826600c4072874f0cf22aa20a1c2410a65008e36186e11d2d001601180051dce2ada002c005004625bc3ed8801018a26044a492a3127d008e0028929000a3b4c0628551004502761e0907e804715d44b489490766326a003c659066d0016003825d08ce1f843c787d70f4e050c04e8007004600140ca85830de235dc13f8771140109fe6bb874f144a207c04b888d05de09fc518911d13e909fe124827e88cf050c04e80070c7a17ac6bb8551193627d204ec09d000e0976758912c813b050c04e8481000e008c9288be513e906361e08199074e092405a890f028f40bc27a84bf16e502760a187e10f1e1f6439287d70f4e1db40038023032a051c518838f013a0d3c1e983cf06d22804512881f012e09740a4ccaf1119027692885150139051e92889f4828700140038a16813b0eac1e081990582138c838809d08ce12643598712813b0b041e086590d6a0a74692832301ca0cb439a403581c2039401240078aa215d4472884f004620dc2ba87d51f5a411c59384810fc21e3c3eb87a7034200142a88c0f0b1e499c7fc8149028e050c4458515153a1544069881f24d200d4003809c82871f5c2ba87d51f5a411c59387e10f1e1f6439287a7032a160c12480b504fe15b44468119031a2f640a1418d87661dc42a884811ff215d47d690470966145445c855115de207c93480d3006a0632607c837000a15d43ea8fad208e2c4a0c6c681030e06340a48147000e41d241bcee7032a008c2ba883707661f547d681c1019e22fc1e0884f033200142c183ab1836065401187d5106e15d41d98fad0382033c45f87e10f1e15446074c1b858241c4378856d237221c2427c023032a20dc31e85750aa2213c47283b30aea15443ea8fad208e326c54f484f8aea154447283c10c7a0ecc2ba87d50fc23eb43c7858f038205140678c0f0582138c14e832b0cb21acc23344e383320eac1e082c10716093c8388209040e0ca427185b90c6a213a607c3b30ee215d464d8a98917f0f040cc83a7049202d445f48378046001441b4aa987820a749628207026520de2ba85511d861f5c3d38b350d433f9c220847b012e115a018c1330d421a6c07282071835008e41b8aa9004600c25f2c2b308b12ade51884812259008e41b8005004520de0028aa9106e2adc2c186f113c30d6c4f04ab78aea3b9c3ea87e11f5a1e3c8238b27162612cc52f4837832a00142c18aa90de230e441b49e193c239ca554caa9156d2e661498162956f18f45128d9108ed2aa6002863d004715d42a888e50faa1f5c3f08fad0e5a1e3c52b858f09ca26941a7802294af303c4e14a4f900e2a8c5f28ab68047201c01189c2906f0a4c413c35d1ce6058e1a88836800b001476981631fce025c28a85511d4612045128573104d21561de875511a20d6236bc6912521058e0028ed324a2058c7f380970a2a15d42a8912b0b122c9c3eb87db09021e9c400881f153e4a8c52b42db90024a8a0b1ced3032a0ef40028755065a3eac55481631d6e14547f3809725964a6c84e85750aa206542c487d70fb61e9c40082db15322c2c240881f2546293a16dd29b023215442ba85890fb21c940c381490e021f5c3dc87a70eda3f9c04b86d71732215416d85310902115a5ccc5510aea16243ed88010fae1e9c5b48481103e4a8c53946d7a53604642a885750b121f64392818d00f61c041c28ab70d321b5c354832b0516040a0b1c3bd1426081c0b180e505320a741c2825106561ad432d4aa99f5609246f64a13873a44ec84b85e490870e5c6f8481d8faa1f5c7d6872d208e1c6a002c1951da6001401883bd0736092428a8a3109023ba43f240319462) (ReplayFast.packedGroup 6 0x25ec2858583076a0d4c37591f90a3e24fc1a88f6a82df256c1a48949000a25ec28585710b121f5c3ec87570e021bac7f3874f012e42dc8598691127e1b6c0f0816f04c114c6002822b0c7a25ec2b8850b0aa225bc16dc2db0b0914463578a5e88af44ac52f43b592f620444b142db9fce025c3eb87a7103e25da115c551000a24644bd91ff0fae1cb44038949123200144bd91ff0fb21c0439287d50eea142c16d8963029e1abc19e82d503163b44115893e85b700144bd891923fe1f5c396881312b618f44c0896f0fb620044818957076a24fa119c6eb206e1d3a0b7c23d1a01056e002823302b605bc95d8b3d1686142c59a8551090214420b7c00502de123c16d85710a1615442f884810b0a1f5c3d387d50f823f9c04b881f08ae2c742988627829e1abc26f45f18a1615c42a88b5f08f614462c287d70a223f9a16dc5f1077e0b6c07391d3241614dc8c6902900e61b7414c86270b56192216dcb6f15722d6c57282db10a244ec3fe8511812e48e2247c4dd04ca284c2474371a38628ea16dc55116de2d6c46c8ab915ca2d8c24085730ce2144433a416f800a426c1ce855124a205bc24082db0a1616143ed87d910021c941b89087065a4a6c08c86590d2b142c34a4371a13612042a882db0a1616143ec87250fb6200494d811906e219664fa92a313d50dc6285814d05de061c1a88a4685b7120484d8ab915061d1416d87da82df426c1ce8b6f1462142c0b7814d210e16241968c070fb105261c982b1068a078432c825f012e0dc40a44659856209822f8c3bf016a1f748bf8537177240a40e644f586a60b0463344d59f764632247cfe7011a3ada132c0e709e905be51882ef15d5056e11980050be2066c40e85710a16056c4e18b4304ca1204551921115f605bc1e280e72416092462288c482df20ac567415b800a056c0b78475902226da0b7c15b0aa215c428585890fb21c943eb872d000a05bc073920b0fca051447588cd1d82032c62d80fb07370cb465b416f8aa215c428585890faa1dd43eb872d0736064407a848f02de11d2247c811158d05be22084810aa215c42c487d50f5605ba23ac81116390e6e1df8b2713ba053c409880716162af41cc87e507b22a24575832d0cb1056e2a885710a1616243ed88010fae1cb43ea87ab0336239424084750736482c47e815b13490e6e4e883bf135e03d44288653134a4ab41cd80cf07b2358c18b918a88eb15442b8850b0b121f5c3968191102611d413a80e7121d11d624085510ae216243ea87ab091e03d4435844102df194c61892ad08ea444406784d52316000c84c816e90d73eac581481d8be208cc2a8800516de2cf44ec8481077e2d6c2b98e7f10d61f5c3ed8ab90e5a20041cd881307b22c1c1a987e515062b9446c8fce8fcb0efc37dc2490e2517c61198551000a426c46d850b0b1217c43ea87d7142e1bec7d6872d103644ac52b80cf001e2c4a2f8d09b0fca17c44088a0c8be3154428585890fae1cb490c82ef12b2207475e835f0be238e40d447e5a136142c48a8a3109023eac3f249158aa2142c2c487db10021f5c39687d51f5a160c177881b019e2394240890f135e003c7d589a52546239a487c55104ca204c247800f1f562a62472c9dd10263eac58548dba13615445b78b3d13b228b43a287d50fae3eb4396904710262c8c7d58b0691a33f9c96588d10146057490544f587863ecc0e4853709e922e632e918c8e27039c623920a8cb31abc4ef44f589ba1c7c0ab85e50fea03ec01f81b0866f4b2c84e929a84670cdc2a880050e2631c495d85150b121f543eb87d90f821ee439284f52416051459e88b90d7608cc58944f58aa2001419b871318e24aec28a85890faa3eb40cc8b3d0c7a285c90c912b10360eb458980cf0ada0eac46d82c109c641c414e865909e9236e2a88589029a1f643928afb0692301245cc03125362ce408c927d1f861b1c0c34713866e15440028713257614542c487d90e4a22e459e92512536234408c8389162523467f3929b075606641e184dd0bca18a45fd48b98aa2001437d8713800a327c389484f807e0412389c551109e142c2df86bb0e2617c2459cddf10bb053c0a68a0c909f426c76187d51f5a28b482385bf16450cde19b884f18e2270a427c3370aa20014427819b078a039c42e92bb0a2a16243eb872d1026295c57d8249200e18e41d088e1097d217664f884f866e1544002909b18e2213a37dca17159e0bbc59e43378aa2001437d8337193e270a37dc551000a1bec64f92bb109f14542c487d70e5a18f452b46fb8aa2426c42785150b121f5c39685f10df60bbc31e8476909f426c2a885150b121f5c3968807109e217456782ef142d21762a8863d1d95213e31e8ab88e270bbc1198a0c8df72c8c8958a2c8d6315c4450433793b226bc4c682ef877248620cac3af1631057e1d98a1c800b0cdc0ca801905de057c00286fb069e213c28a92510d620e3c1c68a9b13e22a5489588d10a9e2a9a358c713079e21643c28fad143215d482386b0909f001417786fb0e2618f45558a1d071e15d44328b188e270ebc1d98a048df70bbc0af800524a21bec555838f143a2d4c5a483b311151bee0ca815f05de001450e85750766332c018d29b1fce028c01842ef86d60014597415f82be001448a800502be031417788b9106e248c95e855312be)) (q (ReplayFast.packedGroup 6 0x9b450e819b073e0eec5a7850b16a6160c2a991ff0fae1cb44098b0106a60b0443e82331206147c56a8a7105560d4478f426d873e2d3c13689c90ada0eb409a8c2f05e50eb65a7826d13922d4c4b88b01073e494439a42f3a1da0bbc3ec8ad50e4a421c8c6832d0a6109b62a991ff24321f5c1af872d17aa204c0d38b4d096a2c02119c6a50c4a0bcc1369014837b1a9463341b9806206f42588005169e142c2918521046606e4597859f1632053c35784df0f921e3c3bd83ac8b3f00c40de84b1185e08cc0dc8b2f000a2d3c3e983791602167c3c687b718424922119c031037a12c46178005169e142c2918583143a05342d182331631168e1db86af09d508ce5a78135160222a41198b2e896300140188b4f037a43b43ea87e11f5a1dd43c784b1165e424450e83ad163209044b8459f8ee232940ca826512e112c60028031169e142c2c186eb096206f412fc6eb15a5090692888d083731bac0dc41bd806206f401889c9000a00c42cf8391106e2d3c87687d70fc21cb43ab878f1f4a204c5c08119143a2c046a68b19074a18f435282c110fa2aac17c824103be097c1578a708b3f00c40de80310b3e168c59780050b06142c2f8465f849e009232cc121069232722f8c6eb0961168e87687d70e5a27244098b008b3f00140188b4e8b0b0f0c593452f8682483225dc12119390de626e871f01be167c552813306f202bc2f2815d24c1120619182c702cd11de4fe82b313d90eb61d78a0917010d861d88770831b063459b4135858204d442f8892867f053c0a6891e84ff160c5da418d8d322e320b7c24f0139056e6128770806305bc0ad8551000a00c40c6833f04fe15c428585890faa1f643f08fad0e4a1e3c8488361075a11dc4a4896d12c511de1e2850b01ce07247d981450a6e21bc08c834f030d0eb64fa896d14190d862b8850b0b121f843c790c9075a0cd41b043ad953e21dc56343618ae2142c2c487d90e4a0bfc1c78a9f029e301213fc97b16462ae419a838f075a228413f433f8aa233c41b0833f12f6258c2b8850b10b50cfe19f836119e215441d685710a160bfc2c48d770fb21c94905814518090eb65c28b23079e1e143c68fad0f6e197c51691d316b615bc73f433f86c233c42a890c9067e15c428582fe86c30e3c1c68a98867f43245918ab9160e2b9415e838f04fe22ec121852e831b15440c6925112f6258c2b8850b066a162417f87d506c21dd4419418d875a0ebc8648d770df6258a018c16f02b61544002818d00620cfc23b85710a1616243ea87e11f5a1e3c8488481129224fc1a585a2890312044fa834f07a60abc4f5447792f62ae445084770903039c8e984dd241614dc2a081570fda170a23bc38f0aa21ea41f5433f831a154419f85710a1616243ea87e11f5a1e3c84884770902252443b89568903137423dc56d07db3f9c05185c2867f154455c88df1142326a018c00502b605bc0c6855107da15c428585890faa1f5c3f08fad0eda1e9c3c790910062256c4a4833f127d00c623d826508f627d450083410ee20f4c1b482b314621e040188a2888f711ec2a886a115b511ee1d888770ee22a6223bc9f510ee27fa1f6c18d12f62ae4450827f07da1ea41fac0e724161c7c0ab8cb287db22841c78db684ff0e3c2a888df07d506360c685510ae2142c2c487e10f1e494431e8981096624fa0c6c97b016a22841f6827f160e224c5b1889d0fc21e3c541883509662b940c68b6e87db237c3d480e7117d09fe3b8878d0f6e39fc5ad416f82b61544002816f07da09fc4ec89b7134a15c42858335075e21b213fc39104fe47fc3eb87e10e5a1e3c5c0871a84ff2e14591827f15710fb6002815b02de15441f685710a1616243f0878f07ea269427d82af13390fd60ad800502de0fb42a885710a1616243ea8fad21221f5c396847707920e447608a4f100e3e940d482c11292046404b83a50d4a0be443e87610c4a3f0400580ff01ce094a1f6c9d915722284403872d0fae3b0a0b7c55107da05bc1fa85710a1616243ea87e11f5a1dd43c7909108f6120448c898d135e26dc12483c501ce0cd41d7814f0532324c0fb875e890316243eb872d07420e440d480970ece0eb41d790c91aee258c12480e7033623848e5447b8ae2142c2c487d50eea0ec423d8361072220cc4db447b87620faa1fac55102de27645c28b2307220cd464988f70f0e1e345b1872d0f4e1edc7d281190c7a2dbc24087450b1a140c25d416f99e205bc2b8850b0b121f5c39683f5075e2bcc4db43f58b121f843c7877105fe0e444d9416f970a05ba1f6c55107ea0b0423d85710a1616243ea87d71f5a1cb4848858507da263445389ae87db0b041e4858307222f542f888a707da2b822f8c8b713fd16162c487e10f1e0ec441a8767133911ee16089d9106e28b423d88a715c911ee2c2847b16b516161d8888e87eb15442c283f50ae2142c2c487d50fae3eb439690910be2196433880e7001d19c64c68813140119664ad849d123117c655f849d135d0fd62a88b0713b2204c39687d707ea2d6a2c2c551076205bc2b8850b0b121f843c787710ece26ca0b7cb07195a27620adc15b02de25a2298c1190d2912c682584b085b7343c09f4261839a0f0c4ae416f82b605ba115c14d031505be0b7896f000a08ac4bd85710a16154416d416f8a620014115855102de) (ReplayFast.packedGroup 6 0xaf409c8b6c801f2c24025830524a206fc1de8249001e03940008cb105760ea4247832504e6077c4ed8b510692156464541bf837e09f631e804a837f2c241a6819706e6012c182925107522ba44ed8b51164a2fcc2ac8dd3057a276c1ca8a2f1026052c3958fad037e09f21b9c34d0096494407a86bb16e2276c5928b6d05ae0484639814f1ba2388447590b0869b012c18283bb067a1bac653433d81ea2dc45748b51150e2d7416b82ab08fa3cfa12fc25f145d04e6409872f0ede04841ca804b0752322c64282d903be2d9c34882730aca02c409c8c16860b012c31e82d18de2209a12fcae916e22d742958b5084b312cc1a683f4848341141568ab282874944025c1430c76012a084d1750049012e55d804b0482050c37587032242327c8fc8a2f16ce2c9408489da84832d0412f8241069e0962120c04b0286090427882d084b30964396878707a60abc543425f9682097c1c7865884bf097c715834f0609097e12f804b067a1d3c351869d17ba050c0258e2b071e28bc5748a8709c612fc157829d07964b340678aae867b097c1c78143009638ac5178ae9069e138c1e787851f5a4b340e080cf0cf20a72197c3a516f1097e13a838f145e0d3c28241a381c24b12025cabb065e050c0d1863b073e1bac025825f067a159437386911612276c12c8fed0f050cf664f833c82130e5c084433d96120cc41fc432f80962c920d1c1a3157508ce0a782328347068c5844257875e2ab20d1cb4104ae0dcc025835706822c9419e80e713b6068c0908191078a0ebc1c9838917fa051419783ce87130af435d8c7316da32241c484af0e450cf61a089db067a068a257c3930eda4a34379425786e6012c5618357137e012c1b98ac306ae30640a18e4f04ae18ec4a88989072612bc15e877d0e5609664ed880716a1095e12c82571a8a0e1c71444af936a1bfc58b437386e62aea0e5c58103950dce584804b06e60e4c32c8b4087f32d9c5178b25024e144c0a585330e4e061a1b9c56d1fce4b2c16885810e95012e0a185bf00950cf615782a51489012e025835d17ba2aec5438b090a4e276a025c04b06ba2f745438abb1fba2c22182c9db15761bfc5a842d58786137416a81c88287050c5b842f389ce245a15fd0b3233a03ea0e8ce6f21c61b720ddc3530582175430e92170bfe21ca0cbc331057d050e55d819702860efc0dd82d10032074407a82d71852392216bcba715d10b560ab85e10201096e32982a71cb508ce090850d07121abc2bb82f304661c820a1cabb028628ba0fdc2b116ed050e0cb825b028606ec592814b067a07ec3b589db072e22bc5b386a51896230a0fdcb5103f636d454391b90562185449a8e58828706ec0cb825b164a2c240a1876b13b604849669047098e454439b86c50a5d050e0008b5116120e4c592814b1972321c5b6814313b6201c2ac82d482872d445848b25057a0cc41de839f25364b2c42a8119183a42745b3838b17f2144c2aa869902850b56397882d05e61dbc3628782857f0d2457841bb832e06ec1a982c1057e06f45b342bf87760d4c3aa89db058220a4289872f0e022a1c63383510dad07ee0fd89da837706ec4ed8b0903f62d443208a8703de188a0fdc52116b906ee0cb839f16120dcc543419785ae2d02084c14b067a22ba06ac50d17e10346289855502960edc606818703f614a439087230d561ab47d681970f7206ec25780d101aa04241fc41fb8a2615540a583b7181a061c29487210e461ca47d68775032e1ee440781bb060a0b54257869301a2035415f81fb07f114be3b68782865f1e143c387890eea1db4392832e83470ebc1c783cb03461e1a16bc2d716e10cbe3c1832f0d8a14ba16bc2d71575068e0c881a28ce31a94625425184a23f920d1c121057a068a293c12103c21a5c6d342d785660f245bd42d18d7622f4592425b8ce22ba20d1c76d0e5a069c0d182d705b2149c12d82d08d2f48947144675869e233a338c73d16b9196634b8a2f164a4b34432459f871e167a328d1130655012e2ef804a8c9f156465645058c9e2d720e1c5050df2070a327cfaf0cb11936109832a86770dfc162c385058a49da0aac6af06760554282877913bd14b61ca8ca2825333d4399812888874ae481841938ca219340c941bf8a5a06fa123c2b5055a29120cbc4430c9e091c0cb465991220f3c1d889fa8c4b157c37685988be3022c07b45a38afe42ba2cfd28510461f0a2adc55b098914c61bd824f127514862ac809b100e48c48fd44df8dda492a25dc0031f9a3a843648ea8896b19b475344b186ba02741ad448f84920f0462743f58c2a47d21d6d31508790bfe5cd8fa685e70cc4136c4bb1025098e32c88128467148c38341b98b46148c8954195871e2ac20afd07318c2059a09ac515069e40fa018c031000a06e45a785710a1608cc5978135163206540a7833512e22d2c4e483ab0ada494455581b3071e098c08c8a4c826b00c40dc8005169e08cc5a98b2f05e627240af8135185e09b4876415f80620bcc4e48005169e08cc597815f0a1615c4580838d068225c41bc83f5185e329417f42f3806206e40028b4f04662d4c597826d23fd057e50e815f115220dc90c8b01139204d4617426d8fc21e3c2598a70846700140188233163220445a74233800a00c40dc826d143a08cc4e4848f12e108ce01880050372))) (q (q (ReplayFast.packedGroup 6 0x1e1443b864713450cbe0848515055a08041dc8575037e2742194c1b7021203140e48329138214542a983b925f2035c5994329821206dc12fc515041b2cd40e0d04508fe4ac20dbc12d021203140e481b7130e28ac508825f144106de0968109018a07240028647000a070410684fb0f1a1edc33885150b1a0ca40db8a26865311fc4c1892f143d083650a89ef0a2a0e2450741c9842a00c20e0c1c1055a0a944f941c1942a0a9c4f741b9985a249a062c97b018a251c2c18b7a836f24bc4c54109957e04b4084895713fe00c432385750a2a1dac0dc86a5036e479408c89af0aa616243eb872d21122a4a0dbc515135e154c0db41b98aea14544d785530b121f5c3968a9310522b820dbd12b158d05860a68515037105665c392f8821304b44ab80310c7600c4323858303be05642c185690c5e0e9437886e70652077c0db82ed159e30944ff8575025602f405b8109113a0d32084c5750faa1f847d6878f0b1e424477181c1028a058406781090d6a2b92084d1c5064e0e04106810882b30564197851503920d342ba8f8d0fc21e3c41b8378865f27dc564832f0aea2bb20acc5150b1a1f543eb87e11f5a1cb43c7832f02b2163c2728379933e499c4d6432f951a2b2441489a6839327f423f89f882c32b149338a8a82b311dc22c40f381e62e1c6b2413585820d4c197412d825a058409a8abf00623eac13483bf02b105860968956826b04b409a8ace825b04b407a816116062c2c23f8a1a825b327c1cf40fd86f2221409681c9174203f21cfc161026a2bea1c9c21b233a29021c4c47f0ca60a9c88743718a8a158c20084c88577140c62442878d5e258a0b0c13502c20aec1c48371006227444ce851506a218ec4ee865308fe18547e787fb0ffe1d6c38086470db62694348828709ea26da1c4c37106e71dac0184371806208544e142bb82c204d44b48919006218ec2c187d311ba145428f85b112f603d415d86bb12ee258c4c086530d5e3e7a1b5c653166907e60fc836a85770efc1a98941256907e62b5918d11ae06d20b0c13502c200c42b985530b0607e40ef85150b121f5c3968b391052191c55141f98062191c1df8c9f006215a42b9855303f211fc5448abd0a2a0d441cb858905761f5c5b4872d0d4a100486281a7012e04648b841f9993e15cc2a9858b0fae1f6c396880106e20e5c41481a7023207e45b491c314fd07e664f80f50d4a47944208e950ca62a2459382a303f238f21b8c371157905662c091dd039a2ee406f815904fb1784025810482c3058409a8b3500620efc28a8a7906a209f45ab82bb0c8e2ad215dc397105245a439681450fae07342b7889c84fb29e41a88c9f16be18540cd86a50c8e2ad41cb827d16b6160415d91dd026e04bc405427d8aa647fc3eb87d90e5a1c040d38ed102321abc8f28b1c82c325dc01885530c762604329847f07aa1f6c400863b13023f3c49f4135826a058455f413582c204d413e8031253a26ca13ec3910aa60ec459481611605097e2b983910aa6097a0b0c13504fa058401842698d76000c56386af15c9058610a89af02c20f242c18ae503be09a21a6cadf15ae2a44125c2b30495058632383c90b0618ec37883a5209618bc570850f069a22640b0434d869a43241c887e10f1e0f3c19a8ac6869b154c2c4857315b509f613e8134867b274c23f89ca857715a415d43058166041213ec031048e191c13e42d78a9e0faa15ec57313a10aee352849306123fea13ec27d253a26944ee82a510ee27443c5847f0ca63f5a13ec3910aa60ec41e4858304fa0a945f383910aa60f44560878d02461edc5b483d516ad09f67558ab504be2af2134c5090c5a1f5c39683f71f4904d609a895a84bf11fc1f44135826a191c01841358792091c4a38134849711fc22c41358792160c37881352096153c4bc42478c7600c2119c38f1349077e63f904a826b25dc2b981348183046406041bf8aa61a3a0cbc8850acd050e1e187bc827301b4815808681ab01d40b340d18016225a025c08301020092007c00f0c8e012a00fc1050202020407b400f80960ea400780d103360354124801f01ce0f1447082990c122e4a06ac0d101aa327c19e40d5809618f4007819720962f7402580d124a2050c06a835b027206fc1198f050b023ffc94b820f115601cc28080091a5a41bc60940d5801e065c825804b01a249440ef92bd17ba276c28f80d516ce3dac09182ed1b9d077e06881970096003c32182c103360ea41e18a3710fa092c0a18bdd0dce09a429c85371e4e0be454381df062e0c6441c90831bfe3d5479c85011ea60b5c26d8b6a83bf0f0c61d8bd7222e00fc0ef42338d7631cc28f80d51ed106fe5ee81bf027207e44cc8a67125e29ea0efc15d1a4906fe56689ab15ba244447b4139962224440df40d1801e012c1d481df01a2092462d83bd1135034609c8247001e04e4119804b2096494431e80d0846708cc0ef424786a2296a119c6eb04bd03465928a2f13b62dc4574890116a22d9c09180d083bf04e4561819702722dfa0dfc9b511ee2c7a09cc00f009622dc7d58138828706fc1238ae705522a1209cc04b0c7a065c0a1800f20962f744ed8e61037e38ac47b8138837f2b3459f82ab14cd065e13e86f08273091c5b2400f9612003c025925113b6065c18281bf077a012c124925116a22c945ae82330ab2) (ReplayFast.packedGroup 6 0x448c518800108fe0e2c14583ee83bf082c0818bd3051644141c541d183a206e485f8a7f1f1a1f547d690d113d5074614a828d172e040a0dcd057243616da09bd06718ad02f60b4882e804702f401186710a1625ea011c0bd0652160c00281df1f561aec4bd81691166100431783990c821a7c18390012136000416780c5077a0f6425081d103ca04dc16f82e9049e009410590570862008c6ea814d0371079600282cf018a160c05e81df1f560ca484d81d10d7605a4200869f0732190435283bd0fa607943b08bc124ee428c8b941e58d4a001416780c51aba0b1414783ae83a307442c687d51f5a0792194c671017909fe78d8d15047e3cd205ec58304fe3eac05e897b000a05a428a85830a3e0cfc6ef41e59262411c48d40bd87960ca416780c5033202f4002906703ca0ef41cc83531282197c04e41e5859e03141de800503ca40cc14a8c631fe107960029067017a2ffc0cc82cf018a0ef462d8ff125361cc423283db05be02440f28dd520ba0dc4492814b12c10dc623f8e5f124d07960e88e4319d238bc74a8e771caa228c0f2874c86530f2c0028fab06e201bc28a82431aba419c2c68bff027605943eb872d075e0ca21b8c005079614541218d5d06e22ffc6f243cb859e03141de839907960f7a1cfcc3b073e4a2a1e5c569059e03141de83990dc219041628c0300020d4c1c5824f079602f42e18ff103e2119422f83d1053a485c03b820b172a10da1e8c00120be0a3482b85151ae613a4270933b03a23a140018ddd0f9e390a1e5c515000a43d44aa43718b1a1eb41b843af869a23b21cfc8fb18750e2664887d686f3402489a4371925624e4414890c860308e411e8e6a85df3e847c484db1c3d08de11b8e81178d08de7a882371a3d0a3e0208a0285032f0c7468cc31ea107ee14e82990bfa0bea0ecc5d514dd0746831893c838f2d5409189ce837f36e40be8cf2826b001c22d4005800a00c2075ce1709b63e02074ce5504623a4a002c63b0009030e16782e709620bac1458e3b1c9a08640ec4005818606fc00240c381860b3c1bc80c4818700c42c186f1059e03140cd80c301d212641e280eb0ac640042d281370816073429f828081d7001426685150b06147c16780c501d203ac06186bb1bbe218c00184db1d0e450c76692a51a66391474f8e9d0602121a074d18b01870b3c06280c301ce03a2061c399000a133416780c5078a07ec10a80c31f5623ac09a81c70d4a1d8432e82f8838f0b3c06283c5000a13347d5813511d61c4c62d81d105de160c28f851510c603347438e9d1ada071c5e2828d0b523a7c0f884730cd638c41188a76838f0e6436e85ab03e21b8417c40e9859e03140fd80eb0b62071c00284cd078a3eac8148d3b02d603a42b186a506e23f22074c005099a3eac47582cf018a03ac0748399078a066c2c1851f0a2a218c6758943118a0a3c14590a31d3e39149a18d4885773df426d8e0e83f70e640028571099a0b3c06283c507121f4c0fd832d06a62fd48c5853f0d76051447586a50c8e19043b08a8f057649dc1c290f505f2162408c8c0b0fb10e2600284cd0b06147c28a82431d2107ee16780c5073231d209ac38507cd001616780c5026a0e6492181350dd60012011cde51cee07647174005826a0b3c062800518b600649058fab03a21f945b78ab903f62a0a002c023000a25ea011c97b026a0b3c062802306f30e641e283de804714541218e91059e03142c083c5039a04d41cc81f9059e03148ee85030ce2090c0748451094613b42778027080a000c01184311cf2163473b8ce91d0a1f5c02c85f70e5a1054194879f1fee0ff43fc85c50b9a38bc90b8e9705d6089a011c24300463a4a194d01f065226721a6c98105622522194c329024629fa194c99d034e0e5c51d4135806218ec09a42ef81ce0f148a186dd05323f6c2d5860705f5030e07383c5033609241d080c30172238438841c984920e8498e413583920b3c0628019026907264bd81c90b0609fe3788e9b0487260423f8976838716e40d7416181ae070a0accda119b503160628243021204b4285839904fe0bbc0b083bb06a6056493886a50a9e154c2a6918d13a9058613f83290fa60bbc2a98161136d0ca6177854f02c22c8213fc0310c763eac51884cd02d200c43238a0d13ea0a9c0a78dd68487091c06281bf899a04d62c186f10269056608c83b90ae21334177814d0a463034275832d0d524714813902c818b091c084812d018a28b45b7851503822d6a09ad04b04fd031606281bf000a056431d8109000a1dac09a8647000904d628a832901ae04d42a989d0826b0d34825912b0aea16243eb875716be274455a8b1d04860e5c1538134869b15d46d18589065f1f5c3968b5713a220a455a4329800a14541dc92f90ce2368a0acc109025a072400286710aea0564292854f16d22d5c329847f21a9056628a83b902b10a0e5128653146106fe0628109025a06fc0e4c63b000906fe4948a31000a17ac3b58515131a154c2c48a250fb6194c23f88011f9e27aa062c0310c7603120dbc5530a9e2612062c32916de042406281c9036e0ca428a8283055a08041dc8575037e2732141cb3b137a154c1418b30865306dc08480c503920ca4197834d000a143c3388b68869b0de44e7834d01ae271c2a88ee486f3154c77280d716bd0d364e790451f5a)) (q (ReplayFast.packedGroup 6 0x14e0a380310c8e056c31d89dd00a627644d2899d251214640f040538292051c018863b13ba191c4d284cd01a62634029828881a703140a3858301ce0afc31188e680a71f6438087250fb620043ea8fad028e0d24018863b13ba191c4d2884d10361a541158053024a04744e8847f01a61bf437b81930ca9056e0a380310c8e26944ea81970c76277434c8705133905260a4884b048e090a0a4c919028f0e640a3800512b5051e018863b028e0f24002858305a1051e12381470732090a0a3c031253a051c4b48963066205244bd81f90e2a24a20a4c0310ad6142c0a7858d0fb21c9426a41478732051c4c08e79129244b43eb87570eda052449f4147818a056c0a3837304ca285a0a3c031018a25a44948147075a25e20adc03102b60dcc05b888d02320d9c1a28a6a82b726040188fa9129220c4285858d0faa3eb440d814d0fb21c0439287db10020d240c3822b12ee049408e805301a61bf40c9893e828f0e7439f412d84920f040a340c58382056c062812d135e23bc56d41c18062056c94e8956832f049c09089d482b703140ad83bf032e154c062812d0692145437a826d0ade2e2a0cbc1c102b603140cb803103360af44e88247051a27744ec847f0b0247748968c3f019e1f5421f87ab0eb107060ad80c5193e056c0628197025a0b3c09e81c1024208046d180f51b6623641f38515028a098a0e0c197018a04b4167813d13aa2744123812713ba03d40e04201818a04b4167813d11c6091c1db89d513a203d409381c18ca636ca0cbc15b00621dac7d4894912ee091c4c080f504b5056e01880c5025a056c0cb838d06c21e1c396849d13a2070431d89dc83830ec44454197818a04b44e184670de9056e0ad8031018a070407ec19701f9070601880c5025a25a41d8838d10b218ec121415b818a04b40ad81c1093a1cb43c387d706c22ce4233889c8383368c062812d13aa270c1d882bd0419056e018929d018a04b46a0896912f20ec416b41099512194c53c40c5821206940628a0102b61bd44c6415b821228941fa80c5140200c41b9863b142e28c4612838d111504260e0810915b6056c4d78553093a1cb412387d707aa2baa0adc1c107ea04242ba803106e62b3c454815b15ca1e343db889d068e2b820e0c1c10aa60ee42ba80c510921bd458141c1840200c431d89dd0a2a07044e8420d871a30da100c0310c760fd41b980c5041a0fdc12f820107ea00c41dc8575071a0d047e580d716b60d1e05b834687ef0fd406283f704020ee42ba838d02b60d043c68fcb0f6e035c44e8b5687ef0dcc12f420d841a22a4100cb0b04022c0a106c3731686142c10643f5806218ec1fa42d7871a0b5a1fac92912ae26041fa8e7912921cf44bb43f58a1607044bb43678a162f3434a4347a092112c62a851908020d9c0258c2b0265064e15883470c2a064c339422b8a1608aa1f5cd8f1b1a133c6c343e980ce059a1f3c3bf24110f661e5881887a71abc58943d18b5244d21e5c121024e26ea146c031076e11fc09688e3018a191c9448e2f051a26921dbc247025a238c4ee43af81ea3e6207ec3fb06ee47b405b80fc875b15c444e854f0d32452c5c64399a53a00c212fcacf04be2d0a1c4c66f1d590dc6286862686c70f0495041bb873206ea0fcc39d03f1072605881c886a7067424740c5859e031219ec19d18f107860f082b11d910cbe1d6861d08790a0e14189fe865338941118e2685e7040c3678104858b15d41c48588851b26cc0f0899c85131634127c47f13a1082e305913483cb38647c884d11f05074604a81d083c7152460041df8ada18a443841b980da31420dbc6cb1ccd06962ba85ea82df067c0b741a39b8e3cf411c8d3481870acc1588932800b00c432380050061008e1e082071a49001631d80310a2a068c7308e9b08a23a940028431084e10b47568e8f1d0619bc2f692871f8238ea002c2cf018a008c08180cf020a068c6798ea5012a074447c8e611d3630e410a80050b0606dc0d2851f0942158c2008497025e3a0c6dc84c9018605f473941a5812e3a940f18119034a3ab44a784251cde38ec7478eb3045e0a220d2c23d0cde42fc0d2899a836f0d6c4f08e73047206e477281b725f106962a992b3034906de1db8a548347160c0db81a28373154c1b189908347068c16780c50046025400281b902d240040e84095849e038422580a7012907460258103020a03942f041b98ce2068e28a8583034606de7d586f08347068c00281690b06147c459886315062ae41588b6e8347160c37886410ad2008c16780c51f56085400281a31cde445c90b861d053a105c06781b7037210c421780f9222a11a20dcc105012e253c0dc85530a9e265c19e905c837315d42c492f90fae0d7c1db872d035226da0dbc5eb036e1624518832f08fe3a445f189ea8347008c16780c518b60cb43208fab077a0e6400281d1034606e41c282c3108e4904025841701ca2f4c5ba41b9859e031400280230c8207442b4821503ca077c4d4820b051606e452f8a3b14fe210c4ce420b82062e5414e41df83a207942ba841703be020c04091050716082c1458101012e0a342a9854f067a0fbc4e5428d8b121f5c197872d07de11fc55e90c513b9082e0dc8a7f0a9e115a0efc4170206041421d843703be03942f0845d05e618420f2c5eb14523e3419789eb0372) (q (ReplayFast.packedGroup 6 0xfd41b588d907ee0a0a25bc2b9075200043738647000a164408280a511aa12dc37145098a1212e625c850b91aa0412284c10511aa1a941ae850592fa001227dcdcd1b3e05e466744f5868e0f2c15a879a89e7309447b44e389e6138c78e44f38cde19ac7b044cd899a3712277c61506a23dba110c221054113b668d821d1de90886483822089d728540a68b3a86df0dbc16844b586a212d20b9c17302f605dc668437186e22cda273ca81034229a2272c66f17110d7e5a982bd0ab221840d38303942a2cec1af8302896b0d3c534412196160d1c09090bb057906360c68b528357396425a8e92831b2c2c1a382bd0ab20e540d5872f0ede1eec0c687f306820da42968b68831b063459d44e38cd23c8a270c2b90abe00c226ac12102462a5a266cdc31aaa09b46e444c9850e25ea170c35105c1131e72a86691cb513162368e8a88af359422b8dd6895f20f41aa8ce2835306a44994165829a052c52c411b862e01cc87b811b095e438c62c411b895e0c5c0b2811b0afa160400288c882cb0c5c039811302ca12bc249903b0b5222b47fa90e304f646ac2518e4b012a10320e1c01b074616c483981c2895f450c871843b062e2e8445681691906127691b8004893302140358432892f0014018448f870a3132246c3c310fa07340ab8c348917146c0b4448996322c9c23e8b1c84cb09945b744879bb605c46d54485829a053c50344838b5a460a128c29904a20a7211ac2351c5111fe26f800487133a6c1c48e6088ef14742cd42b98abe0012150c2b917ae08641504475846a0372233c2351c664624714445987821942229c453211a0f668bd824e87970f641e589b0868f2c2c090834688af1584528893a88ab06047324441888211546f5817919f111560bd818319a911066f78ed702ee33ea010c6e70042314a166c51711120b3492942b985723bea21fc6410fe1102e09e835d1b910ff61418a7901ae291a121c99514c6279c539824314e90a3623690cb05190fe67178d391982341a07dcb53132629b45308a3f01f627921fbcda922c10dae1b58b4287eb3a7c67781791bc50fce6f18e9f02f639b21f3c4c51dc10f5629c91ae879b0d441a78a6a85c30d3c17043b79a4a11521d8c2f905820d6a1d6c7471eb50e6e26784d11c390e666f181711b6501368f5804d05f10e5e35d8003071b144454142f186b60bc21c5c1831bbd0dce41c90df08750dc60d08b6086df06845b7436b86d62b3a1b3c80b22f10d9629d918e86c314ec8be43498aba31f493a42bd93820d244eb41a1834227745b480c50487048c33a40c5848628c45b480c5057a05140a7858525a906860d08349818a277494d81190cea28c21a3cb0b024e274a062c981000a0d1c4c080c5164e27740a783350a1a2da435783ab13024b2c26686bb07921f4c84b8b0b06ae202c9378e071b061dd460488091ec63d6c13686d8818b090c0628347878621fc4ee40c5a46e1234593858713ba2bac92d8abd071e0a9419a8b5f0aee03141b843398926126c09f43318abe449216bc65316390b461e98b3c83b746ec0ed42c589e61ae42a540498092041215fc39122d10af61c891c882fb2114669817d1b35056615e81590306060466442bd99ae380c0bf8d9c84cb05340a78a0a82bb2f845c1817117ed039e1998e4a802f17e40188eb50bf200c40ae80e7002e462a073c01717ea14dc45c401781ce038c00b415d877e0e740ae81af036a14dc5fa81cd109e0c7a0aec4dd04ca0efc05785e5016a028c0ae82bd058e094c2dd85b30d6e193200bc3bf073a005c2f2808d0579097e235825e802f06bc0da9029002d0af61df839d03320af40e6811107150af61df839d0a6e343c8c6428d88da096a144cebf044633f20e0c0030d8a3aba0c8ce9d09a23a220b0c3a50dce1a4428d8b4316d22d7c93181610322155c0918a310af62d4c5b7844103820dbc29a4161a4c628c44ee8b6f06ca0ef41dd8aeb02c22c9a007c1a119550016002800e84db00144854263800a430a12fc00522d5096e0028484849f0014245424b800a1222123c0050905090e0028b70848301d40338436845710ec1158436837f06fc739422b8a3a47aa106ccf302e236e2100c00b0012072407b41f98a3615f493a41e185f60a7a0e0c579029a141c5e490a10d8e30320d4cecf067225720d2c2ab0552259a0cbc5d90c39064e7348ce302f237620c3c56110dd056e15a8e4e8293157484a414780e23b32092cda907e6000a08ec55d1e3103ee1d983910481034e20086e1098103163e383cc80af45e40e68377126d015602b849e806300144bf401984920e84453805504e5001600280310c76034c062812501ce0f1408e855300620064585864715322c0c1cb83d50fae1f6439687250352025c28a814715f6482c8d480fb028a0e6a0a3c0191616092c58141258032280428a8125023a0064018864715320e5c2a982c50232048c62a8b04824b047400c80310c8e2a645858b0723fe1f6c4008b0308fe4a8c529411d828e00644d940d38032256a029cecd0865006628a80d300a6052406280190aa6127439687d70b1215bc8e981a48033051c062898d003211d44ec40d380a6034c2a9839502420b12069c031028e26dc7718fad0faa163431d824f13b9014e02983950aa60524062849d02421cb416287d70b1215cc35892c31449) (ReplayFast.packedGroup 6 0x1215cc341066a2922155c561102a00fc3fa40d181a2093409d426f856a0acc1568a3284d737ec26884cf1bf9090e1cd8e1b09b63e72092c12523c108066fb8dfb09a63cda0dbce151f0a134c7c3416d82da26020d5c2c90d661a14957844b06d905fe7028f6702f2349a0bec59d00b505d630780770afa10720b9ce2f1a4608bc78e416d92ee194c4ab415b85520ad456f415980ce2e847dc8166824300d414e40fb82b205cc0be40ed80da263a029c39919dd008600280210752014c076812104920004258815b0dc203ec854842f0fbd03ee07d805282b708040294121800a014c28e80050c7a03d407680532176048401082b9212a0f540b0842f0c86187490b85ff098642a476f82e523de1a94193816325820e5a076c00500a61bb423b405380420ae400283a900a6498c37691290c4a0c7c88f927b07c614fc1bf8381077609cc0b48081064a03b408b4053800a0ae41d4817f0b2e150c2be805302da092425881210c7a0584321861d242e17fc1b1800305c20e5c0ad82d082db014c002817f0572165c2be90950242008403d863d02c2190c214861d0bfe000c0b68e5b0dbe2a0c15582b5159505b6058816c80a7001431e80210c8e16ac330817f0572165c2be925b1cde05d4634805282eb001415c85970afa05d20bfc121000a008431e83a90a3610c4000817e83173db47af866d1e4105fe0b08fd301ea000c12484b102fe062c735818d97320b820c5c66f036d05fe72c86cb1c9d05860d584e5098d048600282b902fe04842bf86e10b310486002863d0042191c090818d02c2496c03d818a82c30ae400283c90dda0c7c88f816104430eec1ac418d80420484002807b24b618f415c90950b2e166c2be86ed031a496c5b482430a2636ba0bfc1210c8e0014010925b0c7a0ae489486430cc205fc2cb857d04422da412184a88443001415c817f0b2e15f484a8121004244a403d925b0c7a063676f82bd16d2144c6ef8bdb09d505fe15c83a900021b9c09086470042001492d859102fe00fc09d906f0a1105fe00283a905721b9c2c881210042191c3218661000244a492d863d0442020c213851b057a090c5b484b5031a09ac1ad848d052605fa135c4cd1b9237146e080f908a634fa0c6c4b5048606341ae840b1b8a114c6e0422188620082090c64700420014090842f044214748544221800a147400286e10b350486002851d024104be049810082430ae41d480050c7a496c0108b5304021bb4090800121760f548548dbf07ce020425d87df0d760c3c1ae812f131d048600290bb057a156403d82b90d221a945858121245e0e5428e909521ce1cbc392876f030a0b6427583690c9d080623b80048317146c25a8b6904860d7c397872517d505fe31e84f3168505d6002925b0c7a0ae42cd83d50dda130c0ba818b0a2636bc121812302fe26720c5cb6914fe05fe30a82b51cb105d659c85131b5e048c4e1416d86d6236414190910e721c94286834f031505660ac84bd02ea05e466641418d361252070cc1109f605d40bf8cd8804300840b6843d0c8618f407086010c3903860b684350043008408140a58c1e3822010c8950282029407280e1000a11fc24e802506a600841ab848b07ed008605280e501c200941a9814100420ea423f849d0c8e0ae45ba8631067a05a41ad82f105d60bd20a0c02101f6029400080e1093a191c002925b057204f4100906f2552152a010c0fb014a03940008005075211fc124849d057214fc2be85910dce0414192826f06a60084658829102d2045c96c8bab072d00861d4837f0586008207dc51d00090296002851d014902c6141814d11b10296323800505720ea4058824d01f602940a086e70c621644000844f020a152c1358cb10d1a016c24f414182da02c407d80a501ee01c43218875010e001431e824d01a2496c88f822102821a9c3418687065612da110c43724b6146c09d8ec5000634941b782d104d20ab447640fb81f60296052810481f702c412680d102da191c002863d0572095404380f710ea014403883e101f60eec082826f0dda49ec11086bb000612e454186af091103ee1e383e102da10dc287869d000a18f415c8643070605b432382550c3a446428d85b3064e127c22789070a96164411080fb0971090e5b48123057903ee002925b0c7a090c07d847d1511143e0b684370c8618f495c861c897339dc67487431c5d0f8615c816d086e190c1c1837f0c8e001492d863d075244a43738591078e0414371826f07c241bc17c835c87c3445c193424d8036005407b40b18c8e001415c83a90336498c2bf80df01c604142cc832501621f1412683e106fe0714370826f0dc6043c17c84b786ae0fde340884485d70bac170884487c3066c0028cb102224b52126c381049a3f220b6c16d097212da0b6c3f7063e05b4081431f800a1bb41f0416d8a16001415c9095063e080418f83f70d4a0ea40828001014a0f6c135816d20fa1b3c4a1894105c2064a18fc00507ee0ae484a83a9191a143c85d816d02c60c7c0c9450f8162143a1fbc3f70209143e81080d08a13006c37143f78572142432388d5016212dc002912902060f541f383f7006a0d4c097835687ef040c28484b70c8e02c415c800507aa0f9c367805b04d6029484a8001225203dc03880050c7a03d408c832d24b61f2c65883c7062a))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4306860f0a0105060a0897a8533499424b428792b622a44b4422b80d63b32114c0eb0cde26020dac8ff092d03ee24b83a724c9004600881b501f5080e28d8496836b125c2d381b5092e0ccc92d8baf010a146c035871909f106d624b925b04ee0d5c34085a7036903ee24b925b002209dc1ab86810b4e03ec0dac97b032705a4099c6bb028103ee24b851b092e03ec92d801104ee0d5c34086470b4e04cc0bfc97b02d21aec1394133892e18f4099864317522e7c44483368267125c2be8561033210e4525888922720b14009901281f7125c92d801104ee0d5c32385a704aa15840998a4b0842107c2038c8d0452016c1ab868112f605a435d838d01f605fc2f78f028267125c92d83a70b4e158409986010c0e06d4637829c81f703ec52e817f0452110428885cb1c0e34ac781814f04050506143833f1c0d04ce24b822b002209dc1ab86810c8e169c2b081930afa10640998631067a32ca099c4970afa15840cc864309260504963854b060e1134099419382d2064a115c4970a3a146c20e8015196504ae11584968023125c1d38561002206ca05dc0f10255004624b801101763e9a13ecbcf092d004613b835d092e0e9c2b081b50152066412483c1205e0a6c14c8011064e0c8416382db0e8201c4166915684ef137c24b426ba28610da12dc6691ea5080610d8c971481076621e87650f7d070e14b8100836333fc10c8d0c83533bac10e8d128307041446a81828093010c02441838cfe199421b4177836206cc1d390b6829710f42e9832e8257334c964819281fb14344bd40f180f6064c0bb838a8187096c20940938126022c3b9401f816e209400f40b59292030c4c040af8dc20b22055c6690bd20e0a047c92b01362432018c3c309ba0b5496a80df02ae09f200bcb870741001600b80050061015e1358200806300c400bc057011e3ea42bf856b002e066417a83ab0f22487c41e81b3015618dc32b80af0b621f4c0e19095114a0d6c05a846308ba1d9428d849f0d0a41f205ac92106fe02d48bc8071086e1b840ec40b589460b8415140af80ae15ac84a83ab011e06cc3c8921f0156195c0579179073203c2057c51d2139023e05b83fb01fa47b40828377104a00fc31b4057892e02bc0c3812b0262015c278880b06ce05640814057815e061c09588e90746487c00b82f5016a015c2d38b9b0152023c8bc80cf2526052c7278ce102ee115a0a5c14b19c638fc111893e811f169c17a80170d9e01cc047814b1ace38fc13b892d0446338a0a5cecf0351023e00b82e11c9d015e05a82f5015e061c09888e90746487c2b0801703320c0402b80c710ae393c670808f030631da05ac0af11d2052a057c0af002e0d741cd8e4e815f3f9c00b82b9015e00c405a893325960c042d3892d055a18f44c0430192421afc91a40b5812e005c1178239016a02ec23740b5847208bc3bb835506021f4471440af857201ec7f38017016a127405790b3000a1ddc1aa833114d612747f380b504de0ae403d80af000a1ddc859801706aa0cc410b8a8885733f9c1ce8005016a42cc057849d002e15843bb83df06aa338c19882b906850e7600b803105ea0e741d38909095e3b3c1a1439d8062005c1ce43df9ce2073c8bc88f503650e765e589208737005c0b140578ac215fc02b42f585ea019c44f8bb310290bd62bf9179039a01941bb8bb685471aec2648f24844324744b441a5834a0ad44c0414b802e0d6a016c02d045e01fa051c0a30cce4a740a58561231a1f74894831f0bb619242dd91070a09052e59e929d169e028c2b087dd15722d6c159847d1ca9028e17a8b6f0ac21f74051814b0d762cf4377847f08c205a46ff8e2315722b94151838c8297088417a839a81471584110886f102e028c09583ed02620bd45b7814506ce052c1cdcfab1679052e0a58fbf0dde0ba4025810300de0a841cd414b9422052c587422185ea2dbc59e8fbf0dde0e7411083de85eb0bd45b743e58cfe051c21b42f585ea085c51642f585ea040c1f28b0701020fb21f2c3c9059e1ba441342f587ca2c1c46980cf0f0a3eb4441856f05e90f962b087dd15720fb40728ae507ca2d6a237c35d19791156237846b1ad10ec61d8835c87db15841f6444f9b561154743440f9c5e437401d8d2e872b0e545b74233872208ca205c4d513490fde225801e87cf04e408142db84920f0414982da87c30ddc88643c788d611b46c043ad9cae133c729424b8be611ac336824a87530f041248bde8733147460a41e587323632075c1e501d6134c2678e1287430e841d484d309b636221d4c40f1ab10e866c58d9309a2357a1cdc16513d10e666c384d11ab50e5e00192470d9a1b2c74e43958d5e2c9a1c1c6170fde1ed412743818116423c61980f086db11ac125c41304961e8212dd06b04b5092e3da824a86bf143472b43599cda33bc0bb8de284e71b541398f5709b63da2139c4d10759072616083a1000209240e483c105a609ca1a9c49908790d060b485c1213e491219ac76507b61dca164c2c9087d0cc65d5923321690c960db897a85770aec7b941a5926606944a5419183223782121cf071e56086476e41b7848606da0c5c4e30315070e00a81c2861f092429842cd8afa0b320a0c5650281065e301819685eb42ac00242f1a4ba0012175c7b3092d0b96931800485b30cc424b4217842e) (ReplayFast.packedGroup 6 0x2cc2118041187902ce0568041207a30f41f8842706c102b60208451060e02fc33380ad0846109c738846f03f203740ba861f013e090c10f82311dd502b605981fd060e02b402081eb0406450c3df8949055e25a20f5c30708ca10f2059c307016610f408bc4010a1502ce05f81fd060e010485a835b06ba0b041a1841f0406450c25580b3014e0b34081847700e244d410583e501ee2f441c1845f03d502fe1838041089202fc101844a817f01041838449059a10f403c845d017e029c08b844ba28616da05fc3070082112405f83f88893109c237817520ad07f60fe806b084e14145d941fd860e010420b83370406450c0fe4417860e0104237817518790c1e30085d302930c1c315861c817f05d423740ad815a180432240ad817202b40358bb2815b02b4020843d04060522056c4230082108416680bf015a117408b8149a28630f208bc38b08323aea020c0410a4e108c3b485b68083149c29284490b52105c20d919507b61d8c1f88545089614ac21e8041010a486c0258c9702920b0c08b8bbd062605a2295c60f084e16da205c31308160d6a224c4490bbe0c1a293c60108421764183844988920f6c1f845258a4e1494294c3610669149629386450c1e29041b085248a4f109c10191431481149619a806b0846047467b4523860e18cc0f843f993020a261fc87bf1a1619bc1444521840610ea256cdd702f2395a1d6c3ad0005096e7a2825b1ea10b5e2d68c5c83bb2364357839505ae2b1a0cac2930169055619f8195095a2d5c0ee8b0322422c742038b5b237623e41df8adb14f2055451244078406148a0eec2cf032a0cfc0ee8407032912b61a18522890b121458d41958c7625dc19f852109160b5492884ad166a289455a8195014514864e88b35069e2d2431e8ab50e2e1bfc56d8521093a25da291c33f066514861d98a248a3f17b411286170fd6198c3fb90e504ea0bf47ec438180ca0e0228ec7a911ed06be1a8838c818f401c14f92c506f6031c0d7451b886211ba28ccefd1e36088c690434b8042449a1a2c22d068a0d2c72b8af90a0e2bda28bc67b1cdd14561a188d48a23032c856902a88e711ac2398d7c8a1f35147358e6708a6398a284c203228514060ba841d00ea0caa16fc2df027913ae275800286431aec30286b70d160c8223ec97112ee11f44c044fba0da075a27cc805018e2232275c8871bad073619e927e8147028c4bd41578786055c0e6440b877e05a20aec34307060bd41018c6902ba2eb21e8c2c90c3907a63fc8fef03d104a60948b0a81df01bc07741f5854224fa0c4c33d0661049e3f186d0818b29940a689e2801f0d740b18371001e03142aa855716a64a7415e400f86e2001400782bc818b2c2c1b88127018a2cec2758189173a3252062cb0b024e03148b080a3001e275a062c0c5145504a64cd8a7d02522a02095c103020a04f492880b7253e07d41e8812a879711fc1f3434787960d1c159840a89ef19bc22944f380b2092a278cca906b513a61e0825087230e4443d44e595c62b2c15a8a42879f2a0459d8d1915c508ce6128233079d138e16690051b7e042c01244df824a236226ec2c9202113561a1833289a7152c274811302a7056440583e8807f3b7c0a9803f02af0f0c0ab88f2825f21a409792a8899b19a43378f2c88d33cac3368f7e85770aec23484cf09a23842234c8cb1c150bfe74e84cf1d11093e16684690cfa150417f409f849e45ec3fc405f80be027a24bc021074a178a153c26f146a0a9c51e40938126125a051c0a3092d00c60188496866b0cd424b44c789f2125a25ecde9092d12e6484849682eb05d424b41f983f2125a155c2ab092d05660ac8496896f156c24b44b5a4da125a257d263092d12b693d84968953230424b436786ce125a1a4c349092d05f60be8496894748ec24b436586ca125a1eac3d5092d0d861b084968937168c24b4187830e125a0a4c149092d047608e84968933189424b44958b4e125a249cbcb092d123625684968917229424b448995a2125a23bc7c5092d11be93a849680b7016c24b446390fe125a230ceff092d115e8d88496889b454c24b4441a252125a203d11f092d0fee3cc849687db487c24b43dfa2f2125a1d0d167092d0e7e2ce8496839f073c24b439da12a125a1cdd0ab092d0e668578496871715f424b43838b22125a1a1c51d092d0cfe3748496867b15fc24b43398dde125a19bc6ed092d0cce2cd84968663166424b43018b2e125a17fc595092d0bd62c9849685ab158424b42cd8aba125a164c02123710a06000839f0502010492b82c105a50b162138147828e040a15ccddd1bc219bc6eb42a382c60d740c54249a26a450c14e402d8ff21e5401641b39c4e394467088811c79030e23585f30185043603185fb040903ee06c829c8177125c0828431085e0d2204dc4f7092d023e4b88949011e0abc04d891280e7125c02286cf0216056485d805b0ac20332008c4970ac20e9c0d9849701760e9c12480110782343c17f4011892e09dc1ae85a700e602ec84f801121ee1a0424b860d24b6050205dc49724b603ec60a82770022081c340835500ee01cc2d3851d02fd01ce24b83a70ac206cc24b80110176002403b8073182a0ce428b84f88177125c17f8497002209dc92d80151906126c086810b054643dc1e092a70632146c05d42a3892e)) (q (ReplayFast.packedGroup 6 0x69413f80591302062c11f81a301863d3a04ac3510016010413e84511a46348404a8d290be611ac688866d048e2ccc3d890590342104204acd211a46344402b880d198e098c8cf8d2680af29048fb8baa803f0b84005804104fa025402b8f231a223c6c00f8f1c80af015c6908519047a08bc7ac81971da902568cf800b008210dc5208091880638da02bc057011a024c048852103162d640d08b328127089c125807d00c63412048c197206a05cc028824a811b34a411e822f04463db476d81971e01015e02b8d291ec208f411183c71eda2514780405788d611cc6918227047a25147af402381863c8a00fc05908a2030a005c2cd003e008c641800b1746016c0ac83de8047007c19e800b00820b341ce80570406020c218842d011a006c0a188ab00460444048835b22c60fec1df86bb01ea39c430883f10c8a078a048c2cd073a080c041808d02220cf401f84310436024473880b9039e317c1c94091833604040e282d2804711341ad8021004502360a9836680af007c0058031891a0b341ce8031086222ac1ad863f00473f0410d401f8c7602340fc80410046007c0058981012a015c09c8101017214a404980dc80af010400581f9003e008c21984011302025404881f70e3a015c05189d716c22d645158ae30aae048c82283b901ae1cdc39d872d0eba0a140d3409583f226040208023003e002c05f809502721434699871d0249025600581f9003e010401184330802260405f80b30a0a02642838095115a0d446bf8f671eae09b47ae40bf95c60aa42828b3a81670204000827b01661c7410781b7046208ec06e827306220c2c16940b3812a10ca04cc15b166d0256286886723361d9200fc01f011b008c0b0800b01e9007e4c0800b085a007c03381f9001610b4011804108a239c405c836501ea0cd406e8161011a024e72c80e91aca09b4729408d846239ec04f8e92803f0cdc00581f9085a019c1a1801f004602042f080010106002c03d82cd0dc20f6c22f800f87060d0c28186e50a9603d4837811505f20a8c007406787ee0fc2011c42f08620d242e98431001610bc0fc8041059a39c418083d50666150c88b83db011a037400b8081014e1784977802302d23b7c27181110dc2019c034c31309fd019e17b832307760d1496040238082002c0fc870d0862174c88b80230087137c1f940238082002c0fc842f0e1a10c473883330ba6445c1ed80dd08a20cdc370835d059e008c46c81c11d3d008e15d80eb00ae07a404f4017990625ec1f480168033186430d8148801707f40118095093a00640058043008202fc21684010806012c03381f901320584034832d01de040404990570236049405180b281df008c005842d01320cb40fc8069008202fc03381610802127400c8e71016e0a7408d812501672d8c59d851d13ad0266034800b00ce008c04a804b0806010c02080bf08ca040423380938a460194148861080d3008c00580bf00d2024682b80210ec901a600584030c1a1fc2033c0670016008c04a804b0782019420180bf1c6e415a033c00b004602540258081188202fc82b876500ca02e40e14065991a2b643b240238016010c02080bf1c9602145ff842d08060a7403384bf03f225ec011806500ad008e14e897b0046019627486c0804708a40db40198016010c02080bf077a008c23f8e4b010a2ffc21684030032419403381f104a213f406e82310649008e23f83bd0016010c0208e4b010a2ffc216801900ce094427e805712f5006619c8134801709dc0f08041017e10cc1018275001601a40118e7100ca024c0598cf7078a006410d835b05fa02441bd82e70536026433c81348133114405a8e2703d61fe43c986630132087c77b8fd30d863be204cc10d1e69024602080bf00160784011806519ee086c1ad82fd12a639c41f8809300d202cc00c84cb013209d422883b109621b4c04885e70c761b8405a81751c4e096c3fc87930f2e198c3da8247015a087c10280631e6902b6776846b1de9008e05f800b00d207841f080ad06b60f041608023010a0a3c37082808047010405f84330406002c056835b053a01a41209157004502b6005829d07c2078402080bf0866080c10d8fc107b633dc1d4871104820b8435d83c5028101a61ae82008017026402080bf0866080c0f0897b001602b402080bf08660784034835d040633dc23a40ad80d2132c67b80ad05ee21e42ed927706762fb2056d15b06b6082418b829308b602d4275400b83c201a45d983f10a82392c00584cb19ee026402080bf08660d0c077880d05160a4411a80ad06b6082415b40ad85ee176c8a082e10c7602b211ac35d02c608d20f0c47f008202fc219820303c2090c35d826585a2000a121c1e1008202fc21982e106b6080c24e816903fa393c6ec82b504c907f619f813483c3000404a804b01060f0416382d3017e078482b410d821a3bca0f5c1eb048507a615881e883c3082421f40bf885e174c05f81fd053a23c430183c103c107f673883f10a82146a05fc4bf1cdd02ce0498fb0815b062c4c040418082107c2118416808302b405980bf00820fc40fe83610c1e109c127c10507f107f605680b3017e01040fe8349084e080c89a80ff07f107f60fc914282eb05d44c041eb843e3baa0bac4cd08d102fe300901a816702b40598421084a093a059c45b0c1e) (ReplayFast.packedGroup 6 0x41c2bb86f7088e091404487af08f2192c4a64029805a377200ec02d1bba026408d807b087610d40138e85003a00a482e90dd0bae0d6c19c8e01222e01240be838d1d2a3d0c9a28f0e8053175c027839f073a016c0b4401d823601ec17e83130636007405390dd005200ac8e78cc517de02d4646401d86360c4c08d85d720ba323402791cf003a1d940578547022602d417180ed01fd02be25b8a8f00161032013c0270665029e04a8f0b0f3a3c3a013c099005a3a1405380af00f604140818ddd038a390c05682fd00d2009c023905d012902b60ed835a814f029c2158099005a3a142d080af01660d6c17e80b91c1a37d4056802f012902e61ad82fd06ba10ac03d83131e2202e404a905d044631b405a409580b2025205cd0dd005e323c05ac267129d02ce101807b07963772057c02d0132029c8718de6815b37e41118df4814f080c04c802d1d0a016403d8437014e379c7a28f9702d2145411e82fd062e354c78880290129029e19e848b08c2040c082804901be055c27880ca813300b46ee807b02060414367883e805b16f40168e54812b1c3c872402d80f600b41178e2f240202641a18203005a08bc717807b02e2025204cc02d045e38bc0a2807b014d00b60a2807b005a009c86e802b0132029e21d91cf01c1026603d8203068602566d682e9025500b60bc8e9100f604140b88e851b5a025c1a1820300b201fc385901d1fee011404a813d027e23541c380a3020e308c6138e771c5e136426b85d1005a074c1ff85550dee11143bf4095859e0bb41748e2f0da2079c2e885cf1f2a10ac7bc40938a2a10ea048c021019502361d990bc80e71d343cf8205082a3c2c2678f0e80af0ccc74d8091085a10c404980f91d5a015c79882631b09015e0488431011a024c07c80731d5a17b404a805d1af6355c337803900ad02562188091012603e475684511aea11b4131826d02aa137412d4093885a10c47568d4f1d0613dc730408d812210b42188de7012603e474d8d4f1d5a0d941f88e830bda018427b8453211a02348c086670f2620340a782c9214a198c77d82750409024e6f38091085a10c40498e9b013202546ca8d7b1af236646c285ed0cde08942e484fb0c2d026603080951b2a35ec6bc8d850cde092c2e4851f1b2d025675682631cc1024e21882030122379c1ef8427012a456c04940959aea3a6c2368155012a05341c48b58812b05544f384ef1445024e6f3809305de136c7cd8f5504c63662049c09307122dba049c6671d363ab41368d748123109c747408d88a613dc12d407d841a379a02ec05d0519015e1ec9050807b003401e82aa80832efc40d402380ea427a00fc29510e9006600582d70b5a006400f8099086e1424197401f8032002c16b90b506ba0d6c18c801f040e16d434e82d9015e0e94165914302de2f4c012401f8c8e002c16b90b50b7616d441c82130026094c1d2821122b1006600582d70b6a16b400c82030c8e007c21b9135083a040c00481f107f1007e2328765049d006600582d714820d6c2d6843b065e191c0ec87650032342414486b3062a14341058251079d006600585ad065e101416b843b14820d6c2da81d90eca342496f82890a1a006489a841d079e01d422c4019859a0e2c0d5400b8032002c00f8041022e10d200cc0191302008c4b482b50016010413e897912ee007c70085131e663d242358f3a8033002c00f8041003210ea011c01f066e0cca00fc00b0082008c21b800b0046026400f8337046d007e011800b0b6e01f400f835d06b6080c02b897b00820c5c8a7800109d606540d2407d8046002c03e8c3d00fa015c10180230686002c048867f0c7e42d41c1800108b60d6c18b83090412127c087892111d901f631f876480d30cf40ab405780161454082403386e20af415f916902460c0a011c01900460d0c005842b0406015c00f835d06b600cc0348215012601f42e99117012a34941e1808d059a04140818331014e117c07b824d02b9025683b8095067a0f9a04ac2cd0a9621a408240938856002c05640698856015c019802300162604056800b0082114482e807d034a024a02bc2030856008c005845100ae06ec35d809500d202b6052901a80d31324034409580ae06ec011800b0206251419b82a080d301a43a481b080d3389c77c8d1d11023cba02bc34308861102011c64707b600640cb8057069a008a02bc00b0209008e4c080950ec6199c034800b0082114402b802280d30f6c2ef91950c8e07bc3b287e905ba0fc422082d900fa0d6c4b980691161025604a80998c8e1d9204ac0410016345421b8d0300c611448cf8d1b0186345a049c667086e467c713809503521fe43c990592036179c0498d1504be340a049c21d1dda02b4410407d803e0d741ad83c100160b047de8041086e11448cf8093020a02d472a8ce11ca6396c03e80c2812b13b471340938016010413e8435003e0d6c1ae82c1078210dc2e99117065641dc7de82cd129e117c2a5808d87060a8200fc01f0016010404680990126082410380012036025204cc00b0082015c30482070002467c04ac43723e642d2049c3c114822eac1b1829b0bb217fc17d408d8016026407a809500821144046802386a2146402c8022811b08e428c80930119026606c809880473c6c0118f1c813303d404a800b0082114421b8465020a))) (q (q (ReplayFast.packedGroup 6 0x1a428a806d005619dc1ed82e100760d645d583dd1cc900ae012847f0ba600ac2d9861c8057009403d8103254a00742e9800f00421924737802b003200ec1ac802f06ea4742036c07b02060034082808b01ee11fc1ad406980f6040c0068105011603dc95b88d508fe10240364025803e003c03d81050206022c0068069087610f403c807111aa17740be802501ee11fc2049003007e01b61aa80f080d3007c007807b020a040c045800d04061454635843701ee400c03483c106560e141bc406980f6040c082851518d6080c21b90030006007c2db838c807f0f045d2401f80f6041400f803f04061454135403f820a10ec21e8079228617740be401f81b201ec08283db0206022c006887505220a2c00f806f001e000433381550cfa0ccc26a8515084a007401d8033008a009468781ad04e2032c16f845106b2027c2358e2c806701ec029846b090d003e03d810502060034367804f040614540b4800f014a0c5c8a18437203619f40df400f80f6040c036800d009e080c0b38113020a05a41a18869012e000402a82cd016e01642a58383001e05842db867f007e04a2007c07b009e0154166810510d2040c036800d0406059c089800102d201642a583830a2a047422882fd0b8210942e9801d007600bc019866702aa027c00781f1065100ce0278425003a0154166810510d2040c036800d0406059c08980010116021c0b483c100b20a6c2a5838306f602dc28a845108fe0d0c2818145096a3b148b2832d190200cc0d9866d1d650166082851504060b148cf843680ab041402785150406040c045800d010e1b3c02a82c5069610da02ac00d02d20f042e0829b1fc60dec14c8510809f12241ea83330206041403686cf256e235437084b68097350c07c8d64808f00742138ce8807f3eac273403b803a39d472884f31cf900c61bf83c11db10036006803b00d207e424e849b0d7600c41e4821701ea09a4001836f03ba0ab472d4031801a07e401d80690d76118424e803101ea0ce41324031801a118419b803f001a07e401d80690d7612741b582d10cce00c408180e3041e0b841ad8f251a5617d47814031893a00c4535403f801a07e401d80690d760b9416882e106b63dc201dc08306090036270800c80570e5435d8002801f007402b800f08d63c2469893451e71003e02b8f8b1e2e025469e400d8056062419f800d00d200ec0978005093604f40c486e100420cdc00783570d020d1c6d3403b800a00ac00d800d00760244082403b805604bc002803b001a01a4161849b067a066c226835b0a9641bc24b403b873a003419e819b09a500ae010812f0312016c24d833d03360cfc02a854a801f066c19e854b000a126c09e839d0312016c24e800d022607b447688b10862003a013c0f51fb60f040fd401d80563774013801d0076399a015c01d004e00ac023803f1ccd011e041804709360e8406640478216020c0408bb1213e0e2c25490b1019a0b0401081bc807f3a440c08dac807705ec748401d804e00ec8278027007610ec13d8433003a3a14023804b06b60c6c034915b00421d944a98489007e37742688a808097009c01d843b22b609ec219801d07aa012c6e584830636131a025c04b02fa1aec7d5847f03e6254c74a8109148d012e2d5817d1fa5011e0138e908077007401385050076174c88b403b805610bc013804f1eee3cec742804b00c617ec023801d06ba0d6c16782fd1cde00847c7921d04f238bc03982190ba200ec8cb404f8056020c0278e2f0bb200840f8404f809600ac00e804f00b20c6c5d44059803a00ac025804f0a1a10bc0418e8500b23ca47a187e7094e12942508dbd218e3d0202cce850096018c2fd84150f4a1d4c00e8027043200a486682fd07aa39bc04d838d1f31013e74280630bf6143420a87a50ea610bc02785130fce3ca4706821903ad013e2868e850a26018c2fd84150f3e3fdc217804f031e3dea027c0630bf610543cf8ff7085e445c2e28ba905fa00a410c91a31e51012e7218047803a0362014c5fb2325007600e8ce9067e015a013c01d19d2009c01480470096080c35d838d1ec638641ad8165089a21744f4404b8052012c023c2030d7606bc001402980ae0e0c2188083004e080c0ab80290932377472a8e9304760d3c062402984060d0c013805701060e0c0ab8029008e012e733843101d23a4c4ba8e2f22b60f8c830404780420cfc273803f9476377472a82b3018900a602b83830931009e0138e67004e00a4041820300ae054c0888383007e0c7c24b816280530bcc4294027840600740138e85005210c4871840b008e012c82e40478406102c2188027008e012e08280b51931011e101840b0862438c6838063085634bc68b8e2f081e041408186cf199e00b43a690e5219a0bf469b8517015900b62e88ff7203a0df41ff40299d0a00a471782030056015c041842d070600b40b482fd062e254c24c835d1caa39dc7218e93059e00ec09390e4805b01a4172835a80570074674402984060074013840b07b60414040808309220b4a013c19f033a012c5c8401d9d0a01ec04c8027003a0414014802b0a2a10da015c07b020601b4082820321c600ac02391b31932054413383d7237d00ae03d81050206390c2fd81d500da025c067805921ba417403f80950e161c2417e866320b205ac3fb84150826) (ReplayFast.packedGroup 6 0xa401a803100ae19e4010801d0cde00de808800b151100d60828093086d00c60108029003a19bc00f827509120034041803b01f200d401b8031007e351c0508e2d1f82495c032825503920a440b48e4100be376a01fc02100520074337846b02aa2d7a018c03b006e10b41ea8083003e00d407c8021005200743378275091200346a580a11c6a3f0492b8065039200c40b482e907e500ee0108029003a19bc244810107b60374118803308aa3a2c1318d70806f00a430984330a06008400e866f0912003c00680cf01f2011c01b846b02aa2d640198a230476010201bce7d09ee352a014c489001e00ac0148ce9004b108c012402b8456051a014c4892286008400f800f053a082c00180290092107c211812119d6013c2d78cdf19a600fc76340298912450c00f829d0416000c12485e7004219bc00780250b5e337c6778ce50b92185c05587eb08a2198c02a81d719a5009600f848922860a741248057084e03e41a4833f0591008600f8489001e395467080810042108c8a184291d9a394472c8161053a114c07c8d428043003c67080571ca600846eb8061004a39642e9867d222e000c3e687a5126a485c3a9802a804b009472b80211bae394c0078ce100ae17b46b087a50ea600a431086792676196c00186090057002c0eb8e3c8053394c2f686130042375c0308e5502c20db472d40259ca600846eb8061001e338472a8489001a10b42188e511cb2009417e814f090a4604236804a804b394c012800f19c210c472c85ed00ae0bd41c180211bae018472a801f04ea122400082051c7a00a40808d6510d209b42a581610d121b8472e4029801e33842188e59085a394472a801f01f20a546a1816108a500960078ce1086239642168e511caa1d343a88ff70f464234870804a8043394c0078ce10106020402b8e55003e09d42448001001a3b7c0b481671b4a0bf41e082c705a6389c01b802107060bd4216843109a6394472c812f10d217b42288101013e414433381610f26047c3318e3d20ae07fa010c00d091205a417e8e53003e09d472b80211c9e0c5c18d8e3d075a018c2fd90d3040900860068489001e00ac670401f89120034010801f005210c40128e4f1cae0144015c1811dbe3692012c02100ae00a433e85d3222e000c21883d501024bbc214842f004a007c244800d00563b7c09c816902ce113c25e81011ac60b1c1ed832306ee0eec5be829909ca13d42678dae8057008402b80290cfa10a42e991170862009400f8489008500a6010801f09120034014802b085a108c00e803b027201440298e651bb2018412540538042007c014802b085a108c0068489003a00ec09c8051004a0584029846b1209014e0aa8b59006608ec0c840519c9e395c0bd8dd6805700840128161005600ec02880f91ca239642298d42805700ac00e4051804200940b0801f0102015c244800d007603e409c850f00ce01448a1913520060c9c164833905c101460068021007603e41268489027200a401281610106015c219834305ea1fd40688047049611ac0308155038e366a023cd471d1213dc73a403b805200840128161003e04041ed846700561154019c15514ed00ae010801f010212242139003072d00a6010802502c2122472d8e951d4e00a473e84531a9603e46b882631b763a2c8a18e488053008400f80251cda10b496740258066015a010c00f020604146708ce9005601c40288ce7049633bc386809318d5007e0008021004a0ce41eb801f010600a400589352262415c7e08bbd24ad00a600689eb091200a40a68a82805300340078489065a00840128339005203d46f1813902d20c5c6b18a4680530ff41418d5111b1007e07a800f19c233a400f8cef0cda2a22012c00f00ae33ca010c35d00421c3407a8cb5067e18d4175805703050086012800f0052011c0108057020633840158cef00e201441258ce680430d0c0108489001e0cfc53584e702c209bc2188ce080530d741d2835b05fa0084012832d0912003c006833305e200a4370847b005629ac51d8fc104660ec43c481190e4a06140588e5b054e0a9457540338cf203d2017c46b1bc6134474f402b801a040c2f881048053003c0288081020633ac027837300e2334c66f8ce709a200a2012c0250056007e007800d02060414670808b07b621d400f402b8042015c2188fc1067e415c0059130804b0ccc012808300420cfc3b0800b126a44c482b4025801e040c0828ce106e60f6c00fcbbb19bd002e2da800b0591003e2448025001e01ec081800d254a007401580e50e1a007c0aa867d0c32135401980d103be305200fc02500f6040c01580e5003e003c9528df300b2009403d8103254a00ac072870d020a01a428a803b005e0d0c00f800f001a3a2c72d80531bc639240688223012a053c0514059803a003405880591bad01a6012807b020600ac072870d003e003c9528df3003a003425683f5016201661258dda8057009403d8103254a174c00f800f020a00ac0348059256e11941e8405982060034082808b01ee01641e085d305360e1488b832a80d301ec081800d020a022c07b83c1003e009423f801d001e199c0aa867d0cee3f8c1ed833305361454247803300760d74022802f08f6032c228809f036638d49a28e24805701ec081801f004a0034082808b01ee11fc952801d001e)) (q (ReplayFast.packedGroup 6 0x44c0800312e2097448c40078526256a001c00308de080c0008343000e004c1da83c3039a118c0a280010a06003448c4007800224a40008013040625ec0038949068600240608674800f00041c78006802700044b4801180061262007c003073100361a78020801300044948919011a25e2003cab11251000e0008003000a2602001c0031cc20004001838b12f60e0c1af400380060cdc0008003000e0eec0048ca71291002600082b1127d001e000833d12520e2c05e897a80070014000800d071625ec0a68003067a001c0b486bb00120d3c6ec400996260f4c5c74007800e00041c580fc800f00040068003071625ec4b48981127e19d412c8287023220ea001c0010006140c0048007065a0e2c4bd8969001a000448c814d00410036000833d1251000e00280030666001c1ae835b001e1b84160800d0c1612ea006c3a50716231c211804d00320032007c6011269000e0008011087610d42eb8005242e0cf41c5897b001e05a409b831b0036009c001816d0dbd003e0008005001d0046002833d07160054000800f871625ec092924d1fa600041c5897b067a14347438ddf005e05345124009800a00241c18be906b90026000800706ba0e8c1f688d5030e04c41ad838b067a052c1a98c1f01ce00242e991170036005a003c005000214fc29b83430666034c23e8007071625ec19e86e1098212dc2118edf2499001e1a1800f000e10f42008005000211f47488ddd02f233a2007c001000e0e2c4bd800f254a04941c5800f254a10d400285d7222d003e0008007071625ec19e85370a7e003c35d8ec50632130400284211fa60a74200847d170e0792007c001071625ec00380050a6e14fc0078601084240c4260400f800203ac21a840108f9001e000838b067a05a409b8313061a0c5c18d8007001e00441a184350bae0014000800f071625ec23e83eb0026006e013829c8027000419e8b8680230cf41c5816906260c3418d800704fa003e1c586010a01001e00783430802001a007c34300020cf41c585c1028a0cb42b78537087601d406a909f003613e44b48919072224a2003c38b067a14dc29f84c3004610e2002c01f18e2004c007835d06b6007c1e0833f00220014198853d059a001c73080010192023c6a74013801e0d741ad82c1003e0f042a18fbd00520cfc73040078c72001c06d8a38801f003c002833f06660d0c25180130b8203340df80158002320c1f44013867e128c1e680248023004c21280108027055400a867700250056000800f002210c40028203068635748338137027619f403e401387de11542628d70802319f4199400f867a0e6a004c00100d62eda002c2d5000a016c00e4005803e0b5400280090062016c8a190031d9a0d8a004c031000a007c03a841b00ee1064124801d07820c841db4005800a0d741d1801f036a005400e82d5001205bc2e14005803e004c00381b5002a002401983ab0002007c00a801d000a00b401a801112f618ec16a802b001d00d60028199074647148f883408067004c00f81b5000e43a43a7402d89020eda015c167213e0c7200ac01f07820072007c005001e379a004c0130666000400f81b5003a081c31d802b0026001c16a8199068600241db832106ba0c3c1d188b48013000431d801300123b8400f81b5003a081c00a8005033204dc1f4824107c2186c09691b303e900ae000801f036a25ec31d8005005a00ac1ad82e1026500ae00082d5040e0c3c14d4013802600ac33e843a805b000409b85c10372427c063402b800206d431d800505aa007c1a1801d006200ac2e08803005a00440af402d80020b541878199005900c6000863b003e0b54187819906ba0e8c258402b8002007c00e863b05aa0c3c0cc802b02c600b61d1809c80570014012c00112f63764007c14d001d0076000897b000a0072009c001036a25ec31d800505aa066400f8c8307d2004c1a1830f055600f40bb90b7035a063416d885d09623762009c001000a307c0da801f004a0f04009867b053e1af41bd8bb68027000400281b5004a307c31d82d5003e09ec725808500260f841d4893a804b00040124029800225244b482af127d00961ad82e102fd007e00f84af0002007c00283cd00520d0c101802512f605140a7802b00020cf41304029800225a4000801f000a246400f833d08ae00042e383cd005100ae00085c7123200a647b8978804b00041a18503003e001449f8351004a00044b4402580022464010c001057e25e200fc001003e101c23883bb0769007e00080f30002088449f401d86b60b840c9400f800224a2006c001127d002e1018e56800300340008489003e0084014801d001e0204041802b1d26058475380251d1211ac125806302aa00cc0308e47001637845ca831708ce059c08883c105a50096007801d004900ae0078057003a007c2e9867d005603e405d83d08057015c33e80fa801f007401480210912003c081810519d233bc67683db0cda4a9466e8ce708d6092c019806300c208b466f8cd321c6338a00ec0310cce1224015801d0052007c13a800f000200348cf85ab1fb640446768e891c6e179c30282c90016020c723800308a207443fb806300ba1d343a88d6f0f460a5c3e6841505720bfc76f8111085a36c41698e7b007200b471940318052003c8cf8ced00ae19e401b40298c26) (q (ReplayFast.packedGroup 2 0x25ea001c001000600244a4819b069e003448c90bd06d2171c6428006801b000448c825712c5000e00080091292125425c800d09921aec0008005000611f40b683ae801b001400083a707da02a414c8045092a080c65d81cb02da03d41c083f480130024002800113020d3c7f38493012e167c4ab4009800a) (ReplayFast.packedGroup 1 0x11000225a4000800f12f200040018929000224fc00280010a26260415a84b30f0a00047d690910016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32385 : (runProg 6 (evenMask 217) (s32385,get4 s32385 0) p32385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h118 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s32385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,(R (R Z5246 u63 63) u127 127),Z959,Z959⟩,⟨(R u100 Z1749 100),Z6250,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2604 113),Z7344,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4298 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1165,(R Z5404 u84 84),Z1165,Z1165⟩,⟨Z2044,Z6506,Z2044,Z2044⟩,⟨(R u49 Z2907 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4705 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R (R Z5624 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2241,(R Z6805 u64 64),Z2241,Z2241⟩,⟨Z3333,Z7584,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),Z5966,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z7124,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3594,(R Z7769 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R Z5286 u103 103),Z994,Z994⟩,⟨(R u100 Z1847 100),(R (R Z6315 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7393,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4367 u63 63) u127 127),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1199 u88 88),Z5455,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨(R u126 Z2989 126),(R (R Z7471 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4773 u8 8),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1407,(R (R Z5692 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6830,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3432,(R Z7637 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z7181,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3645,(R Z7842 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4159 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z5332 u84 84) u103 103),Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z6362,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (R Z7414 u16 16) u80 80),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z293,(R (R Z4510 u63 63) u127 127),Z293,Z293⟩,⟨(R u93 Z1281 93),(R Z5524 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R Z6698 u64 64),Z2183,Z2183⟩,⟨(R Z3051 u127 127),Z7499,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z510,(R Z4799 u8 8),Z510,Z510⟩,⟨(R u12 Z1425 12),(R (R Z5746 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2319 109),(R Z6909 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R (R Z7664 u88 88) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z748 u16 16),Z5144,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z6102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z7238,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4238,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1118 u54 54),(R Z5364 u84 84),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R u118 Z1967 118),Z6438,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4605,Z329,Z329⟩,⟨Z1337,(R (R Z5571 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2217,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨(R u126 (R u118 Z3195 118) 126),Z7529,(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩,⟨⟨Z557,(R (R Z4841 u8 8) u103 103),Z557,Z557⟩,⟨(R u29 Z1469 29),Z5839,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3543,(R Z7708 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z894,(R Z5196 u84 84),Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6174 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5253,Z980,Z980⟩,⟨(R u100 Z1753 100),Z6270,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2614 113),(R Z7352 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z218,Z4314,Z218,Z218⟩,⟨Z1172,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1172,Z1172⟩,⟨(R (R Z2055 u8 8) u36 36),Z6527,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u113 Z2933 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z429,(R (R Z4719 u63 63) u127 127),Z429,Z429⟩,⟨Z1385,(R (R Z5646 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u60 Z2248 60),Z6811,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3351,(R Z7604 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z589 12),Z5068,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1496 93),(R Z5982 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7138,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,(R Z7786 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4020 u8 8) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5297 u63 63) u127 127),Z998,Z998⟩,⟨(R u100 Z1854 100),(R (R Z6322 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (R Z7400 u16 16) u80 80),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z281,Z4386,Z281,Z281⟩,⟨Z1206,Z5475,Z1206,Z1206⟩,⟨Z2152,(R Z6614 u104 104),Z2152,Z2152⟩,⟨Z2999,(R (R Z7476 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z478,(R (R (R Z4783 u8 8) u63 63) u127 127),Z478,Z478⟩,⟨Z1411,(R Z5717 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6835,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3439,(R (R Z7644 u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z695 u16 16),Z5106,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6050,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4175,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z5340 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6386,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u118 Z2783 118),(R (R Z7419 u16 16) u80 80),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z297,(R Z4524 u103 103),Z297,Z297⟩,⟨(R u93 Z1293 93),Z5535,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6748,Z2187,Z2187⟩,⟨(R u60 Z3060 60),(R Z7505 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z517 12),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2326 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R Z7669 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5164 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7242,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4254 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1128 118),(R Z5369 u84 84),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1972 u104 104),(R Z6454 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,(R (R Z7437 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z340,(R (R Z4619 u63 63) u127 127),Z340,Z340⟩,⟨Z1347,(R (R Z5580 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2222,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2222,Z2222⟩,⟨(R u126 Z3304 126),(R Z7567 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5849 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3550,Z7716,Z3550,Z3550⟩⟩,⟨⟨Z908,(R Z5202 u84 84),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7308 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z5262,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u36 36),(R (R Z6298 u16 16) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2626,Z7360,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z5424,Z1191,Z1191⟩,⟨Z2107,Z6542,Z2107,Z2107⟩,⟨Z2946,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4755 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨(R u12 Z2255 12),(R Z6818 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3359,(R (R Z7611 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5077 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5998 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2467,(R (R Z7151 u64 64) u104 104),Z2467,Z2467⟩,⟨Z3620,(R Z7801 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4045 u8 8) u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R (R Z5309 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u100 Z1864 100),(R (R Z6335 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (R Z7404 u16 16) u80 80),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z285,(R (R Z4417 u63 63) u127 127),Z285,Z285⟩,⟨Z1214,(R Z5483 u103 103),Z1214,Z1214⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,⟨(R Z3025 u63 63),(R (R Z7484 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z502,(R (R Z4787 u8 8) u84 84),Z502,Z502⟩,⟨(R u12 Z1416 12),(R Z5726 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),(R Z6855 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3455,(R (R Z7651 u64 64) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z719 u80 80),Z5116,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z6066,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3689⟩⟩,⟨⟨⟨Z88,(R (R Z4187 u63 63) u127 127),Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z5345 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z6402 u88 88),Z1924,Z1924⟩,⟨Z2793,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z314,(R (R Z4550 u63 63) u127 127),Z314,Z314⟩,⟨Z1316,Z5552,Z1316,Z1316⟩,⟨Z2198,Z6757,Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R Z7510 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z524,(R Z4819 u8 8),Z524,Z524⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5810 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2331 45),(R Z7009 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R (R Z7677 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z776,(R (R (R Z5171 u63 63) u103 103) u127 127),Z776,Z776⟩,⟨(R (R Z1630 u16 16) u64 64),Z6134,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z7288,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4265 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1141 118),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1994,(R Z6470 u88 88),Z1994,Z1994⟩,⟨(R (R Z2864 u54 54) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4636 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1354,Z5593,Z1354,Z1354⟩,⟨Z2230,(R (R Z6791 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7571 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z5865 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3569,Z7728,Z3569,Z3569⟩⟩,⟨⟨(R Z932 u84 84),Z5213,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6206,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7320 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3983 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5277 u103 103),Z990,Z990⟩,⟨(R u100 Z1800 100),(R (R Z6307 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2660 100),(R Z7375 u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z255,Z4348,Z255,Z255⟩,⟨(R Z1195 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6562,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,(R (R (R Z4767 u8 8) u63 63) u127 127),Z459,Z459⟩,⟨Z1395,(R (R Z5679 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u100 Z2270 100),(R Z6823 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3375,(R Z7632 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5083 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z6018,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7172 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3639,(R Z7813 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4128 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z5319 u84 84) u103 103),Z1006,Z1006⟩,⟨(R u100 Z1868 100),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u118 Z2773 118),(R (R Z7409 u16 16) u80 80),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z289,Z4421,Z289,Z289⟩,⟨(R Z1226 u8 8),(R (R Z5498 u63 63) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2176,Z6666,Z2176,Z2176⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7489 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4792 u8 8) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z5737 u63 63) u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2314 109),Z6863,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,(R (R Z7659 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨(R u29 Z1567 29),Z6086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4206,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R Z5357 u84 84),Z1098,Z1098⟩,⟨(R Z1949 u54 54),(R Z6418 u104 104),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2820,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z321 u8 8),(R Z4592 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1330,(R Z5560 u103 103),Z1330,Z1330⟩,⟨Z2207,(R Z6771 u104 104),Z2207,Z2207⟩,⟨(R (R u60 Z3077 60) u64 64),Z7516,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z551,(R Z4831 u8 8),Z551,Z551⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5824 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2338 45),Z7059,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5182 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6154,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩,⟨⟨⟨Z139,(R (R Z4284 u84 84) u103 103),Z139,Z139⟩,⟨Z1155,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1155,Z1155⟩,⟨Z2001,(R (R Z6490 u64 64) u88 88),Z2001,Z2001⟩,⟨(R u118 Z2868 118),(R (R Z7446 u16 16) u80 80),(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨Z380,(R (R Z4671 u63 63) u127 127),Z380,Z380⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨Z2237,Z6795,Z2237,Z2237⟩,⟨Z3320,(R Z7576 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),Z5939,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R Z7106 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3578,(R Z7745 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z941,(R Z5227 u103 103),Z941,Z941⟩,⟨Z1730,(R (R Z6235 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u49 Z2590 49),(R (R Z7335 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z5247,Z960,Z960⟩,⟨(R u100 Z1750 100),Z6254,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2605 113),Z7346,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4300 u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1167,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1167,Z1167⟩,⟨(R Z2051 u36 36),Z6510,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2921 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4707 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1381,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1381,Z1381⟩,⟨Z2242,(R Z6806 u88 88),Z2242,Z2242⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z585 12),(R Z5065 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1491 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z7126,Z2435,Z2435⟩,⟨Z3613,(R Z7774 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z5288 u103 103),Z995,Z995⟩,⟨(R u100 Z1848 100),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7397 u64 64),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z275,(R (R Z4368 u63 63) u127 127),Z275,Z275⟩,⟨Z1202,(R (R Z5463 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2144,Z6590,Z2144,Z2144⟩,⟨(R u126 Z2990 126),(R (R Z7472 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4775 u8 8),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1408,(R (R Z5697 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6831 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3433,(R Z7639 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u16 16),Z5098,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z6038,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3649,(R Z7851 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z5334 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z6366,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z294,(R (R Z4511 u63 63) u127 127),Z294,Z294⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R Z6710 u64 64),Z2184,Z2184⟩,⟨(R u60 Z3054 60),(R Z7500 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4802 u8 8),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u60 Z1426 60),(R (R Z5749 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R Z7665 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z750,(R (R Z5147 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1591 93),Z6106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z7239,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4250 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u54 54),(R (R Z5365 u84 84) u103 103),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z331,Z4606,Z331,Z331⟩,⟨Z1344,Z5573,Z1344,Z1344⟩,⟨Z2219,(R (R Z6782 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u126 (R u118 Z3198 118) 126),Z7546,(R u126 (R u118 Z3198 118) 126),(R u126 (R u118 Z3198 118) 126)⟩⟩,⟨⟨Z558,(R (R (R Z4848 u8 8) u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1470 29),(R (R Z5842 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3545,(R Z7710 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z904,(R Z5197 u84 84),Z904,Z904⟩,⟨(R (R Z1658 u80 80) u88 88),Z6178,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z5254,Z981,Z981⟩,⟨Z1756,Z6278,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z7353,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4321,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5419,Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6530 u64 64),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u113 Z2934 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4720 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5649 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u12 Z2249 12),Z6812,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,(R Z7605 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5069,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5986,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7143,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,(R Z7793 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4023 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5299,Z999,Z999⟩,⟨(R u100 Z1858 100),(R (R Z6323 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u118 Z2763 118),(R (R Z7401 u16 16) u80 80),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z282,Z4388,Z282,Z282⟩,⟨Z1208,(R (R Z5480 u63 63) u127 127),Z1208,Z1208⟩,⟨Z2156,(R Z6618 u104 104),Z2156,Z2156⟩,⟨(R u60 Z3003 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z491,(R (R Z4784 u8 8) u84 84),Z491,Z491⟩,⟨Z1412,Z5718,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6837,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,(R Z7646 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z696,Z5110,Z696,Z696⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6054 u88 88),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2507 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4176,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z5341 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6390,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R Z7421 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z298,Z4527,Z298,Z298⟩,⟨(R u93 Z1299 93),Z5536,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R (R Z6749 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R Z7506 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4815 u8 8),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1430 12),Z5798,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6942 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3498,(R Z7671 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z772 u80 80),(R Z5165 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6122 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),(R Z7247 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4256 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1983,(R Z6458 u88 88),Z1983,Z1983⟩,⟨Z2847,(R (R Z7438 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z343,(R (R Z4620 u63 63) u127 127),Z343,Z343⟩,⟨Z1348,(R (R Z5583 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u126 Z3305 126),(R Z7568 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4868 u8 8) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5853,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3563,(R Z7717 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z926,(R (R (R Z5207 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z7309,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z5263,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u36 36),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2628,(R Z7362 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R Z4338 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R Z5430 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2949 60),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4757 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5662 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6819 u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3370,Z7612,Z3370,Z3370⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5079 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6002,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z7156,Z2473,Z2473⟩,⟨Z3632,(R (R Z7802 u64 64) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5313 u84 84),Z1003,Z1003⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z6341 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u118 Z2770 118),(R (R Z7405 u16 16) u80 80),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z286,(R (R Z4418 u63 63) u127 127),Z286,Z286⟩,⟨Z1216,(R Z5484 u103 103),Z1216,Z1216⟩,⟨Z2160,Z6638,Z2160,Z2160⟩,⟨Z3041,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z503,(R (R Z4788 u8 8) u84 84),Z503,Z503⟩,⟨(R u60 Z1417 60),(R Z5728 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2308 45),(R Z6856 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3458,(R Z7653 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5126 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),(R Z6070 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4188 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1091,Z1091⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨Z2797,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z315,(R (R Z4551 u63 63) u127 127),Z315,Z315⟩,⟨Z1321,Z5555,Z1321,Z1321⟩,⟨Z2199,(R (R Z6764 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3068 60),(R (R Z7511 u64 64) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z525,(R Z4820 u8 8),Z525,Z525⟩,⟨Z1440,(R (R Z5813 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z7015 u64 64) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,(R (R Z7684 u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5174,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6138 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7293 u16 16) u80 80),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4266 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R (R Z5390 u84 84) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R Z6478 u88 88),Z1996,Z1996⟩,⟨(R Z2865 u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1355,(R (R Z5597 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2231,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2231,Z2231⟩,⟨Z3317,(R Z7572 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4877 u8 8) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1479 29),Z5899,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2384 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3570,Z7734,Z3570,Z3570⟩⟩,⟨⟨(R Z933 u84 84),Z5218,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7323,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3988 u8 8) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z5281,Z991,Z991⟩,⟨(R u100 Z1801 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2666 100),Z7377,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z267,Z4352,Z267,Z267⟩,⟨(R Z1196 u88 88),Z5445,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6566 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2978 126),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4768 u8 8) u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1396,(R Z5681 u103 103),Z1396,Z1396⟩,⟨(R u100 Z2273 100),(R Z6825 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3382,(R Z7634 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5084 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7173 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3641,(R (R Z7817 u64 64) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1007,Z1007⟩,⟨(R (R u100 Z1869 100) u104 104),Z6350,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z290,Z4455,Z290,Z290⟩,⟨Z1254,(R (R Z5502 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2177,(R Z6670 u64 64),Z2177,Z2177⟩,⟨(R (R Z3048 u124 124) u127 127),Z7490,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4793 u8 8) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 Z1422 60),Z5739,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R Z6873 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3464,(R (R Z7660 u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z745 u16 16),Z5141,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z6090,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z7203 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4211,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R Z5358 u84 84),Z1101,Z1101⟩,⟨(R u118 Z1956 118),Z6422,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),Z4593,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1333,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1333,Z1333⟩,⟨Z2209,Z6772,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),Z7518,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z554,(R (R (R Z4837 u8 8) u63 63) u127 127),Z554,Z554⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z7060 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5186 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z6158,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7298 u16 16) u80 80),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4288 u84 84),Z141,Z141⟩,⟨Z1158,(R Z5398 u84 84),Z1158,Z1158⟩,⟨Z2032,Z6494,Z2032,Z2032⟩,⟨Z2871,(R (R Z7447 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4678,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1359,(R (R Z5607 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,⟨Z3325,(R (R Z7577 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1486 93),Z5954,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3579,(R Z7746 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z954,Z5230,Z954,Z954⟩,⟨(R Z1734 u36 36),Z6238,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2591 49),(R Z7336 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z962,Z5249,Z962,Z962⟩,⟨(R u100 Z1751 100),Z6258,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2612 113),Z7347,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1169,(R Z5408 u84 84),Z1169,Z1169⟩,⟨(R (R Z2052 u8 8) u36 36),Z6518,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u113 Z2927 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4708 u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R Z5637 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u60 Z2245 60),Z6807,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3339,(R Z7587 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5066,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),(R Z7136 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,Z7776,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4018 u8 8) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R (R (R Z5291 u63 63) u103 103) u127 127),Z996,Z996⟩,⟨(R u100 Z1852 100),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7398 u16 16) u80 80),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z276,Z4374,Z276,Z276⟩,⟨Z1203,(R Z5473 u103 103),Z1203,Z1203⟩,⟨Z2150,(R Z6602 u104 104),Z2150,Z2150⟩,⟨(R u126 Z2991 126),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4776 u8 8) u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1409,(R (R Z5701 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6832,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R Z7641 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5101 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6042 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2497 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R Z5335 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1880 45),Z6374,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u118 Z2779 118),(R (R Z7416 u16 16) u80 80),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z295,(R (R Z4512 u63 63) u127 127),Z295,Z295⟩,⟨(R u93 Z1287 93),Z5528,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R Z6723 u104 104),Z2185,Z2185⟩,⟨(R u60 Z3055 60),(R Z7501 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R Z4804 u8 8),Z512,Z512⟩,⟨(R u12 Z1427 12),(R Z5789 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2322 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z767,(R Z5157 u103 103),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z7240 u104 104),Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4251 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1121 u54 54),(R Z5367 u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1969 118),(R Z6446 u64 64),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z332,Z4608,Z332,Z332⟩,⟨Z1345,(R (R Z5576 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2220,(R (R Z6783 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u126 (R u118 Z3199 118) 126),Z7553,(R u126 (R u118 Z3199 118) 126),(R u126 (R u118 Z3199 118) 126)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4850 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),Z5843,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3546,(R (R Z7711 u64 64) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z906,(R Z5199 u84 84),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R (R Z5257 u63 63) u127 127),Z982,Z982⟩,⟨Z1763,Z6282,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z7354 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6534,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4752 u8 8) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5654,Z1389,Z1389⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6816,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3353,(R Z7606 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5072 u63 63) u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7145 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R Z7796 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R (R Z5302 u63 63) u127 127),Z1000,Z1000⟩,⟨(R u100 Z1859 100),(R (R Z6326 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u118 Z2764 118),(R (R Z7402 u16 16) u80 80),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z283,(R Z4392 u103 103),Z283,Z283⟩,⟨Z1210,(R Z5481 u103 103),Z1210,Z1210⟩,⟨Z2157,(R Z6622 u104 104),Z2157,Z2157⟩,⟨(R u60 Z3008 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z492,(R (R Z4785 u8 8) u84 84),Z492,Z492⟩,⟨Z1413,Z5721,Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R Z6838 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3452,(R Z7648 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z714,Z5111,Z714,Z714⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4185 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z5343 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z6394,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2790,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z299,Z4536,Z299,Z299⟩,⟨Z1304,Z5537,Z1304,Z1304⟩,⟨Z2189,Z6753,Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R Z7508 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4817 u8 8),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 Z1431 60),(R (R Z5801 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2329,(R (R Z6944 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3500,(R (R Z7672 u64 64) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u80 80),(R Z5166 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1628 u64 64),Z6126,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),(R Z7265 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4258 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u118 Z1139 118),(R (R Z5382 u84 84) u103 103),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1984,(R (R Z6462 u88 88) u104 104),Z1984,Z1984⟩,⟨Z2850,(R (R Z7440 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z347,(R Z4627 u103 103),Z347,Z347⟩,⟨Z1349,Z5587,Z1349,Z1349⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u126 Z3306 126),(R Z7569 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4869 u8 8),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7075 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3564,Z7719,Z3564,Z3564⟩⟩,⟨⟨(R Z930 u84 84),Z5208,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6198,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7310,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),Z5264,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1789 u36 36),(R (R (R Z6303 u16 16) u80 80) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u60 Z2646 60),Z7364,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z244,(R Z4340 u103 103),Z244,Z244⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6554,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4759 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5672 u103 103),Z1393,Z1393⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6820 u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3372,(R Z7622 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5080 u84 84) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z6006,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u104 104),(R Z7162 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3633,(R Z7805 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R Z5316 u84 84),Z1004,Z1004⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z6342 u16 16) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z287,(R (R Z4419 u63 63) u127 127),Z287,Z287⟩,⟨Z1219,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1219,Z1219⟩,⟨Z2162,Z6658,Z2162,Z2162⟩,⟨Z3045,(R (R Z7486 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z504,(R (R Z4790 u8 8) u84 84),Z504,Z504⟩,⟨(R u12 Z1419 12),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),(R Z6857 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3460,(R Z7654 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u80 80),Z5133,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6074,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4192 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z5352 u84 84),Z1095,Z1095⟩,⟨(R Z1945 u54 54),Z6410,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2810,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2810,Z2810⟩⟩,⟨⟨Z317,(R Z4590 u103 103),Z317,Z317⟩,⟨Z1327,(R (R Z5558 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2203,Z6765,Z2203,Z2203⟩,⟨(R u60 Z3072 60),Z7513,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z531,(R Z4822 u8 8),Z531,Z531⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5819 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),Z7042,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,(R (R Z7687 u64 64) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5177 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6142,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4280 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5391 u84 84) u103 103),Z1148,Z1148⟩,⟨Z1998,(R Z6482 u88 88),Z1998,Z1998⟩,⟨(R (R Z2866 u54 54) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨Z2233,Z6793,Z2233,Z2233⟩,⟨Z3318,(R Z7574 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4879 u8 8) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),(R Z5907 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,Z7739,Z3572,Z3572⟩⟩,⟨⟨Z934,(R (R Z5221 u63 63) u127 127),Z934,Z934⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z7324 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3992 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R (R Z5284 u63 63) u127 127),Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R Z6311 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7386,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4354,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1197 u88 88),(R Z5446 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6570 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2979 126),(R (R Z7468 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4770 u8 8),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1402,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1402,Z1402⟩,⟨(R u100 Z2279 100),(R Z6827 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3385,(R (R Z7635 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z6026 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7177,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3642,Z7821,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4155,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5329 u84 84),Z1008,Z1008⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6354 u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z291,(R (R Z4467 u63 63) u127 127),Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6690,Z2178,Z2178⟩,⟨(R Z3049 u124 124),Z7494,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4795 u8 8) u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5742 u63 63) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2317 109),(R Z6880 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R (R Z7661 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z746 u16 16),Z5142,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),Z6094,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4219,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,(R Z5359 u84 84),Z1107,Z1107⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R Z2835 u127 127),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z325 u8 8),Z4595,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨Z2211,(R (R Z6779 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7525,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z555,(R Z4838 u8 8),Z555,Z555⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5831 u63 63) u103 103) u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z7061,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3540,(R Z7705 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5189 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z6162,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4292 u84 84),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1160,(R Z5399 u84 84),Z1160,Z1160⟩,⟨Z2033,Z6498,Z2033,Z2033⟩,⟨(R u118 Z2877 118),(R (R Z7449 u16 16) u80 80),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4691 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1360,(R Z5617 u103 103),Z1360,Z1360⟩,⟨Z2239,Z6800,Z2239,Z2239⟩,⟨Z3327,Z7579,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z579 12),(R Z4894 u8 8),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1487 93),Z5958,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z7120 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7752,Z3589,Z3589⟩⟩,⟨⟨Z957,Z5231,Z957,Z957⟩,⟨(R Z1735 u36 36),Z6242,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2602 113),(R Z7341 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R Z5250 u103 103),Z979,Z979⟩,⟨(R u100 Z1752 100),(R Z6262 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2613 113),Z7351,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1170,Z1170⟩,⟨(R (R Z2053 u8 8) u36 36),Z6522,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u113 Z2928 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R Z4718 u63 63) u127 127),Z406,Z406⟩,⟨Z1384,(R (R Z5642 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u12 Z2246 12),(R Z6810 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z7591,Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5067,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(R Z7137 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4019 u8 8) u103 103),Z35,Z35⟩,⟨Z997,Z5294,Z997,Z997⟩,⟨(R u100 Z1853 100),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2720 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z4378,Z277,Z277⟩,⟨Z1205,Z5474,Z1205,Z1205⟩,⟨Z2151,(R Z6606 u104 104),Z2151,Z2151⟩,⟨(R Z2996 u124 124),(R (R Z7475 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4780 u8 8),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1410,(R (R Z5704 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6833,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3437,(R (R Z7642 u64 64) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z694 u16 16),Z5104,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z6046,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4174,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1886 45),Z6378,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z296,Z4520,Z296,Z296⟩,⟨(R u93 Z1292 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,Z6737,Z2186,Z2186⟩,⟨(R u60 Z3056 60),(R Z7502 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4809 u8 8),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u60 Z1428 60),(R Z5792 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R Z7667 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z768,Z5161,Z768,Z768⟩,⟨(R Z1604 u127 127),Z6114,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2524 49),Z7241,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4252 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5368 u84 84),Z1127,Z1127⟩,⟨(R u118 Z1970 118),(R Z6450 u88 88),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2840,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z334,(R (R Z4618 u63 63) u127 127),Z334,Z334⟩,⟨Z1346,Z5577,Z1346,Z1346⟩,⟨Z2221,(R (R Z6784 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7556 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4855 u8 8),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5846 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2362 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3547,Z7712,Z3547,Z3547⟩⟩,⟨⟨Z907,(R (R Z5200 u84 84) u103 103),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6186 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),(R Z5260 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z6294 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z7355,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5423 u103 103),Z1190,Z1190⟩,⟨(R u45 Z2089 45),(R Z6538 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2942 u125 125),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4754 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5657,Z1390,Z1390⟩,⟨(R u60 Z2254 60),(R Z6817 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3357,(R Z7610 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z5075 u84 84),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5994,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7150 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3619,(R Z7799 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R (R Z5306 u63 63) u127 127),Z1001,Z1001⟩,⟨(R u100 Z1860 100),(R (R Z6334 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z284,Z4406,Z284,Z284⟩,⟨Z1212,(R Z5482 u103 103),Z1212,Z1212⟩,⟨Z2158,(R (R Z6626 u64 64) u104 104),Z2158,Z2158⟩,⟨(R u60 Z3009 60),(R (R Z7483 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z495,(R (R Z4786 u8 8) u84 84),Z495,Z495⟩,⟨Z1414,(R (R Z5724 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R Z6840 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3454,(R Z7650 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5114 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4186 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R Z6398 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2791,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2791,Z2791⟩⟩,⟨⟨Z300,Z4538,Z300,Z300⟩,⟨Z1307,(R (R Z5541 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2197,(R Z6756 u104 104),Z2197,Z2197⟩,⟨(R u60 Z3066 60),(R Z7509 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4818 u8 8) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5806 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2330 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z7674 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z774 u80 80),(R Z5168 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6130,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7277 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4260 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1140 118),(R Z5383 u84 84),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1987,(R Z6466 u88 88),Z1987,Z1987⟩,⟨Z2859,(R (R Z7441 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z348 u103 103),(R Z4628 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,(R Z5590 u103 103),Z1353,Z1353⟩,⟨Z2225,(R (R Z6789 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3310,(R (R Z7570 u88 88) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z564,(R Z4872 u8 8),Z564,Z564⟩,⟨(R u29 Z1476 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R Z7076 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3566,(R Z7722 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z931 u84 84),Z5211,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6202 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7313,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z5267 u63 63) u127 127),Z988,Z988⟩,⟨(R u100 Z1799 100),(R (R Z6306 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2651 u36 36),(R Z7370 u104 104),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨Z1194,Z5436,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6558,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2961 60),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z455,(R Z4761 u8 8),Z455,Z455⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨Z2269,(R (R Z6821 u88 88) u104 104),Z2269,Z2269⟩,⟨Z3373,(R Z7629 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5081 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7169 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3635,(R (R Z7807 u64 64) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5318 u84 84),Z1005,Z1005⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6343 u16 16) u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u118 Z2772 118),(R (R Z7408 u16 16) u80 80),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z288,(R (R Z4420 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1224 u8 8),(R (R Z5493 u63 63) u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2164,Z6662,Z2164,Z2164⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z505,(R (R (R Z4791 u8 8) u84 84) u103 103),Z505,Z505⟩,⟨(R u60 Z1420 60),Z5734,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R Z6859 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,(R Z7658 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z722,(R (R Z5137 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6078,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R (R Z5355 u84 84) u103 103),Z1096,Z1096⟩,⟨(R Z1948 u54 54),Z6414,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2817,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z320,(R Z4591 u103 103),Z320,Z320⟩,⟨Z1328,(R Z5559 u103 103),Z1328,Z1328⟩,⟨Z2204,Z6768,Z2204,Z2204⟩,⟨(R (R u60 Z3075 60) u64 64),Z7515,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z550,(R (R (R Z4825 u8 8) u63 63) u127 127),Z550,Z550⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),(R Z7052 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3528,Z7698,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5179,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z6146,Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4282 u84 84) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5393 u84 84) u103 103),Z1154,Z1154⟩,⟨Z1999,(R Z6486 u88 88),Z1999,Z1999⟩,⟨(R u118 Z2867 118),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4670 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨Z2236,(R Z6794 u88 88),Z2236,Z2236⟩,⟨Z3319,(R Z7575 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1484 93),(R Z5923 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z7082,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3575,(R Z7741 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z936,Z5224,Z936,Z936⟩,⟨Z1729,(R (R Z6234 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2589 49),(R Z7334 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3994 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z5285 u103 103),Z993,Z993⟩,⟨(R u100 Z1846 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2705 u54 54),(R Z7387 u64 64),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4366 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z5453 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨Z2982,(R (R Z7470 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z466,(R Z4772 u8 8),Z466,Z466⟩,⟨Z1406,Z5688,Z1406,Z1406⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6828 u64 64) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3403,(R Z7636 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5088,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6030,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2490 49),(R Z7180 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3644,Z7828,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4156,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z5331 u84 84),Z1009,Z1009⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u118 Z2776 118),(R (R Z7412 u16 16) u80 80),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z292,(R (R Z4468 u63 63) u127 127),Z292,Z292⟩,⟨(R u29 Z1266 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,Z6694,Z2182,Z2182⟩,⟨(R (R Z3050 u124 124) u127 127),Z7495,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1424,Z5743,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6906,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R (R Z7663 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z747 u16 16),Z5143,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R Z6098 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4224 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1117 u54 54),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u118 Z1960 118),Z6434,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2836 u103 103),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z328,Z4596,Z328,Z328⟩,⟨Z1336,Z5568,Z1336,Z1336⟩,⟨Z2212,(R (R Z6780 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7528,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z556,(R Z4840 u8 8),Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7066,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3542,(R Z7706 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z883,(R Z5193 u84 84),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z6170,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7300 u16 16) u80 80),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4296 u84 84),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1161,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1161,Z1161⟩,⟨Z2038,(R Z6502 u104 104),Z2038,Z2038⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7450 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4692 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1374,Z5621,Z1374,Z1374⟩,⟨Z2240,Z6804,Z2240,Z2240⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5962,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z7121,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩,⟨⟨Z958,(R (R Z5234 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1736 u36 36),(R Z6246 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2603 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32385 ok32385)
