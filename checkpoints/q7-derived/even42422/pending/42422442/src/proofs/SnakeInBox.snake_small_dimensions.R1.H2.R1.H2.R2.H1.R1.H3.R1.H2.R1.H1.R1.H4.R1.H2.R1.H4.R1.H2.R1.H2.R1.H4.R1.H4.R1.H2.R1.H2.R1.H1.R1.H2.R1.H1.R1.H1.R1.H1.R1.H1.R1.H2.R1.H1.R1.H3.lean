import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 972854491231944716) (lf 57349)) (node (lf 10773132750418740527108) (lf 94567664304172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047669808) (lf 864785691555921964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 2056240) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3391869) (lf 7674728322658879438870) (lf 11476770955)) (node (lf 59926672416805) (lf 7084360455804573614104) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656485138570) (lf 116560312827956) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 107213927809068) (lf 129756868477016) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 85767007830044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 137998104625160) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 1062958374113345606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 123151745384515) (lf 8560181064089500958776) (lf 13745439023113)) (node (lf 7084382990303170461848) (lf 117658348077086) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311374647448) (lf 747682759824424974) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244301) (lf 16375513096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 140747018207246) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 98965710815284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 810743595270570030) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 16846258284) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720901) (lf 9664299075) (lf 11140464678) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 963853888912998424) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 7896161326730020814902) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 129752774836272) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190661) (lf 94568939356204) (lf 17181884534) (lf 99516071190661)) (node (lf 31339772796967) (lf 864783498035593246) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 138001863180296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928128694) (lf 1130534362313244752) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118757524684948) (lf 774702708455473176) (lf 8560226106682844512324) (lf 118757524684948)) (node (lf 1548443) (lf 819754099502661684) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1107970730014720014) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 140749836845064) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 9932505108) (lf 13221666949)) (node (lf 127005338427527) (lf 1179720) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 95662746697774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1130504672546062372) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593105864873598986) (lf 954852741401444376) (lf 2097200) (lf 9961593105864873598986)) (node (lf 855780147877691534) (lf 86871887822876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 1008911876090347584) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 1130533261190987832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 107214061273134) (lf 8707800042780114944038) (lf 47832447000599)) (node (lf 135802102669479) (lf 95668115193886) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 138005219033096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693417238545760312) (lf 1130534363923857512) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10478164998020038606868) (lf 864776900026302492) (lf 9002947965552190685254) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 123156577386568) (lf 4362575901) (lf 4362575901)) (node (lf 761941) (lf 972862741596012564) (lf 761941) (lf 761941)) (node (lf 3391789) (lf 972891874627551240) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 1153056754470141972) (lf 13355835527)) (node (lf 127555698237604) (lf 8264843990133075312664) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933166964745) (lf 100067638165556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130538757407031332) (lf 1892455) (lf 1892455))) (node (node (lf 9731948684) (lf 774708756708950046) (lf 17181474884) (lf 9731948684)) (node (lf 92487031301390908245950482) (lf 7084333436405832597532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 15033172040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1062957274601717828) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879239) (lf 12214362166) (lf 1062963868517138480) (lf 118207768879239)) (node (lf 4362543159) (lf 105563719991326) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 1130517865075179532) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 76969035268104) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 94569275457580) (lf 1153040265822011472) (lf 855771350710796430)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 140753326931976) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 8707836057283482812428) (lf 1106053)) (node (lf 99517413531813) (lf 810743600102408238) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 94563100852268) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 13154607172) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 8707800033984021921814) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 7822239225953552613400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 864791188845625398) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509573) (lf 11275624524) (lf 17181638744) (lf 46731190509573)) (node (lf 103916265447573) (lf 963856087936237596) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 137998641561608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416484532) (lf 1098987171132375110) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 48929945346057) (lf 117653516173379) (lf 9076770962947600744504) (lf 48929945346057)) (node (lf 864792845495894168) (lf 94569274867756) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761939) (lf 882790748645785614) (lf 761939) (lf 761939)) (node (lf 3195157) (lf 936839987327189000) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 9076626824669780443150) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 100065222393910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 7084369475098456277038) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 16846323828) (lf 1892547) (lf 1892547))) (node (node (lf 702640716170477700) (lf 123154966773827) (lf 134151559610406) (lf 702640716170477700)) (node (lf 61026184060971) (lf 116558433779736) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 123157516910646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742765) (lf 134150821412912) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 954857689941966892) (lf 972867685371478052) (lf 117108525670533)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 138002668584968) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 1130538760359821392) (lf 7986913385) (lf 7986913385))) (node (node (lf 118759605084308) (lf 864774701003046936) (lf 9076734940747651481668) (lf 118759605084308)) (node (lf 1564827) (lf 1008905283852566580) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130485979774369812) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 1044942872669356040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 118757188632596) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 123154966773838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661100425350) (lf 963865983540887598) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 92369916755996) (lf 118759604551736) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 92369446338588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 17248936169) (lf 1130537659237564472) (lf 17248936169) (lf 17248936169))) (node (node (lf 47830836371463) (lf 11678277678) (lf 1153052357631524902) (lf 47830836371463)) (node (lf 135801968320663) (lf 810734799580200990) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790460) (lf 1130538761970434152) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 846763051944411276) (lf 10470162460) (lf 9002983994349209714758) (lf 846763051944411276)) (node (lf 499765) (lf 123156577386574) (lf 499765) (lf 499765)) (node (lf 761885) (lf 1071941933398343700) (lf 761885) (lf 761885)) (node (lf 3178801) (lf 1098992666072973320) (lf 3178801) (lf 3178801)))) (node (node (node (lf 891803995751956615) (lf 3162479) (lf 108861718052886) (lf 891803995751956615)) (node (lf 11745468587) (lf 810740302104395800) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535))) (node (node (lf 13959831692) (lf 810734798842003486) (lf 129755660517446) (lf 13959831692)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 14227767372) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 1098986071620747332) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 12886237248) (lf 140751984590896) (lf 118209782145171)) (node (lf 3825639449) (lf 10603790366) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1130531059214909452) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 882787994900283400) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 11275468872) (lf 8707908156658962727000) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 7822230229749414133804) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 90169349013516) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 9529851918) (lf 1597573)) (node (lf 125906229469349) (lf 95667175915566) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 11543347244) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 13959913552) (lf 843877) (lf 843877))) (node (node (lf 42333143932933) (lf 85771571191836) (lf 1153055655092715542) (lf 42333143932933)) (node (lf 103915460010125) (lf 7822284261949826400280) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 107762541953072) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 783720897659125804) (lf 134156257230956) (lf 99516071190675)) (node (lf 134702322458773) (lf 10469621788) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 90170355646472) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 140750777180230) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846101) (lf 14227767363) (lf 1153055657374416952) (lf 48932092846101)) (node (lf 499739) (lf 1008900885806055468) (lf 499739) (lf 499739)) (node (lf 778315) (lf 972862741193359374) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 129749620228104) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 9076770939857856561166) (lf 4630618117)) (node (lf 100617059377319) (lf 12214992950) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 2097179) (lf 1990819) (lf 1990819))) (node (node (lf 774704907479523460) (lf 734173610880778264) (lf 13153894448) (lf 774704907479523460)) (node (lf 25841409253391) (lf 6346391615862070296604) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 963875879145504832) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726061) (lf 882806692436803640) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822122132367603810436) (lf 11544059948) (lf 1153055656032239652) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 774706002561171486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 138004279394312) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 1130533263338471512) (lf 7986815033) (lf 7986815033))) (node (node (lf 221203) (lf 963853892805378072) (lf 9002983993249698086980) (lf 221203)) (node (lf 2056371) (lf 954863187835650102) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130493676355878932) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 1107993268392067080) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 134150351650836) (lf 1543626759)) (node (lf 128104447402149) (lf 14362476630) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 11677581358) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1130531060825522212) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 810737553593761820) (lf 17181376568) (lf 96217938911367)) (node (lf 167129056133164) (lf 6420241642551826022428) (lf 167129056133164) (lf 167129056133164)) (node (lf 16309182611) (lf 116553870311496) (lf 16309182611) (lf 16309182611)) (node (lf 15906709713) (lf 891820488761327684) (lf 15906709713) (lf 15906709713))) (node (node (lf 84023517546408279848181766) (lf 98961147322420) (lf 140749836845104) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 819741998834958366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1130493675819008012) (lf 5973401685) (lf 5973401685)) (node (lf 17248821441) (lf 1130537662727225452) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 810734804009386014) (lf 1153049061244076102) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1008923975550238806) (lf 12953559221) (lf 12953559221)) (node (lf 123160135106716) (lf 16845553686) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309875) (lf 1062968266563715080) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 134150485868566) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 6420241640352802766872) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 98961281613876) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130512369261789222) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 86866519416862) (lf 118761215164496) (lf 12013707411)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 14227767374) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 140750642962500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 13086851144) (lf 140753863868464) (lf 118209782145159)) (node (lf 101717107974297) (lf 10603823134) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 1098963530625744908) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 11006148616) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 123156577779808) (lf 1153055659521900632) (lf 417827)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 1130537656955863062) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178821) (lf 129751768203276) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 7969741115451901263886) (lf 1597575)) (node (lf 6641602578041397330052) (lf 11678122030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 16846094424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797121271134789636) (lf 95668451541038) (lf 129753378816036) (lf 9887797121271134789636)) (node (lf 1062952877763674276) (lf 1008889885857742872) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 12214435894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 114359611818032) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 864785690750451747) (lf 135255903092846) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 117658213859356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 16844718088) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 1044949473161969744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507029) (lf 15033172035) (lf 9002902928456405270596) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 95668786544686) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 891813885987192840) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 9076897040647423164430) (lf 10000375941)) (node (lf 127005875314855) (lf 1008911879311720512) (lf 127005875314855) (lf 127005875314855)) (node (lf 125357547602052) (lf 7822284274044454305838) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 1130494776941264932) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863536647) (lf 810737553325326360) (lf 15838576688) (lf 43433863536647)) (node (lf 91277957943850287122169870) (lf 711654508132024348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010252525640) (lf 963875879145537600) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 61029808201775) (lf 936849887965347896) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7822230220957885309060) (lf 107214061240366) (lf 7674728331454972461094) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 138004682096648) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852466233) (lf 1130538760896692312) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 774704907478728732) (lf 1153049061109858372) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1008911880922333248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 1044943972181000200) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 8707800032884510294036) (lf 4764917767)) (node (lf 1044936279962468516) (lf 6346382606463792283672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130534359360454692) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908618) (lf 954852741669879836) (lf 127556503011396) (lf 783713206245908618)) (node (lf 1466419) (lf 774704903049543708) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 639048) (lf 64327135158293) (lf 64327135158293)) (node (lf 130857723298000) (lf 972885282054144068) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 87421443301511) (lf 12080144436) (lf 140750642249776) (lf 87421443301511)) (node (lf 35737953558581) (lf 864777994974527518) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 882790748511567884) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 1130538762373087342) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 86871082893342) (lf 1153055658313941062) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 7084333445201925619756) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 85222217875478) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 1062977062656868360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3539321) (lf 7969822184643240591382) (lf 1006739467)) (node (lf 26941055131685) (lf 6715398552731947221016) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1130522264866586662) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 134154378182736) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 7822284264148849655836) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 972886381565771846) (lf 958549) (lf 958549))) (node (node (lf 7896026202252887867526) (lf 5235114019) (lf 9002893914660080746552) (lf 7896026202252887867526)) (node (lf 106115288703145) (lf 10603839518) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622493337) (lf 698140415144149006) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 13959299080) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 819749699845537836) (lf 1153055660595642472) (lf 1466531)) (node (lf 1581121) (lf 7896026213243641315372) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 11141341222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342661) (lf 7674584201973245181964) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 140746883989516) (lf 90119)) (node (lf 10773348923200854310916) (lf 954857688666898476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 7896071249239915102252) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345441489) (lf 12349300792) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 3416479) (lf 9002893895968383074326) (lf 13624254603)) (node (lf 59926672416781) (lf 8264952076524132401176) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 8265105214304626065460) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 98967322124340) (lf 130856380121176) (lf 29139004497941)) (node (lf 101716973740197) (lf 85767142047772) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 85221680726024) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 1130533262130511942) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301653) (lf 123158389325900) (lf 9076689898154307928120) (lf 31337759301653)) (node (lf 864792845495992488) (lf 123155906297886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123159866687640) (lf 85221681004558) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162383) (lf 16509747208) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7969822180245194080270) (lf 1089541)) (node (lf 1368103) (lf 954862086713409588) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 810743595539005486) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 15973179502) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 9664315459) (lf 107763280150566) (lf 95117487743109)) (node (lf 1433647) (lf 10201186328) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 116560447045686) (lf 61029271330887) (lf 61029271330887)) (node (lf 9224444023324234301610) (lf 138004547862576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 107213927055404) (lf 8781397866791225835556) (lf 117108257235077)) (node (lf 31339772796951) (lf 92369580556318) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 108862053597192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 1098992668690514000) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 783709907710230552) (lf 8707800059272789360708) (lf 972878684850667668)) (node (lf 2056381) (lf 864790095776448564) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 140747018035214) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 891820483057057800) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 101165002326036) (lf 13221798021)) (node (lf 127005875298439) (lf 116557896908876) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 954858784151896110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 882795697320525860) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593105864873598982) (lf 10939990040) (lf 107764488110136) (lf 9961593105864873598982)) (node (lf 1071961176664260774) (lf 783718704608559132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 12885540928) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 1071957876786708536) (lf 16040960233) (lf 16040960233))) (node (node (lf 30238650327059) (lf 963865988708352046) (lf 8781623047872106397734) (lf 30238650327059)) (node (lf 135802102669463) (lf 7084360459103108497438) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 17181138952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 1099005862830047336) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 85771571232796) (lf 9076734941847163109446) (lf 10478164998020038606860)) (node (lf 532541) (lf 1376328) (lf 532541) (lf 532541)) (node (lf 6241820701) (lf 1130522263658627092) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 1044949469739221000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 91269531746326) (lf 11208417415)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 864790089602433076) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 140748495478820) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237388) (lf 878296495940796446) (lf 114362497499206) (lf 114358941237388)) (node (lf 12282405043) (lf 783712101901647900) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 117653516173388) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 13087719478) (lf 140751447654448) (lf 118209782161559)) (node (lf 3825655833) (lf 86866519457822) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 972862741059141644) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 78068546912264) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 95668787085358) (lf 8707908152260916215888) (lf 999886538786652302)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 891797948437413910) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 140753461166088) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1153055654421626892) (lf 1138821)) (node (lf 95119098552453) (lf 819750799357165614) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 94563235069996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 16845930564) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3539325) (lf 1153040261929697302) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 8264961083723387158552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 864791189114060854) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 1107976778201088038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 1376419) (lf 134155988795496) (lf 46732801187861)) (node (lf 101716973625493) (lf 1008892084881031196) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 137998775795720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 1130537660177088582) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846103) (lf 639043) (lf 1153040264211398712) (lf 48932092846103)) (node (lf 864792845361676440) (lf 94569274900524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 891797947900542990) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 107756703318024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1153030365788028942) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 100065222426678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 819750794927980590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 16509747227) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 1335440) (lf 135251071254566) (lf 774698310208405636)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 105558217130048) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693645) (lf 138005084799024) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136348821) (lf 954857684640227372) (lf 8707755005684329529380) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 6715389548831227346974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 118757658394632) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 140751448268880) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269787) (lf 83572547977240) (lf 1153035866970128452) (lf 1269787)) (node (lf 2056383) (lf 12080971828) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 9932333076) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 1062957271447273480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 127553281785876) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 1179726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 126457193447558) (lf 11677564974) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906709733) (lf 972867689868099620) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 127555697705016) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 954855490448949276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 16040927441) (lf 1130538758749208632) (lf 16040927441) (lf 16040927441))) (node (node (lf 47832447049751) (lf 11677491246) (lf 9076897053841562697766) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7822230222052832739358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 698140415009931276) (lf 1777753) (lf 1777753)) (node (lf 208914994659388) (lf 140753058881640) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 990878240020267148) (lf 92369581113374) (lf 9076770970644182138950) (lf 990878240020267148)) (node (lf 4094009373) (lf 1376334) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 1107999865461932040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3244399) (lf 118757322850326) (lf 1188963496369373188)) (node (lf 11611234443) (lf 819747501359153176) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 98961147363380) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 882796796832153638) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 134153707094086) (lf 1543675923)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 14362001484) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 12885450816) (lf 140753058463792) (lf 100615985488007)) (node (lf 4362543129) (lf 86866653708318) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 1062934733606715404) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 891795194289242120) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 11275468876) (lf 9076843038133824847960) (lf 303139)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 53332555800657) (lf 1130531059885998102) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506497) (lf 9395634188) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 130851414065166) (lf 1138823)) (node (lf 99517413499013) (lf 95667175931950) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 963864884029276204) (lf 140750441906360) (lf 140750441906360)) (node (lf 876645) (lf 16846028880) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 11275624592) (lf 1153056754604359702) (lf 42334217805837)) (node (lf 130304812884133) (lf 8265006119719660945432) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 100060793208886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 138001863180336) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 135255768875116) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 8265096193911231774748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 137999715434504) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 140754334302278) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846089) (lf 14362001443) (lf 1153056756886061112) (lf 48932092846089)) (node (lf 516147) (lf 11544100908) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1044920335231418382) (lf 778267) (lf 778267)) (node (lf 3522841) (lf 130849266073608) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 9076842997451894620174) (lf 2483200005)) (node (lf 96218610196615) (lf 105562780532800) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 100067235512366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 2097307) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 92369916723224) (lf 13288128560) (lf 1171471)) (node (lf 34637770711055) (lf 6641539521041959993372) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 12885491776) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 1130511270958104632) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309074) (lf 11543273516) (lf 936839987327270950) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 7822194193255813709854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 129752774836232) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 1071975468972752984) (lf 7986683961) (lf 7986683961))) (node (node (lf 221195) (lf 10201727000) (lf 1153040265016705092) (lf 221195)) (node (lf 1400987) (lf 963870387090407478) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 747682760227078164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 140750642249736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 135249863294996) (lf 2617368583)) (node (lf 128105521160359) (lf 15033565280) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 7896161322331974303790) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 85766739353628) (lf 108864805060676) (lf 6420178585566483398790)) (node (lf 1369129474381430828) (lf 6641602571436743295004) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8929188018558074372242) (lf 117653516157000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919761) (lf 1130512371275055172) (lf 17248919761) (lf 17248919761))) (node (node (lf 87421443301523) (lf 954862087988478004) (lf 891820483057057840) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 747682759690207244) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248813248) (lf 1099009161364930670) (lf 17248813248) (lf 17248813248))) (node (node (lf 1302559) (lf 819742003264143390) (lf 1153051260267364422) (lf 1302559)) (node (lf 12953559213) (lf 14362673238) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 738675561106538518) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1098997064119549960) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188989885655097350) (lf 3252619) (lf 135249997512726) (lf 1188989885655097350)) (node (lf 15771984011) (lf 774702704026288152) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 954862082686812212) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 936839992360697894) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 86866653634590) (lf 127557308317776) (lf 14161191059)) (node (lf 31339638579221) (lf 100066027552796) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007239381) (lf 14362001486) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 140754334285892) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 1335368) (lf 7305793459875714990136) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 954849988058923038) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509781) (lf 1107970729880502284) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 12348489736) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 1376400) (lf 1153056759033544792) (lf 1351843)) (node (lf 12819292319) (lf 819749695282135084) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 140747891458070) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195205) (lf 135249326424076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1153012773601722382) (lf 1204363)) (node (lf 8412526040113757855906) (lf 819754097892048948) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 15570526312) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 98966986424372) (lf 134151425392676) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 10201137176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 963870381587415094) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 138002668585008) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 878307491996762156) (lf 17181818990) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 123155772080156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 101165472088072) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 1130531063778312272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007063) (lf 702645114417414168) (lf 9076689904751377694788) (lf 119309428007063)) (node (lf 1564861) (lf 963865989043896366) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 936849882931986440) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 1153056754067488782) (lf 11074117765)) (node (lf 127004935774343) (lf 12886081600) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276495052932) (lf 8265006131814288850990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 90170355744804) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863667727) (lf 819738698689306648) (lf 15972810800) (lf 43433863667727)) (node (lf 96218744414351) (lf 711654508266242076) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060552) (lf 1008911876090331200) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503516619794991923246) (lf 1130517868027969592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 95662612267043) (lf 1153029267886997542) (lf 1237015)) (node (lf 105015777091751) (lf 6641611579735509680158) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 134150821412872) (lf 122609976533143) (lf 122609976533143)) (node (lf 7047159865) (lf 1062977065811017832) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 783712106733486108) (lf 1153051260133146692) (lf 1269899)) (node (lf 1548349) (lf 12886278208) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 1130511268542185492) (lf 794717) (lf 794717)) (node (lf 3326247) (lf 1098987168514752520) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 9002983966861419020308) (lf 4765048839)) (node (lf 127554691580068) (lf 6420169582758764707864) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908614) (lf 954848888547205148) (lf 129755526299716) (lf 783713206245908614)) (node (lf 3691421747) (lf 7822194192156302082076) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 1008922871206674504) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753462198480) (lf 1130522266879852612) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 100615985504407) (lf 107214598111286) (lf 936857579513495600) (lf 100615985504407)) (node (lf 31339772813337) (lf 7822284265248361283614) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 891797947766325260) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 1130538762775740532) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399822) (lf 954849992085504030) (lf 1153056757825585222) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 783720897994670124) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 137998776008726) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 1108013059601661960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033287691) (lf 3187075) (lf 9076626829067826954262) (lf 5033287691)) (node (lf 59926672416811) (lf 7822203197156533583896) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181295691) (lf 1008905279020580916) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 10940039198) (lf 135253889826896) (lf 1220629)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 123159664394326) (lf 134704738771093) (lf 134704738771093)) (node (lf 958517) (lf 1130522267014070342) (lf 958517) (lf 958517))) (node (node (lf 7896026205551489900678) (lf 116559171977292) (lf 1153029269094957112) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 7896161313535881281566) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687700) (lf 10403037198) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391755) (lf 14496235528) (lf 3391755) (lf 3391755))) (node (node (lf 1351717) (lf 864785696119324716) (lf 1153056760107286632) (lf 1351717)) (node (lf 11806208975238779568176) (lf 8264961094718503436332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490649) (lf 16845684774) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162439) (lf 7969732107153134878732) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3375437) (lf 8707754992490189996044) (lf 155655)) (node (lf 10773348927598900822020) (lf 1008900884195442732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 16845832248) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476787339) (lf 3441021) (lf 7674737329858134196246) (lf 11476787339)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 117659824472116) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 100066832859171) (lf 134154915053656) (lf 46731190542357)) (node (lf 101716973740181) (lf 10469572636) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 137998238859272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 1071965573368102982) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48929945346069) (lf 1335372) (lf 1153030368606601272) (lf 48929945346069)) (node (lf 864792845495992472) (lf 783720904437121068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866671256) (lf 137998239137806) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244303) (lf 2097160) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8560117990604973473806) (lf 872488965)) (node (lf 30239724199943) (lf 12080775220) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 116557896908867) (lf 118758396592166) (lf 95118293082253)) (node (lf 26941189349415) (lf 7896161310237346398232) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 8265105215404137693238) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 130852286480432) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 94568939372588) (lf 1153012775078117412) (lf 117110136316053)) (node (lf 31339772698647) (lf 954855490583167006) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 138001997414408) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 1130537660848177232) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684850667668) (lf 810731505474502680) (lf 8781587035567761784900) (lf 972878684850667668)) (node (lf 1564851) (lf 98967321378868) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 140747891392526) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 936856480001851400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882795696851353733) (lf 3375457) (lf 108861583835156) (lf 882795696851353733)) (node (lf 6715398561535624495238) (lf 1179724) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044231) (lf 1008901980485648430) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 1130511269615927332) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 10201096216) (lf 108863999754296) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 819747501627588636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 7896161332227578953792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248936173) (lf 1130534360702631992) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830836371475) (lf 1008901984982138926) (lf 1153040263003439142) (lf 47830836371475)) (node (lf 135801968418983) (lf 810734799177547806) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 17181925384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 1130537662458789992) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 85771571281948) (lf 1153035867104346182) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 123156577386572) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 1044920335634071572) (lf 761933) (lf 761933)) (node (lf 3506477) (lf 1062963868517138440) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 10066722838) (lf 13355901063)) (node (lf 3154485291) (lf 7895918115857467949080) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 7822284277342989189172) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 91269867372582) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358941237388) (lf 783715955963707422) (lf 118760544075846) (lf 114358941237388)) (node (lf 12148170899) (lf 783712102304301084) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 639052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 1071964473856475204) (lf 7852679251) (lf 7852679251))) (node (node (lf 100615985488019) (lf 105558351282211) (lf 1062968266563715120) (lf 100615985488019)) (node (lf 35737953542169) (lf 86866653675550) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 1130522263121756172) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 9932275720) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 98967321968692) (lf 9076843033735778336848) (lf 999903581552459926)) (node (lf 4228309039) (lf 810742496027377708) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 936833944711200790) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 140753863868424) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 82472901722126) (lf 1204357)) (node (lf 125905692598437) (lf 864786795630952494) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 11543314476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 13288824902) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 24740957888523) (lf 3383707) (lf 1153049058022850582) (lf 24740957888523)) (node (lf 95119232770189) (lf 100065759117336) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 864791189248278582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 783720896249823267) (lf 135255500439656) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 10469605404) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1269768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705476960436) (lf 1107994370387132486) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 31337759285257) (lf 1008922871206674499) (lf 1153051259327840312) (lf 31337759285257)) (node (lf 516157) (lf 94569274916908) (lf 516157) (lf 516157)) (node (lf 761883) (lf 936833944174329870) (lf 761883) (lf 761883)) (node (lf 3162391) (lf 108856349163528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 8560262105793049591822) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 954863186225037366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 7822239238048180518958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891))) (node (node (lf 774704907479523466) (lf 1179715) (lf 17181229094) (lf 774704907479523466)) (node (lf 61026184060967) (lf 117657945423896) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 105558351347776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 135250333057072) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283269) (lf 1008900880973979692) (lf 1153030367264423972) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 7084324430306089467934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 138003205521416) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913337) (lf 1044953871208480856) (lf 7986913337) (lf 7986913337))) (node (node (lf 237595) (lf 83572548026392) (lf 8560262135479863541828) (lf 237595)) (node (lf 1466539) (lf 864791195288076342) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 1071964470836232200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 129752305074196) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1008922874427998292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 963865983540903982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1130522264732368932) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 134152767569976) (lf 96217938927759)) (node (lf 35737416622125) (lf 1008898685977493532) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 123158187999296) (lf 16309215443) (lf 16309215443)) (node (lf 17248936145) (lf 140749837656120) (lf 17248936145) (lf 17248936145))) (node (node (lf 84023517546408279848181778) (lf 13087653934) (lf 1153055656166457382) (lf 84023517546408279848181778)) (node (lf 9076653869361651925158) (lf 8264952079822667284510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 10403020812) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914457788476) (lf 1071986464089030764) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 990895282651873428) (lf 774706006990356510) (lf 1153040265150922822) (lf 990895282651873428)) (node (lf 499757) (lf 1008922876038611028) (lf 499757) (lf 499757)) (node (lf 15101304989) (lf 1130538756333289492) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 140751447654408) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 127553416003606) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 864783497632940056) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 954862082686779444) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751))) (node (node (lf 82814444134824463330082835) (lf 86866250981406) (lf 135253218738246) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 819740899323330588) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 15033172044) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 1107993270875504708) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 5100863523) (lf 1071986461069115440) (lf 118208171532423)) (node (lf 106115288719541) (lf 954849988058906654) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 1130533258238197772) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 936831191234035720) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 11275468878) (lf 1153049062452035672) (lf 319523)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 1071941933532561430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 107761535320076) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 135249460641806) (lf 1204359)) (node (lf 125906229502117) (lf 954858788178526254) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 11543363628) (lf 565315) (lf 565315)) (node (lf 827427) (lf 14496235547) (lf 827427) (lf 827427))) (node (node (lf 9887652997285959254020) (lf 94568939913260) (lf 11006246948) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 12214403126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 108862053597232) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 17181802604) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 116558702215196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 137999849668616) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 972891879123910736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560988180) (lf 14362632278) (lf 7969885260326791331908) (lf 10330573028832560988180)) (node (lf 516123) (lf 819750800967778350) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 1130531059349127182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375389) (lf 17180262408) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 1153049057485979662) (lf 4630683653)) (node (lf 127005338443943) (lf 105562780581952) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358554259650) (lf 864786790799114286) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876069) (lf 2097403) (lf 1876069) (lf 1876069))) (node (node (lf 43433863536651) (lf 774708756306296856) (lf 13959299120) (lf 43433863536651)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 105558351380544) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307833233580) (lf 891813891691561016) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230218758660702340) (lf 864786790262095907) (lf 972868784883105830) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 7895981169550786134046) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 138004547862536) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597337) (lf 1130534362850115672) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286299) (lf 711654512695427100) (lf 8707908145663846449220) (lf 1286299)) (node (lf 2056363) (lf 1008906383364194358) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 828747553519894548) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 936857579513495560) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 17181081620) (lf 4764852231)) (node (lf 128105521160357) (lf 5829873772398985314328) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 116559910174766) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130533259848810532) (lf 15906676933) (lf 15906676933))) (node (node (lf 711647915559436422) (lf 85767007789084) (lf 114362363281476) (lf 711647915559436422)) (node (lf 167130062790702) (lf 7084324429206577840156) (lf 167130062790702) (lf 167130062790702)) (node (lf 1744981) (lf 622664) (lf 1744981) (lf 1744981)) (node (lf 17248886993) (lf 936856485035114564) (lf 17248886993) (lf 17248886993))) (node (node (lf 100615582834835) (lf 1008905279020490804) (lf 936856480001851440) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 85221546786828) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 1130537662861443182) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850382935736334) (lf 864777999537930270) (lf 1153052359779008582) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 15033761888) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1130493676490096662) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 1108004263508508680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188989885655097348) (lf 3424633) (lf 17181098006) (lf 1188989885655097348)) (node (lf 8633859947400709554314) (lf 94568200896536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1008905279020564532) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 954852741804097566) (lf 129756331606096) (lf 12013723795)) (node (lf 29140480991253) (lf 864776895462899740) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237781) (lf 15033172046) (lf 121510599237781) (lf 121510599237781)) (node (lf 958579) (lf 936857584546742342) (lf 958579) (lf 958579))) (node (node (lf 7895918115861830975622) (lf 589891) (lf 7674728341350577111096) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 963857187447881758) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764505) (lf 140747891376140) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260681) (lf 13153894408) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 783720902826508332) (lf 1153051262549065832) (lf 1368227)) (node (lf 12819226783) (lf 819749695416352812) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 11007123492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 17181016076) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 936826793187737614) (lf 1335435)) (node (lf 8412490009117514285188) (lf 864790094165835828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 16846225512) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 9664299043) (lf 135250937036836) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 963853888912982040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 1008906378532208694) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 138003205521456) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339658901) (lf 94568939323436) (lf 135256305746036) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 774711505488019486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 138001057775624) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 1130533262801600592) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 711652313672171544) (lf 1153030369411907652) (lf 119309428007061)) (node (lf 1548467) (lf 1008901985317683246) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 972878680487821320) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 82473304375316) (lf 13221601413)) (node (lf 100617059360903) (lf 9664315464) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 137999715532836) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448981879698046982) (lf 819744752580083736) (lf 16375513136) (lf 9961448981879698046982)) (node (lf 131403384971407) (lf 7822131141761518780444) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206673) (lf 12885524544) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 1130522266074546232) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 95668450983982) (lf 7674737338654227218470) (lf 30238650343447)) (node (lf 135802505339063) (lf 7084333437505344225310) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 138005084798984) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1130533264412213352) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286173) (lf 810733704497758236) (lf 1153055658179723332) (lf 1286173)) (node (lf 4362575925) (lf 11274911816) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 891797948303196180) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 1107994367903711240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 1153040261795479572) (lf 10134610055)) (node (lf 1044936279962468516) (lf 6715317487938654404632) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 7084369478396991160372) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130537657895387172) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 10940022812) (lf 134153572876356) (lf 783713206178758790)) (node (lf 3557187603) (lf 94568469331996) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 14227767368) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753462165712) (lf 1044942876092203076) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 118208171548823) (lf 954863182198366262) (lf 1062958370958917680) (lf 118208171548823)) (node (lf 3825655861) (lf 7896071241543333707806) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 1130512367516958732) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227907) (lf 140753864188020) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572064459407374) (lf 1008893187614048286) (lf 8560262142076933308496) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 783720898263105580) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1130504671606538262) (lf 6376054815) (lf 6376054815)) (node (lf 3522871) (lf 140753058463752) (lf 3522871) (lf 3522871)))) (node (node (node (lf 80396297311661228071944203) (lf 3219847) (lf 1153022669743390742) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 95667712540696) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214667) (lf 12080234548) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496403) (lf 10603749406) (lf 17181573200) (lf 15944596496403)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 138001057775643) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 1044943975603830854) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551422750854) (lf 116553870311491) (lf 7674737348549831868472) (lf 7896026205551422750854)) (node (lf 101716973658265) (lf 116558836432926) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905638552) (lf 738675560569667598) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178765) (lf 15570108424) (lf 3178765) (lf 3178765))) (node (node (lf 29140078338053) (lf 94567664255020) (lf 1153056760912593012) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 100067101294636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 393243) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211591) (lf 891789696731316236) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 8707800028486463782924) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 11543904300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 105564659515436) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714764496) (lf 13153894427) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624270987) (lf 3473789) (lf 8560181045397803286550) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 7084369463003828371480) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 123157382692916) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 11275624520) (lf 135254426697816) (lf 46732801155093)) (node (lf 103916265447589) (lf 85767142080540) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 85222083428360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615604) (lf 1130534361642156102) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301641) (lf 622659) (lf 9002947957855609290808) (lf 31337759301641)) (node (lf 833265998702641304) (lf 810742502201393196) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778333) (lf 828747553117241358) (lf 778333) (lf 778333)) (node (lf 3522835) (lf 91262686642184) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 9002839848374808018958) (lf 1409359877)) (node (lf 56628540203047) (lf 864791193677463606) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 16375832692) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 123154966773795) (lf 130853024677926) (lf 95118293049477)) (node (lf 26941189349391) (lf 8265096191712208519192) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 117659958689846) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742797) (lf 138004682096688) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 107213927071788) (lf 891802890870849572) (lf 99516339626117)) (node (lf 65424767508519) (lf 11275583518) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 114359611817992) (lf 135804250415315) (lf 135804250415315)) (node (lf 1112522164304265398) (lf 1107999867945271376) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118759605084310) (lf 819738704729260056) (lf 9002947964452679057476) (lf 118759605084310)) (node (lf 1564843) (lf 954862088324022324) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 698140415546802196) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 972885277557686280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3408225) (lf 114359142055956) (lf 1105927)) (node (lf 8486322024707362447522) (lf 116557896908878) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 126458200121538) (lf 11677532206) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 13087473688) (lf 114361557975096) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 864783497901375516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 16040960209) (lf 1098979474550980664) (lf 16040960209) (lf 16040960209))) (node (node (lf 47832446984211) (lf 1008901980485607470) (lf 1153049059096592422) (lf 47832446984211)) (node (lf 135801968418967) (lf 810734799445983262) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 698136016963354636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790492) (lf 1108013062084804712) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 103914386137229) (lf 954848892573876252) (lf 8560262136579375169606) (lf 103914386137229)) (node (lf 4094074909) (lf 1376332) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1130531059751780372) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 1071971067906097160) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 101165136543766) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 86871619387416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 8265006135112823734324) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 137999849750566) (lf 7047274567) (lf 7047274567))) (node (node (lf 13959831694) (lf 810737553727979550) (lf 127556637229126) (lf 13959831694)) (node (lf 16308936883) (lf 95667980976156) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 963886874261880908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 1071975465952673840) (lf 118208171532435)) (node (lf 4362543157) (lf 954849988058873886) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1044920335097200652) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 10066509832) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 105564391735360) (lf 1153055658985029712) (lf 999903581552459918)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 123160269340830) (lf 1130522263792844822) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408193) (lf 140753998102536) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 91268994875406) (lf 1335429)) (node (lf 99517145063557) (lf 95667175882798) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 94563235102764) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214430691536) (lf 16845946950) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 42333143932939) (lf 89620399390744) (lf 9076897045045469675542) (lf 42333143932939)) (node (lf 130303739125925) (lf 864774696573861912) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 138001057775664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 17181769832) (lf 86321931657363)) (node (lf 134702591025301) (lf 963856087936253980) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 2056200) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130538759688732742) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 14228414548) (lf 9076897063737167347768) (lf 48929945329673)) (node (lf 499763) (lf 963864889532268588) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1130517865209397262) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 114354578391048) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 8781623034677966864398) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1008906381753581622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 7896026214343152943150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 16846340214) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 734172511369134104) (lf 12348489776) (lf 774704907278172292)) (node (lf 61026184060943) (lf 123155503644696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 954868679756546112) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 138005219033136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6641530511650192507012) (lf 11543085091) (lf 8707836070477622345764) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 774706002426953758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 127553751547912) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 1130531064315183192) (lf 7986815065) (lf 7986815065))) (node (node (lf 253979) (lf 954846693550620696) (lf 8707836088069808390212) (lf 253979)) (node (lf 1466523) (lf 100066833006646) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 738675560972320788) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 1098986069003108360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 130851816718356) (lf 4764803079)) (node (lf 101716168335525) (lf 14228258900) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 878297595318222876) (lf 135252279214136) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 11275567132) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 5235114056) (lf 14430134419) (lf 14430134419)) (node (lf 17248919785) (lf 140754334187576) (lf 17248919785) (lf 17248919785))) (node (node (lf 84023517546404981246148614) (lf 819754099167117364) (lf 1153056755678101542) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 1130534364192292972) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990895282651873420) (lf 783713206245113886) (lf 9076843028238220197958) (lf 990895282651873420)) (node (lf 499741) (lf 14228455508) (lf 499741) (lf 499741)) (node (lf 14832803997) (lf 10403102742) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 1044953867785797640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188989884648439812) (lf 3342703) (lf 129752439291926) (lf 1188989884648439812)) (node (lf 11745452171) (lf 11275534360) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 12080185396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 891803996086911014) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 89620801486878) (lf 17181491270) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 7822239228152575868956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 963886874261880910) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1130538759554515012) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 10939367496) (lf 140753461166128) (lf 118209782210711)) (node (lf 101717107974313) (lf 963857187447865374) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288921) (lf 1071941932861472780) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 972859988789870600) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 116559508013140) (lf 9076897081329353392216) (lf 352291)) (node (lf 12953575583) (lf 98967589650476) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 1098963531296833558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 114358605185036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 17181032462) (lf 1335431)) (node (lf 125906229436549) (lf 1008901983707070510) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 7896161321232462676012) (lf 581699) (lf 581699)) (node (lf 843843) (lf 14496784472) (lf 843843) (lf 843843))) (node (node (lf 9887797121270128132100) (lf 94567664214060) (lf 114360215797796) (lf 9887797121270128132100)) (node (lf 846771849111306380) (lf 963853888912949272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 963870381587398710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 138001997414448) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 134156391448686) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 10402267144) (lf 65426915254295) (lf 65426915254295)) (node (lf 65427854778423) (lf 1130522267685158992) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101715094462613) (lf 14362001475) (lf 8560181070686570725444) (lf 101715094462613)) (node (lf 417835) (lf 95668786495534) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1062927584632987662) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 882806686598234120) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1153052356020912142) (lf 4630814725)) (node (lf 100616656707719) (lf 954868683783176256) (lf 100616656707719) (lf 100616656707719)) (node (lf 116561454579844) (lf 864786791067549742) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315726437) (lf 747687708499165220) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 783715955561054232) (lf 14496235568) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 711654507863588892) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 954868679756578880) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 95668450951214) (lf 140748628820006) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 8264916051025648255006) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 130852286480392) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597305) (lf 1130537661385048152) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 92369446895644) (lf 9076843027138708570180) (lf 1302683)) (node (lf 2056347) (lf 12215189558) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 972886377069330440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 8560181044298291658772) (lf 2617434119)) (node (lf 101166412513444) (lf 756690509505986584) (lf 101166412513444) (lf 101166412513444)) (node (lf 40136939708425) (lf 8265105211006091182126) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1071946881670430756) (lf 15906676901) (lf 15906676901))) (node (node (lf 783705509597364358) (lf 85767142006812) (lf 118760409858116) (lf 783705509597364358)) (node (lf 167130062790700) (lf 774704902915325980) (lf 167130062790700) (lf 167130062790700)) (node (lf 64327135158341) (lf 117653516173384) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753462198504) (lf 1130517868833275972) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 118207768879251) (lf 12080930868) (lf 972885277557686320) (lf 118207768879251)) (node (lf 1515577) (lf 864777994706092062) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 828747552983023628) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 1108016360619688046) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 86871082860574) (lf 9076897071433748742214) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 747682760361295894) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 140751984590856) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3449251) (lf 7305739397988488773654) (lf 1138699)) (node (lf 1417261) (lf 6641611576436974796824) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 12080218164) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 972868789379727398) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 954849988058832926) (lf 130855843250256) (lf 14161207443)) (node (lf 31339638464533) (lf 864776895597117468) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 117661971955796) (lf 134704738771141) (lf 134704738771141)) (node (lf 958565) (lf 1130517868967493702) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900690) (lf 1597512) (lf 8560172056890246201400) (lf 7896026205551489900690)) (node (lf 101717107875993) (lf 1008893184392675358) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 698139315632504846) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 13288128520) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 810742500590780460) (lf 1153052362060709992) (lf 1400995)) (node (lf 864796144030826654) (lf 7822239236948668891180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401323098192) (lf 16845668388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293509) (lf 7305649320498383061004) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3195219) (lf 972855590743572494) (lf 1335443)) (node (lf 8412526037914533249156) (lf 98965710766132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 10939924556) (lf 17181212708) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 10201169944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 12214452278) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 127553751547952) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525703317) (lf 107213927022636) (lf 17181868148) (lf 117108525703317)) (node (lf 1499191) (lf 819747501761806366) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 107762541953032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259766) (lf 1071971070926241872) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101165338640532) (lf 92369178460184) (lf 7969930296323065118788) (lf 101165338640532)) (node (lf 1548459) (lf 11678318638) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1098963530759962638) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 1044936275599491080) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 91269397528596) (lf 11074183301)) (node (lf 127005875364007) (lf 116557896908872) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 95662612480046) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 828752501791981604) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961593105863866925062) (lf 83567716098072) (lf 16509747248) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097808) (lf 963875879145553984) (lf 15034097808) (lf 15034097808)) (node (lf 16040911023) (lf 1130531062167699512) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 95662612439086) (lf 1153030367398641702) (lf 47830836387863)) (node (lf 101717107859607) (lf 8264925058224903012382) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 135250333057032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338057388088) (lf 1071984265065775208) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10478020865789331144716) (lf 819740903752515612) (lf 8781587036667273412678) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 117659019165768) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 936833944576983060) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 140750776483848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 1153055654958497812) (lf 11208351879)) (node (lf 127555698237606) (lf 702645109585575960) (lf 127555698237606) (lf 127555698237606)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 1107975678689460260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 10469531676) (lf 135253084520516) (lf 114908697059469)) (node (lf 7717953587) (lf 6641611578635998052380) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 14362001480) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753327947984) (lf 1130531062973005892) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 100615582834823) (lf 12215148598) (lf 140750776483888) (lf 100615582834823)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 936833944040112140) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 140753998405750) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 10604380190) (lf 9076770976141740277840) (lf 105014031999119)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 882790749182656534) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 1099008059235991560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 7305793441184017317910) (lf 9597722763)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 94569275613228) (lf 127557845188696) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 105563585773596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 85221546491912) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 1130531063107223622) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 123156241842252) (lf 7969885253729721565240) (lf 1253401)) (node (lf 106115288604825) (lf 8265105202209998159902) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905638552) (lf 1130493675953225742) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 15838576648) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 94567664287788) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702576) (lf 864785691287486508) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474265) (lf 1269808) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227975) (lf 936825693676109836) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p36201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa40128ff8a6e319c428e8442a6df217c9b6c07106a7210c3bb435186a20e941a9536b8c9a1a5296dc1eb25b54da638282e70e114d7e0f6935ea6cf07b4155822b017a4d963db878590e61e129b1c00d001205ca9b0c00902e94d7e33480570459111e20f8446863b01842254319863a0e7418c535d8b961784303527b80ce49ea9adc15d0bca150a9acc11f0b9e141a9abc52f088d05ee0bd9043031e43220bdc18d032641220bbc17b002a05da9aad11f213e0bf482a4f719eca3e0417e8f70a6a707cc01d8218a6a30f8c2ec92d2a69f4d3c82490c9030641aa9a7d34f2086062c81e534f83220614833470d81de04ba384c70d0c3e1c229a6c8870f8721c43e1534b839603bc90f42b984ca0ae29a4c65d04414d1e27885b2a68b1b9c38353438dce1964383534186360e1219cc33d06720ee299fc3f106954cf6077817490c31f8c430420383d600bc1428202a67704ac18b472580fe02aa390c7210c4e1c9291bc1b7246e16ca999c11726654ce60fa824d8d0e093299bc3ed2519183e1d382988c1b183c2cb860c8fb721dc3ed53358e2a2a32999c5cf08014cc638f871d06921502997c3430a81073e0da81cea65b178c303532b80fe02a2994c1bb036a02a2993c4c90de14c9603f80d4a64707dc1358020a603013c9805321a40a0dfc097531f87da102298ec0170c654c6e33a8441882e110298cc41700b6110a98bc2e307714c561d083b3052d4c4e0fa86830c654c46116930f81b61dba07bc0f70a52134a986c6fb0df2288a985c06f0f571eac984c87d0ee11f3643987cca60f1a3c115930581b6216a981c87b0f914c0620b844125ff01bc3fd887b0edd4bf600a801b01a94bee3948eaea5f311d422d8d24a5ef09a41604dcb9d920bdc6e54ba78df61be45d352f589c24bce442882990ee20a2978c6330dd71d0c37585b291030f841fd476591021d94977c8470be14bb61e083fc90eb221439e87678ece21d2975c5bb0e8d10be20a842ea5d31ea4973c87b0ff54b961938baea5c707ac10152e1933e0dac4f352dd8e864b7296fc4150c76119c21752dd8dd216ca96dc2f70c7a00cc10240b188f216e424a40ad815a002c058521587e64852969d2d30be14b660d783e7027a076296bc1af07d202ec0ed502587c2409296ac3cd0d5a1d32969c3ff25a3213442787ea83cb06dc0f252cf8b6e15842f644138a4604e693a87a4826704cc00681388823104c1cd84108eb7010421b4759800e1d6c3ac52cd8d3a1202965c0830155113e032844e8f2321dc3c8444f883e14f4342844ea593193c21a52c783ea0cfc129824aa58b18f410144fd883e4aaa226c52f089913be27784fd0b654b0e1a492b2a5831b9c1a18722a0670bac1dc5031883e19ec226502d85c60d32814c041026940961e183fea047408c81990310e7640a2811d025205a1cc481150258e661cbc8124449883e112295fc41d03e6010c01052bd8caa10d295dc269052d1e2643e878890d321ec4344d9d9b3a366c2d952b9a56a217295bc65d008610e23fbc8430fed4ad643e87aaa5671b9c39152b185e20e12957c35914d111262988448a55b19ec94f52ab8a621132954c0f107714a9e07792a5807e0c4409a47b18a5e1c8a3b1c7630f6102260dd8088a547021c06a52a1883e112294fc41f08954a76340929b8d120b0a94cc41f25314a4610580208edb1e9c2f9876d10a11e8694887a0a5331a24225529783ea093294ac0ef02e51dae2e6876aa5270f6c0e65291911a2112947c129022e0082091c11302460082946c269058d07362e781cca517107c2275289883e1a24227528783ea1a24126528587aa103a941c4c70a154a063fa878190e61e02939c1b524e5203e446880e8f1721b43c5527f8dce1c123ebc76d0fad49f643e87f2a4f71a24125482f911a20ba409c797108d1da63b488128f83220c3e05279a41a211a93bc82f111a21fa93ac767106549ce1ea81cea4e31fdc42187aea4df0f4c926526d8faa21dc3cc526b8fe621f442e5269836e06ec06a52678df60f243a5526584d20b0a931c61b0e3d432e86587350e6e4322865d0cb0e7243fa930d0cd220a1cec885525f8806222292ec08b0d4a493292dc67f0e3d49669069244a4af0f4c2045245878e491292ac37f0811494e1bd9202a4a30d541d682caa49f07dc0fc83b8a49b09a414e524b82c60682924c72b0e5243fa923c05d01a949162e492438df61d2a920c3df243948fe91183fca47b1f9c3cbc8830f2d48ee91183faa47308241eb8296a46f03dc0f252358fce1f4e44187d2a4670b6c18052318aa21304272522f8982148a916c0fb0de6141a915c2e3245309a41eb83b8a44f06b42e481c0a44b03ec0ca474986ce1bec1fd8749244748343f3522187b2047420049d7947a02ec4eb521f839e072c1ec8134a43b0b6c197521b86ee069a90cc5c90e95485e09281a8a42b06dc0ad81e4a427196421d48538f52036e43d87b281b3036400980da8fdb1db43f647578eae214c30c47c7911a1f1a908c0ef0041079e0db81e6a41f131c283520d91062202905c7e5241322343d0520781160a72902c37924070f44204479d87ae0a623b5c3db039d100e3b5879c839b06d408f81cc880306d40e6438d88060e342005201835a16f41e081c08bef06bc2ec83e303b117d62fb85870be947fe35183b30b65) (ReplayFast.packedGroup 6 0x168c305540f8cf21a52a06c6770d29502e1ea8400a8130fbc0f054078c6a10e2a02c0830151500e17280f8a76319e49d8540194420d9c51a478583ea1a0c125802105d203e23aec7850eb94ffe9c38442a7fb206c3fa53fb8bc6078a909c50124254fe63278438a7a7391c72485b2a4a30fc492853bb875a0d529dcc48d085d4e8e935934aa6ef020c2105375a69618ec01a885d24fa10c254bc5570ade2a5a9b8c66708814d9e02993d2a6cb19a4115534b8c761a3a998c68125154c1e24692de911b223496652c58caa10e2930c09b004149063a88410a43f178c0f351ff8b9a072a865c0bf26ca08aa446c8030f7608aa441c68304911e2e3c5800690fb1a5c437487b8d0e4cc243bc05326cd21ce0da934a90e306d490f486d8cd24c1a42cc6370d1d215e3a291fe90ab432c930484f80924f4a426c04d2715210e20e93769083016c9d1483f882e4dc241ec05b277120ee0f592c4816312cc05841c1835a07020eac1af03a9076e0d781da840f07ac103420183d60802102c1eb0409070e0d681c2838b06b40e241bf835a06fa215c415085510b620a842c88671054219483986b249020eec1af03b907660d781d883af06bc0eb422f83da08ba114c1ed0451110e20b8442845707b411547ef88d64dd2076c7ef01d91f763f787dc8f4f1fbc3d3479f8fde1e7a3c9c7ef0f251f8642787e0901b213c42647e3909e20323bcc7e30ef11e1e42187868ec3210c3b0480190862002405c87110151f5643b87d48fa3220c3e8439991060e6203ec88300f9201e4418806903b223440e47d9911a1f623afc86d0ebd206e439881a898b21f4262477f90fa1dfa3dec87b0f791d5643d87548c33216430c483790ae1862411c8550c3116564208594904320ec2ca481f907a165240ec8370b291f8641f85948fa320e42ca44c5903e13123dec81d09891e1e41184c48ebf208426243998fc20e62170c7d105c1099e3de826681db1e1c07640078ebe001a3aec75d000d1d563aa80068ec31d8400353b5836a4ed29aec681088d4d2602a93baa64f15cc9ae52c780b64b1a18ec41f06394c6e0f9934888471d0c99342038c86080a07bc42301ed4b3602d931a8843108496652d78bbe4b5a3adc41d0eb54fde1f692568893019422452bd883a4af2964c41d259113f603284fc8ed706d43b540f9837203e2378c7430de109d60fb8274849307d4124424783ea091a240c421090107260da81c8839706d40e541d1836a0742110c1f30441087e0f9821e843707cc10d421d83e60872122c1f5048910de20e84368d471d1435142ef83f20bba269c42309a508660f9821883c706dc0f141e9836e07a20f0c1b703c148661e792188873107421c4435883a10d23bdc0630ef54a1e0339286a56f107495b53f5898e14fa9f9c1530041184e30986ba8543173c09a429b85360e7c15053f18d0a4a7a9bac03526e94fbe340929ea6830e941cd9340a7db1954184522b87e248aa3ddc7e30f754fae2cc853ea7d30cd41dc53e78cfe4e0c92d53e58cfe1c72983c1ed055a4c1a982d3050d1d4f8e04380d6a7c34e04347539783ea4e5a9abc68526ad209e4418826a7bf196493f84d526864f76178810ca6eb105431d9374a5671a1c1a092b2a7b70194944534780ce4a2227fc4ff268d4f660f682b5045510c620a8430845b07b4116539f83da19a49cf424d80c607d41a4824ca7af194c93f527b83ea49ea9bfc1ed26fd4f569bd8350906716544198877107549ee19f927aa7a719a49c553d1810616ca9e7c06125154f3631d86630d1d01ce373865900e54e5e3439396a7971a1c38e52ab883e1a2495548618ef2218434753c990c21de29e3c7f300e14e76987806a8a7314e49ce47778eee0b4442187cea74f01949d344ed89da16ca225c67b083e019c225486590fa21923c1c87b0f0521ae439886aa75b0a0c320849127594f163d982d0a787037415182d0a60707b4981486f8d761eec3f1886ea71f193c3efc4f9271d1e3e44687df07311dd63c7886d0ee94f0633c86950c3e1c7a9dfc3d706354e2e0f6938aa77b0d0439053bb8cda129c22053b9864a4b1a9dbc6e70e3d14360fa927a8a1314242cc850c8877107421d47ff817e1e143ff53b58b9e072a9d9c3ad05814c0e11582d50f674c0c3d953b18d2a187c38e53af87d60d2c1ce84088f1b21ec3c6539f864a08b2184c41d273d0c16184830507714eb634b86aea7570c3c09953a981d6053a9d3c67b09f94e9626585b28c5318a43158020866f0cdc1dc53a3882e0ca49b892c7270b4e1440053a1883e192c9cfc03d08714e7629a85b2889b107c33c844ca73719f434a539982c6069a125c1f5049501d633d864f0d2901ce280830f0e150006039800100e94e5e1a0824aa72b10540158430a727022c074538f883a4e3a984c7970f451fce98487f2a72300ac2a3467383da19cc194822ca71f010421d52c783da19d4116477b8cfa4b1a03ec77b00f94e3620e864f08754c460f68187064a4c44039538b855608aa9c4c2a301b94d061f993408ff71fec0c3887b0ede01c29c3d27d0ff94e1642187b8a70718b4360452d8a5a14a42d95381a5ce216a9bfc2ad04554df631687048a8f105432284db086115162a285a10a8d4dee0339298a6f3131c2a153778dce1964319537589ba10c2909c41d24254dce194935e9ff3)) (q (ReplayFast.packedGroup 6 0x11a47cc55bd84620b12addc61b0c4a1ad436c55b98d361202adbd30f045956d6260855309c953562e294d52af10a261df82cd051156ce32d8220ab6308cc12b42c986ee08dc12b42c585920e9c16255af823e4ed296ac5b925a9564e1ec9592ab5b16e4a8792d48513099414455ab823e1412ad4c6510441569e2e69220ab4b037c16355a38bc215dc30342798df61ab4abc874910fe22143c787d504f1409e05d9026ab430fb4161559f81160722acec5bb24cd566e37f8300ab33133c07c559787da4952acac44f25120d32ab7d56f1109564e08e81c8ab2303eca8f558f87da494aac6c30f0e0d562e19f80632529562643a9218ab0f0e3c19542f585ea0712ac2d57924be0712a71c5cb29c5560e24b85910bd90bfe1cb82feab0303ec0e4557f84620b0aabec5b70ac617b2abdc5690e7955e635685c50e9d55de2e292d484f30e5c13c82feaaeb03ec271557388f2125aab8c5e10c1555be41484e4aadb08f499f556b8ec220daab4c70923e1559e35986b10c6550be1f5942eaacb222ca7d556384120b94189555f8146557aab0c2090625557e04e8020aabb082412b555b85c60c5a241c81d1052120c27055598caa10eaaabc7e1111120b691d874a8faf1f5c4165555846e0d2aaa9c2db2aa31bfca97554f87f65536911874ca9bf537c249554b88f2124aaa4c5cd0ed6100401c809f021e0082a97c3c92a5d551e3ed87a4aa8b15dc30655438cb210e2aa0c683048d54fe2e68400aa6f0f6ca9b553d899603e2a9dc23d01960b02a9cc79f105954de2e694d2aa6b02940e4829d052e046ca9855338bbe02ec0ee55318cae087aa97c3010faa22143a5552d86fe069aa95c3cf0b9254a6352874caa4f047418b552584120c52a91c3d329e954862638540aa3f1bcc18b551d814a0722a8dc4bd0c1954662f085770c11545e23c84acaa2b049418b551380be0082a88c6f90df631b2196c2a50659543e444880d0bd954362e09266aa17019494a55098bc64852a74c3f529d1541e2ab85f4aa0b1a14223550381161a9414e550182060702a7fd20d24cd53f62e086f90e9553ee37c9218a9f304ac20054f790521382a7ac3ed081d53ce2ad91ca89d713ac2d954f18b9a502aa77c141065d53b616d878ea9c71784a7154eb878a16fc049810b038953a6066921ea9cf172c30454e586fe1042a71c5730c11538606682c68f37202c3cd54df8fc62222a6ec65b04351d0644287670e81536e1e492670206222420181c0a9b312042d954d78d5a4b5404994d5910e202c24b54d3814a073aa68c0412589533e1f5836d2405533627d8708a99700fc10c54c984620b02a63c651043553162e69272a98717340e754c180ca4a82a5fc3eb06ea1032a5ec3f127d20b2a4d6c64928a5268e4d689a301762672a5dc04900d552e60c69451296f1eac00054b5806e51a49388546a423017490854b38cea08aaa58d30b28a503c607882eea54b13ec95254af80524c2ca4954ad8bca0792a55c669295318f434754a780c24fba9e3c02b03264f1c2a3541981d227aaa0bc4df2831207e287831f282d11f693e804d03da00ac31d8759086210bc23e85bf095a1da440f488380be220a3dfc3d508110ace0a18758856318f4014866900921dc43b792b501b620ec102884f26ca08b416d83c505620acc3c787bf05115296013846d09b9528e01d821ca9430bdc1005387a70e4b32a4fc64705fa01ac3d58204a8e700fca39549d8bca079aa4dc2492456092aa4cc03f0cb60c4410f54979062147aa4ac03d086d14ee29d928aa92718f4a2954818cba5202a48c3eb24a5523e333846300521a7e31e947e84eb1a7c13a548d805601c2a45c63d0cc650fca295489804a521e024806ea90b03bc1858134a907093c93d5481808610eaa3fc86100dd14ae29585250b6551f631d9474a8f713e43ad54798cba0c229f0c66309364f82a3bc64f0611484e0209212a8eb10c421785bf0982125c405881ea8730944a1c537f8cde4dfaa39c2550ca251c6185821ea8df19bc426546985f251a2a36c065255951ae324842ea8c319bc0129460a8d3191c10253b98c924ee2a33c66d004a126c98054658cf60c72a31c66f009a518615a945f80de5176987822aa8b719ec34a545980c650e2a2bc6890491515622d868e8efb1df404b53e1a7c21102935c42f24d61a3aa29c02f04fe4b8aa28c03505ee0812a27c65b043d513633e936aa897140ca24c5970a85511e30d929ea88b0f5c926544382ae03e2a20c651043950fe95a885d0d1d50f62d08606a877016c33a937e89bb137421854398cfa19441258249043e48ac10e54378cba087a4d0c2cd134150d61e9840928670e9c14e54318cba0872446c67500b60ab424d888ca80f199c22d844125ce216ca0353a3857e1a0c94b4883857e220a27ad3a3260d13b627a84eca5871a1c961542f86ea1022a16c3eb081550ae2f887d1108d1ffe02a9349055e1ffaa14c2e30625509e3438248818709c431940c18f06030c00180c0a84b0abc509542387de103a940c64100f200c41418097250210ba96fc48b25bd50863cb9200a83f0e7c0e7539f80ae4e7aa0ec5cb0a0926c62b785571361506e34c88428233046407c530780624c1aa0cc6450861505e1169385088550560a08442a80f501c34754138c7621b23aec39b06a902fe3ae80bea823) (q (ReplayFast.packedGroup 6 0x366410187ad0f9a233c0dd81b701ba35ea008c3a107660a7425686bb1c4636642cf85a70b6216b442b80231a9e33fc32192e30f52036c48980111aa61136026937e80231a5c6a7864300464b8c95a885d0f5e0d4c3d4878d03d6003c008891f1ace19f41298d571246356420a844d0eae1b843498632889b19ac3368d731ab61134a328d631a8e064ca5d49239aae353c1d083af0082352418982f717dd247e331868f08de118c23b8d591ab6358c02092ab25124a1c6a48d4b0a1e0c7c48dc04b03024ea2489c3a107660a740dd81b71d422e12467c2af05a121ae06e8d9c8d771aec71147b78cfa092235dc1bb03724afc256803f00460e841d9829d0d2e1edc4358d5919fe352432086bb1aa60924330867d2bde359a435c28310d61244608486b8506347c4358e6b04921a2433e8ed11dba118c5c4486b855a2e123dbc03f037606e495f8023041e1edc141886b1a3e36e44678e6b12030ab4337804d05a21ecc11548cf837606e495f824f04a23ac476e818d0cc6233c42c93c90001233e1d483af08c611dc7688ed9250e4a2434484fd0a5e0d3a435c283036a124432093ad17ba2b5c5f28867055a1fdc2178433021636cc683825108de37123dbc697007e06ec0dc92bf0046356467f8d490c821aec6a982511ace198caf746bb837606dc156866f009a08ac3da87b70f7249f44358353294a1aec6b180dd1a8e129ca5d8d5b030211246a544ad87420ecc14e81b9075206ec256891303e607ec95f88151202008420f891b119e0a0c48f8d6f1ab2356c6a982c3055a33fc22b8938919f107c1d981b5075235ac7a68ee11e02248c1618e7f055a250404988ce924719b401882511a663cec22b804f2bf9246e70f83a107660a740dd81b9122607cc010890103f612b41d4891f0586517a489c4ad07420ecc14e81b9075206ec48d8d991246244c16181f5004210747298925271657cc6b386d51ae94e2e20e84911c11394e6b595fb1ca5244e6cc81b90376244c9c5945f1e9a394c1568e7f03ea57ec010545f922606ec0db80dd037206ec68b81f500421074b02538b922606ec0db8d6f1d430abc06e8d469b333664afb8d6a9b3309fc1418e529a2f345c15782ab1d05345e2d885a70b3e16b46c082ad1b39249e0dd81b701b9246e1d083b3053a3a8448d8d54895b0e841d9829d095a3a846aa8901123738ec14281b90376248c248938b1d2124066aa8ea1037206ec0f992bf00423a4420f84911d2a25c422b8d16902b06e40dd8814895b36641d083b3053a57e40dc81bb095a0a041418d4f03e60084141841f1ab606ec0dc82811a9e4afc6ac8d5307660ea448082c11a8e0aac35689409203016c33a8cff0056115c471c1bb036e0374151945e91c34c3c0374815843a07cc3108020895b0e841d9829d2bf23664b0088e11246249425780b30d6e06e41d481bb036e58240f980210c42249c47189010442177c23c9205095a246c40a83e30f4e076ab04c1b90376582401096071201582647f96078d96096ab01c3e307f9248e0dc81bb1242248c0104925924a123c2458d58924b357c2488ed491c30ecc0dc83a9037606dc16089132c0a008449288e12c062482b02c1b7124e248c4719603817636242488d46ac0306ec0dc938b883a008431184389b330e841d9829d2bf206e40dd938b0042188c6cc84391dc1366673f81f31ca635ac31589ad0f52036c6cc929f1e0136660dd81b70cea016c6cc538b87420ecc14e95f91ad639fc20f8f0100b619d420e8ee1006206ec0db8d3308ae01bc3b780db1b334e2c11593891b3157e60dc81bb03ea008420e841f0c4257e46b58ee11e0200c4afd8e53043a09446998f3b08de57fe02786672bfb18eca3f55fb883a3b843248031083e3c0469984572bf557e620e841f123e0a0432189232bf235646ad80372bfa359c3338455287f50fc41d55fd883a0a0449195f91ab2122c3658d5eabf31074248848f2bf23b52afdc04f296157e620e86cd1de1247e310841f083a57e414189230922390c768821d04a2347c76e8463123d57e60dc81b51ab2356c6a78641043a093c1288d5719fe359c015846f009e199c347885d10be49f41a9843100e213540bf818d02623522af9c3a107660a746b58d551ade57cc6b78d6b0c6e0e841d9829d1aaa06e41d481bb1aa60b0c15689130502353c0f992bf0042356420f8d5b00b611544364913837206ec489890f004157ce31b81b9037607d4010841d1ab257d4af995f78502353aafac1bb03724afc6ac866303ea57bc010841f1ab611543478cff10be00ac027835300dd57be0dd81b9257e356401f8cff1a9211bc9ba868f09be217c6b883530cb600040c68d57049e57baaf9c41f1ab6115448f55f1827e075aaf7c30d043557b604981c2abd708c4af4c37704bd579e092837d03491e6e25985b90126070c3cd9572abcb19543298502abc716ec91f874cabc308d434555df83ee07d416055dd8b9e021c03f85b30746073aaedc5bd2a0105b60b3816d004108e611c825aab670c44ad955d984de0b1aab9c5b92ae5575e1f985e502de0792aeac5d51995574e313861b0e1557461f9815b03c1573e2f2815d03c5573625587691069572e2f2815d03c957261f9816b03c1571e40985f2ab8b076cae1c7a10be156ae2ba95aaab8317645b04aab8ad6156c55555bf88a2) (ReplayFast.packedGroup 6 0x6e40dd8d5b17b6199c02792bf1ab21b8601595fc8c53343431480110da61b1c6ff85b10b4e167c2d686e117b630849e9948b1e0930865718e6297b7353c6ad8ae3809e523a370c0110d8e06e40dd92bf15c635646b78d5b00564f3402786e095c706ec0dc92bf17b63b94782866715c52f6e0dd81b9257e198c7048ae3804a4d2c42f83530f3701bc0278e0c8c5314f43468e1700221b1c6ff86a50c5249a46ff83b307420ea41d782c713d2283c68b8689252e4a2427e852f069e093c1b9829714660b344fe4629836e0ecc0da83a9037612f494f86290d120b0c06e8d1715c62e5c6228c3f1882096c107820b18422f6c1e3879a9bdf1b4c6a14d7581d249a269fc05b10d91ffe03c84a70ffd346e297928a8a8f14bc959453d9bfe00440dc81bb0a8e14f467f8d1f257e3444a458d370d8a350a29ecdff0a9600440dc81bb0e761cd43978d1b257e34ec29e8d711d8e396ca57948b009a01247a98e871b3e0d049d14d3b9ae6397ca57948b009a01247ab8e8b1282368229ed3d7037606e495f85010a7a3b346ba8e631a7e52dca49453d8a021b9c0dd81b9257e19541d083af0e0e0c4c36286d31a7614f40008d3f837206dc0bf8189031e369c1a181728a7b198c2d885a70b3e16b43b883530f12217c347863d1a9e425c6d7802528ce063c9ef93d301d61a146e9853d258134ee6b78e571b92524c0c794b69a37167c2d68eb11dd237bc77645478a960044212873b0e6a1cbc2a3859f0b5a346c69d8d3f1bdf194c9eb86e72b1a14122a3c0110e763b842a3927d10ba37bc9a54f019e021a0c33f8e8a9e033d5c3438e829c0701340374def80221cec770854724fa21749e6872f0e6a10942a5859f0b5a199c3348e030a0657942828f011bde3d5c76186e72b193c062d385ad1e1a39bc373887a9c0700447018f011bdf1b147af844f1bdd3b86015872f0e6a18ec3b8835324fa217c21893cd09aa380c3628f5f27ae3d72701cf5727ae3d4a6f9c04f088537be7708df28a8f00ac31d84250fde10c42a384d51c060004037817f1bde01340da8e87275636ca6f7c06f009e00040c4817f037206ec0fa8f4d049e37bc6de80451e7537be0da81b71bdd3d360da81b7000201bc0bf8189009e3d346f7d58b02660c3c6f74f4d9b7a49ec6d34f3b883e0082795c69926253c0678693d71e113b860c480009d430d0438f4e7f837206dc29881749ca7064c0384629837206ec3144e3f8c4a1ad26b5c3271741341e0dc83a9075e06dc0ba817d03360d32600c64f27352b5e3d5806a802337fc0088e1e924b14bc944486580960604035478180f2025a008cd0d00223532256c04f037606dc06e82bf1aa619d44714011802212b401183a107660a744928ad7009e1e044308d93124e0a8c15f8e7b0cea08ac47187b508ae4ad476e82030086393a430c04f0c6e118c333947e8f03013c20b8283004601e443088651dba010c0208e4f1b8a07ac10187a90f5a1ebc3aa878106a6025407e806a90cb115c43248618c6e118c333886129112b5e01193ef05063bf456b87710f6a1f2c16882a3180201046de89271b164d9ca5d8e6f0302063434192971bc60cfc75a4c019da212442378c0895af18dc2d881b90b4e167c2d681bb24fa4ad410193d3257e3b44248846f085d2b4e76e8e6b009a19a4471492585060044256802307420ecc14e81b5075e30040fd81eb0c86514c3d487af06a62b5c6b58925082e013ca58806b08ae117476a8f2300820c6c6df82fd15a62f9404780fd0ea9249632194530f5e0d4c3d687810f5207ac141802307420ecc14e8d0700d6249407194a70d923c42492c023036a27fc4dc8897091e249404780410eaa03f46df4d078006012404b848f1a0d35ae365801095af190ca2987ad0f020a0c0118ad7012e000ca5886cb05060e841d9829d13fe038ca5386c91e5611747884d339a663bd42398ef89a6711742308f1495af008c56b8041091e190ca2987af06a64b2427b86cb1b7e3c540c7800129761184683cd8d294e3bd2600c011050612b41d083b3053a06e40dd8d071a664afc107825515ae2f941d083a90d92102c60083671d99341e0088d071a671b247314d07850600441d083b3053a06e40dd92bf17162b5e3658924928306ec0db8867857e0372432c4912501215e43387f7085d004600882a3095a215c69b886519fd248e95a87ca90cb0a0c16887cb10ca4ad49d682031a3e010c688485787660ea400882c3058e0a8c25680231246366442b864325c624e63d687cd05a1248e1d983a900220b0c16384ad07420a7401f81bb03724afc1518023036e248c4a08ad712720a0c16887cb0f9e21941a993ad00d636e40bf8181031a377c7588bf3867e4d8a49ccd5908ae24e256bc1bb03724afc03787710ee649f43e682d1050635646a48641282e35c4afa8d6704a251324a0cd6f1dca0a0c2488b8b041e08c41278be517e60d747614923837606e495f804f1272248c4898f049273244c6ad492385060b443e58865275a3b44489c6890639215e01185b10b4e167c2d68d991a9e395c42b82d10f961f3c4328353275a390c0208daf0d7601ac02789128d7706e40db817f031a060471f8dd3067e05ca008c6bb002237d248fc5d92b89244e18e93d290af1984344867d1c8e393c027863708c651fa370d3c900dd004600886bb1c46)))) (q (q (ReplayFast.packedGroup 6 0x1f343c0890d10d70944435490d9bde37fc0dd81b713d64f0c071486b8d8616c41d985a70752167c2d681bb036e0b0c43548158ff21de403744b9893612e2216c8150ede036c3b88dff04fe00946f7801102fa4a6c4b692ab2566519c21686158d86395a216d467082e49f413b80250b6206e40da85a70b3e16b40dd92bf0d863b9421786110c2a19149808f53093a24346ce8dc911c63a0c128842ca56749f413f8277037206d40dd8e47257e3b443618415085e3c1430a864526fe3c24737890d04a236f4216cac9011a10b2955cdff1bde05f494d896d009e01347378e4704a2506240acdff04fe09dc6f7817d253625b44b8804f009a012c7378e471bc6094440a877b007e3ad46de818d000125c6012806e92db06e40da81bb1ace34bc78c8efd004a117420b804f25564acc13f8e4f03e64afc76e8b0112da25c40468021007e3714216877100dd10b693e8759020210b2959cd671a5e3c6477e92ab009e117401281b9036a06ec9598e4f03e64afc76e8b01181225c4010803f042637146358103021601b43f9842ca5674aac027845d004a06ec0db946700de52c479f87710c221dfc3c08d9311c6037415f8e7aa557013c22e8025037206ec0db848d1dba4afc727827f00de52c43b986110f9a4c0424e93c31b254a6e0be92ad1c3537066e08ed908d23c526e0c46d08e63b526dacdc1032636d294cc1630349350e3678d42a50301bc987937ea4f701046df52719b7e063475c4ff99ce611a47354f5f809a4e749bf4f5d9e3e11a47724f3b804a3cec7398e6b1c6e26b493893b89e770094026806f0ee21dbc95a80db26fe395c4d68ee49de303844f14def82fa37bc70d4e4b837206d401f830b033a04ba6f7c6d1002136466a98e831cde1ffc6c04d77804a00ac6ac4c459c12115c7064c238cda4c02569c64929612b0e01480251a9d243601f95b282fb004448686c702f924469f7891108de118c61049119a46115468f417d8022243434c817d076606e41d081bb127e195495f82970d6924360be81b90376243448892bf127f24fc23784751da924fe69384671a3d2446486817d1bfe06ec0db891119fe34dc688827f29261eb43e688cf05a2340c15180e901a524460dc81bb08ee11bc23a84631daa3c546af8ff91e3e425c77a841d04fe524c3d687af0f9a0d4c16882ad1ce607d495580211bca01044328dbe921b05f46ff801107660e8477882971bde11dc2378463121a358c6a78d591ab600a432a94d1086a3d346a484f71a8e35c4024949f02fe0604622490d9df2388c7a6893f121a392c4888d90927f390c4888d88921b3d341d083af0caa4b14020843509ee0c6c4868daf1aee244613f94931246233a486c3b307523d3416380250d1a06d4486827f1afa01e402482af1276024c611891102063cea49dcad31585244604980ff127624fc3ac490d804a3d743bf92b5292635f403c8049055e0254486891117ae03fc3ac4f5d804a1dc43e58865119e0b446bc92ab1a2d3be601285b10b4e167c2d693d31da23c1477c827f292619549628041086a1eb43d78dbd09ee1f341a98f0905a2219439482a3055a378c786824d1cdd37be6f780109de305f40088def037606e495f801108de1b4c7784f4d87660ea40dd81b701ba4a6c18e4f3b8ee201aa799d3cd26923622770c0dd01c13b366cd8dc91bda213c07581811d06053c18f92969a773ccc9e68ed89a3701240258d9109fa35e2610d3ef1da12b4e94c825a924b13dc21a46298aea4a2a29ece7f1bbd13d6a5380e282fb37fc686853d002206ec0db8629184200940be84f5124a199c0278ae32602425c24d849d1cae35f447180dd057e38da492c68d0b62169c2cf85ad27a652bca45804d0092012c7828e6f1b16378c44193a3067e0982433ced115c6390a27ac0250d1a06e40dd81b7257e13d47688ed50cce4c04a33849d1dca36244338ad289eb009427a95ff1de913d60f981b9036a06ec983848d09ea1fe44b88bbd1602199c3bc8021041e000401f8c6b020636f20becd0d002237fc29e8629184206e40da859f0b5a06ec20f817d1e2a249472581f3257e008476c803f260e12342828dc10ff22c046688105187f1de40004925a95e522c02680491e6639dc4a08d9082fb00446ff853d1a1a308461f8df50c5200446ff8d0d0a7a308469d841f004a06e40dd81f3257e008401f8d1b1dca36e40be8ddf009621943b780db26fe24947354ec78c5a1ad2492c1bb03724afc4928eed0e623ac412780e913d105f60dc83a9075e06dc73f819b0a6256540be4d1b883e009468d885d10be49f41a98ec7260e0004432817f1cfe379268dd3cd269619843328d1b1ead34ee61f841f004a06e40dd86990d8a1a0469d877106a649f442f8e6303e6195c95f8ec70c663bc4983934b282e199479186e71e4d3b1e0dc81bb03e64afc010803f1b7e4c1c6dc4d3b804a0004a44806f02fe01340258e7f1bae25046bc4c3f84fe524ca5787ad0f5e012402587cd06a60b4400082a302fe39fc4938d789843358c6108c3f1a9e18f40148ec706a6217c34786630cca35bc69d852f26613b1e000806f02fe012c6224c3f9842107c0dc81bb03e6195c95f80211ab2008c01f8d49187e0004432817f188b39fc6a54c3f8ee20d4c93e885f282e4f349a58d711ade199433486991ae6354c37393129843) (ReplayFast.packedGroup 6 0x4423784b89c973a7c2378e909bb319bc9bf822b0c2f0ad46c1417d800601840338065008e387c985825f0c2e1b1c95b817d1d4a3a447328d831d3e3554237946082fb05f46ec8d9b1b263604a098d889bb335343b7835301b6217c6e2884f28de3cfa6e2ce7b1d064f34735417da56e35dc6af817d08de27ac7358ddf1c96213c6dc87b906a621920becd5f1aee359c6f48e7b02fa3b7403c846d1b89357e6c9846f1b11185e00180672616097c1d4806107660b0403280470012038c6ec8ea90c2e364c23a8d8c8c2f387c78c8475127e11dc6f28d5f1ce6556478a802500f20aac27c86171b7e1dbc4324f199ace37a473d817d1e32009403c84731b8b185c796876f1c9621946e24ea980c2019403380471d52359c6f48d931cf605f49554ea980ce01847548d17141d3ab66c68de51abe39cc6a6802500f20aac94d4ea9802e387c34c865700321a04319806100ca019c0238ea91b0235e46a38669004a01bc3b7835301b6217c9b9868f1b42367e31c86e71b3d3aa60338d4d0ede036c9b38df89a9b52246a64dd9800601840338065002e387c7328d831d3e35546ec8e990cd2009423a946329123a943b8876f06a61a64340927d01b6217c98393731d223ab44218ea90c721a3a985d30b1d3e355400180611b06019c7328047261e51849608ea4a61f11bc95b8e90a617000c1d480610766019c16092c11a2e3bc2960c8191c3d4afe6c88e64a56700ec32b82950439184e0dc81bb0c254aae012948900f24a6e30b876ea4f70954a2d52718556061c19294bb261e08a2492c6591249432e1d983a1036a06ec05480ad00760a62731c1b9037607d403380209bdf00e40574d998c9200dc6bad30b25c5350e0da80ac9a6f0ad4337849f2195185e0f6878301b608ac11480bd0c2e050c3aa4d338aee111a34fc4750cd21a7a508c2ab1421249e03089269a4f002406e4d239b320a1471d4d11927e57f476a4d038b920f3c3a64cffa5ae2f7690583fc97b703a406c4ad39d3e118c74a49eb88de11dc76c496d9036127c24e8f04921b019ca2b486b8b921d32434c49f1add206e2d885a70b3e16b46c68d9d0936362a40cc6c51c65205e0db89cb0b620ecc2d383a90b3e16b416389ed13c602ec6c18d8d1b3a345c24d80671b151f3e5ed8d668f1724e4a494781963a02ec5c6477f85562e123bbc49117b9188622e94668c2b0ab49e2937e821b1e2c08646138c42188c01044b99ace09fc727401180223562256c64b0d2910b62d885a70b3e16b46ad827f27a505f66c982ab1cf5026671b82ab1af9025624e8d7c802309fc72140039bfe0ecc1d481bb036e37bc94d80031dea10b478f8011058639cc06e82ad01c636342538a12802337bc0018d2725363bd402786151bfe357c0be896d076606e41d081bb03ea004414b909704fe02641298eb9095a0254010841d1daa115c5694095809e025402084571da912b675c8dbf24e2080656b94a08133425c13f8ef50cfa169c2d680990ef64e5c2a48de51e4e14745c74099a12e09fc1d083af1d724dac7918315012f0be45c3409584fe01bca5887710c924ad476a94a124f500466ff8def02fa4a6c4b6867d085a0ecc1d48251049235d416340038972185404b8dff02fa37bc94d896d0022184c2588003012a12346ad84ad0f010256768849b0d863b92001c0970972185430984b11bfe37bc0be929b12da00442d883b30372169c1d4859f0b5a06ec0db841d257e1b0c3c0877727a63c1413f8099093e1f2c3e78d8b0efe4ad41a980dd040201bc00082c3000607d404a8021020601046de47778b62169c2cf85ad037606dc027849b093a395c6ce827f01ba01bc15187768f03206c6ad4615837206ec56192bf1aed184e25c929b0c26356c22e8dff1bde00440be896d260219b430a46139bfe05f46f7929b12da025c246861309723b4422e80110d86519c7724613897237fc6f7817d253625b400883b303720e840dd92bf052e1b0c0dd81b9257e192c2d885a70b3e16b430993d31e0a09fc04c8c0b0f9634cc95a843528a613dc3c046138d9e06ec0dc92bf08ba302c13f8e62897337fc0be8def253625b46a18010812f00446ff817d1bde4a6c4b681b90376025c67f886b1a224afc68f86c31a46114401881bb036e34dc24d866d0ffe12e46818819102e037493e88690546184c217486b87420ecc0fd8297012e33fc6ff827f002205f46f7929b12da1b0c43548cf86fa095a435cd231a6e126c607442d9bfe00440be8def25361b0c4b64097802237fc0be8def253625b42d881b90b4e167c2d681bb085a11742348d331ab63b449c792bf1b7a4f4c13f809701321dce3618f04813306ec0db88cf05a24e246c54097804a1f2c3e7877f256a0d4c04b80990402000c081806a885b37fc6f7817d253625b421687731ab5206e24d8d6e8ee7013c0dc81bb10d6353c95f8d771ab201bc3b8877324fa206c21784b90c2235bc98084ad893a12b46a3486b809e0044014806f0ee6206c25c86158d8635ba216c42d0c2a0e841d981fb052e30223c0c6471e1118566ff8def02fa4a6c4b680110b62169c2cf85ad0f024f4ca3386148f0310b40128dff1bde00440be929b12da24345de82511cde013403787710ede1dfc06d878126fe21aa486c04f1bde10b40128dff02fa4a6c4b6801100de519c3b887730efe)) (q (ReplayFast.packedGroup 6 0x250416ad3cd012b16c42d3859f0b5a367404a8f1e828f05f4008870b028e002401e803900761a7c6ff88411282210c31d8867279a4d2c72b8dc90cca52e47ab8ec306824ce415185470fea1fe43e687790ec60b54000820507f205fc9584547a79a505c3f78f530a8e34ea433c009036e217442f927d256a0d4c218806f0002012c0bf86bb1b4e2fcc73f8db48d77219c35d4843836e390c6dc863d1dca198c347885d10be4ad41a992db00022194758817f17e6377a420c03d007600e420f8e1f1086390c6dc8d890c7a0124037877106a64ad442f82050d1e0bf433286631dd23bb44208ee4908700ec01c84af083e387c0da890501ce02b413b89270ee20d4c95a885f10764f349a58daf0cca505c421492780de01246bd4905836e1fe493e877910ba01bc000934b0092012c0bf86651af236841a4936290cf041c10248439cae397c72d88418d321b9c32993128d3f00440a3803900121c2c0be869f00de0004026804b02fe36cc6eb8e7f031e39da34fc011028e00ec01c803d001e1c2c0be835310be2104421804d0d3d210e1a9885f0ee249f420f8e1f1cd637146d986990d02505c9a58e870cca194c74586e70c6521067218e370c761e6e334868e828f05f420f8e630e1600440da81bb015e09dc0a3883b0f5e0d4c0378781809a37e20a3ce1f037606d40578295083e398c71d8e37009a01bc3b780db109e051c9b2470b82fa107c0088e1f094f008c0158029004e398c9f684a6828f051c1518926894f390c6dc865725660a54110830b04bd05f60088e1f02fa008c0158029036a06ec0578295094b4fb4721417d894a05f43b8879a82fb022c70f85b1036a169c2cf85ad037649f495a84a71c1202bc13b8295107605f49e944a7a7da387a252c03b007200f404581b7094a1dc40378001009e0134025817f1da236f47238e6f1bc618eca5c8bf31d69129643392b524fa387c31d843109aa05f46de8e47282e081478482f1020e194c000870b06a61b9c42f8f0d0cca4d2a0bec1ab009e199c03793010ede0d4c973885f02fa110a23ec277015d05f62ed86670c765154217847928e9051e0da81bb00e635f204ac0df24d101ce14a80ae8023387c0018009008e004404a805f02fa129c0398d53004a01bc1a9885f258a3712039c003012a017c0be8e1f0022129c3c0805d008e19a40a38d77004a009c6aa8d5b1a9612946b78d491a7e4c4431c8d5700e635c20a3c6690006011c0048e1f00de1dbc1a980db10be4d940a382ad258a4d2c74841478006011c334806f0ede036c11692e70ee20ecc1d4805f0586017405980091c3e06ac0db8f051bda105c98084430bb6146c0a380d901d212bc962847d1dc91e0600180471d3e359c73d8f3f004a4a02253c00300121e046ec84a71df905f670f8003012a004400486c51e2205f40658dd9148112966b38d4b1aa635cc231884082fb025470f86c7036e2f6a04ac011012a05f477e800300124b0425247cf93ae27a41198a0e894b356c6c58f05094a129e23792b71da1129670f948906a6217c9e692c51da105f670f80950022000c023800902fa118c33387cf094a009403793010ede0d4c973885f094e210c6cd92c51e65210e02380631af220fc6d086671c3e195c00c86b70d32210c9898d9f28a9129e00180631c3e127425388431bca1b1c6f648438cce011c221850f002e20fc40c890504463c0470f8ed51e3e3c9c34c88431e461cdc9de8eb8920b002470f92c50d8e3b9240cc6672695129633384631c3e06ac6a38d4d0ee21dbc93e92e70882110c25084a5093a4b146bb947d1ab11f3e00180091c3e1f3c9628d768f9f000c23180471c3e16c42d3859f0b5a01bc3b780db0f9e360c6c0937f1b3a1b146d247cf88c6199c001804700de1dbc97380db2602387c9a4849d0f9e3a943ffc6c71d311f3e33384632602127470f93671b221b1c739442d8c7610ba0bece1f1d3e364c6b38003001237643ff8f3f0d8a3d2a04ac0110006011c70f83b3075206dc98a8ac30f0201bc3b8876f256a4b9c0be8417012a0a8c160823d00c608cc2168e9f1c9e359c6c98de903d652c413f80790eb2184458e8145088510b620b8003008e2b0c037876f0f064b9c333844315c635f46a78dd300f202f40a2814b120a1d520becefd1d2a10b441d8e46812b000c0be80471586387c008878100de1dbc97387cf0cce4c0404a8ae31abd025670f86c715c6025484b47cf8006096c11d8063008e2b0c70f80110f0201bc3b792e70ee24ad400b8e9f1c9e359c6c98de9135a52c43ff883f1dba191c79f8f4728363d0a3c0c00300122b4c6ec8efd1ab611d423784771dea1b1c77c417d95864c5400880030012387c0db817d10321f3c6ec842d1b161e045c24dd988c6115c9628edc8f9f0044561817d0b62169c00180470b3e16b4037876f25ce3bc43e78d5f27a51f3e5618819262a000c02381b70f9e52bc13f87811b25357e6be93491cad20665698e951b063a7c7528663094e4c020bec17d09731b1c70f417d800612e470f40118006387c033806102fa096c00884b981c6206440b40118006019c0be825b075201841d982c1008e002470f86c7258a004473d8e371cca354c25c8e6a8023000c02380111d4a3cfc72b8d6f1dca12e623794ae80232b0c98a8003008e37643dc835300de357c15a8b851c96) (q (ReplayFast.packedGroup 6 0x4862436c5c1020a0f3c0e0486984624cfa29ac6850a6a4a2a433c3db2a91213e42186330e860b9c914484d814a564a421c2350d7e4992420c13d0bed206e2ea85bd0be1205e6b28d630b65104e20981d88fff0e9c3fac39b05311fbe1ec81cc821b01e4016810c8f9f177409f81d88f1b178c3c0c7510c151dce2a6922e8ec70fc4a64470b88f216fc2ca46bb82b60fcc1a54617875a0e7410482988a7b0b0c163807f2a2514061e194fc897317240e144a580760a5411044a38ca63caa199c02b0c76199c19980710ee21dbc93e92e7086215446f943338cce00ac31d85690abe4ffc218433186660e4c198447d8bb61304ae68520875301349b242d5806e19242184099837206ec04c42b38a5e1c820d5c2f10e1105f6982822a829f017406e40958c7611ac436401180223432039c37f04ad006601b864925c5004670f8095003200449628c44802337fc04a80111c3e0ecc1d4841f1cc601cc001806105821b0c30b80e31a2e2862039c01128ca387c00886c3002251b420f80951cc637fc68b83a907660b0400c8e1f27da0ebc30b8ff91b823d749ab83551c2211a46c48ddf1dda127c1948c2a8033387c00886d1029e383400c8dff012a004470f841f1cc64e84039817d0f02382420f8e63037606e401081f3035600ac037876f01b64dfca5382b2835706ac735417d883e0254731817d009a01246c0417d883e02547318dff037606e4039802103e600640088e1f27421b0c0be41ab836a06ec0d58e3680e700640088e1f2742107c04a8e631bfe06d40dd80470d8601cc0bec17d056706d40dd8e571dca06ae23e8d9882fb06d40dd847d0c2a38dc6cc8e6a8033053c6ff80951c3e004432583b30752000c00c817d0566398c030843903560b0407186c31a2e3cec50988691a8d0ace04a8dff029e000c0be80471c3e00446ad802500de1dbc06d82b300be39bc9bf877285670ecc1d48d8b01c61b0c782896d058e50920d5c0951bfe053c001817d008e006470f80110c960ecc1d48e6300ca018421c82c101c635dc0378771094a06ac6a98d4b1a8e49c46ab41ab875e0ea41a581b7035639ac6eb8d81082a123403c889d13b20acc51541ab894606ac6ef82d51af112960018e1f04aa1b0c40b44a39d62361c16ac48d142106ae1d483af06ae0c94938834b1b121234515417d808e006477a8e6300ca0184756414f812a00440dc81b5029e0094013817d1aee2b0c6a4938f28e6358c6ab82d5026e0c440d542d5802205f40a78025004e35246bb938f1ac62b0ca398d570a0206ae39c8d7082fb387c0a780290056129470f8095036a06ec039414f809e025470f81b5037614f40be814f258a4ca406f80af04ee0a54037876f25ce357c6cc8d8926923b920a7c17d0a7a013c21e8dff012a004470f84b90d3e06ac037876f25ce053c40d896d26923c7a0a7c04f00de06d40dd847d029d06ae70f869f03ea022c0dc81bb00be008420e82d5009e01bc3b792e70ee249f40d58f1f1daa425c336946b0c924c042218479094651d234fc251256512e6027806f0ede036c25c454780324c7229ec04f00de1dbc06d80031bfe004470f86c30c2e14f421e8003036e038c2a387cf103628f230bce1f0da200422a3c43d257e345ca59453d80be12e6711937f1bf1129e0a3818d26da1eba0a7c7710ede4ad497384410c2219b49718e56812b387c008809502fa053c01186d11c1a384416ace230563126c611417d80221b0c70f414f8012000c01e86d1029e115c2348ef4829f3b4422e8ed4828f1924a2840ff81fe269408289bc81ff042c083899a812b002495680119c3e0ecc0da83a9002202549f68e4b1c36118c237893f13d63b440a38009004600e401d89111b72390c7728f4d058e18f46c48049055e24ec0be806b1ebe1dc43b78e6b256a1e343449289250e081427e850f063e03fc0a78dde82fb05fc0c0853c828f107c70f81b50376398c99480af1cd6037c13b82950cd23624721884d0052214c41d409983e600ec01040959c36004470f817d083e129c0a3817d0022387c04a8099056212e404c841f087a398c01e8c20856300440be8095083e0ac4731803d007200ec42142b1802205f40a380950132387c9f68e6b0a8e01340378e911a2e1a7a04cce1f011606ac0da81bb0012011c0338061015e0a549628e4300de39ac1588d88812b051c0be80111c3e06d40dd842505aa0254004804700c2185c36380af04ee0a540378d991c76026434f46179d321aec739409585aa051c70f809509731b1c739804d0c2e19a425c88e30d773634470884e8c2f1ffc70f409585aa18ec212814702fa107c00883b307520b0c04a8e651d4a013435d803b04b63d3430b8b968d7706e40da81bb004202bc0f982771b3238ea04ac5471a2e0254024806f0d3f1dbc1a980db10be4d946e240959b020254026886c8a8f02cc934809501be198c739804d1a210b56008817d083e398c01d80390c76051c70f886705aa36fc9e686c71b910b560be841f1cc6004401c803b0c76219c03381470a8e1dc43b7927d256a036c3c684310fde4fbc033841f1cc600ec31d86bb00720ecc0da83a905aa0b1c486928704c20ddc19f869f1c7608140858a5e8d3f1a2468d8067279a3b34287928885ab02cc16a4547883e398c01c803b0c76219c344806700de0004024818f1a36) (ReplayFast.packedGroup 6 0x1b9cae9871e90d321a43b1530b85860ddc434c3ad10d11e669858798a4b349643f3943186ce0ff215ec2e910d109d615e8274a84b0dcc208541b81661d8aa0cc15b275d505e11e82c0a8270a6401d93ff8ca2087a9f9c79f1116499a9f0c10b2b354f7e1e385c3021607029ebc5c9021655429e9c7e727870f7c1fe53b9879e17243cb920d2771361e1f38d86a77b186c38353b9897249743a653ab808650da9d4c14b0bba0cbcaa381d8a74719343834f438b920f3c7a184b8a74300eca27539d803a003c054539b807600e4189539799524e4638a8cfaa7174c2449d5389801204c29b9c2c70586017c9925301802600240554ea9841e3aa266dc3d9023a4c04ac94a99953215c42b48cda95332a9c2b38a9895174dcc5458c8ea6e733341af8aae90f30f4498f47238c5a189439147dd8fba21e29b6c06305894d960fb81f505854d6606a95dea69b4d341455357846a0b120eac39903a94cee94482c482d705ac0b28020a6734ca403182c09b6b1d0c6da5329858e0b04341824aa63b002406b4275810a09d298dc71529dd4c5626785b29d630f640938eb0a6230efc1ff530f8f4a4c2e3c8819493071bcc07d95b492ff25fc4c18020a6034c04a518312a60b21fca7e53018626196c18b4f0187e63c026c6c2e31b1935ee0958e3b06320b9c6bd52db879a53f2756c1211d59089e0b78f46844b089c112956aa58701740b952c18bca07a295fd22307fd4ace9119218a563170c9584c238916308a958c1050ad2139a955c3ef03cd3c360828f0ca53717940b781e8a4070fbc90152998d0a1c7a944c6870e3d4a061f792529e871e7c7a1527187d22e0a91bc13b032948be91e83fca4531c5426084138bba104a85dc5c32175489e2e183c1217704140e050b382be55b2307c60f0815428621d9481007a0a5a7fcc3d704263be27aec5a3013e02227abc3cf244d3d4e36782609e9711547da4e87879e3a1a7a3c2e306953a2e1e785c91d153d0e445874e9e7f02a414b4f3b83ca01740f34f338abe3dea793c3d7024e029c0e44f23a142404415a90ba9e3f1c1418a4f198d2218ca78ac7390e953c4633c871e9e1b0f3c913879f2ac93c263ec87949d070f3c7414f0587da4812780c16b2aa93bf61fa92289acf1acc6b34ef9814e0a5a77ac553245d3bc609e832e9b3b173c6ce4eed8b8a123c3a64ee987e209a41eb820906de08c414c92650d860962772c3df06be0ff276ac75321813b461e1874a9d9b1d4c8684ec38ea638d275cc20905353ad61b892989d63083c1894ead841e0c62754c12106253a9601e85049d3f4dec2a24e998af606a274ac43f216507563d181d49bbf07e46ef4e91847e4992745c74d24be12e2743d20d0f2e172425c874d01161a94a224e83a41a1e5c1eb85c9113a12e43a683ad2a0539fe3a2826d077139ee0ac93f29cef0e94a8f4dc9878637241ff4e7382a654f2737c575098e4d62735d20d0e9939960dc82e52451397e2e483cf1cbe0702731c54b034d37a60688de883f707ec1894e5fa4be486272dc24d04b9395e109932a9ca7079c03f8dae9c9f045409380209c971c1418c4a8b86d60d845454e4787c60dac5ee87ce9c870c644a085089c770f6499d4e37a416076a59fc3e107c62cfa708c16d03c9383604584b89bf30eb41cf83b3018537b61d6839f062937a606780209bcb04440104de383ca48dc0bc421d862a0c5c01f821c961717142e48b0a9bbf0b940104dd98df255ea6ebc6f3063537061618dc1058d36fe2008dbf039d030e92780c307712d4e1f183df16a5374e01d944098630f846184dc98fce371690685009b83017c1254dbf807202aa6dec1cf080200e43924db98412096a618c3df186136d617383b89af335e418d4db38772493c13686329b3f0f5c6cf4215842a0a6a6d7c1e503ce017406b4da7803605e26d2c85304093686109829a9b3f0a64181c3030771367609581d091c7173c4714d9b87be48fa6ccc7ed07f9364e2ee81da9b230f8c0ed4d8d87e60ee26c5c2090c2e0c4a6c4c13b034527ae1ec89ea9b0f052c6c1c5dd03b1360610882609afb09a43ce4d7b842218ca6bcc3ad053d1f163f187c49aef358c36b4d73823a0f640e84d7187b210026b7c20904c1359e1eb82151acb09a414c4d638d7a1afc3194d5f8066527a199c455066534de0298d369ab7013493848598cd221626acc1b52bb9355e1e195e29aa701347294d4f88b64f826a6c66728a9352e12894589a93196421a47738baa1dca555c5711555351e26395aa9a77032c0734d1b896655ca68bc5dd2be1219601388649a230f64a934c45878e5402615c3d72a492a5e01793b889bb00d426e41b18ad62a5a076c1b101d91e1e20d87868f7b106c3de475f88361d7a262c41b09890b860f882e080fb06cc03e426783de099a49dc3cb127512e61e784b8984700dca354c2180b652ca5edc0651cfd2b4e2369390958700d4a0b453b8d0214ea52fc1972b15284e1e6957894230f6ca6949eb8b9e53e24ecc5332585275e20f9356907f016441f49ad87de487a3a4c3c30e9125b61ea81cc894b195c2524941808650c249fc04326350bfe1f795ca850f0bfc143493b8b8e57b2493c5c707fa48f4af649118b7a0f1c2b785f11026576a482d2b727da0a5a471c401039e01fc94748e18252074244ec3cf0b921e5c90681c12b22))))) (q (q (q (ReplayFast.packedGroup 6 0x473422e91e0aca3118423991c4ac9f3f5c7e684591f7d1ece02d82ad26fe1ecc167564d80b618529d6c02900dd4c6633a931890af124401888572759592e01b8206ac930f54a8f5389802a4e22307c3d30c1d591e2b785f49c230fbc7085645827a0f9c71b41d18b9a0742907c5cb0ae6483a6bcc3d7041235e2b21c5c90bda49e490c55159eae4c240ec474785c60dc4a8a448590ea3b421c8c5630df2171426085d52afa21144238827241a13843a587470722121440e564187a650bab1fc3fd25a217d2b19c5bd1391576e1ac83faab2b19ec22349bfabae26faa18c3bd286155be2ea85570be15066a8686ff2add1ede02f87b69e9b0dd4a0c4333809e0cca756d4a71e990af61bb82bc9ce70df47564113822639ca585c5bb161554d61e395daa8df0bb4a37453b80ca14eaa35c3b300221a941d0829ca6cb00a484b4279879a09e229ed3650a790a1e1e28286a2cf0f6ca9a514380ca565289ac3c12c6540be0dc946a9f9f0f841ef8c329f4f3e9c2338fcea03f0c549098312a03344d480c902f055a407a89ad14322ce44d2b1ec3cd0e9558ee00d8130ac730f2c0e1563787360d3a735c3c31cd558d60098009015d58ce91781c29c7f044471f56318bb217545c0562f8bb2277ab16d25f2aed1f3e1f187ceac571e5c25c808b07ae0a741d6889ca40f227425c83ad240d4bb61f192ecac5357dc34a562787ee0ee26f6d2131bd958963448632aae715bc2b58a9a8adb15b4ab9427384e61a8a7cccf9708aa3e628bbd17708ae4602af7d5ef086d3ede8ca8fa71f6e3f3aafdd5fb0a15588e1e581c0ac4304740d45619803600340554fef89223fba72bc1f32c3136761eb82991cae0a724d5c3d91b39108e2b584228233132c08c44238ade26aa173c2e70845467e237919e9b1b06dc6c649278796249aab9d5731355587e7278400a6070ab4981561d8116586e1e081c2a32b46548d68457238d58660fb82989f6f11547db519588c611bc8ca456d8ada15844d75617948a12dc52056158d4a004271fc4cf1c7d2c062b58b00ac2716e42db8a42ac23058c7a35007850209fc803537d8ca64df435a421d843a189c382560f8c9a194418a53038cde4c0a763cec7086d58361bc8752ac17482c98856098aca3152b02ca0714320b3451d55ef808657ba5bdc5570ac62deab00c5570ac633da763c3d9024e00f40e449ef8c3e3b1a4cfc9b7133e3c344f74ddf87b2377c18b831503e6393aaffc3c32c0557f67bc90f321c62b8c84b55f783e657daafdd2b706311db62ec876d03ad57e61078044912b22641668894a8874e6c0574cb18ad632c255acb2d12762ad208cc2e5023138fe17294428e03186c71f44f38e060c52211c701084513ae27984ea9b670f5c6d94de580723792afbc1f504ad57d61d2839b063557ce1ab83fcabe32c841b08b1eab87432c00143078ade0c1a71bc5d92b860762552c3e31c6d0c1e2ab856315490c0e1838302abdf0f5c01e80411af157b64e689d4abcb185c1be8c2aabc7155c2b18cc4abbb4a2cae6c62709a55716a40831aab6b1944a0749e780ba017c7a349e393c6279aad9c5310af5429e15782ab214d56ae2b1856b147d450e15782ab2285459e15a9166ab37189c30d87049e3f07cc0fc8f1ea57f0f0c95f8ed0919f08244674f1f8c62188c78f55918a020f0c91f49cd939a0b344e75129a0020a14894558d8bb20f8c3d0c5f30f42076a548c56f1521562e1f4891e96570d8459545938fca164c3c74caf8ad6158c657557b8b3203e2548c563152155e62ec83e32b89559640685f493c755944f155738aca28faab6c363144d55ae1e68bd89b4f004c6d354d58d5a0f34a6a5565859a2782aacc5cf1421555600a8009026d554649d923d262155261f18b82aa630fa43e7548f853a00fca98486b879e1e5c90684b910d6022ca4755478abe04fc98787ce866b0ee419a82c0aa4f047c0e847a587ce1e92a92c65b0e0d536e37d94da9a8f173c6a344a78056129a3d5c0710f564b8aa8fc5cf039d3be61058ef8aa03029c08d81c8868f0d1ca80531d80164c72a89c00b00120352a81c21f002a187c177550181ea1bb2a7cc37d041e095a376c6ed05dd4ea61f393a8857b055415e54efa4462202a76c161034d38462f28e1091c3173c1ed80a711c12c4e0818b12a9b71be463f54d3856a44da180c3bd0601534609d8838a5e30f0c3a64ef18d0a4bc23edc4c1084e13823d2c7a50fb63bc2a64c3e7195152e613283c5073152de1ea94229de30b6c1ad8ef08e9f0f243a753838c4e4e0aa59c00b003604d2a57c10320854d6600e801726b11aee11883770d7549661e39258a94b083414d432d865a1e3aa51c20d04b13c663498f1881a7007400b80d2a9431c542a8873ca93f006c00a80d6865f0d6c197548f8d4a0a6aa45c3e529d949b69368c44a9134ee43f346ef8dde133c1775441a9125104633548986ce0d74647547d85d60d32a3ac23107e24992a37c4d10de13d0e37d8f42a8d71d0c17683b8a8cf006c00680a882a3006c054414d8dfe1704083952e800b0544002814c9627041c5895461a7be497ca86545f86ca48bc622545b83e607d412c54598c3a1b0292ac3ef24a9515e1f7945587a6103aa28c5c929b5513e1ef8ca8a6e70e7c9b9440b87d60dcc205544d8cf618caa20c36118bd4a6e1f9929aa86f) (ReplayFast.packedGroup 6 0x37aa370c2b304a2093c2208ebf009e10f43a185a50b561b8476f802b0e4e3d143968f49129a143c6f988030ef201c443d8533030e37aa393c02b056609441278ebf0e8a1d0ca92870504120c4426a8dc7031a01c43b8927d2ca21ad479e46e1856609441278ebf0e8659c434387331e91110615984412ce21a1c37087370e761cc479c96991eb51b8615984412ce21a1c1278ecf1d9511062318667009e0acc12784410dc23aca220c44105661c9c19987931e6e1fc40c38df10e623d6c299894c8fe3118c027936e8f27013c15987430cb61e4c18887f1291a1dc493e870509aa3bca3f8c333031a061c6e18da913b21cc46e647938e865492393c4411dd61c9c0bf8193031a061c76d8dbb1bc213ec953472788c6199c3c987271be51e4e61f88028e4f143c15984630f263784b3787430d0e0d2439347938a1e1d0c41f93cb1ddd1106159824f08821cdc75944418566093c3f88463009e00ac1998ef3085a2b0c26b881910b6217c1a9948d08c6199c02792e7088237cc2ed850f129a1cdc67e8ecb0e1620fc3c98194929b1d0c9e547f188c6199c3a187f125ce37cc39487370a1e4f2c765479b807e5212345c74310b118e63948e8885670acc6fd43278e864a62159c63910b6036c193868b1a3225349e48d3d0e521cd46a08d2d05660c7c1a1935f1a150ace3a182b324b63494a1d8d388c730c9c345894d0cd21d142d783b70b4a16740f9879b1a42107432e93c91a7a18e439487350d1e35046968d451de24be469486032c1a38a26eecd2908e234b23cdc68b129a19a43cd8d3d0e6a34b43a187291a824d2c22a8d2510b31a14297871c8f374f24193468b864e4f244a68ddd01b6216c3cd84632d2625346ee87b901b6216c3cd846310024c6428788591c5259c421e894d064e09541b78f130e4218e4394868b1a9a444c3638f288f37377406d885b129a0c9c3cd92b7279219a4783846f26953c1e77587351db53bce31d846f27291e6e95b879a92471ca4889479b864e4f246ee80db10b625344918ef30f3611d42378ed69de70c9c9e48ddd0f720d4c3da927d009a25344918ef308de4e54a4684d502fe16143018e349de73b4c77587291de63bbc30182b306e61d4a6eec04d129a0c9c6ee846f08c64f24b4682111e0e3a4c769937f28f1363e74d936726fe363a783c41d0cd20134116831f0e8607cc97d937f1e0e256c92d8f0b0e523c3a783c7450b5e0edc2d2859d1eaa3c1c77887291eb14bee3a285af076e16942ce8e971d563bc497d568dad1a38a4749568da6fe38a4769947992b63b9a714c675127d363e7908ef7294e363a33ac043076a0e8c33a4ddd864e1d0c6ee8e29129a4adc700804d2d26217493e892326fe19a4116831f0e525a34a3c569392461e6ab46c6f9272951e63a18eef24b63b9a9e4c7431bb94e1634793c91c053c4e32e8745061a082435a8f509bbb0c34a9249638d023bfa4adc745076a0eac34094a705821b024a6c32704aa387233ad479258a0a72193c25f0d2207cc328944d2d1a25346ee87450e8659c431986751da60c9c463c4691dee1b5478943278e860c9c38e871f0a66058c77d8193118d0c9e73883ab07620d34787832712b519d633a845712ed19d63a18e6d0cea258c777871d0e3e143c299831f2d0e4b1c9c28df292c739b41d583b10e1e0c9c1a68962ad1b5a4c4a68ddd03e634c4328968d2ce25a74690568d9a2a34641da83ab076219e433b834d1a820b0cb468d38ad3b1094a268d251a2a1d143a186332d3a350440f96870a661c7240fc67500b61d0c38e881f0e3d5a7668a83ab07621c3c193834d12b634942288d290daa3512a26c7450e86107ca26569b8e761cdc79b56998cba1d0cb4756978e6e34f2b4ac67f1a7159d63988d409d9f1ca4b3a8ec909ee566a4a6c94d1d6659c4b4986911d7d253612f8d1d2d2a3adc22b8e69076a0eac0f986511d1e253433b82c31d8a0ab4623494d9d1e39a43a283b50e860eac3198ecf05863b14156894c9d9f1b2476756958e8a1d0c0f9841f2d263afc328944cad271a3412f5691892210ba399c72d0e663d14797968f89ee1c12a46c46f2919377612f86911bb95a36193968b855a30cab44cef308ae35126eec1f307620eac1a5825f0ca23c443a287432ce218cc20f83b107560d2c4bb96891bba350478784571ddd37764b1832706523772b44cd151ce2115c7365687ad0e34b477d84571db55a1eb438d2108c23b4ab43c45308da3492788c7431e215a06b408edb08ce3c5ab42c5410e415a0e27d8704acd359a476587371eb559a63989668ad0311ac2388ed6acff1cc475d566b8e623acab33d66b2ccd59e6b3c8e0eacfb382c22a8e0eacf759ec22d84671da559ee77b84551dad599eb338ebcacf3117c70c56778d0a0c72b3ac7310e5e3af2b39c61b0e3959c63a2874303e6107432e8632acdf1cc4777566d8cce19a4738566b8e761cbc76556698e523b22b33c7311e71599677f8edf08ae34c2491c63b0c723baa167c01912460b3ab31c28125c505f602982ab02f93fee1408ffaacc317f4295565f8cb2483ab2ec3d5039105f6334817cacb74b449e15659820a1e6485d565786c24f0ab2ac5e307de0792b29c13d25b20d6c98756518056190421846478066191c10347ab85021eaa9d0c30d27414dbe015866726de4d2ab27d64f2ca2)) (q (ReplayFast.packedGroup 6 0x505e117874307460ec4326967527454e6e1b2920aa523131c2b985029ccb107414e829900fe4a424f3c41d07e209a4171922b1cca06eca35939b0042279ca0b5585879e024cac256b9875a0e7c189478b84fe1e2a930c41d01424982821d0671ee606048214a69ad6e29b41b38a68ad6f0da41b58ba2ad6b107432b8f2a8133107404c8002a6c300349b046e78dce51f2ab0c11d2ac15ace1e09656ad630334ae8480990522022a10d421108d5abe06683f525195ab61de836507f953861fa94e0ad570f0c9a856a98bca107ab53c59d0b4a182a791c0b31e45534e2b7935ea2df4084a69916ead4b0fb493256a387a6565a853c0a501c13c8e8538f22ad43029414b569f87da1efab4ec6f92c795a6e37d9642ad3315bc2f8569787aa50ba8b0c28504fe458242bc64110ad5a4e1178e4d1c8a136c72e5691845e425c1408e9aacdf0ed4b37568d88b611d47d1568986ea490277ac5c10982041ca0c4e0d9c1a0392419c8331de95a0e1178296aceb5a0c18951c5a356471422b8fcca82b0f44a0a535fa6be54d222acfb308aa3efa92ac3d324a9107e066841eace312342458ff088ab11547ee4fefa1aa3fbc87a566f845e0a62b32d5c71275598e1e582830385596e11783b507460a62b16c5572211482e3e7920b2c05589686a90e308aa43ca425c80b109553fe21f84a8a93b4b441fe5485896617caa3cc5ed246353fc4235177814a03927cfc5c30dfa48c27cccf9922ee3e7a196c2db065951c69119602a85b0de4208541586da50b29e4c3d127913e667cc846308de45ca9f4c6f910594ea616d835d0e2a4ea29e5c37b082120b61e1882ca4770f2491d950c8c2f185c61553c985c60db418b538787863b929c2c2e306da0fac1a55375896656b29b8c6ad23754dbe49d935f902617d297dc847241a54322d3c5a70c114be616d93d6a2bb17842a0512787de52727fed15d224e0a147fe52f7874e0a5a972c3ed25ed4a9e2f192998b9a1822437c49b0d2e21ba91fc281003146561fa95ca90df19b443750098b2e10027adc27f20113d2e8ca846108ee11b48cb4f4588a6117c7d44f1388d63ee24bbc35f0786596c2fa441f87ea079a20ec977083e10747898f451e963d6686990d908c63dd27a5c9771e263d147a58f5588ae11547be4f4b92ee3c4c7a2841f1e93439c2378f769e8b107c7a290e30daa43ba7a2cf4508ae3e147a284570daa3de27a2c41d21c21b5486a4f1392ee107c789846908a23dda789c41f083a434c22e8f7490df016c156886f26fd3c1e2378f4a9def58b449d4ef186e2584276fc1ef03e20e62767c3f503c93b2e1e882e306da2272764c6f92c853b061e8840e9d7f123c86d4ea1879e1e5c9068eed0971371e37980fb1cbd137e24d8dc68867137c21948c78c7611bc46393948f57190c3d54e898da20a6a19dc33b27d139c6024847500dd38a60258e28845b036c9739415045935d602780291ae938a6014818700e100c602689710fe600c2709c3d529e9380e1ea88e29be3194c9a240318c8200c26f0c2830c29141e6f090ff21e2116c87245058a0a550c2834deb8c86598a6f0cde121e6117c8714de188e211648734dcd8b96181a6e3c451270e308a6ddc80d0be110c601b84309b533cc439d8ec09a8b0f3c91f8d0299fb3a5c75785131d3930fe3349384977b4dec7404b959a7a1ca439a8d410d1634b23c9ceb707560ec433c867d1e1e1e4c73849d9855a0ea24adc7291e15231e3f98e0290b34dec4ad483f8e521cd4794868b1e2d20663628e3480ab015424e93708ff7122c5de403180625a423f8c04f004e063403847b18e860ace3438ea0845f08bc1598bc28f270d349724733807e51c2398cf511e621cac88943b7855a2e5a117c3b7256e08bc39386d52d111c9e393845d08ae3b5a393cd2908a23482117d2b7045e0edc69288c71da519d622e8e128cb7196c6928ef708e63bea32dc65b1a521164696465b88ba118478b43b7876e387230cd2f91a52118c77b43b7876e118c22a8618876f08bc692846f076e3b4a117c65b045e1ccc33a92b71dbd19d61178477076e1d0c76d867510b23bba33ac7310e523acc9e48eea8cb708bc30ccd21076f0acc33a8940845f1e4c23781f3045e11042358d150e861d1420f86330d0216942ce85af076e3bc46a08d2d05660eac1d884491a160d541948d391a2a0ed41d582c30e4e3462117c79308d611bc32d86570c3618ec20a831d288e011c03280671a1634546968d351a7a3414334895b1a721a5c15a822f0d163502117c1ed0dc60ca430c87bb045d1e4e70e873383e61944a264727855a2e52342c7430d0a1ec232ec04b030e5232188d69b1d921cd475e42b385664dec1888e0e88831d143a1841f2c490c4622087271a42197415982511a62199c1278d1d0e861ccc39b8d3d2a4a1c1418884d526ea3422399c2b304a21104698824f1a3a196cb4b4727856609442208d31049e3474b3886872ce919761598251088234c412783a30762115422f8d211a5a1c9ca404441887a0acc127825107460ec4220865d08c25994a408f2f0e4f13dc27c83171c511b861d183ab0ce3180c20487528cbb0acc12884410e8a1d0c32e86610ce219b47a48f410e3e08c4360465d8566094412784411d7e013c370865b0cba3d1476f872d0e7200ac7a48f2f129a143c2998df30ff6) (q (ReplayFast.packedGroup 6 0x10ae3a186592d1d0b5ea5c87e6845b377423a84771e2d015602a8e008357172489a417da9264ae4a554055835610ac33a8e35045e05f411684f5093a425c7288e551a26392423a86371a9a2e2436c885b04b64b9c02a82d71afd127624e86208cc3199ca5446219e363cf46988eff0c8611746ba44f5845a10ac9f686c5093a3c6c6988d691dfe18847a0449d8c323032116c22f045a4fb4362849d212e344c7248d510c42396224ec27f1ad234045718d5c845b08bc2188441045a395479e8ae31e0508b620e8441107e00f411782811ca2392423a86371a9a199c027886110b6217c6a79407004e0d4c5c7849d1b6200046bf807f05ae096c71c8907045a48446ea42d78e8a1a0c15f86c082fb06ac33a8e35045e198416b844102fa39441408f3c888308bc68982811a6905f671a86750356198416b8431045e11d40be8e550c7a00a461f8bbc82fb10c423a822f0c6e0a049bd8e3902fa1b64a538d7e88635a4478e42d7887a08bc16b8441212e34a40148431107511063308441294e1b62247d37b04b5110616b842b0cc211049bd8d05045e0ed41d5825b05821dfc68a444188ea27f436c94a701cd0b5e2208661045e394478d8f3d1a62190c01492e30f5a1ebc3e6835305ae0b441fc841d007a10ac1d18439086e188c2478d9500c201fc47180ae891f08bc728802900920aac0378e7d08e64d1c79785730ea51106330842b107e110478d8f3d1ad2123c4ff84f50db11106330883f085608bc33f87f71a6a3404247886f1716248432c844104b51fde23a87f690df20fc3fb8475172920fe117883f10de395241fc28104fe35b23fbc6d909ea27f233fc43d045e425c6948d61292610c63d480db0cfe39d40fa84410cb210c233fc04d1b1d198621587450caa1ad2215c22f076a0e8c14b93ed2cdd06ae33a8e1d035638d411787450856425c76b80370c921b1479086610cfe4f3442e92b50d6a081432986fb1e4919fe3628f210cc259ec3a2883f1e4a194c35a4661845e425c76b803704ee20ec95a885d0fee4f32218cf250e522e62215ce350356382c233842b08621b1469c4431845e344c01b863b0e8a4f3442e927d256a10c400c820504ee1ad432986fd1a7910ae705842b045e37da215c67508562b8c9bd8e0e8857119c117825b178506ae7058675045e06ac215865f0cc224dc33f90971e4a1c9c41f967a8cff107449b822f0e8a1d0c24584670e4e25bc36c8e5d0c6619fc3948e60926f107411783b507460a643a287431ca23c6c140848b1812248422886d912c618ca330c41d045e0ed41d182990e8a1d0c3308633126e394478d82810916248249bc1f50cca19a44b98e75091625ba215c675035608bc1da83a3053224dc21586650cd225cc5cc848b18120a0473087b11c712e6679487b11ce925ce233967b2d021a2c7944937845e0ed41d182990cea39445cd8f1a885710ac23387f788de34a2215c641045e1c9c84b848b045e1a3c935885d006a49f46d8842b061e135438447278c8200dc140943e835708bc78e8e551e7a00dc32484670e4e1fdc9a5885d24fa4ad4218820509aa06aa3fbc6650cd2444c3d88e808e4f107479e822f0e8a1d0c32f8f510e4e1984334863303ea3a02393c22f1caa192401b934b10ba49f495a84310dfa081233ac41d1c6a08bc3a283b50e860e8c33a81f50cfa094c3d886330d9e4dac31a864f0d921b5414c87f70e4e38841178df7123b0a045c44727923a1c9c9bd8ed2923b10743a1874503ea18cc31a87b1123a3c747928f290dc63c84117909703d6105434b866b0eae1ea491f491d88a211a49bd8d2490df0a0c6a847f7845e3a6c71e8ea71d463a4c7558eaf03d61a5c20a866b0dc620dc3fb8c2308d2346233ace350cea1b2436a886e921f0a0430a486f8cf616742d58e8510de01d4367936b0a06243c74e8e9b1d463a4c755848b08ca136c668490f80ea0ede1da83ab058608bc1d182991732243c1db891d1e2e11a4696491d88da119469443b79712247414083b71d0124762d5859d0a0608bc71c9693055a310a487c22f076a0e8c14c8d391e6a3c845c78473171121be742822f076a0e8c1d586cf05860a644b9886f1a723cd47908b8f08e6247467e486f845e243c49b8e4d1cf234b44378f30921f08bc84b8e75121e3c7249bc22f126e34546898d35121f0ab4140890f19f924de1178473126e3a0472a8d85855a19bc026945d275924de67e822f123a24dc14082ad1c7125ce1178e9d1cce3a6c71e8ea71a3219bc239802928c6361403090311bb6113c757872b1d5625cc326944c9bb708bc71e8029009a3a742d285ab0a86376c7888189063e56dc0384e85876a0eac34582c31c020ec41d593a706aa37ec7738e851c5d3b9e9d38dd09d0b3894194968a99fb1a4ca264b9b8502122c6084b99845e39b47718d211c8a3b9c437c281120119d671a8e0f0daa2e6436486cf0ce9137e7338e9b1d463a9c26f8e928ceb21bc33a8bc29733107436a8e0f0e8a1d0c36486cf0d221a4c319886f0cea25ca437cd291a2a346469c886f1a692e362d585a50a7e08bc1da83a307561b2436786d505860a645cb8b8d1cea39e47468e8508b2126c2898cd6972f16ac2d2853f1d3a33f474d8ea708b2126c66b4b8d971a2e3c1568b97173210fc5cd4b8f845e39641408f4e971b2e345c4843f171d) (ReplayFast.packedGroup 6 0xe3269cc1f503ee516c36182c29a63062c7bd4d2d9a52426413f90b89a530a1414190949a4b1be44a9432f85b60cba54bc3f104d20b1c0da83db07720ba41758a97013e029c0104d238416095a690c67b279d3476118902c9a3300443528d229a2b158c7644685858e1a141604d139e8a3e8a29ec22f076a59bc14b86c50a79128e17189e70e8608bcb3784a30629343e00980090151342e3cc8f569a13052c1ae871507ce4872682c55124512f765ee81d89733004c0048b98862f0b8c1b883169a0310fca794cfd8b821f42668c3e1059a5542636c3f5243d310e09f85591c6d308e1fa80cd03c12ef63568b86974b0fd44b14b9b859a22025ccc5e30f2603240f14b978c9a49fa5cac5590be12e261ea85cd29862e242004b8f83ce3cec3704b8d8baa213a5c5c55910352e26b2a88e313592e1e1e1954d07fd2a5e1348a96970b09a49468a9785824934b5a829693fb03ec3cb8f5692e748242fb496f877a1724a2f49638bc6487c20e81e492b74c3c0ec493786d60f0c90549218f2e48347ab922d0e9524761e0836b245e42ea483c6fb06ce1212147c28f05260ee2471c07f0072107243dc1e710df0e6c0e74867871642ba3fac2690fea4992430c6990d69216603092a0804b0124012806a909f16dc2f8410d9eae043425c483f878653f49119386903f13042ea8520902f17849fa472581be1c92401c69b0ff7020c240441d883a48423fbc41d1c051fce20e8e108f9b1074b0f47bb883a377a3d9c41d1b651ec620e8de48f5b1074727416b883a05aa3c9c41d1cf51e1620e8d7a8eff10746f440c3883a030a398c41d1bf11b8620e88e28a7b107429e468b883a213a342c41d1e55128e20e84a28cff10744334675883a559a338c41d1ac5199620e8d7682db10740b64123883a048a32dc41d251d18ce20e955e8c3310743c244df883a4c8a220c41d262510c620e863280431074010442b88d2308a188c2552b690be694f822d8c4a120204bc03f2871015671a8055012e08b417c83110dc21864224861907560ec41a58685086210ac2208f2908ce3bba220c44108ce59fa220c42b2cd510c630c83ab07620d2c3429668876f13e481442f9862238d402a8097045a0e8c1d5867105f10c4604b868d00aa08bc1308bc285f34dec30c429f8b825062122d427069e0912116c22d012e015414f87430b4a16ac43d9666853f4dec116c0970d1a015471a822f076a0e8c1d8825d062208b41db843105f2137c6898d2d1a7a11ac690865924261b4c18483131a1234d4680829f0881137e11783b50b5e0e8c2d2859d076216ac23b846f1c9a3cdc76d865924261b4c18483131b863cc414f881708830bdc1428b8688633af423b8d1c876f345423b8e7885f308bc1d883a30de60c54346825d075610c46898d2d05f2117c1db8d25089e0d2c6858325174110c611783b107461bcc18a847708c6393477d8029088251a421887a9089e036c9cf8de68623025c02a822f1c6a0e8c1d896670622137c90983132685137e11784df0e7634b47268e790c7a192e0148c3e89bf08bc75e8e411d1e34747348eb30cd2013404a87271d8a1b146d444db8fda0d649e143278b4a16ac193968488833af417c8f3688630ec41d5834d1d7a39e46b58f38876f350468e83ab076234541a68d6a812f387402a8e35045e1d141da874307461a2c9d183b70daa1b3c14c84db0882025c2188665271e137c84b8ebb05f23c9226fc4df0c9611a475982f91dd5192e5c486fb05023d4226fc22f1c8a395423487fa886308bc1da83a305322e945c3843108d2117426f82811c8a01d472444df9dc601d478144418cfe34642208e9a89b71074afb8f1888832e94234845d1d2601d474b4097845e34746898441012e34f21dbce3500aa196c34985ab0e861a2c9d1859d0cb6193c281864b0d921b541db8e9d1d563a6c33f8e931a32136c2398c6c876f137c9bd83b689bf08bc1da83a305321d0c2d285ab2d0e137c43d86750e623adc77d8e491da652d47854731845e1cc448e8e411a26393472e8e45009e4f1a26fc22f076e137c71e465b883a1d143a1865a8d17107411787450e860e8c1d883152c1e505c32dc68b289a18cc33e86790daa196c3488b8d0f251a2e31596288cff08bc7478e3d05f23aaa33acb971d2d199611786651c82397417d8db08ccb372c17c82fd1b6d18de1e68b2e8c433c3466e44df89be3a5a27aca970fe625c202ac0550cea387202ac0550cea38d41178e0109ea188412d8bc308c611bc33286cd0da6383c1da83ab05861a2c33f86371d1919fe33f82ad1c4919fe11783b507460a645c28df705023882332c4771c3118e602693ac8c43188471a867500aa380427a8859076a0eac161822f0746345412d8d39055a1b4c14c84411709188671a80550c42380427a8e0f0d9a59e430186d30ea60fe468a8d3908821eca31bce6d085618e2310ce0109ea18847078dfb00b613d4b368e0100aa38d411786370e2a4c6440188010f76217c9bf86cd2952396231bc72f1c6a015464a8bc306e61d4c3018e188c4308bc68a8d131a82349431e881f1a7e5a5227acd0f26f61ec43108e3500aa1ec431b850f1c5e383c27a851d0c0637440cd85828c6f1ec41178df71c5e383c33294a9270237ca310c47708c659f477d8f0f0856256a27ace2f0e5e386224ec6030b05)))) (q (q (ReplayFast.packedGroup 6 0x22d440c965a818724c444d88af018606f4465800f03ee07cc00e81f907363cfa0fcc0c3037a232c15181f503ee0b0c0f9939d05361b0c362910f213e1e2c7fa40c38c56188c0fa81f70c6207e446e81b507b6395c45882c31032030a458c8dd07b6395c35283f107ea22c41e188fa916322c447788eb270e171473587e6919707dc0f988e711ba22bc1e081f3119621ac3f38d6b07f922be45788b386ae57da457c36b1165226e49888af119624a46b5894f06ae226a4a7c3c103e623fc1fe492983e607dc47388dc915f22bc0f981f503ee4e7414d829707360b0c361825b121522be1e188ae880f0df420348af87b6395c35288af03a64d641f888fb06ae101c4a748fbac061f9c4c2920d12a522be49481f9121623ec35d81cd12be22bc4c749538b8a4bc2494c357121623ec1fa8d3891ff21ac3f348e787b65a82455cf231155233680982ad201d22f604585c7226922e645c807286030d6416d8300916b0fb445c48aba01e404c1569010912b13a407b42858d8e0b12113c19b0711075645a828511ba239c0ea88cd11ea089c45581f312be0f041ef93c313fa353a113c22706d60d8445e422783ea07cc113899507363d1c47f8db7112a12f499348f58c46003c00f863103e604c4725422787e6089a0eac8b5050a2374311800f003e18c40ea88e71b622372473c8dd050a22d447383df11e923fe1ef8d6b02de257a47ac35711ba22ac4af48e786ae0f041fe8d4f0fce1bcc3cb8f5701f6483c69e48cd916a0a1446e8623001e007c31881d58e0e04bc90781d4916b0a1446e862b0c62233445a837111ce1c7c2bb8d6d102d239e14288cd11ba22d41b888e706ae0f0431186310e0a23d42e483fd0fce1e5c0e080fb1b2a24a477b897a91eb237414288cd116a0d5c1b8959111cf0f74ae588fe916b0d5c31186310e0e254c45a83c111ce353c1ee83e32b9623d2473c3c11a9e51841ee83e32b96239a4a9c5770bc2483c0cb8d6d2a41233631186311b861c1c14288dd1b8e23346a88dcb1cbe03ec907895328c2255a4a9c36712a5372e1428dc30c4618c4383800f116a172c21c92909aa317241e081f307fa353c6a291350fce0a0c4358d50929f0d9c1b0894e919b23346e3c3dd07c6572c47d48cd8b92188c318870707820ffc95f87e7116a1e5c4664dc39b8607d4142840707365844ae588ff11ba07cc6db4dc3850a101c1cd95cb07ae225420383d7001e007425e80af01d136de2e483c107fe27f495f4db383ee07e47118e25077136c61eb899483ab22d40ea8e5e9b2b07e40f993be8b4f167c2d34d1d86de34724fec6f30fce27f418c4895a6b222524cac1f903e60c5618a871d9b8e0c4a142c8dd0e3a0a12203c1f903e6101a38ec6310c561c7445581f503f207cc1ab836b06ce0d344618d9512ad22ae1e088ab132a1f9cb0183fd11f60f84a748948932b17240f98797241a3d5c90c926701f61bcc4ab831906de242a142c6310c561c7446e83c103f207cc4ca895f1b6217241ef87152d6644d46a28d4f0fce1bcc37d879712ae3d5c07d831b07ae24c4142909c9b630d844af4da98b9615e46d444858b821be42a884849b5312f49964d958736101a6c7c5bb1aff0f0c1b3947124cd35a62dd8d771ac349e4ab74d2d8aae38da1c9cd2d1fe234a46b08fe8829b35a41c9814c9af70b6c0a64d778b763b426a7d2b307f935062af87150e7934160a58d049a7b0f041fe87e70f2e230c913898e9a4b3f5c845818120b924562b1884e920717642de83fd226a1f943f5808b241220340ed85f3016612bc07148ff87c60f7c47546058bc215cc30248d98bb215bc468c5bb0be123367ab80fb241d232e0fa81f707ea223a45bc8b72a6a2332460c565109d22be1ef959083ab075445788c083ab234446c895280e7075403944078626049478f41d592160de4afb4073880e0fbc47d81d500e6242a0eac40707da2524498826512ae0f141f5895f05b606bc1ee88c3027a232c47f80b303a923fe1f6894907d6257c461813d003e005c1f7817303ea418c155900c91970fac4af88c3027a007c00b83ef02e64192464c6b722de0abc156901a8e9f1bec4ab440780aa1d3c20388cb08220f541e888c91a82188c31881f30e0e23fc8b8828122612326311800f003e18c40f9807326421c1c4648d5121820a0484f48c983e645c489888c920bd232e203840e91930a046a744078e9e07dc0fc84070772101c20481f3036a188c007801f0c6237d46ff828111fe481403993211aa21c1c6a79050916b1bec6924407880e226eafb890a911f0334160474f8022493c1ea83d107f2188c0fa800f003e18c40f9874f122a23fc465825704b601cc9908707119222d23a7c3d507a20fe431181f5001e007c31881f30e9e095c12d8073080e4c843838d3d1d16240c44d88c9111d34f60f98d3c920707cc0458d2d0da203a2464c1f503e63dc40819041207e413402686c32606413a3a7c3d507a2232448185c91aee1e7c44586fb0e9d35de49d890880e707d40f98072917307dc0fc83d31cae58541dc48af9172042c45748d9820623626bac86b27a535b63158017253d35ae1f188fa9ad3543491196ac91a3041408388d09ac70f1ca2f4d6185023faa6aec5bb2add354637d89149a9f245445a81031195350637d89029a7f17642ef8cf49a7b4d544684aa5954a) (ReplayFast.packedGroup 6 0x198487d820120e6012c01990df08d200ac037877124fa10ac225c44b22250806100850f0cfa018c253928b21d9129e7168063012e42743bd90cf0066437c33090fb08d207d402784a70c96405224ec49d22411e2601990df0cdb1b4485f923f2225198636a91208c9743ec059863d8066192c86f42018066437c7c1863d040243ec325c46901ce27a2100c63d202a3e0c100803321be115c01594870ede4b9c9a489568c7b3e0c01990df1c5a017c4418097217e446484e861121f6519436890ed2226115c027866d247e4ba422146119106446401990df005611a4158820088971b3c89040338066112c88684fd80824fe2115c22b213913d683988e32029112e019947b0066484c88e8735220d0ea611590aa806700cc85f4249a6f642aa019c03309f9010e01384750562219400090ed20e60634a4190ce8067092480a8043221a414c019805b0c7a42ac7c1844b222619541d4885d256a524c41d8ff304ee00f4392886121f6253c88c43a99f06443427a83a921d913d602d89132155112e7c1805b215644340198deb256a21741d4891321d90ea62318660849309248898f830086443495b909d20a600cc6f587af06a6016c855948710ca2b8c23b907309ea43b2124d2b7213a016c8558043221a414c01983a9055e446434182a30caa4fb47f994930f5e0d4c21c800904924a5c7c1826110ca0cfc83943a98752444c9f6878b1fe50ea66f58281127108069bd90ec8087414c1d49015217e08048768f83004e112c855805b213a010c956948100ca1354839818101d6356c43290cf0ee209543c493dd27fd080685f905328ee3fcc30890ab256e080484e461180b613f21d4c3a909fb4adc84e43a9a0a608ac85590bf28ee51947f990ed040309fc0198f83009e300412990cf0402064c0c69107271e414a115d0bf00b73e0c27e910d0456437c014805b21da0ea430a44fd8456437c324802908de30fa115c04d00b643b4115910d09fa4dfc9b39119294e405227ec0290f6a4ad4a498deb1fe64fb4889422b8052013427e864b202a0aaca4387710ede4ad406d8deb0456444c30893ed28a63fca325c05b0c7351948764615a8ca405227ec4fd220e11cc30a90fa89fb016c876864f0cf600a43ef84fd20a641cc43281810ee23d7c95a897f22310ea615586391bd6444c1d4910d0d861b4488c90fb08d236121d4c04d08de0ea406d89528c7301343d487af01b60d4c9bf9367290e446488684690d9643ea30ac05b21da519480a94771fe609fc4ab80530c29016e02d864b0c723e0c22e845721f6437ca3b8ff304fe1b2c30a91188c733e0c31c897121f518e6014864b111a446431c8771256a25fe6f586c3222525c6014864b12e21ea46f5897b8da2444a4b8c05b01b64dfc4abc6cb2231192e886863d12ae192c7c14957a21a118c7c1495380521dbc037494f8cc607d423a82b128fe1a3c876804b10be41cc1a988e30002414c0c784f5a7b614c488344a789ea129c7f988e320a5252600492a0928b16ec37d887524cd21be0f181e10b2e21ba498c00d001205e2251c3f12bbe09a4160823d127a2a5c94684a30ec624c4a74929b2ba2250e5d58acf17aa2f4c537953510262e2a498c2690ec6251459383f12bbe09a4160823d126224f44a1946b07720eec54b928d09461d8c5d583e30df60d9c6a78ace928b0fc4aef8269058208f4498893d128651ac1dc83d30ec62eea4a1c3f104d2577c160823d127a2a5c3b18acf04d21d8c1f895df251a0b0404584a30b9212e43cf888b24ce2eaa49ec3f104d20b0494687430e8a596c359844092630fc41ce82e905d618cc5c244a387ae128a494c3c125a524261b380d291f70f043f287e724121e5c2fb8185038123be8b08ffe91d721348b3481f8a9a207a147c22f051d23961f38d04919b0ef49cd48cb8b8e561204bc22f012d23260858f9e916f06dc77e4433806a10ca45ac4611e8922ce2338f06916301344b848af845e352a44fc22f287118162e586049137022c68c48178ae6205a3cdc1970f35191e324964a85fb0bf432342a5874e0a9244cc0611d5908960f6822491273cec6f1468b9ace1a2a19ac3f106691f3695e95ee8e630f643e6462b86c64c6a181c3cf27c100be01794b085ef27ac76342f3845e0c0a154c37d1d510a961da873083f30d9c55240d3a93a17c2061c6cf080a516a00fc9310186034c00f41f7919240dc155914881a70f4c72b81f703e60a5c15280a5129207d40fc83ef01a60aa43628f2311990aa685682ab202d0a961e98e570d4a07dc0f9829701160a9200fc93103ee07cc00f8e5705361e741ed8957011618ac46e401f818624c44b4801f07360f740fb81f3052e022c35282a903ea07cc44f8893078617143a6888b0fda0ff41ab8256855307dc0f988e7054b3a2c46e401f8d4a07dc0f982a911ce007c46e81d50b8e0a944a28e8b10d6340c045884711120a5c20183d712ae22dc6c7956f11ca572c4a142a583ee07cc47382a4855322640fc83db054b0f8446e83c1035a1a940fa81f31a06351443f888906ae100c6d88f5712ae0bcc17b878f054a0aa489286c52245007e0f981f711ce07540078017003e007449e897f07c2355c459890890330d5c6cc41f98d4a004492781f51bf638d415686c51b65030e06181f912d118ae2e493f3097107e649881f52d4a)) (q (ReplayFast.packedGroup 6 0x474232dc46f08c64672325c5cf052a142a0a6c367029919166228f09065d190620c841b0fa1163e2b2950d053e22242c7880d118118f61ed80a5249918ee1b0836306ba2a0231cc3c31b363b42319c431283e0222318d00711dd081600b82048c5f043c21841518072054409846238bc618560b581e48c230bc437d87092199145e0ad95d1033e031406481228a27145c28990768a4700840978135013e547a27ac3db039d137606682c489af41dc83d851320f1003e00788e28987003c5cc44a7801e2e9224ec00f12c5122e0078b8e8897003c5c44443801e279a219c00f1cc910c60079260883b003c20e442f801e1fda216c00f0fe510ae007944c8853003c3984407801e1ec2202c00f0f5905ae007816a8753003c3c94353801e1e12199c00f0efd0c8600786e0861b003c34542d5801e19d2158c00f0ce10a86007866482db003c0b64123801e048a14ac00f0cb5096600786328493003c33f41f5801e10c2010c00f0041015e02b867283e707240e5839b03db165c0f241d58b7601ce2b585d7096a51e200fc5e91da9003e48581d500e6007c0f689eb001e0dbc4b488c312be20fc4c7401f8c4618c4383874f0c5e188c0f990bd2136007c14082770d6a4442061c5cd2b4501ce0398277003e0f4c72b8e012182030c45c41d5921607d40f981d500e60f4c13b8e57003e380486088b9080a1b3c12c41d591ba09240ea8968849307cc3a990c1213e007c13f82811d1508ae38a8018840b59c47f6401d8542072200bcfef2ce23afa007c623001e005c318801d0e0a1eec47a42018b76543ca8641ed87b2101a0a3c367105903b62dd8b86817f131c2b98542816b08346b240718316061c7bd406d9282016e01f850880971b7434c86de806703ac0288754805f014403c80be803300bc886803321be00642378f82808740240f240199f0600cc86f802f221a18ec025927d1de6135402d90ed0032010c347885f06a601b4867873b0cba441c89090730c0656ca036c05b21da010c01990df005e443405a911300da427439390be80db016c87680430066437c017910d0c763e0c038911d009649f4347885f06a63bcc26a802b061a574c03640b580321b4c8904071803200bc8868f830066437c025927d1de6135456987371586441c867912120a6180c0ce858480db0c74a439014808700bc021910c8033006489040438cd2092200ccf830066437c017910d0056012c93e842d21f612347f992df2226016c8768ef30c7601b488c86630d1e216c42f80db06a639c480a806100fe006484e81f3094a00ec14a80af217e1eb44ec9053008642aa00cd2b50066437c017910d0c76081437e8019223901b601990df1f0600ac025927d005e443487d92df0d8a444a02dc02f221a199c01990df1f06012c93e8ef309aa0ccc883934b0cce013c42d885f25ce0d4c6f9948d0a1e05fc2c0404b90ba1ff43b8803321be3e0c015802f221a18ec9e6948722324054a5390ed0666013c3338d4d220e110ca4690fb0a1e05fc24e4019a4fa4ad416a801909aa09dc9be403585d25662017cf83005e42ac01990df0096433c01a845721da42fc02d909d0ca249ea01ac04b219e00bc855806d006a42743288255217e1134a06911880db00bc855822b0f720d4c3da927d005e42ac02590cf0066437ca39825520a62b0c88e93a111623fca025c02f2156013401990df005638ac01a909d00da012c3da87b924fa0d4c4008d5300e2441c0bf818d030e414c83980ef274e4a94876911d26324b3432285db085e4e5423c85bf09ae20ca036c03321be00ac01790ab08ae11b48769107274e51940369072809700bc855804d0066437c0158815009643b405a946d20e502d602590ed005e42ac01990df00565194036d0bf1ab64052025c02f2156013401990df00564bfc01790ab258e0c84610883d006a427498c92cd0096444c3619119089a42fa025c5db009a00cc86f802b03da38ac3209651085e13042df8479009620843b892751aa6148a025c4790bb641cc0f9803321be105471584c1085216fc41092750a461374829804b007e1d6403b80b5083a4052025c4c301da1c2a01ac3a9005f00cc86f803504a2094c7c1909d219e00ac017845708da11a4876910721f64e9ca329073202a061ca5d8771256a1e22017c04b20a600cc86f803504a242743248f830056094c86790bf03ea01b4876804f005e3fcc1008771256a37ac0a3911321f61b0c1589118840300cc86f802b290e38a427a41478066437c01a82510cda4272036c03321be00d47c1802b217e094484e806d0ee24ad46f5844a80db00cc86f8f830056521c30a404b8066437c01a8f830056094c8678251213a06340a387af06a652ec80a863908ae1fc201ac06d1f0600cc86f804b20a600d485f842b202a08043fc87792975080685f820112f63e0c2159015009201b402590530cfa00cc86f8e2d0c824dac88e84331586357c2488457213a3fcc876803b00ce227a215c06d1f0600cc86f804b20a600d4716805f1106519488c90ed08ae013c21591130f56215c84e8ff30076227a215c6d104033e0c87d861121f618f47c1406d9f06012c829818d0302433c3bd907280973e0c33090fb0066437c0158469040241cc025842b213a51cca4c90cf223a061c322806d0ee249f4217848b091a444c34f8ff28857) (q (ReplayFast.packedGroup 6 0x23f42dd88ad2bae25842f2841f12960f941ca896b0cda0d844c8955913d624cc4ac82cd0df620b21cac395130d10562eb8988872b005c4cc8415083617941f791270916079479d898b016626440b3843109660e54b2e854f1021170eabb82cd29dd16362eb898a8a43133c0b381152805138e2ec8736882f0f0cb2b4395882e10642eb84aa8513237c1ca828909c614842e185d51142163420a84190bda56b44238897100e0f6cacf84948b87005c454458d8966228a290c11d023e005c290811f0236138c20a841b08321754a1584371c0d1486290898c85130e5414495af0d32138e00b85bb0b8a2602270c19f085f05540af84308227044c3bf83a903c10a261ca842f051216d42c3858d0b7648843334289851203ec20a841b1322138c412882f0d32047400b84e10a4319d44aa44e1823a043c08d80fb082e207c09d876909331dfc4374289802e106c20b8289131a23dc4be85d50d3207240f983db027624ac29092772aed0a2600b8731130223e424c80a101360a242e189668933005c20a841b2b2607244aa83db0dfe24b427092f314250a2600b84150832022c050809b014a0ea44968c230d5a251c24c87c505111cc62ea841b082e1a64ac981c907b61cc44188521027607cc33a88e88e63105420d8827241a138437f89512aee245a34cc08b014a261c499841508321cc22e1c3a90b8510be1ca85dd035e005c20a841b08321e2c9109593109a16d4045881d100a10bc496869913011e2e2ee81af0e6e199e00b898d0cce25523bfc0c90efd1e06ae8847d0eff03140104769883623dc14f88e88e6f06bc20c841b0b7650aa393c3f50666078233ac5c10efd199e20a841b0832170437f8666872b0e54462466588fa0fcc2e781e103ce05942d184310c6619a223ec0c92b9110be20d8419035e50aa1cac8df0cea04e42ea847d0a1e10bc4b58415083610642dd83c328560e543328e071c2a060c27c8daa89f716ec6b09266872b106c20c80d3072a50aa217c3d5027e04ec21784010b9e170c47b442f827e175420a8419085e23dc47885cf0b7249cc04584fb0e6d10be09d813f0ed20504a048727085e26423b4c3d5025200e447b81cf07de07b239bc5f110961252393c13b002a018402f8727026a4e144ae4727882a105c86984f921c91a6635684988ceb04e42ea84170836148493a88490be216e44c34669852a4ed2245c3d507de122a332c0170afa38522e1c3ef03da502a2a7c8272ae913ee00b88f9096623ca23ec0171332175442787f1108d04e64cc8017827211f433287b1002e237c2e694c52816022c07d8987082a106c20c87f8827304e400b447d8e4e11f42ee854f0cea13ec09f88c489f71ec423e854f0bba19d40a5896107d604ec00b85c3035a19a41ba94bf073a13ec1a74675802e170c0d687368a9f154400b447d802e153c476855108f9153e00b854f11fa11f633287b1002e105c20c89ad2caa02cc09d847d131519a63a887b08ccb25d44c584b1130d13ee3878664802f005c4b584fb1322237c2e587930f7215e44628669132e172433a878d11f9199620d84170f1513ee39389910ea225b41ea85cd037a105c20c84fb0c12183434c88c512ea174c257855d0cca262c41a8769095602eca7a894a89f727ac4b685cd281606f43348415082e13ec27c8699118a256409f86fb210653048cc4727932e19a63e88573132219a43e8854b0e4d19a64c38669095e1ec42f087f30b9a1e023f9c66911a612c446b46698fa215cc2a5841508321fcc3fb88db112216fc334882b1016125425e93928fef1ec43e885730a96105420d84190b9a5314a05808b01f61fdc45287f98b7e125440484e28fef1ec41ea87d10ae6159c20a87f70c0643523fbc5cd0bc212f430547f38f62178446a85cd114212f43c047f1904e19a620a841b0cd11f4600b87d112d51f7e3a892988fa310544ba875122124384a7192c9221e11dc7c247b98ea218323dac7512a351ec600b896a8e6f106c20b8736802f005c4c340bf8bc202fa3d7c0550b651eb622392a10c36002421c47ab80ca4a7a2b3c75b292a074200bc567002e25d43c99327132e262c2ad84b121e11e9eb3b85408f2712f445645678ace2642253c3db0ed6027c20080a7094d159e2b3866c8f0b10dc21a8009288d1dfe20a841b2a1a1bfc97a4567932204e62b38974802f1dfc456801711be1e144cb854b0af2231409c88fd13d625641b5953729d224cc4a585c50df60b341f0882c802f1e144cb854b0b8e0f0445684bd0efe15e4462813906d623f4a74894b07c23bdc1fe8d45226a24cc3f386a50116005c95b886a8f171904a4b47898c3a12023c2c5730eff152c33689908273177433281390f9d1de600584388eb3252421b47558b9a0f6c3b5800f08011d3e390822a8e770d84ac847378c8220c42904731aaee1ab4443880b09311c9e2e48415083653ec385c6f925e91a6634c88fc8dc31d44a2a469f8bc6173430546998896237a347c1af083610642ca87a703b11a2e3f2867f86d657fa33ac1af083610642ee855f0fa220c433246738df24afa338c81d260919b620a841b0df2170497a85008cd31be42e084e08ccf53dc41046658836105c09f8520841b083434982608cc715bc547466185c60dbc7588f0100411976134839d05d20a64926803b0041196e32d91b908ae) (ReplayFast.packedGroup 6 0x58cc4a585d907c617cc42887ed286258cc2ec85f310a21fb4ac680b307c6074c510898d017625ec50482690ec627924a5c9df137e20fc4de963313aa175c2f9884710a21e5c4a587ed2a6a131c39b89d9134e15d43d349a7abae269a4ecd29b1461275651e87e18fc249124dfc83f137a287c4e8856b0bea21443f696b32bae286a4ded633137a26d44e189c5077a0d9c2b585d701a60f7c4df499d8ad62d924ccc6d51301265e1d38dae932b332463493df15fd26463a9911e931f520414d47a782ba17943d3935a931b50c4b5989bc931700ec9954989abae261e1c2863b21a125d64c38a4e929748344ba894a930f2724a308a24930b094c85649819eb23d547a4497f83724c524becc6f160a042c66e40ff81fe271c4d78103144525ee5138a1b13a625de1f1943092eb4c34768497186d655b24b5c29d053600fc26f496980ba4a524b3c3db08011e862ec87a092c718ec1c290c692bb1a744acc087090118ee4ae863b12b1257631d895c82d305c40b4802092c308243ce495f8bb22daa4aec36b06ce29fa4acca8706d231724abc6fb0df231924aac4df0539254e2b7899c929f0f6c0da83b91cfe09a4360494b946e543450e49418bae292a41fc83f11c225044a3c94b1a8d250641f8947129e4a6c4f58a3b1282277a4a7c423147626cc5228a41146212dc4bb483fab56251c41f95cf2c5e16ec4a749518b32512241fc5bb107e4a6c2b6962f129f17c4423920d14761404527494787b6253c0e685e90ea624e44a7894700c238fc0ff9592929f251c03083db064215b42f487530b0a44224a5d5431cdd24e638489389293276c28089d4928f17a43a984bf21fa43bc7c2845d148125066c78a248b1f158c4ed41079366293c51281070b1d24e6986911e8b1f26cc527858f144924ce1718354907f28ec4d98a4f107e28c22a3c71b0e32151a272c6f909c91f366a487cc9227027c489492d92562a341ac8a8492570d7c1b28c6091bb237463e465b8ac217d222ac65b08a9245e369829a9227029c0b6490b8b36022247cc26911f123f600d84cf29b123e61ed8ef891ef158c67448e384d248e447a8ff911c523d61be82092b6123ce42887ed2861055e0b0815683ff027c0ff48f18ade2a8a477c5630ade2aa2476c3bd121123a665e85b924ce31a2471c09f0041237e240862d0c4a1c7a46ecc9f117e33c246dc3a71e76137a199c5e507ea079c0f28167066523662db85b916d9235e97d85f28c730d6437f863891ab0584a9648d3896e4b3a0abc157004123162eb84b32af9230e2eb84b3040123062f283ef03ca059c79d81b71e4e137c72992732cba167418248bf86b635ea45cc3db2ac10cee19d883505620b0a458c015001204d2456c56519ed22a61838cfa81eb03d416048a5913e0b123b0c563182d07fe053802083fb07f40ff8760914716f42dc8b0889b721441de84da91430dfc920489787e255fa448c3611ae91c9e16d835d27ad010e1fa826907b62174021872706660ea47ae81e68087054c0878042911b0f1c0e148839a1e4c92437c5791b9921861cd8e52892b109c24a485f990a1bfc67b482187c2208242ec3db2a011d863b0883290b716ec2f98857a4f255da425c797240d20f61e687c49077046c053965c906f0f7c65348358e8640ca253c3e3170100ce2e684a6802f005c019402f802e00ba086c0170219089600b8224800f005c0034833802e20da411c01710451d5e00b87568ec3005c3b047fd87b61ff219bc3ed07a609a419b93f69063482496b8ce2840b08147f7482da92a1d6c8ff482b8c06435a412c3d90ff920861ef8c2e8d630f8462c430d87ae0c3410486b11ac9207e9c88018902b0de46b748118bae33ca404d3b9108d20163dc8c84900316ec91888d8828f1bec0a347fd8b9a530c20080390ff30fcc311807f243d1fde16a865c8fe70fac1b987be8f4b1e9496c431587ae082417183148fe315fc88447e18ad655944444731841221aa07ac0f50e611f461b580d28f8b53f493c89148e63018c0bc46418fca211443f83fd11a21ce46bb458d86c2034a20dc3e3059a582c96b406d8432537403644198b921e5443f96631a0510563a88e1282734b44b2b4017802e10544b583c1027216f40d6841b0832261c320858d0271190640e85958f2a211443f84b91dda17ca20ac6410b2a23f417f8997082a005c09c85bd035a106c20c85572855190609c87310272005c2de841b083206b42c6942a8b2b04e42ec80170b7a06b420d8419079e16543f086410f3e222442381c30be63bb44c34415882a04e23dcc36d10f11ec61e0814b0bba2f723c9c10306d248ca3c5d53925610a261f19590802f005c144899883d317940b681e88ed348d418042898512237a39bc3bd2cad1a3e0e6839b2b950a26144868f0e6315bc2b588be8d1f0a24347856313211a3e4b6896b039a0eec08f85bb0a96106c20c8731035e17641f1868f103a04ec3f295f303451cc60e6839b0e62572c47e44158baa1052398c557132d044e0e695af073a0e6c050809b02251a6608e8e3f2b2610c433ac161034107ce0f995cf0236043c3bf466d8bca131c2e781b503c6079c43d816d07564f42333c3db2a3907ce0ae95cb2b9e07cc1d2839b01921004abd8430872b48c42f842898512237c1ca89968a9f175c9ba44e387be034a1cac13909c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2624411403585f629f401a89bf131500d657385b90bae521442887ed108e48343cb884508f201cc13b850f035a0f04900961b244e311407d80fd011e4bc47689387103a1a9c372878704ce0b843c78fcf184e05bc94d8035019217ba17dcac305f51cc6398884695870f844c54a718782262217dcaa307c216e42eb948514c6211c42883c30f2e48343f692012c364bc476883fd01f6022c35286f305f629bc6bc8a8494b72f7c77b8ae493170f0c4c4c56f06d658fa4b1c357109525562dc85d7290a21443f68a0710670f84419490b92762f82462ca711276296a419c2cd2621208e53a8cd114c51d7e1df9656800f001c2f4875314760b3c4c4466d8cda258a2f7d20d1a061a94039886b04b20f5c109895481731a9c3c38832800f330c65e8c3d152a143c462856f08f2175c2dd85ef108a211c4078797241a242c0d683cf127642ec0e181c11232024404780fd0e9a50ac3a586a70d561bd43af8823000e1ae405c8c5c92174b5456a48c58bae16eca4288470f2e48344748aff1a0612e4352808b1d722eea1a2c5e5118a0d1406480c5064219a41cd80a102db05b40f248c5859e575c496853d151a2a145548a750dfe0b6c1ed80a52b0254ba3fbc3bf173519b62f284c7068a356406480df0cd1170e1b0853d8786170a290c50124f2231223fc25924710d162e785e50cda028443d42cf8bca148416780a101361dfc0b681e2859f17942908345093205b43bf82ce868b0f6409381c885e73bdc50042cf83ce0e9c485887a84e711fc13941e9879e070a083c073020e07a4a91421f84d21fda0f4c073020e0b3cac783ed04d20f4c0f4821f06ea058cb4b883515860b54b2d898b05320ee497287632a4a0d149d58975098e15d4a25421f80e6041c0f482cf05fe563c1f6826907a60bcc97e95130a7a0ee4177861f0c4e565c134821f1b810bce0398107059e07a4ac783ed04d20f4c99b86c5171249bc14c803b2b2e2e1a167c073020e0b3caeb87b91a950b3e039810703d20fb413483d3059e21e46b383791b6a0bcc15882992d4a1b3c369850d2c2e57f2167c073020e4fdc0398107171e352c6a7898b0d8a5a941e983f9070e585c1674d4f87a62b8c47c8332971f07a41f6826907a64cdc97286bd0d8a2e249378299171e0bcc43c4b8f84d20a6401d899f171e2e1ea81932883d300445c3946a820f01cc0f482ff020e25b4b198a1913be3534510958a9a9b28644ef80bb1495346643589c883d301cc68c81e9299e108c2dd8d3883d334640f480729097483442541e987de07a42f281b707a6449c79d84091ca64c7426f82969a3334646a5c9b313be34f64008a249a7326cc4ef96451461346603981070bca122c4cfc9b3144a51444e4410780e63464039810728aa0fac1f7899e820f01cc0838d1985fe58bcb0995ab1a79230669c8a18820f01cc08388c1299e267eb098d1913bd23060838d4b00e60f4c1f784091182267a6a5c07307a6041c1bc8209240a0e9c7a982988edb02cc09d876c9a7b17c450c8845241234e652592d713bd212ea95884a9a3328c44d9856d2c8934164558a1898cb1c64a3e48c7a56e241414c402b8056231a127c84304d2093c11992bb1aca07fc81782d4848f091caa0867d0dad07de0fb916e952f2a5c2a24c5d8bae545a61fc69303e930061bf825e8fef08f43fb80990771087e10f86c505312b0e11f8ac2974b09a41e9933725ca1b14127829897332a8c64f856f0b7659125c7c269046602d40ff902f0881262e13483d313152e261f6826907a60ee4362965a970f1a9486542cf84d20a8c13b824f1aca1b4c48290b5212e0b3c86a47f785d608fc3fb4b4ba4ce4bac37c8b4a852f0bcc14b4b85953e2dc4b228c9896cb52046f64b3b810e56e2571c3ef05fe575c1c3840895bf187c9314ad3a66607fa561c71b06a12a96531924515092a5e266871e951f56745a74a878ade299a540d59d167529fe9338ade947b0eb4136834f0e3207d2126c24d0a8110ce26f8432931749bc4c5829883d3006c006949f03d11bbea09829c8ddb0ee437786ed0a8527a62d689e8946b51b429f4a33830e3d920bdc17b1eca3dcc0c88f7a945706e49544a238dba012c36049fd8b322544a85853e8caf0a7432b82968ddf16ac37783b8811300840ff808893d313343778e7f03e9272e34994a2816311e42dc80b124ba124a4dac47708d63e9241fc791246d01ce0398a3a8b1b02ec3d0407380e616344ed8e351c6648ac1eb883f0bd212fc87e897b13d2268ea4496b2914b09a41eb94450532367436b8d0f04262292323c64721c116364ed8a230a9620fcb1980730b1a58bc4fe85f1108a211c42892090f2e1fb44da920101f6268c0b18371033d268e06c90171346272c1b5836f21a11636511854b107e16324dac9c513764b5c4da4647a56a191a4e5d2e12bfe272a4fed62f2c6627f22c6d5d71f9e16324fec9fd0be1288e4ed9109144315ac5204a1b8cf24eda2c6d6331392292c51883c10bae16324fec8510fda27f2504c3d71b1527f64e496b3146127a651484b71455279e263853f00ca4de24edc5e90ea527662b78a9e93ab0f7c5aa49c38a022dca4dfc3e118a126f61b08af2934f175c23c84b3095526362b180d29297320485d8a8480e720fcb19894b146628740398a349297585c4a5497b938612d44e2494b907e) (ReplayFast.packedGroup 6 0x2bac7828d67052e022c68d86a50f3a2e3c9d087330b3e385c94185849733533c575456d8ada17d219dc269257651ac32b822f06751d063a09266970b15bc2a74ae3812611e42598ac38df653523f1c5b9101a1f8cac14aa58ac20802547cb39150e2a062a78b7894ff2c442a78adc94ef12cc5bc4a7391621bd41358ee093b3175c60a495b827a0d8c4ad49998966327a486c90d0dbd1bd61ea80a511ce523cb2e42b78b7a2c32016c5d71079001e0168007148908961bc825e811b16ec4ec8b710bb22e142f88847241a5674a678c76800f00b46258a73000e00b44cc83ef0bca575c0f291270276059c059877f004633942eb8265079a16ec54f89d9193217c43e283e506c62114423884919d21f1c3cb920d0f22122cb1e874d032a2c3431f86f50d52598c07e9639056e02341124a73805a312c003802d133233942eb85bb13b217c41f78847241a30441e9959d081231dc1bc8bc6933300b45b885bb005a0fa453b8ce492a702ec672402d958600b2486c701144515b62598b79096616e42ec85f1108e3a84588402d800e00b44868ef72aee216c44485d30bb220342fa856d12a6122cb23899a921b041c50348c5aaee281a355d57716711a9e2eb82ad9026353a126c8230be5091eabb8be0842b2fd4b228a72812316e42f98847241a29f46ad92671af500b6ab98091000e17a4547802d042a091c10a83d1284616e46b04247a85a362a10ac2ad03a616e46d7402d951e024400388c5049a0f44a11802c811f1acc10a402d8bea211c90685e916aa442453395770b0a2ce401689eb158100b690687971a063d5c25c921910d603f435286a70d5600b4248808f0dea4adc1048225048e44ea126c8c50bea211c90685b91b660934a2b8d9c918b16e42fa884524124b5c0e98d74812355cc5eb80070bea211c9068b9901220ab45a0957707de1794167912703ca059c5f08ae7121a1dfa156c5f510921e44423920d15020fbc2f291271e7607940b3813b0efe0ab43df843114fa0d5c912965c855b17d4423920d0b7229fc462886b07a6082c5714091800e2f5c5cc85e90122093416789eb05ee2da42c28b7d084e435a126c3d50bea211c9068845101e16e42f48db307de179424592ab1e7607940b38d9f0b0a02cc21889a718ba073c21e86b7055a16641264091800e2f5c5cc85f5108e4834552809107de179489381e502ce48143bf9577159e2e4c486c21310d502462fa8847241a1e5c5b48b5514ce2b046bc8d031eae12e490c808f012203f443586a70d56124437a92b70412089486a90a3121a2662552c5f5108e48342dc8aa51b2a0f4c6d983ef0bca449c79d81e502ce2b8c3bf82591b6136ce9338b4e9b63082c48bc91701d12e662dc81d3173236be6ad8a7c973317d4422920925ae2e626d5caf32c8a298a5ebd573151f001caeb85f5108e48345eb94cf151e533c2fa8847241a211490492d71b3f567463e4d9d954a365690687971b2a366eabb8adc9b2b24eca698bee97af17d4423920d000e533cace8c26918b17d44238797127623149af8bd69b174424208858513d60e1a156d0b7214a0ab48814d8595e624ec5fe424d849a14fa6bdd4cf184d35e659c893b158135866b08a7c9aeb2a8c5bc856f0bb259142f88c9f108e0faca0a8797250a31f46228b109adb271449d8a0088472724503842326dd35ae4e48093140d35866ad8ae7282a4d7c6134d5f8bae353a6adcc332c8a2d026acca7d15464b5c5334d5394f62dc26a8c1832841022626f80888f630f9c3d848fb8b7a23ea6a7c5b9290931762598c5c95a70f6c5694793878e1e4a6a5c3d72ac522e61be88b8971b15345c6462387e6188a2a9c5531de927561f189d49a83041c5284d1d84d21d8a60fc3f11a392f7e1bc8708852f4fdc13483ed28d60f4c14b4bdd878235d213cc36704f12e6e1f18bdc971f596c6cf4b8986c63502221c3d708852e1e1f083e316812b961df80d295a30f8450c400795a233945688007096a3352568c007158712dc2598cd894f717644aac5bb12a929e62dd8a5a94ef312c4ec80bb123d19fe2dc856f0bb219fc2f84a5b8786034a4dfc3bf0fa125561e187d0925b0f043e8c56f0fa1242e1f08c4a91bb16f41e080d28c733a843f340078c7223740038a7d16820f8c2dd85d90be621443f696ad108a482496c8847241a312c6198c2705c6216c76895ff17c21bcc1ab8c2b173d237631c8c3c9047175c5bc466d878248040c196028c7319b456186388cff21443f6867e8cdb16ec3364787814a26aa336c66d000e57042f9884524124b5c661466d800e2d8231cc5bb152a001c533958d01762a8a076c3e101d917be3f688328b1b09ac1368480868b55dc5f8426787ae21ac133884a85f70fa42c6426784120e2202dd2b700b505be77b8cbc80e70f7c49340359276301a003c007006a312c1f0898b153d00d6003803500e605bc62885d710b62f820b7c16f14960f8416782672bae19b20b7c3e112aa0b3caeb816e85c30efc77240ed859a1ab40764073800e00d42dc80732ab20b3caeb8fcf04ce0b8417d87eb101a58242fa42fbad5a4e1c60f42e194f629dc31c8a7884cf575c16785b9068a23740b7c5b90bae521449688510fda0f0c1fe4035806a05bc52d85b90bae5214423920d04ce55dc56842678b72175ca4288470f2e242a0b7c3c307c2)) (q (ReplayFast.packedGroup 6 0x16e42b78911100a262a115c8ad131502e61d2889c8123001c048872101722c641158af28173001c04887210b7202e44a5956f108e1e5c07ec22b1b0902e639085b9139602e4ab78847241a03f413388e881fb1754488872107de0f4c20480190e2a31841bc8bb6817315bc0d685b91326329c1e78f0d003233cc38987110bae11e42598d4f2856590c42386f70f2e48347ab874d01fa02e24e5c7210b7215bc6ad898b138b24141158b549317329cb228b808123001c048898b0b72252cab788470f2e00d4a6782fc92973bdc60d4091800e02444a5898b96322bfc27d8b98929716e44a58ccb2ade13ec4238c6910d608245dd494b87e60f4c20494cf06e6252c4afc5d51021252e2b785b90bd224442f88c7d108e12cc1e7879710d6590c4a58f5727561bcc07d88e78b061422048c5b9000e024458c8ae7120a2b02048c0072c6216e40488a8716c224442f883d3169e239c4234091800e58c42dc80910ade17c47508846920b0fa46214091800e58c42dc85f3108a48242b78091199654c461e40918b7258c42f988470f2e31141e9809107d2310c64288e786da212a003c073000e2a7a20cc7e508324c42251c5d712bd108e2db80d283170f8c5b84007800e108a046c3c10b7a17641f1818b0be2034c6a88e36800f001cb54808d00e632f45b883e31aa50236046842380e62912046c0072d520234039c07311ce26ca039c07311ce585a039c07311ce041c4828a0714620efc251407391ce585c21188e700e6001c08385e5131628ec24588ef10ae17d24c5cc07091615bc60c8c1511862fbc7828b928847239c0838422930f175c6614905abae01ca473c0730bca107c00347cb86be249a399c5d71a9e238442883df06be366226dc4db182915b64238d5e89b73bdc58844a387be262214bc4db1a9d01ce251807314cd04a609487cb052d128e03989b30e6617640398007152a15b41f18845108e21441e19209241a1fb4b01965703b655dc1ab8a8d0166128c53a47338e6601cc4d94733800e01cc2ec856d108e4834abb8a7507a6093c9dc8a62849b1afc9ab424184620972039c073049a0904423920d00e6041c355463d87e24c5a120c5e900e61ccc12081070b721d4c2b791090c7a27ac2c2463d90a21fb4423920d0c7a23a2399c0732c2e211490485d925b201cc083873311c119b62dc866c91c3216c5fe47338b72211c906866da99e1cca179c2f3138909060398241049b58bc262424180e6041c42387971af221443f688470f2e21149048073048217dc33689c8848301cc12088470f2e041c01a424180e609044238797020e12cc6b6424180e6176442381070b2a533c6ca41918b7229dc12640b184820b12039c0b100e6064453b89d5131501ce039819114ee2a1c2fa465787e206d41ed8269014a493432b883505aa0ac47484073908e48340c88073000e16e435583f1036a0f6c13480a511ce4934168822f051e1a9406380cb24560ba401088e1169502c6058819116c123ee09487cb822e1bd606380cb00411a1611893bb0ec519fe117821e8c7b0f8cb5685d9137e2fba0c8c19107c629ea168c3f1036a0f6c13480a50c7a20d432b8684832301cc0588190852f0fc416295d9047a0a520c8c5d9032215b442b8c068323001c2dc85e92ab20a5c3a98a91130e59141688bac83170f040c888fb2c061e540c58972832348041e088fb0322580a331c79715fe3114323d3b907ae31a2039c0730162198c32385e90ea64344547879f11161aaa323c6630dea191a331c0730dea001c2f480b10cc61d4c868898705a257c2331c6f5016217642f48753130e198c422884724124b641338af28cc717642dc85f11a9e19fc3314073800e1bd40588389070a0d5c2f482d10c8e01ca3e4cabb1dee2cc2039cb5515822ce40398b608c8f17642ca856c85a31d4c86082f1054609dc134820907ae0b444b0909f120a191c3e546f5800e02c437a87c913952a3e1b58ab4939717a476187531c66434454783f1245629a41189475108631944e586bd03e91f262f48ec30ea62a3c8608e3307e20a8c13b922b071608c468e884305a242b406587c901b6308494f90ee806b00d457f48f19276301c9138c188deb001c05882970dea17a43a990d10ade17642dc85f1108a211c904879714fe0f3c0e0893b030617dc60346f5800e02c414b83570ade16e42ec85f110a21fb4423879714fe0f3c49d9603180d0a5e2f487531c6638d4915829706770e2c53490d0852f1764a3a8d1d0ada1adc0598845108e203c9068c5d1b3d02c600380b106762a3c127c269052e1bd41f687bf250a0f5431e824f0d8a5a923dec3d52c924ccc218433b8162001c2dc85d90ada21144239209241a4b6419d92672aee318414b8bfc86770fb43df83d50b72533c19d8733aaee499c5f74297814a0a5a372c6cd05890cee052833a8b2b211442392090f2e4b646c2456d8b7217c46a788f0898b16e4b4c4491879e16e42ca42fd988a24ec5f742d3988a318210acdab0f722baa058c007016215bc53f856f000e0fe42dc82a30a1e06b477b83cf1e1a51445f794cf042a175c23c84b31a9e50acb2188470dca1e5c90684b90382340c07e8491098a1ef43e587a905a60bf485892b72129085610a8b3081630fb413493f707a615bc2f4856d108e201c90693b91622567425980b1084a) (q (ReplayFast.packedGroup 6 0x3c9c0e4938701f604543f4883f0931091e17e892b048d0bf61ef8fcf13aa28c4168c0cd214d091e2dc82470baa156452d424794a23214aac814d19ed034616980910b72001c06882d1048e0bf42ea85590be221144239209241a1f3c46283130d550bf65288c1b10220bf4189c0cd083e11f461185970b460594319842885fb0efc2dc84a70fa1091e06885b9062617542ac85f1108a211c4289209241a1fb43e782fd048e281c4198a18848f11f4171824710662e4c6bb836f1d621bcc3dd80c504290c4e2dc8c1b0d6220444df42d1800e024416980d10b720b442ea85590be221144238851241248343f687cf118a0c4c38886aa8627091c1f088332d5a2fba17ecb3910662d02168c0d11836204467984b310b503f61df85b90d621f42068c5b907b60b442ea85590be221144239209104e1f3c06880fd13d6293c4f982e306de08241898983185503f611b8b27014a0f6c79384f5039211f42ce811509be3632068c2d10b7217542ac85f1108a48243e78847241a03f432b89df144a0ef4068874c81fb0b442dc85d50ab217c442292090f9e21443f680fd144a2b44b5640fd81fa5ab41f09559029a315207ec0a507b617a45a7955909ea07242cb80fc85a3294440882d105fa32145e98237814a0dbc10492392d7209ac20282372ab90b4635884a7019a0b4217ed6ad0fd620346a78cf285a702442dc800705a60bf418c8b1915e62b742ea855906be0f7c572431987820c645c5884710a21e5c3f68ee51b090c6641b8ca70f96306a17ec00701220b4c2dc84c50baa15642f88847241a366c048800705a613142dc85d50ab217c442387971276281c04883c10b7217542ac85f1108e1e5c0e1920101f624ec1fc88f105fa06b442292090f9e35e4906880f000e17a47508d770e9a1bcc244942b0e262f843a988e7256e033417183f306360c641cf94e105821adc26d8341067e12a428c851b21251c4e2ea88e0898b2c6460d881112761e5c42384c485a716e445b82d30e2617542ac85f1108a214490487d90fda1f3c474891113922b045738af304d20fd4066835f07be050416093c30446561a488c3c10be2211c1eb891127723f3a488c5f110a21fb442383fd06be185a474c5d50ab217c442287d907c223841c783c10c562bca470c3e10fa11c4e58c8837194e0d7c1e093c30fce3a844c442d392561c4c2ea85590be2211c3cb88e107be0b4c57948e18be221443f696ad01a60f045754713906e1c4a45bc8e111d216e42ea85590be2211490487cf125a211c90682e312222b0457388b707861d34352965a922316e42ea85590be2211490487cf125a211c17183d707f217a448b89111d8622da488c2e312222e7a49ec3d704d25a0c45b492d87c2255248bc2e315822c9c488c36f113923a61718a51163202345c088e918b222dc066893c91d323a42598cf291d30f8453848e191c216e447485d50ab217c442387971222211490487cf241a17a44cf8db3019a34744a14911984e54d457348e98b72321458c8c450f2e211c6af8cf291c316e41f087130baa15642f888510fda5ab44968aea8e2732146b18b188cbb1bcc6bb4617a41a0f0c6bb874d01a61bcc35283570c2e58ac56240d18d4a0342048c00701221c4c52885590bd21d4c456421f945604d2068c26907e60f6c0da924d0532596c04f821f07720b04068865c915b160c884471381221c4a402c715176d1e6e27d8c608e2716e400387130f3629423a7ca510e9e28c23cdc5d50ab217c4424876709f628943cd83ef13d61efca678a4f06ae28c438a8dd88f73175442d47138b72001c4e48a511716211c3cb893b0e26281a3cdc55913be34e448287b914311c4e4e48b8b108e1e5c6228a251a3208244f94711819a085237bcda70cdb02bc070456f8e9e327a10ac3f3042a07822a9cc7d0aa633c2133c0cd2672308a10ac47d02ca10c407040fd87e611f40f2816512d603a436987f0812302442dc80070bd203f410a83ed250a099c066841f1846165ca05927301de10c403186e501cd099e1f687bf06ae4a141ea824f0b7217a4b1882670ab217c442288471092482490687910d5604fcb228d17032a02cc07d840101ce173c25786cd0afe2384162833f20d5099eb18824f04cd03f604885b9000e17a407e8215abaa15bc2f88847241a0854abb8c06842b55643a987f081fb02442dc800701fa085437b85d50ab217c4423920d0cda1c8400c87151332238237bcc1b170a33ca10ac3ef0f7e52dc0528a112ab259742cb81e50f36245a07ec5b90bd258c410a85590be2211c90680fd0dee1c844e28d5a8def16e4a678db3120a091a07ed55901fa15fc0bb906b0cc7050409f8b54842b58c42dc821504cf1314423920d2aee306a10ad559045603f6052965d2ab2533c3f98a728123024400380fd15fe085419b8b190ab229fa10ac5b916322b042ac84fb042903f604885b9000e099c0db83f5019a03f4aea856f0be2211c3cb8c45006a31a4134928d1ace0f5c2cacdb5056103f613380910b72001c19b894b09b655bc25988471b2a1e5ca67872101f90cde611841f0b4a03341fa81b728ae4fdc972928d066e2e9403186bf0495099e04885b9000e58c4133856f0be2211c3cb86630069099e003963104ce2e2c4238797241a16e437b86ab05fa3b2c2ca46f787a64ee2133c0072c62) (ReplayFast.packedGroup 6 0x234453c884706ae1f421ffc3f92c0a0f0c1f083ff0fce4834456499b8f8a55bc2ab884714f248341ab83611aee212c30b86f30e8e271a456c8c514891f4642587d1133506c62f481b11159268e4258846933f0474ac980a7013e0ea40cf49298b7a24a2386c70d007203824c5c3ed29ca565c07380e1073e1b34ad24405818e101449042f58b920f14049898b2aee21fc444878f08060bd23c0c19f021e046c3c0499987d254ca3eecd090fba52824c9d5af023e13824c5c6ad01264d34abb461587e61852338c5c10ce125164c489448ebb0e743ae4989931226d4271498988ca11c42398fa8930744047bf818f2099252e824903d03123d924a2cfa71f81250e0208438927b002c69348a981463682187c17f115109662c685b284870e9c1b881631c7e3bc451e824309bd057e0d3830f034105560af815504b124b6ae78e3f0efd101e1d485990b2e07940f183a501921dfc20380f8921715d4263890a925758d4495448389064a7a495c0af02463a92490c0c72bb1245e132878e92230b345ce47d78462033426e847d18461d8c0b2826f00420384073803b2c0d1e9696c87a52ca61e8c39587d69153157c45447d78fa61e4a181c8c90fae0c0a40fc721103e32a2342c3f10d0924369d9835492171e9cae748f582460682478c0c5106f20dc0cf48e986ee145a424c37110911266052877f09320564044411186fa0442473c3db10ba02940e480e1021e1bd2408c11b0395044640881111a95238671f8810916f308c066815302b20964070484184620af468e8377108121261718cda9083032c0638d23004120461348810907f15ec0d1430182160c0241bc11102420082180c6fd0601204647a847e8f9f0ddc43447cb86c2249a3d8cc0501262bf20f8c3610f6107be0f781f10f1d1e4652a814b14b9139626084e48ce31304338478d84b203a224ac5bf08f212c424a4701a40a0e9c4b046db8bb611e425894fe84f30f8c0d782db04f105b62f2816c8caf032c69d82330dc9101636680e687232abc20283910cae1d44a914657953e195c1e9875128ae51541d38a631ab2171c3d183cf0f2e48340e1808b2a520a7232bd53713650e462028391155d18ae056865687232a7c1c884150ea253d41e88a7514c62a14356862a87230e4454f46578ea23fd21c8c391136512b61b99240872312b492084bd14de0de432b8391150a299c5468a630e4e1e342e58aa88caf074c920875106f2195c5318a752716356232bc4bd0b9a2a14546860b2752178455644ad8ea249041b984bd121a12b436d867728b21a52256c7010959101655784050cae1e4454a47bba55e29aa3ccd4892bfd1e464d994e92a6e299c53183e324b22a141eb87911dd229ba3c8ca6313462a3232bc65715291c761e789208caf26cc557840514de54dc53e8a6307c249641e18a8507ae082443587e72d660ff4546835705c61c746154405955e101432b473f873e09bc6df440593662a7c54a840514e9131626284468e274af496486de880b1c4c20247338cfa0b12389c5c529d2299c2e684bd1afe2a1469d868187b235c408a86658862073a32bca9f14fa29d41c68a948c57024c7a1438d8b8a0e3216bc3e106b20b6c16b87f68b270e14130456585c60c6a2acc01924924414397910a8a3715042a284cd24b64cea271d1a123ba11b47e144db863a039a262c859090512267db8f4b1a25120e340937b0589104e53a84059dee298a1c8c44b14cd03ae075810c871f0d5caff438d859a0f845de436383fe1daa198c38f18890b4e38a8944856f58649808174811b16ec046414187ce1c54209408d811a0244003814119d60b4c423920d09f6140463b89eb19d105060488cbd000e024467582d310921d9c0a08c77011a27ac67486f91712533c64c4141800e024427d8cea811b024415b80070122050458683c3011a33ac2ea82d3108e21443cb920d0fda586c6228b7118ee4bc47728c9905c6022c1b587d1071a242c141893d1821050604882b701220e442028cbd02822c32112c26f0041050616988490ece211c9068797108a1f642ac8f57243203ec37993c91932050438a836306621cfc111868d044a2f1a202c2d3108e1e5c5868c4518ed0e46003809119d50e3e08187988633323421f8c88862711f433280c5064219a414a839d014210c40b5953c85f721fc241888485c30f6c052831885a717545ca4247828204fc4e9422b89660bea0cac4b3072103f61b48a1c81a309bc31e409185a602442dc800701a208ac12380fd0baa15642f888451092214490487910fda1f3c189838f032a281c1708a30832b0fd42ac80cd03c2079c09d85971ae203ec1b58194871f2ce41708b54862717542ac85f110a21fb47e7831305fb2ff44198c3281fb29446538c1b06be0efc17e881101f9091e2dc892b0786091c5288a310baa15642714247848e0f0c49585b905fa17542ac80d307be327c259873285fb20dc65383fd0fca1fac904880d10822e0420f8cf30ba6353a123c3c3125616e47e782470baa156406942479f9e329c60d8c8518b20b6c1df80fd0e6e09942c9422b8b72091c17e822b14a228c4189c5d50ab20d7c2f880d3108a0e3c3ec862a84570f6c052822b0baa156462185f110a21fb418983199e4e072408a877f01c10c4e9c38b54845702944d583db194e33dc115835f0aca)))) (q (q (ReplayFast.packedGroup 6 0x2ce477b8ac0848719cc4b288f1000e212c2b188f71a8216e411583e9082e2f2c1b882e307ae38fc104820d05520b24121847e882f16e420b85d90ad62c0c64988192d6618e42f944178bb217c442887ed12c6105c57648f78b7208ac1c68c148ac7001c3f785b90456001c08e8e3f0ac61a64ac9854b086228dc53d4563948e158c539484b8ce6259447889f511ee17641f483c30c82482442592d70ad6333a47bc00711ee13542dd83c311e20fa42ec817f0c8248240ed85f725ae0f0c5838979181e03ac91e883291ef23dc478484b87ae16ec1e183e90bb2247c2f880d30176211c1ab884b160d23de2dd88f707d2254c48f49f5800e1fbc003811d07d2176471f83c30b7627d434c95930a9610c40698a3782c20d5c0cf49f58f8a290a4b2c007146e16ec3398a77197a23c411584d507d205fc57b896513ea2a3e1e785d9123e38dc2f8881301d529de3f78006946f23c451b867294d70f3c3e24a378b7632bc53549fb909a35024d1c9fb107a28da339c12111e2268c3398a55151e0f8453b856b156e064440cc3d70786211c4288819109529de1eb83c307c22b0454883fd06ae212c4238a770be92a463f387eb1d425592547c0ed167129560908b7089c323741ab84e08ce7001c3f78007023a0f0c2dd83e11c7e295434c884d2b26152c2188161033e0d5c33980d294ab041caf68a5520492a262b58cd6950f228c1f485d90aaa247c53c82cd01760d5c60984e1161d29ee2ec83e914f129d609285751d6929ce2dd85d92af20f0c05d87c5148d29c605d8c1494d70fa4531c91f0176330a52dc5bb07d2176448f85f11c6e02ec4238af712ca1e5c1e780ea8ce723641f085d716e619cc5984a558fce25269068948947b0f34ae087c4941f36242fb4a0b8ac633ba501c13b2bcd27d62b58cac934704845b0499b8ad64bba478c27d184d13861eb89a311a1040608e84e12b2500be2de83e30bb2211442392090f2e17dc0ed92012c360424080802e85df0dec2f489f50af6588213ec99b05de04845a0827d14060deca4888f10aea485a501c5d9292223c44fa8ae7079e1f1462a49f586f60474b2e8935833e026c050815684fb0bbc501812113360bbc4fa8b41126a0dec1e88a3d04fa15ac507427d879a17640d785bb0be2211c3cb920d113a070c3a682d905c609f450583e7073128f64b689ba926b27d42ec83cd0f8a2852177c12116820bbc49a856b188d24d61e185d907c6190490485f703b61f142dd81af133605fc2f88a79108e0d5c1b08797241a3b7c0758d770de62b9c1ec811d2ab61fbc61642ef85de15ac61a42ef926a04844cd8b410bb216ec0bf85f1108e1e5c90682ef15c20f3c90c94fb0de630e451e83d70e8e30a41f38e3701d6247a51ecbd91dee30da177c7ef05de2134506496387ae0f8c2ec85bb0be223744b1884681d7014407581c088470efc2114a03820e533c47849d987861f12177cb3d0bb20bba2aac5bb2d550bbe61c956b0f8909161ba815b285e3d34474839d0489048609082ef0aaa309c9408c3c938b0f4c205455585de266a24cc72123e5104e31393bc85df155424c812105de31a492a8baa85df155424c89c505fe2fbc6428c7d082631da147c2ef051d274e38a8c60938b12640908c688aab12642aa44f389663452016caf715aa00b457c4211842213ca4d3cf0d146d12660908499138a4a0439889d319961c846618987080e2bfc4d384b51965269e2ab85bd0bda21144078cbd19221c542f48cb3087e1b6c4d382b50ea6453c94391da93a724b4ae583a507360aa45dd49cb8aae32c24e2c49902424a0451d49bf8e2a28c21a2c345191526d637c8aca93631c5464f49ab811a2a5224cc121011a126454a48ada9f62a2224cc3ef240a29ba1ffc3611159048609083ff135626c424c8c7c936331f463b8bab0a42357c64088510fda23a4b598c60935704842aac08d1509126624c85d715d631dc642821309662fbcad6855518dd12660f98aea8427199c508885d021e166c24c412187fe084c090899b080e2b9a090c99b0e623f3c478815d133e24b42a5812118a2067c2eb835711b923c6390801918661c5462c421384260ffa30bcc1301da338a209c5570a9d084e2098731080e0fe42f4821315e60d8430b8b190e421c543a9919306fa2b3a30bc407125a572c1d2839b05522b3a109c40704261c8400c88f119a226c439080190b7a0f844d585d50aae1c54ab78617108d26ae6538bd306c226aa4d8cc1b0e2a2ff2478cceb0e2a3262109c3e1125a05744cf82130242152c0cf835711ba175c4ec8cd119c91cc6ae8837102b611f44784673859a19ca209c41305c216ec0468a63000e2ab453787312add104e046841314c627ac54f8aa30a422aa2209c1bd08262a7a4d7c5d7162126ae1048bdc8233059408c49a1896e2c0a109c3d7125a572c051821325ed101e91095930142026c203499f925a04840ae81a087ff0ffc50c499b811a29f2456c71509090ffe1ff8a248fa3155c52845c38ad6158c66e43ff87fe170c3e8899f06fa27ca3e8c10714a217541f087d08b8722b49108597242a170a4aac2cd140522b61f08955059a26844568a0092ab16ec33989eb148e26bc456c5d712a9170e5038a310b8629123e8c95513650ffe1e1963307c20ffc6a083d70baa266c6a081070baa0f5c1e196331362) (ReplayFast.packedGroup 6 0x17642ca405180a2211c9069577148901462dd85d900a217c4086c56b181901464f9809106fa1764422920900a2294409c82e307e208c415e90b3069653e4010813b04de506c0eb405193e60bc4048801f02fe08a426a8bfd108e1e5c42292090bb20f9c0ec81db125e2b740288143021903061ec837d018208bca1441399b0e2ff200fc139003e01ac04885e9054e0fe41cc81010d5e57c42208b7b2c62108a220c13900d60a9c1fc8091003e0e6408085e90d5e57c4ac98e3f0d3210c42a580cb01ce12bc2fa8847241a270c2eb8422873301ac09c82a70b1e0e6446c962f0be10e661fc8949108d0b265998b2b2b2103061be83d905c60af406090b31d620082153c13900d60244ac783988273024400f8139020248842da85d90bd21abc22083e30ce60a9c5d9956f108e48342808bb0854f0f8c04892210b6a17641538673012248842da863f0be217cc50584b3059118fe4238851241a1fb43af863e8ce7024434c86370ac7152c1ab8a788883024400f8139020248842da958f0bb21104af185630be221144239209241a19ca2b1c563012111062ec8091003e04e491085b50d32152c2f88847241a563c22046af823a0df431b8e98827327cc78281390bd21f443a984d98af6442209cc5bb0b8627cc26c86af0bb217c40488229077e04e451846af8bb227cc78289a289b313644f98f05180d19ce6c383448c7f140460b45898a022fda080c371020113662ec89d9183111ee2ab8760881b103460343238f2e0bce49d8b70855327545aa87cb16e109ee03580912b1e2d82114c3f10ce5007e035801f04f62ccc035822900d629ac558427b803e0bca017c3e3079e17640d785f12af238dc4238797241a3b7c0e081c301d61d2c3a6802f021201e431f84d9002e33f4431847b08f21aba00fc01f0b8601ac13d8b7d1b8a211c411884e84f70244ac7801f00d60e6200fc5c30b76024400f958f079a176413d87c515f109ee2ec85f1108e48341e6874d2c7a211490481af07c64d44abc8a790bee09ec059813b136a1e3c15483230b11007e2e180912b1e16ec1e585d90be2211c3cb920d0e9a598c00f42ad855a24ea339c2311de118e62ec85f1108e06bc1e787c51dbe2a3a2f5c80d0b2b585c2f9448980d62ce2206c3ed01220dec1e885e9091210322c4c6f915dd0bce2ec82f28a332d6c41e8b2c89e71d4c8c544a18de6390a211cb21164a2c7458f83df0845122643c875283d301749b641998bb2208a068d60f0d2903060dd80d080d7024427996b107ea572c39080191846257c06684070912074c15185e90ea63e1480b80e101ce022c25785bb0be6211c3cb81e9163258b40248e3102fe152c0cc844920aa43bc013851900d650ac3b784a1018115565628361158d13ce04884f305c6056c1b890b32ba2033c41b44f387ea0244ae5874e806b00d465e448987ea494c0484441980e5a74664441787e208f44994399965a28f45ad42298bae2cc20d8c04d1b4a08a20c1cfb709123d2c45a8f12816f060c5194091816e143c04881b086a70fd40db82691ace0f5c2ca96ae842309341ec821105820b1c35e84410e060d4a183d4cf0ea502464ed82f1012202347828a6e844b089499442ef84e20b1a058c6bf016108461d6821105490b661e585bd03810aa61b7886881eb0eb407a4145952e150205bc0070551024604894cf011a01cc28788f1024205dc53383e90b760b6405b84d502890b6628785e913d615fc183906b02962a320a2c145054f052c69641419b0e052c90488452a0e55bc2c485eb0281051645d8a5d0aae16ec54740b78a1e0c1c05b85bb1c6e211c3c8814b241a22b205bc5d50a1e0c1c468409191e201cc04689ab0242299c04885d507861f145544091878616ec26a81af07c217542ab8d692ade29e42aa95791c6e1bcc4238357059a0a9c05b81450f2e3b7c1cc810d05b238ec52c8c2b14ad01ce039809107a20484177841706f627ec451963108120e941ee8b81163222743d1884703b212462f8813b1cc50bbe0398091082e294460d82ef16323bdc67542ef92da0bba20bc0730553023455641fb90462df42798b7880e70244339807306f616e4478812105520fa40fd8637045617640398b11079e12443e2920919e207642ba81251b110bce31c8adc83f7048447882a903f6041c2dc822b05e507ee08388f102420aa42dc822b140223c409082a900e6564c0458107023a0fa40d7837b07a2099446283cd0d5a07ea154c07306f60f44154863724a60e945bc84171abd0aa608382a9020e01cc4b687c3108e483435547c38b7258bc2c785f08ce70244003837b11e229541f485d907a2291431b9253074a16ec3398575024a068c09d81d91c6e1e8c44e8b008ce717645868a6b19d118e65358c1888ff11fc4e34637823a24d4ac9461782ae067a23fc83d1371105e423889d15810a2e00781a6848725b431b87c516d907ee43f88870f1e1f0c16c81fb051502461218a5111e2048420b847f012218e42dc822b0c2e16e41158a89150d185e42686168c730f8452880ed166a213455f88191abe2dd2048c5b9012229941158aa088ff090c4788417024211fc5ae456394a221343f78c03107a331223fc5b9045632fa20bc24311e204845b78cb90bb20fa41648b09078220c432042c985921fbc1e187c519cd0b260468a9c8553)) (q (ReplayFast.packedGroup 6 0x9ea0cac14303e60b240a181c1024207cc0ca847b04fa30520cac1950286070409082cd07c216dc0a34195828607040f98195189a1484624419598a20654625427d9186304213dc54f1931070620f8c23019a165c2d1815902a610c431988110041050e0e08143149d08a617f8a3a838307040a1801f04521e5c42389412b56213a121c01f144908a69ef8a24838327240a1c243024209ec2de83c7052e48540ad85d304520dd40a1854b0be2211c3cb81c101f6067a114c297242a174caeb827b048608a462a8c1919920b341f0827c852f09ec1218229052e0bfc09083c7035a315460c8cf719460b6c15488452c02206a154cca307ca245a14bccc9024206b462a8c1905ae328a13ed601125109ee1148b14848708a400f9195019a257c58a85bd1902039c07084af011617cc409888c845316dc114812104864f7c3cb87e7108e09ec13e82ff12be245213dcb8d024216dc154827b242a056c2e985f10a96158414b42a9abae048439b82fc852f486c5df427b8e6e30bc4198bf88487090c17f827a8487090c58c8aff2b960f741148121077a26bc2db83671319090e114801f171a211c42887970fda2b744ca883315cd08a62db9195019a257c114824305520af407393df095e571a121c229232a257cb5880cd0b6e09f414b8243055a4f7c3cb87e7108e1cdc6a78c9a855b007c5f582ad18f10a5e67582438b6e2e3442387972c3a0382114c5b7048646544af96b1019a007c575822915f62bc45848297161d0bce00f8aea85a7155c0b742c999d23064b00854f19e10af617f801f19090aa6154810b0982153414f42a98a9a0bfc4af812118460334b58813b01ce12bc2f68845105e1dcc00f89d284fb007c65e8c0718d253ac4c38cc30f2e12cc4238caf0bd909ee58c854d14fe2c32121c9af05fe308c06696b10276039c2578b190a9a17b4422882f0ee61c545794229935e16ec2a680e701c212bc04585ed108e201c5868b11092a2c120b7c35d05a5050e0ad81a682730b6c1ae830281d70dec98f40b9896e12d45b54051854a1a8a016c8752c79007e01680eb02720bc400f812100a216ec039827d2ade211c42887970fda20cc05c8ab516b102e6178801f0242014456082f101220dec1e8801f00e616ecab788470172494a09cc16f00a30bc400f80730aae0142075c7ef012101462dd802d01221fbc178801f00e617542f888510fda211c3cb827d07d238dc422891f0176014401684d5012205fc09c83e905e202440bf8ad9079e03aa09cc83314b50146178801f00e6155c2dd82f101220dec016801f04fa0fa40928e370276067a016c2f1003e01cc2ea850f024209f40488139005a2dec46c85f110a21fb402881430a320f848128833139a0404164414385e2007c090809100e6175409c802d00a223642878b7b0be2211c90686ab0485014655e883d156100b6178801f00e616ec2ab805102860bc400f827d07d204e403985d5012217c471b884710a2052c90687ed005a04041a288330b1100b61148833005908a656d850115a90146178801f00e6143c3e882f10122007c13e8073028601441b882e30272175423f89a31a221bcc6b4414385e2007c039855705e202442dd801f04fa0fa409c80730baa143c2f485f11c6e211c09d814b104e050c07d811d29221394577405180a216dc0a08a2c80a30fa42ea8e370be201440a588510bde289a09cc2f1003e01cc287812102722dec40d88470f2e0bcc0b7c2f1003e048459c413985e2007c039855705e2024409c85bd003e01cc40d88470f2e588c07d85e90a1e09f41f48e370276050c42887ed1066298a0a1c37b107d04e6178801f00e6143c23d827d07d216f4538891e80d7155c31c405187d2143c23d8e37029627e200fc0510122007c03587ef158202440b78143042204e4028806b1dee2c8a0a1c1390286014403582a882df014403589de8287014413d413989120146048801f00a2050c09c821101221fbc56741398122007c3f78139028605bcac78229054f15ac582422987c617642aa8a7882df024400f87ef028604e40b783bf07c6176432092090bee04ecaf3854b137a29e20b7c1430122007c3f78adc8287050c09c83c10b7a0f8c1788091003e06bc26a817f02de106415381ef0452152c547416f878216f41f181af09aa0bc4048817f083207bc9048a8f0bee152c501414382720f042de83e300a2176400f84d505460bc4048817f120600bc0ec8f148273024400f87ef2b1e04e453a85bb02862b5457d956f108e4834abb8af48287024400f958f027216ec53a85d9081a050c77b8091003e563c1e785bb14ea0b8c1b890b3108e1e5c906874d2cc632d465c92a11d2a32aa09cc091003e1fbcac78aff05e20244ac7801f02de04e20ecc87f1112482420181d8827316f426a817f17e224641f38139151d0a9e2dd83e30bb2106407589728453024409287970f3e1f9c44595ff1aee0d5c25041d983b203ae90481af03b607bc075421186fa0b8c11882bd216653e401080c704de1d8a0a1c9cb0be104e62b58bfe80a304e45288d5d02860f8c02881390122007c09289f301820df42ec8845108e482490681db01661c841738211074a197468841438272050c2dd956f14a1050e028813914a2024400f812513e603044b688452412361c6484139803e29dc028c5bb00a2) (q (ReplayFast.packedGroup 6 0xc0c2ec800105b216f4036837f043612bc074822901cd01b618182d90b7a00042ec8005003e086477b820100da0bcc3d188470be217cc2a584af248a1bec4448e5f080603ecb1c808b01ca02cc0eb81db02760f9c0d18375175d01b6036857509f6334a100c20104330c0c16c85bd0bb2001400f821905e6266a1cac56b0be10bce1e58797241a58e4694874c85b30004002896d160a000416c800503aa25b458842d9800200144b682f28453022c05996390f2a1e5c90488470922075a10dc5bd0bb217cc423879705b258e407d808b033e1db40704219a6a6532c49f8219043601b411480090c3618a2181c14316d2050c00f8b4f03aa2de2002c00518320e5418185d907921f121cac00505510c0e0028302832b0654145d12905063fea0cad12f1eb6459201ac0e901ce0a2c0d440058b8616ec00285d9072a0652002c14315022dc2000c001180e00140008a3a800b000401a8005078a047c9da80a1128e272a1e2c005000232ba002c035078a047c9da80a1128e007c0a1800107ca16ec002841887cb16ec5ac8c630bb20e521e2c0350002050c2dd83c507ca176420cc8570be10f961f28b56878b00040a1801f16b2318c65b85d9078a1f12206c6530e0d0f96abb88871016222440686ad07ca12dcad687e30bb2022cad78b5a878f1bf41ae87dc85af1bf43ed40058baa17645ae400188820f1c0028001081a0b5c20c440d878e00042064441878e00044ff44199abe2802206c01f13ed0f1e0028001006a363c00f83c307c617643e2864117d248242fb813b08322fac0a0855717c629e41ab8992800b0c0c000c0010bb20f1c2dc8005003e28944bb85eb0fd503b60b1921a800b0f1c01a800101da00121a2d2090593076c0b7c0b301cd03b62dc83bf07c617641b396030fca1fac904880d03b617cc05984af01cd00162ec834501da216c087811b11e212bc37a80e6800300d41e382c90a1e050c0bf801f02de55dc444888b101a1fb46af8737088210643848b730df210348388f8100021dd4002444182c62d42211c1d516e5106608f85750341103625b865a82df55dc444880d02dd0f9625b85b9084e234c2c88492878f0b2401a8399003e050c5b885d9077e363c3e28c728733047c6a393b5007a251a191c76906450d662ea8398868b0f8cabb83451112152c40688d086470f7caed42c98646050c01a811f276a0b24b18801f0b760f8c08f83592aee0d14444854b1b750e662ab890886b3363c63b4345aaee1ab443f8d5724120d5c5074323803e17a419187530e12217c88f43238bd21d4c2ab85e909b10bd62bd81a68593022c5b895770d5a221c4058d1b16f109061bb8240857b4bec5c642ad8b6e208c46b422b87364dca0c5c6ff2a1a4bcc27340938aea492a01ac093006904361f48c3c812708ac08680930bb202cc1f181db24121f943d185bd2b1a007c0c5943117ca12cc5f3418b87c61e5c00f893b286231c425a8c6a812708ac1818143003e062c0498b708457043415680b30bb20f8c0ed92090fca007ca188aea83f356742b58764821b043401ac035197a1a9c66141c191e6357a086c10d02862e1c0fc85bd0382176411582bd11e617cc6af84b71882334460542bd8b7a335467282fd189508ae00f834511e107e600f89af03f22b020c8c5b9045502e62dd801f032202e43e492311abd02e65b184a3017209ee2b5969a83230e64559418b8b762b04b0d87970fce211c0b78191031650c20b7cb471abe2d22086c323057a0b2413d810d02dd09ee1f182f50ad609ec66a42f58b7a0f8c2ec85f111ba38dc423835902761e5c49d82f48593007c5f782c90ad631ba164c5bd0bb217c4423879705910af619182bd0b722c3215ec2f30bb20af458082d70be6357c4d04323828616ec19182ac87332ca477b8b468647208c19185f30be2267425984b516c50c8e4238323167105be1f1816e868b31f420d8bee82df17640b741f995ba2b9c5758b11059a02ec0fc41c190462ce45a08b690ad60702181c14316710bf61f480bb096a1e8217acbc70f9e326216bc3e311e50b2649d8c76857b0f8c2ec88ec855b050c5604229808a531c4c04201803e31ba0a1c143045208045288575098e0bfc51d801f144a0d9c15687a725350ab64a082ff0d1e272451d8a3107be288446e4201855a050cad7808b0452281c52288c5110e1ab44058200855b0ab41149616855b08a450385d5055a08a42de966514890ab611489c88553007c5f7427d9ad62912121c479158507061f081c08453050c485822904fa090c13e82290286242c08982a92ba25ac423e815b12be031435881230a2e158c0d042a9992e2fe477b8af084fb09f427d812084fb08a400f96b10f3508a613e81431216044c00f8b190452306c6758ae319e509f613e82d302410a5e13281ad05e909f6066801f01ce12bc13e87b905a62fba13ec2d318ed090e6538243199509ee1b3892684870dd428b422982425aa464241c1859a24a20b7c36711b9050e0a18a4f028605bc114814303822942100ca4b1a3629120e0c54d0baa585c1008195803e2fbc63e854f18ed05be1fc8143003e17a412187090ea61bf488f414382de050c0f982c882df06540a181f32c0205bc60d8cf30a9e33aa0b7c1c1024209ec13e8cc302de5a5c64f427d8382230c090427b997a3044672816f2d2e) (ReplayFast.packedGroup 6 0x1f404881e105fa0d9c2878721137e277c24283f5149e292c2bc81d91a02290217ec1e1012207041f185dd06ce0ef49d495911736328c09d811f0af206820f0c1c103c2143c17941c194760244a8489df038235fa039c1b507b61dac04f807285e71c8400c42df8b8a35fa16ec5dd035e19c2169c00117a90af60008b828573000460e42ad84624c2a154cc8107fe318203ec0912b4e01f451242298aa24bcc1144199800228e40cc8a4c853f0004643422f800227ac526419980020ffc5174141800227744728a2e80fb05040cc809100fa075408f8c548333050414f819900fa0244a8481d501f6047c4aa822e853f01f4048844b0282075408f8cc8828301f4048814103a90a1e9fd81e503fb0e6c6de41d58b9a178c8ff88610801066603e80910b9a112ca8485e305e20f6c124929310ba1004009815903aa017c030819903fa293a117c3c90df60c8c65141fd937e0d9c24241998a1e1c84384895703c2452c84791d70a2a47bc0ce8319064a463a0a4c001195101f603e8199170e17340a4929307f258140cc8b87028e07062e28a4482930d9c1fc8a4f020e48ec07d89672c0901f600089dd0002066459f81c1035e0f2450b88a70df60d9c52480bb252656bc502808b04ca0b343fb81470e921f943f3858b0d5248243e3878f0f821f4c03e899905720b7c16e828702921ae40fe41c180020bc438494db142e29341b383c7145e27c406c8a4906ee409a0ccca3b12da06641ea8751297e143c39082f10e1226fc52780d90dfe353481c4199803e00042879697103d06460009396828303ec083c4c10aa20a7a078c00118b502460008a52811b03c4b13406b800233d200fc0011999001e0008cc0800b0e6c0f24001800e0244083806b003e0f5c00093b9108e023440d4001800e024400280011391001e0cc8007144902362ab8106800f06640034001811a0002003c00709f62942090c1b5023a0dc4a14822f0c79043613483f1106a0ac4039c26907e220d4932823f0cfe0b5414c4001833226cc03580730002563c512400180d60004021826907b6041c0da8a251476043408e8d69076208bc6eb410d80d628944ef863d028228c2083c001000a3502035c08d020e01ac0e08120820f01ac090807380020014156406b8332277c16980011a82041c03983e9000235040bf89c909f601aa039c2bd00e60434478880114f9041e27d88f080e7041c0398d41000234f44d941078322000400f84fb020d064615e819112da0b4a0c8c2bd05a60f6c51d82a91ad20504379874714610436000896d1a8204344788c4b187a16e40c842bd857a25d450c89c905e2023403983e900d50af60038a512c260b4c5278a1900020af45c6854d07d20f6c51288471c6e0474906814b14625a5c18b865d14750b4e04689b2855313ec512410785522692079c0f30269001e003810700010ab627d8d4080d716ec03542a993a216ec48242a78cfa0d4213dc5cf2a4d08061f794ac83f70e74b1b41e18e2a32420ecd2a1298201840f041d58752078a0e2d2a100c203820e0caa303aa2a6a0ccc005000e023455680050122023427d8a8483230ef41ac40d38192039a036d20d0f2e0f3c68181c50d4a022ca1a402f81ce03a406280c901460ea447a400581a600040cc8005005e0f4c66a8cd9277215b2017c1990002001445b82a301a616f4036817f19662da41e083e30bb2363c3e28c6f005e07641eb8ed10e721e62002c199032200040e096410332001417f8c9505a6337a0e0c199038206465b48c4719b2064466a41c1833200040028cb3188e335466c83e10381066600080d30b7a07ec45b819904020f4c4048394840307ec06985bd000222dc0cc83950402211c036817f0ad609ec32382a30b7a00ba13dce87169d0806423920d248a034a0fdc20111e2000400280d302fe09ec0cc85bd000215ac2f8884703f631f41bd8e8283f716f40cc85f1108a482425a92d703f509ee0cc85bd0ad609ec086863884f72d845a78b8709c10806069827b033216f4100427b81a60a9c17f827a854f034c15482a7197a3f3c92c42a78bd21d4c15342a981a612dc3f042a7abae574442c90ef1f0a115c231846121c2443c88492b7271e4b2427b935483f72dc400083d3033207ec5a7925306f6049473b964284f709ec0ea8ce484f7257c25b827a81a7000406980a501d212bc50885b5054e17642f98847241a239c07080b30f420fa4ace88f0854f000406980a501d212bc949884d04260a9c5b382ad16890a9e00080d3014a03a42579293109a084c0cc8b4f154a108a069cb05161a0bcc56789af000216e415488412d460a9c5608af315fe0d841f180d302820ef458c88e115d50aa62dc82a905e72c14000800503aa2c4216cc37108850aa65738b1105fa2b020c5c5c1031506c601481b084531704272421b8b82554a060c11d018108662a5898883f323bc54c410d87c604320ebc8f1184901b613b806c80e70bc4039408d82fe02320a1c59713f902e60dc88fc800b22dc090400180da00040a1800512da02e42dd81d7181a176425b85f3108e483493382a8817302e455841d7803e2f945978c090bb207e2036c06d14820c0c0eb806d003e17642de8a25040315ac3b2924483af16ec03683030bb20004002896d003e075c423920d24ce2baa0ebc97b0be5068e318909680db))))) (q (q (q (ReplayFast.packedGroup 6 0x65c175894f0d7a48e468e823106ee0e4401886df0ea6188c074816b01aa1d742a381ab14a100c601880cd0c4612fa018c6cd037e032c9f792b7222a3fd48568f8508aa00c487041bf80020e440b592fd025e415483a81811f0905ae0b59246821b1acca5240a99a3a01fc05481b507b6086405a810c835728ec51288cd13bd02a605482910462096c349947501520a441eb83bb073a3474045823103564cac441803d04b61aec36486cb294e06fc5888b0d04762c120dfc00107222894081924524be06fa0d5c00128ea0ac4054829107ae0f4c1dd8d1d00fe022c0598231019a210406580df01460e443c6825b04ae13443648357294e10e40e1824904f20f8c0d54279a8a22d3a124c249156e2ae411d8aba84932c3416f8aea83872bfc00083910b92070c3ca92090492345c6658ccd0bc21c640b48548849351445a1423b89624712054cd1d00fe51d413483f104320a6405a803b056202a481786f484331a943598011021907c62e692210101070615882a5058d06b62b4895a833345e4adf9186832f1d0c3a281f482ab0e6ca194139800232a41ae8c86826f0dfc00a816111aa067c2ba8136817b01cc45c82e511c501de2e68d7080df009c00f402f81660502013c001005e009c0378c83162e0d9c922887f11161f643f692ed0fee2dfc62b96b1184632940c894d080df009c017806f163253a4a848c851b520d9c0d68821077e066416682650fee1f94a45923b194101be013802f094e321458c8367124e33aa013c001027200bc13b875302aa074c14f836703820a8cb588c23019a107c0c88721207603842d085971fce464c024819b032e47cc830855b0aa2009c037876f0f0602f403b892b19f10706000836718b614f467641558002055414f4139838200bc0f894e92a123f3c6d48219027217240a34139a9d20b3409c41f183e2070601781c106ce09dc11d9245110a222c41487ed11924bb45be85790b9612f430380e901ce168403f892a847700bc0e08ac1077e08ec5738b1104922c5416e84791619092625e85790b9621bc30685a104ee2c3413c8af307e203a4202892a84770d9c29e8b0c845f018499841c195d62d3c25e83e303f905561b3822f020f000458d402f838200bc0008cfb16320d9c922888b0fda4bb444287d5097a2e04a8485e3194e21bc1808cf6805f070408385c9248a21fc442888b101e20a43f688c902aa08ec0008cf906ce0ef401784af0002307467a8ced19c222dc2ed8479087e1b6c62d84ab055e2202017c001183a2f54474802f0322152c483423b80020d9c117d24511161fb49768b8282ab041c92288851052232444587ed10fe06b40aa94e90bc6542425e886f0fb20d9c1de8c5519463f3c4408715065905561b38107248a222c3f692ed110a20a4464887f0b9206b45be84bd0fb215e443785d316722de45b88479103a05545aa871510721444483415582aa2c9a083c0011636041ca848da904332c541ff8af2820f086458a85c10aa2041c2808b0d110a20a416b897c843312f42bc8add15822c342e2926710fe1f646848af302aa2b3a0e0cc850002070464341fd81d2039c04580b309724c246c941c195d607040f8d5090bc60aa40e6c4bd10dd07062e483c1035a12f45f78b4f0bba07c463b8c61038215e40aa8baa8383320438486f909821544a7e82fb21f1055607481552435066662992f9185d04e6619813918a90236021808d14a1050669f8d90810301cc0218a5103321734040808dab9e07f4ae54081808629440cc83990e1215dc2f085cd0c12015404095a300e606d436a86cd1b7a20b406c839b073e0b0c02f937b2546060c2d99511099a05041598854810302040cc85cd00862944ad185770bc21b5430440818332010c52885770bc2173430495a300e60e6438486cd010221540cb91ff080208ac0464081833217340218a512b4615dc2f086090d9a0e64039808129860e6c1cf82c7011b1c249869605217902060cc804314a215dc0d0811b034e1734ad185e10c121b3402a8073036a4c040e392cb015616cc04084cd03820e0c046824d253e146a0e0c04314a20e64384805500e606d41bb94bd13c62e9c85e4141a20a05048854199808629441cc807d800201f20a2c0011781050639780188243503c2a240eb928a086407584e308d246b2075c475233d03060008bb8812b00046704073808e010c52880910aee17843ef404787b6010c52881b5018215dc2f08249039a011c0b080eb04d201cc030805f29da15142a085ab099a0ce492d8145286e186c33c90a10306544404a910a80e703ac060804314a217842e685770c1209240b095a30d9a02c403982c500ce051204ad0a921ba42f48828095222d03ae0218a51018209241ed81cd0b9a10042f085770c12568c36a856701d603ec090806129da060c1ab8a1f147e086c514412187b603040e6804314a217842e685770c120924ad186d50ace03ac02a86d30e12058400a876b036a573c1fb885507061bb4146858d0cbe096c2d9823b13d103ae2bb870910aa0ddc4f940c180020f6c0e6807d8e12536c4c8404383820f6403e80eb0382569c1ec807d008607340cc80c11091010e0e095a707b201f413480430242050411741c18382289217ec43f21d50786134873e8383070403e809129e203ec1ea959712da041c5e741c18382) (ReplayFast.packedGroup 6 0xf8c4f5959119b90b5e1b584e0830b455c80c81950eee459205bc1850721013e82180b7009d09e62d18608821703041b282ae8003000417e831902160ef2000c001078a09e2156d481203d011ea9b95a7008d090e240869d05dd053e21c965f086d052e0738090828b0bcc26c8cde827311e4aab8a12826f00b43a98055067638cc915823a804f0fc41564007800e08c416940078b1e0154003884111ce0b6401380c0800f12bc169858f04220ddcaf5800704ae1a4c4c98221007e3a62003c027000e0cb416b830307f6090a08ec24d038101b6048806d023a2054169411d80da154c367870105a501b6b20811d0aa60f4c0a29257263e0f741f784df1616041c15e8d3f05a6082c09c86cf0daa0554073809d016603740a78137033e03ec03687a303ba05240a5839482730f4cb208145263e495c1d382d318024a1c46381391f32025226fc14524ae0e9c1e982990aa61b3c13082d2828b0dfc169411d8aa60f4c4b6883b023a029407481c901c2043c2eb837f033a23ac26f80610daa10dc0a245d7823a029407485530da650d208ec83b00e6010c08e959306f6294404f86168aa7539416944998df60a7a23fc2ff08f5101609d8d0a87db15dc0d0426787da099a1fdc47f06590e5e1cb8091080a1d4c24c835322a2158c1c48209020e007c1e788ff07f512661328405072e007c20f83fb0fce48340838d0305721ab40b5439781220b3c4f58391061e15fc3a98191093109961e183cd05ad098e131839704ca03c419583f50aa517562e2841f2a9e1ab415c45d3a4da1e4a2e1c08709d9129e1b884a68b7b198c99a45bba3be47ac22d91ca8b6f4a7494f4181a0d2060482245ab826613b4a73434d8c3e59ca016c58f2482163c1f686e106ae163c2db85ab069a1c3c0168add0df656242a587b4805b16ac37d837306ae163c25e85b7069a1c3c3a8860d0a96562401685c5159116e608188ca8b6f10542c745aba99e16ac3f98baa8b572e64a6785ab0b1e0fb4a6786e117dd16ae77b8c768b1f163c1694595a8a20a7a2c7d42506e608c41f68409073e55fc364825e869b163ca67834d06e60dd41c894511755163e2c78751069a0dcc7098ace8b23104c9b5458f869a0e761b982d2869b10443a8931f07a60fc41ce834d04621efc11d432587e254ea11dc2a904763bdc10c4323864a09e477b8322891b0fc448643c9891a4c1c9fe83c88b1b19ecadd458b8cde4f622c4c56919b915b65688d448ad71a4461f4567a7d618222b2d17522fa115c7cd43478ae6205c1a39520878f0d7c1b283c68ac7007c1f080f08ac316140fc85578ea61104ab443c5820a0c5a146c303051a0f1439383ba8aab496418c45538446223a2a3c06506aa151ca82454f8b3250f22a6c3d70ac9144e289918289f713ecb1288b32d19148683785211efd14de5ed80988a430604826451fa0da0604825451b803214664028bd28a2f14acaee4511832641aa0c2c94b030a06040c7906a830b3dec0c28f6689f7589427d846908a23ee227dcfa908ba465a0d5c3e503560fa41ae42598766096227ac59b2821139e013895689cb2544ad1421d8c360872271c1032a291386ad383908987131c26781348237130c2f185cd0c5e046c3bf887a89b31c5464a44bb8aa633ca25bc53711be16ca25ac03d01d112ce95e898e89170f04b2c444b8df61be45f4438389824b6c93b851e809f410c7b3818d20790126024804f205502666d68d0d0302373a001c00301320ecc1d080110d4a0a646a1417d88960fbc0be85e505fe0e4424595d702920e6445f829f240a0b4a0bec17d0896075e3f982d282fb112c23d40bb82fa0e0c05d81d6895712c404884ab04220b4a258c4a3060112ae1b3829e894f010c08e8a5102c6067a251c36b003d128632786550dbd125643287751235124e1f2841907f91246acd936a828b060c0a244898782391a000c001162512160008910872300041c8447f80021ec223dc001103d110600094da885f0004aa444238002532220fc001289d10660009440880b000454543ff800249c21f2c00116a50f2e0008c308793000425d43c78002317a1e2c001191d0ef60008aa6877700046634399800233e21cac00119f50e0e0008b4c86bb00045af435980022a4a196c00119750c960008bec8647000463a431980022a0a18bc00118fd0c0e0008c668603000455742fd8002298217dc00117f50b960008b3685af000460242b380022f42157c00117510aa60008b90852300045da428d80022bf213cc00115d109260008bcc84770004566421980022f12102c0011939070e0008bc8837f000462741ab800230ea0ccc00116ed05f60008c7a82d7000467640cfab5e047c2bc842f034100760048015003a13d2054d30d01fe417a018c0a928d609a4a3a8d1d04620fc408682b1106a00c436286c705261b0ca53910f21fa43bc22d909f221e3fd4860817d215900c668e8031019e51d41f880a9021a0ac4063946b04d220d41e9923900360a6c009816b294e4adc4c08a4082d70bac11883f104aa1b2436586e718ca4cfca5392b702ea05acb278a4082d700045288a4102d64c342bc820519d905ae0cc82fd280100c6054829b041651d408682b105d63474118803104aa1b2c99f80e902d500c6118825f000202a414d820b07e251ac1349475021a0ac441a83d31086)) (q (ReplayFast.packedGroup 6 0x34dc7c986c90c0a10d2101d47728ca1b2c3688f611ec63e4c7c8820310a6014a012c25308b6121401286d5226500961298485012a116c06780250daa4552012c67b0c9e1b2436a86cf061242547ff8025063a4072242c09508b6033c84a915922c644dca3b94650d961b448019021004b00943b8876f256a036c101805322d911de3bd81a888df01fc992833301ad0e3e06c80d700ba595216ec85901cd08a687e90e108ba101423b910e820b041411441ef89ae07bc8bf851d231107be28a851283b71e8c9048e830fca0e3a084cf732192062483340ffa61a03fc384905080f71734021951914a1005e2ee85c907c606bc1e194fb04520b74260855110fe2224084846f241207bc2018d8303b612e403d8017090e1df2114c22929f911deaca90ee88eb0ae477b816a88e7055494644718c121b34303446f8e161402236c9512a310f1e1e3845d08c243c21e3d0d7078e4352235d10921c2118488744698b9614120d1c1a3032a10ec0c842798b3609e2233c75303ed11968a69091065247f204ac46d0129118e237809488c311ac04a445f88d2025222ec4670129116e239809488b3157404a44578ab6025222ac4630129114e230809488a3117c04a444388ba025221fc45b012910ee22c8094884f115c04a440988a60252202c45101290fee23b8094879311d404a43c788e2025212cc3b504b10f162bb84e4803b0f6c00e40819ae602021a3c5e1068d0ef623383c882030404253411ba92a12ca087c10f02350ee605180e880a7014c2c540bd91ce02f21bfc5c90e39065e0cb87b286bf0d941af8ba086d31eec5364361ab2a03aa1a9c4650129098e2ef8262866f05c4065823d09190cc624282a8865f4de42638a348657040c1f3813d0656161c3d2432b86d2174c198872b0c890c662ca81068273130409c43158bc2159a187c2f3294e1b7207ec36b01f9056604a8a69071605620d4c1a902f60e4205bc1a1016d0bf64018481010e0382072c08701c90b6669080e685a3056404a427f8036005406e40eb81d60252133c4550129099621f809484c70f9c09e84e2844726fc52841e78d7e1a44af041919ffa06447fb82812009064613f82832255060e0fc85850e1204cc220800120b505662b295bf1f2e11748b941538a0e025207ac4a108750336187830080cb03d4a7480652d52308c06680e701c2054ca4a839f012a53042bd82d9284503d607a94e900ca163c19b817d07ea03340f385970b425aa461180e102a609bc3368931033624aa0a9d4e900ca163c61180f52d520cdc0be80cd01ce5304a7082670d960dfc0c186f681eb53a4032858f2d520334390819107ea079c611840908220e7ca7082670a761b34364898b012a160c55585ba80cb5aa4a7480cd00ca574423d406582a60d4cb5480cd184605646d389310cda0fd40668c232d52054c07a822303ce16942cb81b707b235c44f5868107722d9403281e901ce089e36581b3930202520acd4e90fae1c440a983530475054ea7481590fae054c06683910216308c388870d04460a7ca57810682b3054ca7481b30601054eb548c2329d203340a9815905f906cea74801f29d20f1c1e1817f06c20b440d94223a9d20d5c11387d7062a0c641de82d10722099400f81b385720334a74841f184604ecb5481d3053e0e540a4816b05b61754356957710fe1f64197826306561c5c3c782230366137443b8da30d8a365a1dec31929d2089c3eb831506c3041c18085c9003e107c6b1829e86335aa461194e9044e1f5c18a89311b4e03341a9960d03221c8433689eb072215fc18791f2862b089cb548c2329d203340a9815906fa0bf6070843100dd089eb548c2329d21d4c17e822703221c847f391f3012a530423091da85fb53a438896b1026d060e04a80e1007a160c0c140f585c603d2179c4fb01290bbe0c1809485b31b540c141fd884e0252040d27301010536285864b1bdd033e2b88095829a32cc04a8751019e0b6404a40cf819e07f43108b048233566c08c40cf95360bbc9e580cf012a0bbca7187092a22447a177c75101290b66a7180ce83fb07f40be8b6907aa02543a8840f07d632541ee94f101f617340678cd92a32538c2ef83910b12256a0feccb3029b29040fe814d05b2311c66e83e11b910b6604a84bd012a4c9c06741fd829a025462383e1059a0f0c6068bc32a6e2c1492c8c6f028a08244488c94829b33540fe814d1dee2c120a6c14d012a33542e28d7f05b231ba0a6c095029a2da20fec1fd148230345b480952a6e2c1402a83e324b231bc1eb879906ae0d842218c9483fb02540a6d4e9148105161b78314823305148fc811923f905160a287290e6a47ca0a2d1fb0e5647b208cc72f23e1033e0a68a9b19be02540678b0503fa32cc1b5848916d23c342e49451178633746378a4129d20514623811906de11f425e83e1215e351489a828305dd07f60678b0519be053454d855f03fa31bc081836905e62da409f8d0a85e7053454d81fd18de0da40678b050206337c2af8095080a59520fed4cf028905360a6814506ea490404a414d9966025466f80cf160a0514a848b6907c6290425e81fc819f05140678cb30fe62f0a067ccdf178602542e6814d15364884067837718de0d9c308414d812a24dc5b4882518de053466e83131481033e067804285df1e3460642d985ae) (q (ReplayFast.packedGroup 6 0x275c9bd94a7211a47ec8a3903500ae0aac9e2415b80da1612047c24903fa0862039d5a700e5000604895d700ca056c2b1875300020c4c08383f3036e05b42588165003e0e541e0896f1a8a0ff42e4855f053e1a943f2913505c601ac407808b0bb6077c35b9383011e09940f6408f8dbe11d433b808e83db12bc254847902d5077e36b95950b0609948e6416582b60004189816d0601056e032800107e611f40ad82450721056e1ce94cf00020c4c08383f324ae056a038c0711f39056e14f82b902d612642dc40cd87220d9414f4001819a05940ad95d7000103360ad94cf2bae1d4c06687f082cb0fcc0028091042a11f406281df0d0219840b281ec83bf05f4aeb815b0e121d4c22080cd0afe47c20adc3f302b6572c10981df000a010c1bb878084271cc404841df83be0dd40ad82f483bf01bc048416d8e6201ba09cc49f236611a47eb4035806a12c2000c4410afe0334000410f8df20922085c11b0af60bba064c3570c6e12c2060c10701820a341f2925881831064181831707ca5642046c5cb09f213a427b95fa808f02443a8841106f227ca002c17d0192030402385e30b9a023408791ff0802028404d83a90009030609c810b0182024209cc2130121042e06480910226101c0f98dfd055e08640e1824905520acc2ed85bf0dfe04e2064c2d3019201dc08a812713e61dfc19840c981920e440be838b052242ba064c9f30216029406080c901421fe404d82e10b9a178c1cd816d11261204391851a8193042c05280a101821fe40be8381013617341c8840103be4fec06480df06424cb4a6696b7174e43320efc5cd080212740ef8331897a039a060c065066203021adc35f06b5042e4f9839102fa019429e82130216030419888668a7b12f407442e18b9a0eac1d1849d08010a460be96b6850f17342f182868437173c9998664818305f4060421387b605f4aac86671422029410980fb0b2e0e44170810b116252cc29e82af0522086c124453d87e6575c30a800d008225ac07486d10afa0764177453ba3aa109c7f142cd859a43520c2c1851f8d0d9e1b38f8885af0b5c8aa451da2ea45f42138f9a89c33f948de842723b1127e24f8453012a4672234c42723990efe8d891c9084e3f4a014c02915ae37aa1b3d139084e44f20c2c53b23490096012818520010b7e16f8fb51f1250ec7e342df884e14ec226913c85af3e3c213915a859b3de421390e2845f1bec3a042299eea110c869414788be3dfa08fc147023e332c25e817f0b9a502c3a8860d0b0213e4114411f872212f427085cd14220b3408f885f0e1208ba166c4bd23fe028416685790a9e11a2166c4e110be1c2425e85cd142208be07381b100ea0184117858d2515051e2e68a11037a306c1b38b8100ca1ac462c82cd05be33dc2e0814727d20b5c6424367897a039c1b38c8512ee0d9c64280b30b9a284460d83bf0fca1f9c904920d1b22161c92143678b9a284460d851d0196316420d8cf285bf2c644f58367190a0b7c675436793d655645c08c1b19d6321403283670a7a31622a9c94309fe0db630d878900264a7a03cc36d00f23dd422e8f7c80f30f2403c4551a08e412c1e48f648a7f3dcc863845f218514ee213845f237d01e686c845f00f114762e686808a2b109c8424513aa0a4d74a60925080eb01d48e08fc9084e469a285d1e308be3f62283c45d08c63f12282cf8521c2109c87744fb89c63f447d584611fb1138e27191af07f646d2271c463012a47a226fc6430c92468a01bd09726ca00dc7d2407580ea46642218fae80eb117c03a44898e42146a1e8c4551ef10db603c8f78867b3dec2288f7686730ce48d991e108be3f5a19cc3392356116c7d9433986a602547e6432d9efa12247bd4307a1c2442404a8f84854b438487e840521dd06c6a4a80e8820304042bb816306e2069a08cc46b0c0203aa080c11902c60dc4080937b06a214bc0d341018232058c08085970b3215042ba85d08233046416941978b2e166426f417185c61d4c34a83d106da583a08cc30706de50542588ecc820317342e784e3299e13ec08081f90b0a0b8c2808505065a1d4c8b4836f07220f64178859f0b3a0c7c08c833d0e361c641a18339068245140b8833105460a9431a8d251fae06c4185909e82e30294047c08f032d04662e785cd299e04042c287530b2e16642a1853f02e24ab408c929e8a0b1d4c8d9450187b235243ad95c489f71734a678101096217342e794cf02021392279c4271f4113960fc858509e5138e2e68090865b0eec0fe832c89bf4cbc29f4145853e051416941338d263602000c709000204cc82d421f84d20fc4915821e83230654229819089bb5974b24813489b30e1476644d789420c22260d46509671b2c16244a7a18a431c2218f7286b70da45d6835b1745127e7ba84091f7d12262308f74890f3f5c7ee84511f7d010e0218a50890b3ec42028fbc856b46a48e184271f95080e12982550fe901e6879846321a901d67dd84051f91014e01e932a804b0094029845b08a6456c36a915e80a73e3421d8078804b009403a820308b602548aa86d522b1009684a8253004a3e1c02982039f160d4c03ccf8f0daa3e52029c2031f1e01e49f68f9128ca3d8c0298f930d923e52029c49f0cde014c15a887c80f3080c33d8457063a3d847c7864f1ec6038c03c809114a2) (ReplayFast.packedGroup 6 0x1c241718163000e032c1a881fb26f60ab415240cba4fe2e5c32986de818f4e8c20686de8183058c2ba81a68177538c05d83710e1102ee2bb9398814715dc0928eb4813b0a6c503409b9476595c518408f8ae6058c02dc375034d011e047809b009a011c003862a808f026c026805b07221d4400385cd07aa53c40238dbf2482103c07d94b306ae0f74a71954714a1026e00389f3000e01343a889c50ea2011c3a794e31271023e045808f009a531400389f301363ae436888148137013402d83910ea2001c4f989c5149628944e482631461023e026808b298a001c13e405b809a228400389f2809b12fc003c00700b500a61f0836519fd001e25e8007003e00a425e80f1097a0e340b54029897a05ac25e84af0052027425e8029057212f402686ad2aee221c405806b0b8a12bc23c849701164ed447d80e0800f001c25e808f005212bc15e817d0139001e04784bd013617140268029095e074c0d783e7014659243de89eb12da34fc045800707220ae409e83cd0d5a55dc43f88872412202c0ee8497017611e416d8917037d028e04784bd005212bc04ec1070b8a0ae4051806a8137023c25e8029095e026c08380c1005a000404e85c705ca028c0cc40c18b8e081417d80a388f2535a04ec08f097a041c01494cf01e20fa415c8297053d026e047804d097a00a4257964913d6022c15c809b08f22b0c14f4007800e384cb4f8657070d026e25e82050fe6070a047c4bd02d5013625e816b097a1714257802905721ab4abb888710160e640fe804c80d355dc0b5405b897a00a415c404daa9601aa015d37b0055009e2438fd72592127a003c069009a00b401484bd0ea6001c0b1808f0da21b2c964802700b5023e034804d005212f425795eb021e0aa40e18249011e086450984790b821ab4a6f4069809a00b425e87530b0a07e425884e50aae0dbc17181370a02023c8d9405b8432023c9b882a8809b01a401484bd00b60134af5823a809b1b2c02d83f112420134162823d0246026a02dc04d00d200a425e80e12c6a120c02d866d007a06cc36595bd026d016e0268069005212f41378763047501361f8802901820eb413a82bb009a028c04e9677063a096c1aa84c5183e186c20982210a62016a026c0df0da21b547fa90ad1f0a430488d9115009a378204dc4bd01350306065806907e200a425e85b701461b2c44b823a81470274118825b256e06ca04ec069005212f411d409b8126001a034c5cf00d2037c47d81ca80d301a41f8832505820b1c3b186bd013a131c07080a1013605a414a8618813b019425e85e70b9e06d410d80e107461fec9d2843080d3173c0da8065097a0e7c1da826f04e2120404e80df0142100410d8129047a1b2c03485130bce13b427f82ee813b0e7ca8f4069866e05a429c806880af16541c84049884610bc1ae4029897a00a4169402ba56e0bba014c02b0d9a1b1c25e802900da0f4c380840f0722077c0aa4029897a00ac36380290092041c258839102d6007ca28829f028a3ae420f88bc80930294aac8eb90ac100a601586cb0d9a12f401488cf04b64adc02480a507b609ec07087090882529c2704049897a00ac365802904be0ddc46786cd0092042c3848441018201bc9f3815d08ca0522024c02b0d9600a412d92b70d9a01242ba830680534dec01586cb0d9a1b1c25e802900ae031c2ba82ef01da4adc14d80a3013a0c240ab8adf0a89031e341937b0236042c9c186c10c3a09b43828961018d042e01880650222030202bc4bd005200ac365810b009312f402b806e805300ac36680a507b609ec014402b809200ac13b84bd021a012425e875300560d5c282820d256e0c247448260821b1d4c76690c1223643bc7c28455120226148874029823612f40148585109a1c24063c44109c100a624f91b305de00a47eb40bda30a13cc8bd405786fa04946b786d11411012601584bd0092015c1bc83d300da02940e4964902b604344a18709088207e41df4057897a01b41c8804906f20c62024c04908221b5440a4049897a01b41c884110da6077ca1a402b897a4dec02b802b04be5194024402b82860d5c9bd84bd02d600ac1eb8db904120dbc36894652b2a51b414d8d650ffe4b0404580a50b8a06ac0839135003d00ae0a1805726f610f413b84bd017a0004018837701e2031c33d82390dae119c95b820b052612940b2806104fe148c0e4818309aa3e14856802b21c1031e9bd831d08cd02f60a184bd070a02f40b680f0817b4dec05e826900ca499416284c5018e032c060839b063a048c2ba88c7082614220b6c4bd00aa015c9bd82a308ce519418e885911321b5c12d86270c4a0bf4105816d121617940f9877f0ba225fa0b6c3f704fe0a3a0a1c057097a01b41e9837328460de41c8831907a612f403680a514220724b24815b038a0384b3b814280af4dec36a8db904b6082c02b937b097a01b4b52839102da03840efc0a5063105b625e806d07220f4c06f806110b205b43699423063209fc26e416582ca3f720b6c3d3053a10cc135842d04fd015e25e8752805309dc2138463012a015c25e86d5005251949bd8049858a07dc07840298daa1b4413b842708c6025402b84bd0a76457c8e98901227e094c12891850c1e0a6c89684a301be01240144165a3ee45ac8e8890126f6451a02bc6cd0d9647b48b591d10892)))) (q (q (ReplayFast.packedGroup 6 0x2e40ff406b800200bc0148233046223e4a9b807307b600cc2e6806b080200042f0929500d901ae000802f005208cc47c953700e60f6c2b9808b0e1251bc0ff813503a100be000876b000200a40358033046254dc0398177072208cc00e83db03fe01f41c2802e80fb01f4045c23505aa359412880b500020ac415086030db101f626882ed0de2533407c406b84621c82014c0012a6e01cc1c88001005254dc4f940298002007403580292a6e01cc31d838500ae097c12b8033021225a4a8592b7058a1b2405e406d8986150a035c00100d654dc039839100520074019806d00df00040bb8a51070a18ec301824720f901b6000953700e600a400e83850c7601ac30185730e124c348c8406b800254dc0398029003a0e1431d83db04d2231c29f406586b60da202bc00107b654fa024ca5102ee1c840f74035937e091c83d402980020f6c2e68029080100c605180be805f028c05d402d8ed60002014c031000200a4053876a80530004a9b8073003a0e2c00083db0b9a073c04f81b504d20fc441a953700e60b0c160841d06a20d2c1d882e9043e148c030834727c9007620a8001803a00bc00082bd0292108c0148107012205ac2e28001057a01ac69f802d01e24b5c3d1920d24ce012414f806d0f0e029418083992cba03ec0d6402d8122000415e8007049e01241a2887e8053007400082bd0846024400380290f4634fc16440298f2e12e40458091003f001c074401d803e533c00f8091005a03c400e8029020e0a7c00083ff05720a5c0b5402983ae007e014801e803b00a400f94cf006a019400e8057020d00761e98091005a00d40038001014a55648bb81c9003a52cc06e4065806a00a425883590ea600a41819451020e0f6c04880a50df6001caac8a1103920eec38485b501f615a40c5900b23ce0ef411740358052590400f40298122001c00083f90052019408385c9057a35fc01a829f0166076c0a0402980de00a41fc8091005e1d4c15c816b05a612ac356821106ee463424c89ef081a4642037c001057a0ae4078841b00d500a61fc802880d319ec26d402985a600bc180806b005203c41f88001057a34fc1e1823100d20dbc7a3813b09622e6a034c3c300020af469f8301018203341fe8b9b0fca1fa409d92090ece0504059868509321c3c067873c8053000415e83c3005e0244169841b057200a414f8145046e041a01ac001057a041c0488e0d00d61e5490492d701e21e5c3f3802f01820f0c25583fc805f01a40488007003e00bc0b78140805f00bc0488007003e0f0c00087a324121e5c3f280e90116124c23d80c90972041a017c0690122001c00f83c3006a0ff43f280e7241200ba034c0010579019605280e8809301a415c40358092000603780910002024c4f58107006a01941f78ec108f61b3c100912702ce1dfc454847480cb032c00084b100ca3b3201ac0cb006a01f2065c0930002242c23d4035806a0244003800108f6080489381670a621dfc25a82f280fb12c43a9807c818b12d49c64093800211ec01a806f0122001c2c282ff2b9e24b43a984b5012500d604880070002032c01a80d308f608048938167018a008425a80df078e07e487f90f121ae4ab420290e481bf024400380cb006a0004037847b224e0314069820102ce008425a817d020e04b428486f32432222420193930971032e03780010122267c23d4035806a0004032c38906ae01bcb06807d04aa024400080df020e17241e7806f072e01942b180cb003e0ff489a87e7050621ac15c40cb81be032c083407d81be041c04880650ac6001c36f86a500f9037e037800101220b3c23d40cb812201942b1807d9a8a007a01ac06f2406024400380351d9901be048800100de05f408385c9000e11fc23d81490402449c0b3877f07720e4419186fb0ba501be0008091083201bc083807d02261362037c01f0002024403283cb037a01bc2aa896f053d01be048806f121601f2063c4051ed503062178001083d01c67bc860300e102fe0388f6e81773d9c6988108814704240c38510809b4b2c296404b8146013402540a38aee028c07689f28147001c025405b86823a7a025c04b2a8a012c04880e701d2016c049803d01e9024e1529465061d016e07480e700fe058c2ba8093024603b419c8061094204840a9404b80b615dc02583750ea5012e02d85770ea6016c2bb806d009615d40b180a301764e1412e8351127e14bc17940bba6f60bcca4082608147016c2bb82d28097016c2ba85770096058c05d875306ea028c05f861b02e2110403a89d727a902fe34a940f054d02ee02d85750aee012c0b1837701461d4c05d93af26f601d205dc3eb24a61102051d38f033d016e0b1805b034e0dd40cb95a30ea5023e22d843b06a63e8a02dc16326f6016c1a88375078a1d4a02dc71b253e016c18e814a80b7058c06195a3264e068408095548097016c025808f0175012e060805b0aee1784025805502c607c405d85cb098e02fc051952110de1c6438d8df12cee4d149bd929f0d9a549430e80ed0026343c1628481053616cc4f18d5511362782060c05b0bc2073405dc70900b615dc0b1815e80b7012c02d870929221d4a02dc1630aea016c3a9404b81760244060837706e21c242c884130aea001c36e80c71446012c0a993ef0c3e0bac1f8937b0a8d030606080bb0122) (q (ReplayFast.packedGroup 6 0x258445841c58092343a0d7c071035e001caca80cb0cf60c749bd86cb148a13040fe81f7142906beaca80cb014e143ca3692ad26f619ec038806f00da275c06e804922264e247f0845f2282422482c8329092901c603881af1c3e436c0e1c1c90f5906be79e8ee30c9e10aa038ce1f035e3eac69a81c31fbe19646a48439001600243d682f900e1070e0e187351fa1070e0e2853128f614840e141c58eb213dc0e28fde835f06bc0e787ad039a14c4a3d8520839f06bc1fd81cd0f5a029c7988e1f1306154c3ad41cd8f5a0fec0e18f311c3e07260538785011e131c2d9836d0872002c00482f8838b275c49141c3872206fe04980910eb106f69508447002a57320d7c3c90d1a138c8d18065237506b600382dc8207040c96241ab814a065a0d0c1a11f7a11447ed41a188a60fec8e74193856a121422f8443233503ae0758007096a03a40cf819327f2054a0cfc08f292903ae0cf800701d5067e00380690065064e0038067014e0b720c7c08f014613a43d741898326114c0c7818907f6460482b8a5f210d0676053808f098e1eba0b4c32d02d2118c1fd90d6833701942824199836a0e841d98613053258d20cbc10105ba43f487784431f09062e250843882e3022c037806d011e16020b1c53707210576265858082b700343c640e586ce061416f844d1f4900b60b180650d9e00b4072809f257a0bca081c00b2b710396367802d02c60194179816301ca16043528011014a018c02a815d258900b6016844902c50396367802d02c601940ad809303364af4179934704be216407389f2805b058c03280e50722056c0b8809302061b3c179818b033e00b4384837d06e212220c5d347033a097c4f941879a1e4a82016c06502b61b3c049819f030e0df41b887210a3200b20c3c15b0d9e0bcc9a381870e42088c0164187abd22e9c0c590dc82e3058c072839100ca056c16e816300ca040c36782f281cb05c40b1806500c61b3c081818705e61a94008805501ca14aa0c5d0f908ba442a0c3c16300ca1b3c081817f02e1060e05a85c30cd105fe16e82f282e3040c36286cf00fa058c052806300ca01541798187031605c4528934711560b140c1417180aa1a9400882f3013e14ac0bf86a500aa4dec0b888ab058a28344dd836b0ad9062e02a816300ca018c05286cf0d4a0044081818705e601840c592a30a55062e367810302c6019442c82f2830f05bc1794183939e24dc50641718d3656e440181658172002c43841038d4a0044367807d02c60294031806500aa51ec95b92bd0caa4fb40b280b50126027c27b84e9072229442d9869b0d6a15443a7854d01fa2724821810302e2274449b8a1c82e34d040f2415d89d2002c0ae40e590060394adc416f836e02fc0f2806110b20fd49f1852a82db3f548f584552395058e36986cf02c505a60b4832c82d74d8405b416382a603ac0b192bc821f0cb40b483fb08c6043a0b4d0ff012a43620b3c33d07f611548724165896a4b120b1c0b30f5a0d8206ccd4d01b2408a08cc091014e0464033405183ea0ac4028415f87be1cea0a4c4c702910576adc85b282b7056c05992bc82b7024403786cf01d501c605384ee806700cc86b90e5080a43c2000c07100010566b44800080e701cc0004157850e000208fc11f000105561f68000811b02340004119823200020a7c471000101ee03d8000829711b40004149a83a00020a2c38f0001050e3fe8000828309e4000413d8b4e000209bc315000104d60a780008187030c000412d8b560002094c3c50001048eab8800082432094000411b89ea000203bc0770001045e0ea8000822712b40004111905a0002087c82b00010436370800082171fe400041098d3e0002083c75500010406302800081f7205c00040f998da000207ad2a7000103ceb53800081e3373400040efa9e20002076d65500010386b30800081bf26b400040dd9a660002069d5a70001033ea618000819b487c00040cba9c60002064d50900010306a9b8000817f4fec00040bba482000205ad1ff000102ce9938000814f178400040a58bf60002051c5f90001027e2b98000812715e400040918aee0002047c5cb0001022e2f1800080fb1d44000406f8c1a0002036c60b000101ae304800080cf181c00040658c060002031c5ff0001015e2fe8000809317340004033811e438c20490d4805f19ec9bd831d058900b6016802f1f9611747ed402f88c6117c8f2402da36e3ec41e491a8805316cc27680f2803b00042e683db08020004031802f00520074a9b807300660e2c035802d0a1a0194024402d87b609a403383f11456015c016406b80c6015c000953700e60f6c2e681cf15a61602033c001005e54dc039801d071600cc0318057267a00a41d883ab129a0d3c0328e04805b07fc0164057800254dc0398057003a00bc014823d00ca0e04033801500c600cc1c88049076e01bc0ac406380020f6c2e68401000200a4a9b807300d6002403380631162130c2b9915c80d700041b18001005e00a4a9b807307b606d40068015099e045c077806b0002178434386890a9101ae1258055043d00be00080292a6e01cc2e688f9046208cc01785e100d64a24316874300da01f42b980b9026901f60008029046608c4019953700e600bc035928900da4a54266937b22b901b600087430c5a17841ed85cd03a2) (ReplayFast.packedGroup 6 0xa6c072409b815e001c0388017256e0e44130825b091e08c411995c301622494a3d83852bea026a058c16721fe06247be409b815e001c00b8385061a026a057c00713be011c0578007147502be003801707222304904868a814b1604075409d8d92010e00381968067005c1c84025ab22293a00bc0170066001c0128a510066010c3688007013a4adca3b8457012b0a6c04a409d804a00cc02195950daa04e2049d0cb015a09a4452822b0ddd010e01280430f5a05a2021c033000e009402180c914a2024639089bf0121010e0198007004a294422b804304ca059c8e3404380662f2c17792b7004a010c04889b1000e09041bb80d8812306840b64043a56e0d34390894304820ddc72d81a48067005c021806f012600cc0a986cf256e0242049c025268e005c07588592542111c9ae80b11a09024607581a30139010e00b804280e709340284043808601ca040c2b10e660142039c03328ee054a021c02501d6010c07581868097029c2a093f10a850096012809101d6012c0da8049010201cc088817725960672025c04b004a024c21a8adf004a024c6a492c90122156204dca450d5a281a04ac195140d024e065804b012201f407589c901d60f3c263808f06fe1f9c04d407b95be1de425b402f807211ba012c025012205a2012c091012a1b5409c809101d6025436a807b0d961b44049937b28ca4ab4a36802f1a1e052c0aa81a7062255541bd837d0536278c01240958126024408c8033255a51b4061804b012204a433a81a72aaa0df49e040938122023c26385030096029c0498a1b065d024e04882ef01220524092808f098e140c209804b014e4a7c04a801302c2279c19393450f1214e203fc0db0359005e0498091002e03740df92a12b2a06f40e68625002606340518057028d005e03f8093014a02bc0328016815f02940578e33039d02be03f8093002f352400b40a5833602860e982cc80ff001c04880930362075416c807f014a01d203fc07f0126001c0d8809103aa0b6401180e9018a0a9403e86cf09ce01c406080a12b52425c140844a80ff024400380930362075416c82a501a61bcc0488007012606c40ea80e701d201fc36781591ce6579405741598122001c16c93b103261cb416883710a3102960488093000e06c40ea80e701d20b74326807f01261c24248870526d2034c1be862d054a256403180a50d9e4b741d083b312c2510a00bc1b9012602440dd80190e4205640648a510a96277c5258a3b149e27242ee82650706005a0ddc1cd012229440dd84a714961cb413290ea839b02440df959500f106ee04881b901261d3c1b889748247012403e81228373030c02140db81b6110c1e490e6835b438c1e890f28157259c05580b482c706ec0da81b902c64e2401041818302115428f418d9c3638242318d0c82ef00f402080b4818f031c84085151ed9031e063844308be41fa04ac177031a3cb404a8edc831b0fec2318ed882ef34bc69584611a3d056e2de9074829b06347bc40c7818e3da209fc2e3268e450c7a3410d8892099a081c0651f09007e00f89f281df023c0da93b512ce16cc01e92ca807700ec04f801f14a213e40498391011e01b4045818b0f5a4d844ef813f1ece060413289ec81b73df421f8f768077024c04f803b072213e406d80ef07d60fbc1c38177009d03be95b80a309f200ec07784e9003e023c086840f015a0e843d7810301cb0e4c50340dba56e00ec27c84f72bea3b0201dc4f909ee024c00f92b701b60e2c1c489eb0a9a00ea06dc093011a0cea01dca45140e3bdc4db4037811601b2011c007039a0b5a00fc007013e0b7400380e9000e007c179814d000e065c03e801f03ae00b402a8093072206ac04f86c92762056c17880370012008c01c803b00e20b5c0c28193212e0a04335869703d6137c10387a90eae1b8c03a936b09d619f46838098806f024c1c88007032e075c00f807d02b61b2401b86511ba61a5413b867d000e0b5c0c2836712023de201bc9eb05e2001c0cb86c9003e075c016909709be039c03882d7006e01fc1408207015e1ea46be80db0f6e03920adc00703590536003819700fa007c0eb8093072206b4047800703b6020c2d4801f03560774004815b029a08b49b541dd93d6001c0cb80830b5200b404780af03ba09643ce41dd81061944116869483b7001c0cb802d26ee1b6200fc007032e00b425a801f256e015404781ab09d2076a0ebc007032e00b402a81ab011e007c0eb84e9256e12d40edc4390c3a06643fd85b283af001c04f82dd03a708a420281d2835b0e2cb5b851c8357001c0d5417fa186101486240c5818a024c048800703ae05fa062c00701220b6404980c50359075e00381b0835b06b411441d5800e05fa0d6c405012206b40e9c45f1eed07360e6840508be3e320e6cf8b0886454a0c6d047031a431a038c071039a3dfc22190f480e301c487441d1896a4fe20e7c057014602440498435086e187c30e800b001a120426987ae839b3dfc03881cd21d2114c88041918322281a0e6c0652229072602b80a30b66063c44a861f086906be02b80a3086e10d4005861f0c3a22540a3c4810f5d01c60388425028e13ec0d780651fc2118c03291f4835f051c03885070a15051e03881af028e43d20d7c6d5035d07160e2800900261ebc24086a12596343c30e89670d2a))) (q (ReplayFast.packedGroup 6 0x51b4a3280be802701ac0478026801b0724133400b802e015c001808b036e1ebc005804500aa0e4400386cb0da2003400f858101ee575c7678389263a04c4027400d802e002c04586910d2600342b586a304e6265a005c4cd0015003604581b7002e3b3c028852d001713242c0400980060fbc076808b036e005c02b852d0b02224c089801e8007000c023800713bd000e001800d00120bbc36a800d000604e4004c003001a02bc0b4937b0981000e001800700aa028c004800b002a13b49348012802b002c0038017002a015c051805500060034057858102a225fc0989513007e006c0d986cb0da2008200dc0170b02019402a8e3301c1002e0038017002a0024001800d015e16c4951801302a2006c0d982f9001658ea00dc0070d961b4416280970041004e003801700120194001800d015e032c00f803b14a24cf40d986cb2b7a1c8400940158012015c051806500aa000c05780170722001c0da81e1002a032c00f812b052a13b4528933d010e1d8c39083850c7600d200ac00900ae000c0578007003600e400a92cb010610a400e4015815e003400480170b020054001801b007206d402a8057014600a40e3800703c218f43d784cd0a4e0194018838904ce1b440254031815e000c02a8009036a001c02b81e100364c9401c8017014600a42c0897f0f5e13340e3863d001a005401883a50112010410e80d103650106032800d015e04cc03986d104cd00c618282c7044a04cc158401b8012005c2c080af000e015c0f081b501460154001800d019e0e6c1ec94b30e12035400d87af0052133401f80310d8e0b1a018c2c70d96197c158401b800e00240018017019e0f64a5980d50736090c0574015836a015c0518055002e4a7c070862505f21fec0b2400980ae019402a8003015e005c00a800900364dec030828500761604458813110e2058c0708525088a4ddc018403b81961312018c1b50012005402b80a300ca005c003812b10e2071436b401b80ca0034282401382b60062001c00d015e005c1c8803100ca028c02b801b007602643d7800300261084282937b00c20b12001c0310146006c02b8017072200ec04c87af009e02bc00392a300064dec4eb93ef253e494412683888007001c01880a30036015c00b8391007602643d792a3009e0104001800d015e06cc36586d1058a227c010403b8036001c01d803100ae028c001800d015e11240d986cb0da207a4ae187af25460b144579405004311cc072401b802e00c400680af00b6160426680f7015e16a401880550b5a005c006805b0b02038429384cd03661b44025804500060e4402783890716105c00d80208097079c025405b8b52015c02a801f0992016c0d986d10d22012e3498050808b133c0ae401b80620034057801b04de16a402b8055002e0114025838500b606cc36586d10d22094c12a869300a20b0c37495f480b716b42d4852b0989012e1f888970b6e089a022c5ad0b52015c0328055003e145c2824041800e00ec018806500060034057932b015a120c0d986cb0da2080c049403b8062015c0518055000602bc00b8391000e06d44b380ab0396078403b80130036020c39285b30076013c1c58763070900ee2948174806302bc00680b70062005c00381e90076035497e92c3010a0fc4161833f035100ee05b80af001a00c40f482c5090611dc17740318d961afc3d582ee8007000c05b80170006001ca898009001a02bc1c8817b17e6120c0204003800e544c004800b015e005c0518057007600c49b1852907e2090c00187ae806300ec05180550062001ca89800d015e005c1c8804f00960fc400b8391013200242418685091a15241c5823f2936133403b80ad0382085c022404b800e544c004800d015e005c1c4838500ee083cafc8483015a06cc3688d7c807700c40039513001a02bc00b83910b024d8400f804f049a1a141c289eb041e0b9cafc80ad05aa35f2018c0072a26002c0578017072200c40518057007616049b0834d0e42007c04c83f1023a090c375403b80ae028c00b83910a4e14cc02780990f5e1204210862d0c4a1a8438f83f106820b2a018c0072a2600340578017072200c401d934f26c60d24227804189660bba01dc0072a26002400680af002e00ec1a193628077012c2d48535099a0bbc36586d101020b1402d8ade8063005c0b5400d801a06d40578017000e05dc08882f70872007430e8011007613c401880a7033a010496580ce80830e8c1cd8007009207840da814f0b6625641634031801a001c5288031002e0e4422c801102ee4b1403880af05ee007495b828b140d00c600b839108b21eb400380af05ee0074008803b02ee4fe402481e1036a1c940e3930100aa4cf40188335012100ee0bb8135016a0adc05b40118222001c02a80a328f613a4077400d80761a9496292bd0022002c00695b9031d00ee0038017256e02bc1c8809b0076010421b8439011e007c30e80b1014e04d402a80b9025e35f4056839313c102c652887ad08b2059c87f4041802e001c04d803b256e0e440048041001a019400f8925086a186c94f80b1035e06047c240b1875e0e84713831b2619003600395130082002400680af002e0e4405b817b26c205cc5f983430dca029c09e813700d616740e1403b802e1b5496484fd27f200ec065816a8137001c95b809b28ee) (q (ReplayFast.packedGroup 6 0xe4400289df1392003452740038022000400b80070226000c00480f0801f004400b800702260004001804900ce002600283911476277c1b583e3126e004c04f8a508003004400280070226000c00b83f32bae0794528813b072228ec1b5800900da00040a18a07148a1ab40074001800a575c00b8391000e044c51d836b07e62724a288a2500020dbc09f90c480170044002800b00fa001c05d800300da023c5ef801701e6167c0248379023604b4054400b800a0c7c005874e8013157c024808f0011002e00280030166293c0af800a802700140124011800a0044053800702261d3a008c017000a0e4400880a714a224dc51d4011800a022c4ef400f805a01c2005c0051475002600289c9000a122c527400793e600160048007000a0282004c00700d2001c03c8005a56e002400580eb000e0014031802d00aa12d40d880e901ce1b6421c84e912ba06642d94005a56e03ac00480070e26135c0c586dd011e007c071825b057e001449e400d87c62472005c0eb002e029c0d580a48013001c0e84005800e00da000c001001a2942000c43d0002000c03f4001800600140088001084e4352000c011000610f40758017014a007c0118005000200cc0cb843d00061b2436790f7029a01c412a8253212e0d9c140964c8003005c1c88011000a03ac00b80a5003e002c21e802301d6152c00186c90d9e039c074818500e2003c063800100b251cc1299097121e0d9a002c4430022004c00480048027005c04e80a48023005c05280eb003e1a4c00184b50871003613280048017005c02180a48013126c2028fac800b0014006800918fa10441bc8bca80132f2c00b839100120014008800d000616040918b110016275c224937b01da2de41958c9f0eba102a005c00b00120bc40018cf10dfa1c2403a400b800a000c0088017001216040918391084a004a004c003001a065c5254005801a000c00b800b0212330c002810100120052002c01707220dac006800300160424002400b9622005c1c88f0d001a000c678810102e2002a00ac11f14a10046006801080272c4467886f90f1621b2008c00300dd0036008807d002e002c0088cf30ade003400880170722004c001808b01e2007c1b583f303b20054588945118fa0dbc863808d02fd005604583f31e760334001805501e206dc0c1810b02ee0282009ccf3078633c425d815f020a327c0908b1080230034001801701660e44678836b02be0014aeb8c9e801b01f4661400b99e600266618aa3126e2de2002ccf105122de2001c013002201940068267001a002c001800507e6002400881b7002e4adc492947b035e57d42c9801e801b000c002800b0022005c1f9801300ca141496493f9013e24c2005c003000a0fd4009801100ca001c05f931d00164fe4282400b800600141fa83f300220194005872127ce027c00686d68017001c00183f5017e4c741f980130022022c00c8223013e152421b85a90015004e008805700aa000c0458007089205ba006c6d100060044032808b257a002c59d810d03c5002e00880170b02015c02a8003036e14ac0d94005800603340058b3b0022000c0328005011607942248055036e0032005c0050022000c04581e5089203340328055036e1b5c4ae800c800b0044001808b03ca112479d80cd0012019400280170722001c365800b12b2021c30e86250d42035c34a82c3112e094c4b88013259202f2009c0070022027c3a740098022019402a8003000e104407680df07de0024207895d12b2021c1cf869b028a1b5c3bd95a08023001c00180130022015400a801b0da6009c17792b700420074a4a87cd0321008601380070006004c02a8011000a005400d86d3002e0e4452884590041009e0038003002601540088015003606dc0e1810e8037022c035846b011e06dc95b81c3033e1f3495e8190802b000c04586d5002a01ac04792c902710046001808b00aa001400b81b7000e00440358141025a023c07f40118006001400b8391000e01f436a8011003626dca2889e4802300a41c540058006005c002817d004e004407a86d5003600a601a83848023009c001805502fa012400b8391000e019400880fd005200bc015839f1b7900a60be80bf019a11241f980288057009c001817d002e0e4400380fd0022019402a8005005e055c224802b017a099c98e83850d96225a015c0070006005c1c88055004e0194008817d01fa00bc0ab808b036e1c9401580b4805f05f4024808b002e041c0a1816f00530e1405e4027800601240458017000e27ac03b8115024e21c40138581066600a472980bf02ae0e9c017805f0061009e1ec800300ee049c08a80050092022c00380f5004e1b4c6de88db12c100d600d808b07e6575c0f294c1067e0bbc95b825a8063000c00289610da236e2015c04900ba003c0c188728053015402481b7000e244c0264027800603341f9800701f2045c00b817d000a03d436a801b070a0bdc185848f05dd006e130802b04bd004e00b800700262944081801a8043000c0458017000e0bbc95b809500a6519c687803d021605e40f1401b9e660e42009c01b000606dc02a81c30026040c0b4401b8006575c009810305de006c00ec0032bae022c0db808f033a03eca9085af00f5006e6a484350c3e186c38f85588027040c00186d5002a022c00940158006) (ReplayFast.packedGroup 1 0x5001628c40028007002e044c0078003000226a44d389c08003000c0008017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36201 : (runProg 6 (evenMask 217) (s36201,get4 s36201 0) p36201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z6975 u88 88),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),(R (R Z4805 u8 8) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5455 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2475,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7354,(R u65 Z226 65)⟩,⟨Z1108,Z4980,Z1108,Z1108⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5637 u63 63) u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,(R Z4256 u20 20),(R (R Z7469 u16 16) u80 80),Z466⟩,⟨Z1330,(R (R Z5148 u100 100) u102 102),Z1330,Z1330⟩,⟨Z2182,(R Z5956 u68 68),Z2182,Z2182⟩,⟨Z2982,Z6582,Z2982,Z2982⟩⟩,⟨⟨Z567,(R Z4603 u102 102),Z7699,Z567⟩,⟨Z1460,(R (R Z5302 u63 63) u127 127),Z1460,Z1460⟩,⟨(R (R Z2292 u100 100) u124 124),Z6118,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3375,(R (R (R Z6790 u16 16) u68 68) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R (R Z7117 u64 64) u88 88),(R u65 Z34 65)⟩,⟨Z934,(R (R Z4830 u8 8) u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5511 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z284,(R (R Z4015 u8 8) u102 102),(R (R (R Z7411 u16 16) u80 80) u88 88),Z284⟩,⟨(R Z1147 u88 88),(R Z5030 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1990,Z5687,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z6474 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z499,(R Z4334 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),Z499⟩,⟨Z1362,(R Z5197 u20 20),Z1362,Z1362⟩,⟨Z2211,(R Z5992 u68 68),Z2211,Z2211⟩,⟨(R (R Z3048 u124 124) u127 127),Z6616,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4736 u8 8),Z7742,(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1487 93),(R Z5340 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6162,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R Z6838 u64 64) u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z981,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z981,Z981⟩,⟨Z1788,(R (R Z5543 u100 100) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z6360,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4094,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z324 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z5072 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5727 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6516,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z522,(R Z4388 u102 102),Z7607,Z522⟩,⟨Z1395,(R (R Z5234 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2237,(R Z6024 u68 68),Z2237,Z2237⟩,⟨(R (R u60 Z3078 60) u64 64),Z6660,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4757 u8 8),Z7773,(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5377 u20 20) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6206,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3528,(R Z6856 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z7292 u64 64),(R u65 Z127 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4916,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1827,(R (R Z5597 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2575,Z6396,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4194,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1278,Z5104,Z1278,Z1278⟩,⟨Z2157,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2157,Z2157⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩,⟨⟨Z547,(R (R Z4511 u63 63) u127 127),(R Z7662 u88 88),Z547⟩,⟨(R u60 Z1420 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2253,Z6072,Z2253,Z2253⟩,⟨Z3325,(R (R Z6719 u68 68) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4784 u8 8) u20 20),(R Z7802 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R (R Z6877 u64 64) u68 68),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,Z7017,(R u65 Z19 65)⟩,⟨Z920,(R Z4813 u8 8),Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5464 u100 100) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z6310 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z244,Z3878,Z7372,Z244⟩,⟨Z1119,Z4995,Z1119,Z1119⟩,⟨Z1934,(R Z5653 u100 100),Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z477,(R (R Z4278 u20 20) u102 102),(R (R (R Z7473 u16 16) u64 64) u80 80),Z477⟩,⟨Z1345,(R Z5159 u102 102),Z1345,Z1345⟩,⟨Z2186,(R Z5964 u68 68),Z2186,Z2186⟩,⟨(R (R Z2995 u124 124) u126 126),Z6590,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z574,(R Z4627 u103 103),Z7716,Z574⟩,⟨(R Z1464 u124 124),(R (R Z5317 u20 20) u100 100),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2298 45),Z6130,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3413,(R Z6810 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7126,(R u1 Z38 1)⟩,⟨(R Z957 u20 20),(R (R Z4839 u8 8) u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨(R u113 Z2513 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4031 u8 8),(R (R Z7420 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1152,(R (R Z5041 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1998,(R (R Z5701 u63 63) u127 127),Z1998,Z1998⟩,⟨(R u62 Z2743 62),(R Z6482 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z503,Z4342,(R Z7505 u88 88),Z503⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨Z2219,(R Z6000 u68 68),Z2219,Z2219⟩,⟨(R u60 Z3054 60),Z6624,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4740 u8 8),Z7746,(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1491 93),(R Z5347 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6172,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z6842 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7195 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z985,(R (R Z4878 u8 8) u103 103),Z985,Z985⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5553 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,(R Z4126 u20 20),(R (R Z7437 u16 16) u80 80),Z331⟩,⟨(R Z1199 u88 88),(R (R Z5079 u20 20) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2871 120),Z6524,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z530,(R (R Z4418 u63 63) u127 127),(R Z7629 u64 64),Z530⟩,⟨Z1406,(R Z5239 u103 103),Z1406,Z1406⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6668,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4767 u8 8) u63 63) u127 127),Z7779,(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5392 u20 20) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6218,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3545,(R Z6860 u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3818,(R (R Z7298 u16 16) u80 80),(R Z139 u68 68)⟩,⟨(R u93 Z1070 93),(R Z4939 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z5607 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4203,(R (R Z7456 u16 16) u80 80),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2164,Z2164⟩,⟨(R u113 Z2927 113),Z6558,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,(R (R Z4550 u63 63) u127 127),(R (R Z7672 u64 64) u88 88),Z554⟩,⟨(R u60 Z1429 60),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z6080,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3335,(R Z6769 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z776,(R (R (R Z4789 u8 8) u20 20) u100 100),Z7818,Z776⟩,⟨(R u29 Z1567 29),Z5436,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3616,(R (R Z6932 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z924,(R (R Z4817 u8 8) u102 102),Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5480 u63 63) u102 102) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z265,(R Z3979 u8 8),(R Z7396 u64 64),Z265⟩,⟨Z1138,Z5005,Z1138,Z1138⟩,⟨Z1943,(R (R Z5662 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u120 Z2661 120),(R Z6454 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z488,Z4315,(R (R Z7480 u16 16) u80 80),Z488⟩,⟨Z1353,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1353,Z1353⟩,⟨Z2193,(R Z5974 u68 68),Z2193,Z2193⟩,⟨(R u60 Z3003 60),(R Z6598 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z581,(R (R Z4671 u63 63) u127 127),(R Z7731 u64 64),Z581⟩,⟨(R u29 Z1471 29),(R Z5322 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6142,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,(R (R Z6824 u68 68) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7156,(R u1 Z42 1)⟩,⟨Z967,(R (R (R Z4848 u8 8) u63 63) u127 127),Z967,Z967⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4054,(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z299 u102 102)⟩,⟨Z1160,Z5058,Z1160,Z1160⟩,⟨Z2031,(R Z5711 u100 100),Z2031,Z2031⟩,⟨(R u120 Z2764 120),Z6494,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z507,(R (R Z4366 u63 63) u127 127),(R Z7565 u64 64),Z507⟩,⟨Z1384,(R Z5214 u103 103),Z1384,Z1384⟩,⟨Z2224,(R Z6008 u68 68),Z2224,Z2224⟩,⟨(R u60 Z3061 60),Z6636,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4745 u8 8),Z7751,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5356 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6180,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R Z6846 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R Z7199 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1019,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1019,Z1019⟩,⟨Z1819,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6380,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z4138,(R (R (R Z7443 u16 16) u64 64) u80 80),Z343⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5088,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2128 109),(R (R Z5754 u100 100) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2878 120),Z6534,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z537,(R Z4435 u102 102),(R (R Z7642 u64 64) u88 88),Z537⟩,⟨Z1410,(R Z5250 u103 103),Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6048,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u120 Z3310 120),Z6680,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z722,(R Z4771 u8 8),(R Z7786 u64 64),Z722⟩,⟨(R u93 Z1527 93),(R Z5403 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6236 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3560,(R Z6864 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R (R Z7304 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z4952,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z5617 u102 102) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6416,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4219 u102 102),(R (R Z7461 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2171,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2171,Z2171⟩,⟨Z2942,(R Z6566 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z558,(R (R Z4556 u100 100) u102 102),(R (R Z7686 u64 64) u88 88),Z558⟩,⟨Z1442,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1442,Z1442⟩,⟨(R u60 Z2262 60),Z6090,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,(R (R (R Z6779 u16 16) u68 68) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4794 u8 8) u20 20),(R Z7831 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6284,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3632,(R (R Z6941 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7100,(R u65 Z27 65)⟩,⟨Z930,(R (R (R Z4825 u8 8) u63 63) u127 127),Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5493 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z273 u8 8),(R Z3994 u8 8),(R (R Z7406 u16 16) u80 80),(R Z273 u8 8)⟩,⟨(R Z1143 u88 88),(R Z5016 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6462 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4325,(R (R Z7484 u16 16) u80 80),Z495⟩,⟨Z1357,(R (R Z5182 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2203,(R (R Z5984 u68 68) u88 88),Z2203,Z2203⟩,⟨Z3041,Z6606,Z3041,Z3041⟩⟩,⟨⟨Z595,(R (R Z4707 u63 63) u127 127),Z7738,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5332 u20 20) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R Z6830 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7170,(R u65 Z66 65)⟩,⟨Z971,(R Z4854 u8 8),Z971,Z971⟩,⟨(R (R Z1761 u100 100) u102 102),Z5535,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6352,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z319,Z4070,(R (R (R Z7429 u16 16) u80 80) u88 88),Z319⟩,⟨Z1172,(R Z5064 u102 102),Z1172,Z1172⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5719 u102 102),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2806,Z6502,Z2806,Z2806⟩⟩,⟨⟨Z511,(R Z4384 u100 100),Z7589,Z511⟩,⟨Z1390,(R (R Z5221 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2232,(R Z6016 u68 68),Z2232,Z2232⟩,⟨(R u60 Z3068 60),Z6648,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4753 u8 8),(R Z7758 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5368 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R Z6850 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z7267,(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),Z4906,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1823,(R (R Z5576 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4162,(R (R Z7447 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1254,(R Z5094 u103 103),Z1254,Z1254⟩,⟨Z2146,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2146,Z2146⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6542,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z543,(R (R Z4467 u63 63) u127 127),(R (R Z7651 u64 64) u88 88),Z543⟩,⟨Z1414,(R Z5259 u102 102),Z1414,Z1414⟩,⟨Z2249,Z6062,Z2249,Z2249⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4775 u8 8) u102 102),(R Z7795 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5420,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R Z6246 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,(R Z6869 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,Z7346,(R u1 Z195 1)⟩,⟨Z1096,Z4967,Z1096,Z1096⟩,⟨(R u45 Z1873 45),(R Z5626 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z6424,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z4235,(R (R Z7465 u16 16) u80 80),Z455⟩,⟨Z1322,Z5141,Z1322,Z1322⟩,⟨Z2177,(R (R Z5846 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6574,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z562,(R (R Z4589 u102 102) u103 103),Z7694,Z562⟩,⟨Z1450,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1450,Z1450⟩,⟨Z2281,Z6106,Z2281,Z2281⟩,⟨Z3359,(R (R (R Z6785 u16 16) u68 68) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4801 u8 8),(R Z7841 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5448,Z1606,Z1606⟩,⟨Z2466,(R (R Z6298 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3641,Z6951,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z6981 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),(R Z4806 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5458,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2478,(R (R Z6306 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7359,(R u65 Z227 65)⟩,⟨Z1111,Z4986,Z1111,Z1111⟩,⟨Z1925,Z5638,Z1925,Z1925⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,(R Z4262 u20 20),(R (R Z7470 u16 16) u80 80),Z471⟩,⟨Z1335,(R (R Z5149 u100 100) u103 103),Z1335,Z1335⟩,⟨Z2183,(R Z5958 u68 68),Z2183,Z2183⟩,⟨Z2992,Z6584,Z2992,Z2992⟩⟩,⟨⟨Z568,(R Z4604 u102 102),Z7703,Z568⟩,⟨(R Z1461 u124 124),(R (R Z5306 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6122 u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3382,(R (R (R Z6791 u16 16) u68 68) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7121,Z35⟩,⟨Z936,(R Z4831 u8 8),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,(R (R Z4019 u8 8) u103 103),(R (R Z7413 u16 16) u80 80),Z285⟩,⟨Z1148,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1148,Z1148⟩,⟨Z1994,(R (R Z5692 u63 63) u127 127),Z1994,Z1994⟩,⟨Z2731,(R Z6476 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z500,(R Z4336 u102 102),Z7497,Z500⟩,⟨Z1363,(R (R Z5199 u20 20) u102 102),Z1363,Z1363⟩,⟨Z2212,(R Z5994 u68 68),Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z6618,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4737 u8 8),Z7743,(R Z614 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5341 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z6165 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R Z6839 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R (R Z7191 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z982,(R (R Z4869 u8 8) u102 102),Z982,Z982⟩,⟨Z1789,(R Z5544 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4118 u63 63) u127 127),(R (R Z7434 u16 16) u80 80),(R Z325 u8 8)⟩,⟨(R Z1196 u88 88),(R Z5074 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),Z6518,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z524,Z4398,Z7614,Z524⟩,⟨Z1396,Z5236,Z1396,Z1396⟩,⟨Z2238,(R (R Z6026 u64 64) u68 68),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6662,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4758 u8 8) u100 100),Z7774,(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2336 45),Z6208,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R Z6857 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7294 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z4920 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1828,(R Z5599 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z6398 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4196,(R (R Z7453 u16 16) u80 80),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1281 93),(R Z5105 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R (R Z5790 u102 102) u103 103),Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,(R (R Z4512 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),Z548⟩,⟨(R u60 Z1423 60),(R (R Z5268 u100 100) u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),Z6074,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3328,(R (R Z6736 u68 68) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4785 u8 8) u20 20),Z7803,(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5431,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6258,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3613,(R (R Z6880 u64 64) u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7035 u64 64),(R u65 Z20 65)⟩,⟨Z921,(R Z4814 u8 8),Z921,Z921⟩,⟨(R Z1654 u88 88),(R (R Z5465 u100 100) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2485 u80 80),(R (R Z6312 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z247,Z3879,(R Z7382 u64 64),Z247⟩,⟨Z1120,Z4997,Z1120,Z1120⟩,⟨Z1936,(R Z5654 u102 102),Z1936,Z1936⟩,⟨Z2626,Z6442,Z2626,Z2626⟩⟩,⟨⟨Z478,(R (R (R Z4310 u20 20) u63 63) u127 127),(R (R Z7476 u16 16) u80 80),Z478⟩,⟨Z1347,(R Z5160 u102 102),Z1347,Z1347⟩,⟨Z2187,(R Z5968 u68 68),Z2187,Z2187⟩,⟨(R Z2996 u124 124),Z6592,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z575,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7717 u64 64),Z575⟩,⟨(R Z1465 u124 124),(R (R Z5318 u20 20) u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),Z6134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R (R Z6819 u68 68) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7144 u64 64),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R (R Z4840 u8 8) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1733,(R Z5524 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R Z7421 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨Z1999,(R (R Z5708 u100 100) u102 102),Z1999,Z1999⟩,⟨(R u62 Z2751 62),(R Z6484 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z504,Z4343,Z7534,Z504⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨Z2220,(R Z6002 u68 68),Z2220,Z2220⟩,⟨(R u60 Z3055 60),(R Z6626 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z618,(R (R Z4741 u8 8) u100 100),(R Z7747 u64 64),Z618⟩,⟨(R u93 Z1492 93),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R Z6843 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7196 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z986,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z986,Z986⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5558 u63 63) u102 102) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z6374,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,Z4130,(R (R Z7438 u16 16) u80 80),Z332⟩,⟨Z1200,(R Z5081 u20 20),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2872 120),Z6528,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z531,(R (R Z4419 u63 63) u127 127),Z7630,Z531⟩,⟨Z1407,Z5240,Z1407,Z1407⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6670 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4768 u8 8) u20 20),Z7780,(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3546,(R Z6861 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3821,(R (R Z7300 u16 16) u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R Z4940 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5608 u100 100) u102 102),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6410,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R (R Z7458 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2165,Z2165⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,(R (R Z4551 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),Z555⟩,⟨(R u60 Z1432 60),(R (R Z5277 u102 102) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),Z6082,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R Z6770 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4790 u8 8) u20 20) u102 102),Z7821,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2446,Z6272,Z2446,Z2446⟩,⟨Z3618,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7078 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4818 u8 8) u103 103),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,(R (R Z3986 u8 8) u20 20),(R Z7397 u64 64),Z267⟩,⟨Z1139,Z5007,Z1139,Z1139⟩,⟨Z1945,(R (R Z5664 u100 100) u103 103),Z1945,Z1945⟩,⟨(R u120 Z2667 120),(R Z6456 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z489,Z4316,(R (R Z7481 u16 16) u80 80),Z489⟩,⟨Z1354,Z5173,Z1354,Z1354⟩,⟨Z2197,(R Z5976 u68 68),Z2197,Z2197⟩,⟨(R u60 Z3008 60),(R Z6600 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z585,(R (R Z4689 u63 63) u127 127),(R Z7732 u64 64),Z585⟩,⟨(R u29 Z1473 29),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6146,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3439,(R (R Z6825 u68 68) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z7161,(R u1 Z43 1)⟩,⟨Z968,(R (R Z4849 u8 8) u100 100),Z968,Z968⟩,⟨Z1737,(R (R Z5531 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,(R Z4058 u20 20),(R (R (R Z7425 u16 16) u80 80) u88 88),Z300⟩,⟨Z1165,Z5060,Z1165,Z1165⟩,⟨Z2032,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2032,Z2032⟩,⟨(R u120 Z2773 120),Z6496,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z508,(R (R Z4367 u63 63) u127 127),(R Z7570 u88 88),Z508⟩,⟨Z1385,Z5215,Z1385,Z1385⟩,⟨Z2225,(R Z6010 u68 68),Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z6638,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z7753 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5357 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6182,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (R Z6847 u64 64) u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1024,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1024,Z1024⟩,⟨Z1820,Z5566,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,(R Z4151 u100 100),(R (R Z7444 u16 16) u80 80),Z347⟩,⟨(R (R Z1225 u8 8) u56 56),Z5089,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2133,(R (R Z5755 u100 100) u102 102),Z2133,Z2133⟩,⟨(R u120 Z2880 120),Z6536,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z539,Z4442,(R Z7643 u88 88),Z539⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨Z2246,Z6050,Z2246,Z2246⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6690,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z724,(R Z4772 u8 8),(R Z7790 u64 64),Z724⟩,⟨(R u93 Z1528 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6238,Z2382,Z2382⟩,⟨Z3564,(R Z6866 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3854,(R (R Z7305 u16 16) u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1088 93),(R Z4958 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,(R Z5618 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6418,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4223 u103 103),(R (R Z7462 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1310,(R (R Z5137 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2174,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2174,Z2174⟩,⟨Z2946,(R Z6568 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z559,(R (R (R Z4586 u63 63) u100 100) u127 127),Z7688,Z559⟩,⟨Z1444,(R Z5285 u103 103),Z1444,Z1444⟩,⟨Z2269,Z6094,Z2269,Z2269⟩,⟨Z3353,(R (R (R Z6782 u16 16) u68 68) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),(R Z7832 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5445 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6290 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3633,(R (R Z6944 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7106 u64 64),(R u65 Z28 65)⟩,⟨Z931,(R Z4826 u8 8),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5498 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,(R Z3998 u8 8),(R (R Z7408 u16 16) u80 80),Z275⟩,⟨(R Z1144 u88 88),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R Z5681 u103 103),Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z6464 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z4328,(R (R (R Z7485 u16 16) u64 64) u80 80),Z496⟩,⟨Z1358,(R (R Z5186 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2204,(R Z5986 u68 68),Z2204,Z2204⟩,⟨Z3045,Z6608,Z3045,Z3045⟩⟩,⟨⟨Z601,(R Z4733 u8 8),Z7739,Z601⟩,⟨(R u93 Z1484 93),(R Z5334 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z6831 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R Z7172 u64 64),(R u65 Z67 65)⟩,⟨Z972,(R (R (R Z4858 u8 8) u63 63) u127 127),Z972,Z972⟩,⟨(R Z1762 u100 100),Z5537,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2525 49),(R Z6354 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z320,Z4073,(R (R (R Z7430 u16 16) u80 80) u88 88),Z320⟩,⟨Z1186,(R Z5065 u103 103),Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5720 u102 102),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2810 u56 56),Z6504,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z512,(R Z4385 u102 102),(R Z7596 u64 64),Z512⟩,⟨Z1391,Z5222,Z1391,Z1391⟩,⟨Z2233,(R Z6018 u68 68),Z2233,Z2233⟩,⟨(R u60 Z3072 60),Z6654,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4754 u8 8),(R Z7762 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6196,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3506,(R Z6853 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7275,(R u1 Z104 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4907,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1824,(R (R Z5580 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4163,(R (R Z7448 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),Z5095,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R Z5769 u100 100),Z2150,Z2150⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6544,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z544,(R Z4476 u100 100),(R Z7652 u88 88),Z544⟩,⟨Z1416,Z5261,Z1416,Z1416⟩,⟨(R u60 Z2250 60),Z6066,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩,⟨⟨(R Z748 u16 16),(R Z4777 u8 8),(R Z7796 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5421 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),(R Z6248 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3575,(R Z6872 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,Z7351,(R u1 Z207 1)⟩,⟨Z1099,Z4972,Z1099,Z1099⟩,⟨(R u45 Z1885 45),(R Z5627 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,(R (R Z4250 u63 63) u127 127),(R (R Z7466 u16 16) u80 80),Z459⟩,⟨Z1323,Z5142,Z1323,Z1323⟩,⟨Z2178,(R (R Z5856 u63 63) u127 127),Z2178,Z2178⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6576,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z563,(R Z4594 u102 102),(R Z7696 u64 64),Z563⟩,⟨Z1451,Z5292,Z1451,Z1451⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3363,(R (R (R Z6786 u16 16) u68 68) u80 80),Z3363,Z3363⟩⟩,⟨⟨Z883,(R Z4802 u8 8),(R Z7842 u64 64),Z883⟩,⟨(R Z1628 u64 64),Z5449,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2467,(R (R Z6300 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3642,Z6952,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3671,Z7004,(R u1 Z9 1)⟩,⟨(R Z907 u20 20),(R Z4808 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨Z2482,(R (R Z6308 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z232 65),Z3876,Z7362,(R u65 Z232 65)⟩,⟨Z1114,(R (R Z4990 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1930,(R (R Z5642 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,(R Z4265 u20 20),(R (R Z7471 u16 16) u80 80),Z472⟩,⟨Z1336,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1336,Z1336⟩,⟨Z2184,(R Z5960 u68 68),Z2184,Z2184⟩,⟨(R (R Z2993 u124 124) u126 126),Z6586,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z569,(R (R (R Z4618 u63 63) u102 102) u127 127),(R Z7704 u64 64),Z569⟩,⟨(R Z1462 u124 124),(R Z5313 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6124 u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3385,(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7122,(R u1 Z36 1)⟩,⟨Z953,(R (R (R Z4837 u8 8) u63 63) u127 127),Z953,Z953⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,(R Z4023 u8 8),(R (R Z7416 u16 16) u80 80),Z287⟩,⟨Z1149,Z5036,Z1149,Z1149⟩,⟨Z1995,Z5693,Z1995,Z1995⟩,⟨Z2734,(R Z6478 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z501,(R Z4338 u103 103),(R Z7500 u64 64),Z501⟩,⟨Z1368,(R Z5201 u20 20),Z1368,Z1368⟩,⟨Z2217,(R Z5996 u68 68),Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),Z6620,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4738 u8 8),Z7744,(R Z615 u68 68)⟩,⟨(R u93 Z1489 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6166 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z6840 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3758,(R (R Z7193 u16 16) u80 80),(R Z87 u68 68)⟩,⟨Z983,(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),Z983,Z983⟩,⟨Z1811,(R Z5546 u100 100),Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6364,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,(R (R Z4119 u63 63) u127 127),(R (R Z7435 u16 16) u80 80),Z328⟩,⟨(R Z1197 u88 88),(R Z5076 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z5732,Z2107,Z2107⟩,⟨(R u120 Z2868 120),Z6520,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z525,Z4402,(R Z7617 u64 64),Z525⟩,⟨Z1401,(R Z5237 u100 100),Z1401,Z1401⟩,⟨Z2239,(R (R Z6028 u64 64) u68 68),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6664,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,(R (R Z4760 u8 8) u103 103),(R Z7775 u64 64),Z696⟩,⟨(R u29 Z1505 29),(R (R Z5385 u20 20) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6210,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3533,(R Z6858 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4931,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5601,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z6402 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4198,(R (R Z7454 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),(R Z5107 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z2159,Z2159⟩,⟨(R u49 Z2901 49),Z6554,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z550,(R Z4521 u103 103),(R Z7668 u88 88),Z550⟩,⟨Z1425,(R (R Z5269 u100 100) u103 103),Z1425,Z1425⟩,⟨Z2255,Z6076,Z2255,Z2255⟩,⟨Z3331,(R (R (R Z6749 u16 16) u68 68) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4786 u8 8) u20 20),Z7806,(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5434 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6262,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3614,(R (R Z6882 u64 64) u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R (R Z7053 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z922,(R Z4815 u8 8),Z922,Z922⟩,⟨(R Z1655 u80 80),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z6314 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z255,Z3881,(R Z7387 u64 64),Z255⟩,⟨Z1127,(R (R Z5001 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1937,(R Z5655 u103 103),Z1937,Z1937⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨Z483,Z4313,(R (R Z7477 u16 16) u80 80),Z483⟩,⟨Z1348,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1348,Z1348⟩,⟨Z2188,(R (R (R Z5970 u16 16) u68 68) u80 80),Z2188,Z2188⟩,⟨(R (R Z2998 u124 124) u126 126),Z6594,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z579,Z4655,(R Z7726 u64 64),Z579⟩,⟨(R u29 Z1468 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),Z6138,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3422,(R (R Z6820 u68 68) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,Z7152,(R u1 Z40 1)⟩,⟨(R Z960 u20 20),(R Z4842 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z297 u102 102)⟩,⟨Z1155,(R (R Z5046 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2001,(R (R Z5709 u100 100) u103 103),Z2001,Z2001⟩,⟨(R u62 Z2754 62),(R Z6486 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z505,Z4351,(R Z7538 u64 64),Z505⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨Z2222,(R Z6004 u68 68),Z2222,Z2222⟩,⟨(R u60 Z3056 60),Z6630,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4743 u8 8) u103 103),Z7748,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5352 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,(R Z6844 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7197 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z988,(R Z4884 u8 8),Z988,Z988⟩,⟨(R Z1815 u100 100),(R Z5560 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),Z6376,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,Z4134,(R (R Z7441 u16 16) u80 80),Z334⟩,⟨Z1203,(R Z5083 u20 20),Z1203,Z1203⟩,⟨(R u109 Z2121 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2874 120),(R Z6530 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z535,(R (R Z4420 u63 63) u127 127),(R Z7631 u64 64),Z535⟩,⟨Z1408,Z5242,Z1408,Z1408⟩,⟨Z2243,(R (R Z6042 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6674,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4769 u8 8),(R Z7781 u64 64),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5398 u20 20),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2359 109),Z6228,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3547,(R (R Z6862 u64 64) u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3823,(R (R Z7301 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),(R Z4941 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R Z5610 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z429,(R Z4215 u100 100),(R (R Z7459 u16 16) u80 80),Z429⟩,⟨(R u93 Z1299 93),(R Z5130 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2166,Z2166⟩,⟨(R u113 Z2934 113),Z6562,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,(R (R Z4553 u100 100) u102 102),(R Z7678 u88 88),Z556⟩,⟨Z1440,(R Z5278 u102 102),Z1440,Z1440⟩,⟨Z2260,Z6084,Z2260,Z2260⟩,⟨Z3339,(R Z6771 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4791 u8 8) u20 20) u103 103),(R Z7822 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2456 u64 64),Z6278,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3619,(R (R Z6936 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7080 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z927,(R Z4819 u8 8),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z3990 u8 8),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z268 u8 8)⟩,⟨Z1140,(R (R Z5011 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1946,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1946,Z1946⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6458 u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z491,Z4318,(R (R (R Z7482 u16 16) u64 64) u80 80),Z491⟩,⟨Z1355,(R (R Z5177 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2198,(R Z5980 u68 68),Z2198,Z2198⟩,⟨(R u60 Z3009 60),Z6602,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4690 u63 63) u127 127),Z7734,(R Z588 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5328 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6148,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3451,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R Z7162 u64 64),(R u1 Z44 1)⟩,⟨Z969,(R (R Z4851 u8 8) u103 103),Z969,Z969⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5532 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2522,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z316,Z4062,(R (R (R Z7426 u16 16) u80 80) u88 88),Z316⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨Z2035,(R (R Z5717 u102 102) u103 103),Z2035,Z2035⟩,⟨(R (R Z2785 u102 102) u126 126),Z6498,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z509,Z4377,(R Z7571 u88 88),Z509⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2229,(R Z6012 u68 68),Z2229,Z2229⟩,⟨(R u60 Z3066 60),Z6640,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4751 u8 8),Z7754,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5358 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6190,Z2329,Z2329⟩,⟨Z3500,(R Z6848 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z1030,Z4904,Z1030,Z1030⟩,⟨Z1821,(R (R Z5571 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6384,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4155 u102 102),(R (R Z7445 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5091,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2136,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z2136,Z2136⟩,⟨(R u120 Z2883 120),Z6538,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z541,Z4451,(R Z7644 u88 88),Z541⟩,⟨Z1412,(R (R Z5257 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2247,(R Z6054 u88 88),Z2247,Z2247⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩,⟨⟨(R Z745 u16 16),(R Z4773 u8 8),(R Z7793 u64 64),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6240,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3566,(R Z6867 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3860,(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1091,(R (R Z4965 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1837,(R Z5620 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4226,(R (R Z7463 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1315,(R Z5139 u102 102),Z1315,Z1315⟩,⟨Z2175,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2175,Z2175⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6570,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z560,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7689,Z560⟩,⟨Z1445,(R Z5286 u103 103),Z1445,Z1445⟩,⟨Z2272,(R Z6098 u64 64),Z2272,Z2272⟩,⟨Z3355,(R (R (R Z6783 u16 16) u68 68) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4799 u8 8),(R Z7836 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5446 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3635,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7110 u88 88),(R u65 Z29 65)⟩,⟨Z932,(R Z4827 u8 8),Z932,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5502 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,(R (R Z4013 u8 8) u102 102),(R (R Z7409 u16 16) u80 80),Z276⟩,⟨(R Z1145 u88 88),(R Z5023 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R Z5682 u103 103),Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z6468 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z497,(R Z4330 u100 100),(R (R Z7486 u16 16) u80 80),Z497⟩,⟨Z1359,(R Z5193 u20 20),Z1359,Z1359⟩,⟨Z2209,(R Z5988 u68 68),Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z6612,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4734 u8 8),(R Z7740 u64 64),Z607⟩,⟨(R u93 Z1485 93),(R Z5335 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R Z6832 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R (R Z7173 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z979,(R (R (R Z4860 u8 8) u100 100) u103 103),Z979,Z979⟩,⟨Z1765,(R (R Z5541 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6356 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4074,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z321 u8 8)⟩,⟨Z1190,Z5066,Z1190,Z1190⟩,⟨(R u120 Z2076 120),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2817 120),Z6508,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z518,(R Z4386 u102 102),Z7597,Z518⟩,⟨Z1393,Z5224,Z1393,Z1393⟩,⟨Z2235,(R Z6020 u68 68),Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),Z6656,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z671,(R Z4755 u8 8),(R Z7767 u64 64),Z671⟩,⟨(R u29 Z1501 29),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6198,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3524,(R Z6854 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R Z7277 u64 64),(R u65 Z125 65)⟩,⟨(R Z1039 u68 68),Z4909,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4186 u63 63) u127 127),(R (R Z7450 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z5101 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2151,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2151,Z2151⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6546,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z545,Z4487,(R Z7655 u88 88),Z545⟩,⟨(R u60 Z1417 60),Z5262,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2251,Z6068,Z2251,Z2251⟩,⟨Z3321,(R Z6706 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z750,(R Z4779 u8 8),Z7797,Z750⟩,⟨Z1553,(R Z5422 u102 102),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6252,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3579,(R (R Z6873 u64 64) u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z218,Z3868,(R Z7352 u64 64),Z218⟩,⟨Z1105,(R (R Z4978 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u45 Z1886 45),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z460,(R (R Z4251 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),Z460⟩,⟨Z1327,Z5143,Z1327,Z1327⟩,⟨Z2179,Z5910,Z2179,Z2179⟩,⟨(R u60 Z2962 60),Z6578,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z564,(R Z4595 u102 102),Z7697,Z564⟩,⟨Z1453,(R (R Z5297 u63 63) u127 127),Z1453,Z1453⟩,⟨(R Z2290 u100 100),Z6114,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3372,(R (R (R Z6787 u16 16) u68 68) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z900,(R (R Z4803 u8 8) u100 100),(R Z7852 u64 64),Z900⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5453 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2472,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2472,Z2472⟩,⟨Z3644,(R Z6973 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7011,(R u1 Z18 1)⟩,⟨Z908,(R (R (R Z4812 u8 8) u63 63) u127 127),Z908,Z908⟩,⟨Z1645,(R (R Z5463 u63 63) u127 127),Z1645,Z1645⟩,⟨(R Z2483 u80 80),(R (R Z6309 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,Z7364,(R u65 Z233 65)⟩,⟨Z1116,Z4991,Z1116,Z1116⟩,⟨Z1931,(R (R Z5646 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,(R (R Z4274 u20 20) u100 100),(R (R Z7472 u16 16) u80 80),Z475⟩,⟨Z1344,(R (R Z5157 u102 102) u103 103),Z1344,Z1344⟩,⟨Z2185,(R Z5962 u68 68),Z2185,Z2185⟩,⟨(R (R Z2994 u124 124) u126 126),Z6588,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z573,(R (R (R Z4619 u63 63) u102 102) u127 127),Z7709,Z573⟩,⟨(R Z1463 u124 124),(R Z5314 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2297 45),Z6126,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3410,(R (R Z6806 u68 68) u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7125,(R u1 Z37 1)⟩,⟨Z954,(R Z4838 u8 8),Z954,Z954⟩,⟨Z1723,(R (R Z5520 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,(R Z4029 u8 8),(R (R Z7419 u16 16) u80 80),Z290⟩,⟨Z1151,Z5037,Z1151,Z1151⟩,⟨Z1996,(R (R Z5697 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u62 Z2742 62),(R Z6480 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z502,(R Z4340 u103 103),(R Z7503 u88 88),Z502⟩,⟨Z1369,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1369,Z1369⟩,⟨Z2218,(R Z5998 u68 68),Z2218,Z2218⟩,⟨(R Z3051 u127 127),Z6622,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4739 u8 8),Z7745,(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1490 93),(R Z5345 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6170,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R Z6841 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7194 u16 16) u80 80),Z88⟩,⟨Z984,(R (R Z4876 u8 8) u103 103),Z984,Z984⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5550 u63 63) u100 100) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,(R (R Z4120 u63 63) u127 127),(R (R Z7436 u16 16) u80 80),Z329⟩,⟨(R Z1198 u88 88),(R Z5077 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z5733,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2869 120),Z6522,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z528,Z4403,(R Z7622 u64 64),Z528⟩,⟨Z1402,(R Z5238 u102 102),Z1402,Z1402⟩,⟨Z2240,Z6030,Z2240,Z2240⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6666,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z714,(R Z4761 u8 8),Z7776,Z714⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6212,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3536,(R Z6859 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R (R Z7296 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z4936 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1830,Z5603,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6404 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4202,(R (R Z7455 u16 16) u80 80),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R Z5796 u102 102),Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4535,(R Z7669 u88 88),Z551⟩,⟨(R u60 Z1426 60),(R Z5270 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6078,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R (R (R Z6764 u16 16) u68 68) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4788 u8 8) u20 20),(R Z7816 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6268,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3615,(R (R Z6883 u64 64) u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R (R Z7069 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z923,(R (R Z4816 u8 8) u100 100),Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5473 u102 102) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),(R (R Z6316 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z256,(R Z3974 u8 8),Z7395,Z256⟩,⟨Z1128,(R Z5004 u103 103),Z1128,Z1128⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6452 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z486,Z4314,(R (R (R Z7478 u16 16) u64 64) u80 80),Z486⟩,⟨Z1349,(R Z5166 u103 103),Z1349,Z1349⟩,⟨Z2189,(R (R (R Z5972 u16 16) u68 68) u80 80),Z2189,Z2189⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩,⟨⟨Z580,(R (R Z4670 u63 63) u127 127),Z7730,Z580⟩,⟨(R u29 Z1469 29),(R Z5321 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6140,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,(R (R Z6821 u68 68) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z7154,(R u1 Z41 1)⟩,⟨Z962,(R Z4844 u8 8),Z962,Z962⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4050,(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z298 u102 102)⟩,⟨Z1158,(R (R Z5050 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2030,(R Z5710 u100 100),Z2030,Z2030⟩,⟨(R Z2757 u56 56),(R Z6488 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z506,(R (R Z4365 u63 63) u127 127),Z7547,Z506⟩,⟨Z1383,(R Z5213 u102 102),Z1383,Z1383⟩,⟨Z2223,(R Z6006 u68 68),Z2223,Z2223⟩,⟨(R u60 Z3060 60),Z6632,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4744 u8 8),Z7749,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R Z6845 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7198 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1017,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1017,Z1017⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z4136,(R (R Z7442 u16 16) u80 80),Z340⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z5087 u20 20) u63 63) u127 127),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2877 120),(R Z6532 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z536,Z4422,(R Z7632 u64 64),Z536⟩,⟨Z1409,(R (R Z5246 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6676,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4770 u8 8),Z7785,(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3550,(R Z6863 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3825,(R (R Z7302 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6414,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4218 u102 102),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨Z1304,Z5131,Z1304,Z1304⟩,⟨Z2170,(R Z5817 u103 103),Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,(R (R Z4554 u100 100) u102 102),(R (R Z7684 u64 64) u88 88),Z557⟩,⟨Z1441,(R Z5279 u102 102),Z1441,Z1441⟩,⟨(R u60 Z2261 60),Z6086,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R Z6772 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4792 u8 8) u20 20),Z7830,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2457 u16 16),Z6282,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3620,(R (R Z6938 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z929,(R Z4821 u8 8),Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3991 u8 8),(R (R Z7403 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R Z1142 u88 88),(R Z5015 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z5674 u102 102),Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z6460 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4319,(R (R Z7483 u16 16) u80 80),Z492⟩,⟨Z1356,Z5178,Z1356,Z1356⟩,⟨Z2199,(R (R Z5982 u68 68) u88 88),Z2199,Z2199⟩,⟨Z3019,Z6604,Z3019,Z3019⟩⟩,⟨⟨Z594,(R (R Z4691 u63 63) u127 127),Z7735,Z594⟩,⟨(R u29 Z1477 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6149,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R Z6829 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7169 u64 64),(R u1 Z45 1)⟩,⟨Z970,(R Z4852 u8 8),Z970,Z970⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5533 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,Z4066,(R (R (R Z7427 u16 16) u80 80) u88 88),Z317⟩,⟨Z1169,(R Z5063 u100 100),Z1169,Z1169⟩,⟨Z2041,(R Z5718 u102 102),Z2041,Z2041⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨Z510,(R Z4382 u100 100),(R (R Z7577 u64 64) u88 88),Z510⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨Z2231,(R Z6014 u68 68),Z2231,Z2231⟩,⟨(R u60 Z3067 60),Z6644,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4752 u8 8) u20 20),Z7757,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z6849 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z7259,(R u1 Z102 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4905 u20 20),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1822,Z5572,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4159 u103 103),(R (R Z7446 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5093 u102 102),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2144,(R (R Z5762 u100 100) u103 103),Z2144,Z2144⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6540,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z542,(R (R Z4466 u63 63) u127 127),(R Z7645 u88 88),Z542⟩,⟨Z1413,(R Z5258 u100 100),Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6058,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,Z6694,Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4774 u8 8) u100 100),Z7794,(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5418,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z6242,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3570,(R (R Z6868 u64 64) u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z7344,Z194⟩,⟨Z1095,Z4966,Z1095,Z1095⟩,⟨Z1838,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6422,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4227,(R (R Z7464 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1321,(R Z5140 u103 103),Z1321,Z1321⟩,⟨Z2176,(R (R Z5842 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6572,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z561,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7691,Z561⟩,⟨Z1447,(R Z5287 u103 103),Z1447,Z1447⟩,⟨Z2275,Z6102,Z2275,Z2275⟩,⟨Z3357,(R (R (R Z6784 u16 16) u68 68) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4800 u8 8),(R Z7839 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),Z5447,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3639,Z6950,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3699,(R Z7111 u88 88),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4828 u8 8) u100 100),Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,(R (R Z4014 u8 8) u102 102),(R (R (R Z7410 u16 16) u64 64) u80 80),Z281⟩,⟨Z1146,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1146,Z1146⟩,⟨Z1987,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6470 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z498,(R Z4332 u100 100),(R (R (R Z7487 u16 16) u64 64) u80 80),Z498⟩,⟨Z1360,(R Z5196 u20 20),Z1360,Z1360⟩,⟨Z2210,(R Z5990 u68 68),Z2210,Z2210⟩,⟨(R (R Z3047 u124 124) u127 127),Z6614,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4735 u8 8) u20 20),Z7741,(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6158,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R Z6833 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R (R Z7189 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z980,(R (R Z4861 u8 8) u100 100),Z980,Z980⟩,⟨Z1770,(R (R Z5542 u100 100) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6358,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4083 u100 100),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z323 u8 8)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5726 u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u120 Z2820 120),Z6512,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z519,(R Z4387 u102 102),(R Z7604 u64 64),Z519⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨Z2236,(R Z6022 u68 68),Z2236,Z2236⟩,⟨(R (R u60 Z3077 60) u64 64),Z6658,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4756 u8 8),Z7772,(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6202,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,(R (R Z6855 u64 64) u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7291 u64 64),(R u65 Z126 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4911 u100 100),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1826,Z5593,Z1826,Z1826⟩,⟨Z2574,Z6394,Z2574,Z2574⟩⟩,⟨⟨Z383,(R (R Z4187 u63 63) u127 127),(R (R Z7451 u16 16) u80 80),Z383⟩,⟨(R u29 Z1261 29),Z5102,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2156,Z2156⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6548,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z546,(R (R Z4510 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),Z546⟩,⟨Z1419,Z5263,Z1419,Z1419⟩,⟨(R u60 Z2252 60),Z6070,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3323,(R Z6710 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z767,(R (R (R Z4783 u8 8) u63 63) u127 127),Z7801,Z767⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6254,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3589,(R Z6875 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,Z7353,(R u65 Z221 65)⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,(R Z4254 u20 20),(R (R Z7468 u16 16) u80 80),Z465⟩,⟨Z1329,(R (R Z5147 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2180,(R Z5954 u68 68),Z2180,Z2180⟩,⟨(R u62 Z2965 62),Z6580,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,(R Z4602 u102 102),Z7698,Z565⟩,⟨Z1456,Z5298,Z1456,Z1456⟩,⟨(R Z2291 u124 124),Z6116,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3373,(R (R (R Z6788 u16 16) u68 68) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z901,(R (R Z4804 u8 8) u102 102),Z901,Z901⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5454 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2473,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2473,Z2473⟩,⟨Z3645,(R Z6974 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36201 ok36201)
