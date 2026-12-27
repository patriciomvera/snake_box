import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s22514 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008913530995081268) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 810742498443296812) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 7305586267904576503816) (lf 121509793800333) (lf 121509793800333)) (lf 134706483601589)) (node (node (lf 11476770955) (lf 6420169582758764707864) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 900818889037381684) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164759) (lf 8560181039900245147660) (lf 135804116164759) (lf 135804116164759)) (lf 3416479)) (node (node (lf 117110136316053) (lf 9298167903037351002136) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 1008923971792142422) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 1153029266813255702) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 121506572181645) (lf 1135001672419213342) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 140754334040102) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161893) (lf 8707800059272789360708) (lf 7584161893) (lf 7584161893)) (lf 85766403506204))) (node (node (node (lf 1089541) (lf 963875879145463872) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 8265060173910305767468) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 9076626821371245559816) (lf 7583965261) (lf 7583965261)) (lf 135805189939383)) (node (node (lf 774704907278172292) (lf 963853888912605208) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772813337) (lf 7896107283534492270646) (lf 31339772813337) (lf 31339772813337)) (node (lf 794709) (lf 8781388847497343172622) (lf 794709) (lf 794709)) (lf 3408159)) (node (node (lf 47832447049751) (lf 6715389547731715719196) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1062934733338279944) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1153030367264423972) (lf 1892547) (lf 1892547)) (lf 3342697)) (node (node (lf 794653) (lf 1008905279020367902) (lf 794653) (lf 794653)) (node (lf 57729796874309) (lf 1130533261996294212) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 1153049061244076102) (lf 62129722466349) (lf 62129722466349)) (lf 107212853608476))) (node (node (node (lf 13221666949) (lf 109964249923656) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 8707800026287440527368) (lf 15034097864) (lf 15034097864)) (lf 860217)) (node (node (lf 95667109314694) (lf 8264925054926368129048) (lf 95667109314694) (lf 95667109314694)) (node (lf 864792845495992472) (lf 900825486107148352) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 8560226076996030562318) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 1677910037) (lf 7379517370382741323804) (lf 1677910037) (lf 1677910037)) (node (lf 17248559293) (lf 1130538755796418572) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1153049059096592422) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 12148121765) (lf 105560632983582) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035209) (lf 1130534363923857512) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584210991) (lf 9076897090125446414440) (lf 7584210991) (lf 7584210991)) (lf 116559171977246))) (node (node (node (lf 13355835527) (lf 1135023665269669972) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 1008901981559586862) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 6789041407241773760524) (lf 121510330671253) (lf 121510330671253)) (lf 9335178535360133824700)) (node (node (lf 12013723795) (lf 864774698855563288) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 918844282663174216) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1153052356020912142) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 84122774184073) (lf 9298077833243826683932) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 1130504671606538262) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 9076843020541638803512) (lf 7449927719) (lf 7449927719)) (lf 107212584501272)) (node (node (lf 1351817) (lf 1008923970718318622) (lf 1351817) (lf 1351817)) (node (lf 59928820162573) (lf 140754334695542) (lf 59928820162573) (lf 59928820162573)) (lf 13651122103080490516530) (lf 954857684640227372)))) (node (node (node (node (lf 1204357) (lf 1008906378532118582) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 819749697698054188) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 7305649318299359805448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134705544077493)) (node (node (lf 13624500363) (lf 7895909108658213191704) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 8265096207105371308084) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 8560226075896518934540) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 117110136283269) (lf 810733698323562524) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559197) (lf 698136016694919176) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 8781587010278994346006) (lf 140752589668572) (lf 140752589668572)) (lf 3539279)) (node (node (lf 990895282651873420) (lf 900815587817930782) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 1130531062167699512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1153035866970128452) (lf 15638241481) (lf 15638241481)) (lf 819740898585133084))) (node (node (node (lf 4630585349) (lf 105564055928896) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 9298122878036193493036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794705) (lf 8707745983091911983112) (lf 794705) (lf 794705)) (lf 1112522164304265398)) (node (node (lf 7527046286980775231620) (lf 6715389545532692463640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362543157) (lf 918834387058524214) (lf 4362543157) (lf 4362543157)) (node (lf 696345) (lf 8560117990604973473806) (lf 696345) (lf 696345)) (lf 3178789)) (node (node (lf 100615582834823) (lf 7822194192156302082076) (lf 100615582834823) (lf 100615582834823)) (node (lf 516143) (lf 1098963530357309448) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9002947946860493013028) (lf 1925283) (lf 1925283)) (lf 3375473)) (node (node (lf 794689) (lf 900819985864507422) (lf 794689) (lf 794689)) (node (lf 7047094345) (lf 1130517868967493702) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 8707908152260916215888) (lf 139104127639757) (lf 139104127639757)) (lf 95668450738206))) (node (node (node (lf 1543577607) (lf 1008918477656555596) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 8265042160611307880494) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1153035862943596552) (lf 14295916691) (lf 14295916691)) (lf 2056427)) (node (node (lf 122889) (lf 7379508360984463310872) (lf 122889) (lf 122889)) (node (lf 516147) (lf 8265060184905422045248) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 9076734911060837531662) (lf 1728715) (lf 1728715)) (lf 3375413)) (node (node (lf 3825410071) (lf 7379562406379015110684) (lf 3825410071) (lf 3825410071)) (node (lf 581699) (lf 1130531059349127182) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 7674728341350577111096) (lf 15638241445) (lf 15638241445)) (lf 3506557)) (node (node (lf 10847144907794593103878) (lf 1008916274136809502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 140754334580840) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 1153052362329145452) (lf 131407344877742) (lf 131407344877742)) (lf 123156241842206))) (node (node (node (lf 1122313) (lf 1135024762163740739) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 7896026217641687826484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 8707529812508821061644) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 25636487230)) (node (node (lf 83418980840614172431630340) (lf 900803495874592792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056371) (lf 1135017065582559304) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 7674584206371291693076) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 84122707067016) (lf 1008892085954936860) (lf 84122707067016) (lf 84122707067016)) (node (lf 125908377247941) (lf 140754333909014) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 9003083065844430651448) (lf 16040927463) (lf 16040927463)) (lf 864774695835664408)) (node (node (lf 1908921) (lf 1135030259721961502) (lf 1908921) (lf 1908921)) (node (lf 100344827885064449117683724) (lf 9002641686692668473352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577880275) (lf 107213927350316)))) (node (node (node (node (lf 1204359) (lf 900825483422752832) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 8265006130714777223212) (lf 15906218155) (lf 15906218155)) (node (lf 7449747471) (lf 7674593206973476683784) (lf 7449747471) (lf 7449747471)) (lf 1103514964915290292)) (node (node (lf 5167620109) (lf 774702701744472088) (lf 5167620109) (lf 5167620109)) (node (lf 7010591510958326464662) (lf 963869283820683316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 9003074034455920082956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 918820090991067164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091061) (lf 882790748243132424) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1153049058022850582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 253981) (lf 95665028186142) (lf 253981) (lf 253981)) (node (lf 57729259987013) (lf 1130537659237564472) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8560226107782356140102) (lf 15906726091) (lf 15906726091)) (lf 900805692213452828))) (node (node (node (lf 9463472261) (lf 1135012667535679552) (lf 9463472261) (lf 9463472261)) (node (lf 16040452239) (lf 7084360467899201519662) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 1153029265873731592) (lf 62128917192781) (lf 62128917192781)) (lf 974965)) (node (node (lf 253967) (lf 7895981166252251250712) (lf 253967) (lf 253967)) (node (lf 101717107974297) (lf 963870383332311094) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 9076626824669780443150) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 118209782145159) (lf 9297933718055750565916) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 140754333794312) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9076861023945032040484) (lf 1876069) (lf 1876069)) (lf 3506545)) (node (node (lf 1351843) (lf 1008906378532012062) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1130534361642156102) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 1153049061915164752) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 105557613084702))) (node (node (node (lf 2617434119) (lf 112163273179212) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 918829989012013102) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8781713103371979554824) (lf 1744981) (lf 1744981)) (lf 1711436585126035516)) (node (node (lf 5435924489) (lf 7084369463003828371480) (lf 5435924489) (lf 5435924489)) (node (lf 417819) (lf 954868681635692608) (lf 417819) (lf 417819)) (node (lf 1663131) (lf 9003056021156922195982) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 1677893641) (lf 8265006121918684200988) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 1130537656418992142) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8560181064089500958776) (lf 16443547845) (lf 16443547845)) (lf 3408255)) (node (node (lf 12282290311) (lf 963882476215304222) (lf 12282290311) (lf 12282290311)) (node (lf 876619) (lf 1108015258624950299) (lf 876619) (lf 876619)) (node (lf 62129856946281) (lf 1153056760509939822) (lf 62129856946281) (lf 62129856946281)) (lf 7516741662))) (node (node (node (lf 110511187370119) (lf 1135030262339436640) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 7231952416195958210572) (lf 5839151175) (lf 5839151175)) (lf 17249042624)) (node (node (lf 99516339626131) (lf 8265060162915189489688) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 9298113888429124780108) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 7674584207470803320854) (lf 16980353237) (lf 16980353237)) (lf 3211591)) (node (node (lf 1269787) (lf 810742494416699422) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 140754334023716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 7674737355146901635140) (lf 16577847527) (lf 16577847527)) (lf 1008889885857701912)) (node (node (lf 3154485291) (lf 7822203208151649861676) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 8781289765007005958152) (lf 130306155323595) (lf 130306155323595)) (lf 8389566579) (lf 1008913530592428078)))) (node (node (node (node (lf 1335435) (lf 918841539252813888) (lf 1335435) (lf 1335435)) (node (lf 15906218125) (lf 8265042159511796252716) (lf 15906218125) (lf 15906218125)) (node (lf 1504262754050588686) (lf 7305739390291907379208) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 974903)) (node (node (lf 112710479093899) (lf 864774695634059288) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 1153052355886694412) (lf 794711) (lf 794711)) (lf 3457297)) (node (node (lf 30238650343447) (lf 85769423405084) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 936833943771676680) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 794655) (lf 900818886352863262) (lf 794655) (lf 794655)) (node (lf 7047028807) (lf 1130512371275055172) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 9076734941847163109446) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1008892084880957468))) (node (node (node (lf 10000375941) (lf 1008916274136809539) (lf 10000375941) (lf 10000375941)) (node (lf 12953444525) (lf 8264961095818015064110) (lf 12953444525) (lf 12953444525)) (node (lf 7584096337) (lf 9002902895471056437256) (lf 7584096337) (lf 7584096337)) (lf 974905)) (node (node (lf 9597698182) (lf 7084333434206809341976) (lf 9597698182) (lf 9597698182)) (node (lf 12953526453) (lf 7527172407557188288576) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 8560172033800502018062) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 7896026202252887867526) (lf 9297942725255005323292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575609) (lf 1130512367516958732) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 8560181054193896308774) (lf 7315693637) (lf 7315693637)) (lf 3449251)) (node (node (lf 1351717) (lf 918839882200645662) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 1130531063778312272) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 1153055658985029712) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 109964249595934))) (node (node (node (lf 10134560903) (lf 1008922871206674499) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 9298113871936450363438) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 9076870015751124008968) (lf 134704470319301) (lf 134704470319301)) (lf 139104664527037)) (node (node (lf 1543675923) (lf 7379562404179991855128) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9298122889031309770816) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 9076861011850404134926) (lf 6510321741) (lf 6510321741)) (lf 3473723)) (node (node (lf 3825410057) (lf 900805694897848348) (lf 3825410057) (lf 3825410057)) (node (lf 97926681079912863791333380) (lf 1062934734143586324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9002947957855609290808) (lf 1892455) (lf 1892455)) (lf 3539327)) (node (node (lf 1515687) (lf 963886874261880862) (lf 1515687) (lf 1515687)) (node (lf 1053954476615417994) (lf 140754334629998) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13577312605488510992464) (lf 138551552344094))) (node (node (node (lf 13490004101) (lf 138546787516483) (lf 13490004101) (lf 13490004101)) (node (lf 65424633159703) (lf 864790092018352180) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 9002839847275296391180) (lf 65426781003799) (lf 65426781003799)) (lf 3187075)) (node (node (lf 99516339658901) (lf 8265105198911463276568) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 1135019264605814860) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1153012774138593302) (lf 16980353181) (lf 16980353181)) (lf 3391821)) (node (node (lf 1269907) (lf 954857684640038942) (lf 1269907) (lf 1269907)) (node (lf 5839069255) (lf 1130531060959739942) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 9002902928456405270596) (lf 15503777959) (lf 15503777959)) (lf 107212585173016)) (node (node (lf 11745452171) (lf 7084360466799689891884) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 6789068426640514777096) (lf 130306155323589) (lf 130306155323589)) (lf 7852433461) (lf 864790095440904244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966986162228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8707538817509052563464) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461525)) (node (node (lf 13624254603) (lf 7084252369413516525592) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 7822338320538517733428) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 8707754992490189996044) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 99516339626117) (lf 1134990677303492632) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 1135024762163953750) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 7674737329858134196246) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)) (node (node (lf 846763051944411276) (lf 810743593928343582) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789314) (lf 1130511270958104632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161865) (lf 8781587035567761784900) (lf 7584161865) (lf 7584161865)) (lf 107212852936732))) (node (node (node (lf 872488965) (lf 1008911880586788928) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 8265096202707324796972) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 663629) (lf 7305793433487435923464) (lf 663629) (lf 663629)) (lf 135805928259798)) (node (node (lf 918820095354028164) (lf 1008889885857398808) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825655861) (lf 900819988549009462) (lf 3825655861) (lf 3825655861)) (node (lf 6510256153) (lf 9076536752677232869390) (lf 6510256153) (lf 6510256153)) (lf 3440927)) (node (node (lf 84023517546404981246148614) (lf 7084324429206577840156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309023) (lf 1130533257969762312) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 8560226089090658467876) (lf 1892515) (lf 1892515)) (lf 3178861)) (node (node (lf 6510092317) (lf 98963563118622) (lf 6510092317) (lf 6510092317)) (node (lf 7047028805) (lf 1130534361507938372) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 9076861042636729712710) (lf 68726792233005) (lf 68726792233005)) (lf 1134996726765027356))) (node (node (node (lf 13221798021) (lf 1135017070347386952) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8781587002582412951560) (lf 1728595) (lf 1728595)) (lf 1693418338862825528)) (node (node (lf 1006739465) (lf 783709905562746904) (lf 1006739465) (lf 1006739465)) (node (lf 516157) (lf 9298059838636526469184) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 8707800029585975410702) (lf 1827019) (lf 1827019)) (lf 3408175)) (node (node (lf 13745439023113) (lf 7896026204447548293148) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559289) (lf 1130504671069667342) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 9076861025044543668262) (lf 15906709733) (lf 15906709733)) (lf 3416479)) (node (node (lf 15369412773) (lf 1135012667535654942) (lf 15369412773) (lf 15369412773)) (node (lf 1044949476249747652) (lf 1130537662458789992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909359) (lf 1153055660595642472) (lf 909359) (lf 909359)) (lf 116553870237726))) (node (node (node (lf 11208417415) (lf 1008923970718318659) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 9298167915131978907694) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 8559928838321111941132) (lf 134704470204565) (lf 134704470204565)) (lf 25636552814)) (node (node (lf 14161207443) (lf 9298023787849274884120) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 9298077857433082495048) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 9076897040647423164430) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 101715094462613) (lf 7896161312436369653788) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342661) (lf 1130531059885998102) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 9003074058645175894072) (lf 7986798663) (lf 7986798663)) (lf 783715955561054232)) (node (node (lf 1908901) (lf 117655261069342) (lf 1908901) (lf 1908901)) (node (lf 59928551661581) (lf 6789032397843495747592) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 963864884029186092)))) (node (node (node (node (lf 1335429) (lf 100066497790006) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 7379562415175108132908) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 7674584199774221926408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980628)) (node (node (lf 7453250302387237781643) (lf 8264843990133075312664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418967) (lf 954862084565925940) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 8707908114877520871436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 819740897712521244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980123837) (lf 1130494775062216712) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 9076734915458884042774) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445)) (node (node (lf 8117414155484147122316) (lf 954858784151683102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 1062950677531951160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 8707908145663846449220) (lf 128108541542600) (lf 128108541542600)) (lf 864780749122306076))) (node (node (node (lf 2483134469) (lf 105560633008192) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 1008900882047959084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925777) (lf 8781532959386884407304) (lf 925777) (lf 925777)) (lf 135805122822326)) (node (node (lf 918828892453707908) (lf 7084324427007554584600) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11511056563710617616408) (lf 8265096208204882935862) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794649) (lf 8707691943194918322190) (lf 794649) (lf 794649)) (lf 3195173)) (node (node (lf 118207768879239) (lf 7895981168451274506268) (lf 118207768879239) (lf 118207768879239)) (node (lf 516127) (lf 1130537656016338952) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 9076734923155465437220) (lf 1990851) (lf 1990851)) (lf 3408241)) (node (node (lf 303139) (lf 918834384642424862) (lf 303139) (lf 303139)) (node (lf 5436416009) (lf 1044943975603830854) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 8781695128555888640080) (lf 139104127639725) (lf 139104127639725)) (lf 98966985670686))) (node (node (node (lf 2617319431) (lf 1008918473160097859) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 900815590502498350) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 8707908112678497615880) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 5435940873) (lf 7527082313574408159256) (lf 5435940873) (lf 5435940873)) (node (lf 516139) (lf 918839884616663104) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1153035863346249742) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 204823) (lf 7527136358968959959068) (lf 204823) (lf 204823)) (node (lf 614467) (lf 1062934733740933134) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8560172056890246201400) (lf 16443613413) (lf 16443613413)) (lf 3539325)) (node (node (lf 10847144912192639614982) (lf 109958679560222) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044949476249731208) (lf 1071986464089030764) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040935598) (lf 9076897092324469669996) (lf 16040935598) (lf 16040935598)) (lf 123151745310750))) (node (node (node (lf 4899020805) (lf 123156241973344) (lf 4899020805) (lf 4899020805)) (node (lf 9002857885867424759956) (lf 8264961099116549947444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 8707538819708075819020) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 210014640652350)) (node (node (lf 86321931657363) (lf 9298059816646293913624) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056363) (lf 7896161338824648720460) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 8707908119275567382548) (lf 16980386013) (lf 16980386013)) (lf 3195205)) (node (node (lf 101165338640532) (lf 9298167905236374257692) (lf 101165338640532) (lf 101165338640532)) (node (lf 117111747289221) (lf 1130531060825522212) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1153052358839484472) (lf 16577798375) (lf 16577798375)) (lf 918823944382414872)) (node (node (lf 1908873) (lf 138546787516446) (lf 1908873) (lf 1908873)) (node (lf 100344827939109294114947084) (lf 9076428662987640897544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 900827140743299136) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 864785693971841068) (lf 11611185293) (lf 11611185293)) (node (lf 7449665551) (lf 8707610875103090622472) (lf 7449665551) (lf 7449665551)) (lf 1135041811574325428)) (node (node (lf 5167751181) (lf 783709901133430808) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651925158) (lf 1008905280094470196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 9076861010750892507148) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 954848888546902044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 1130511267736879112) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581)) (lf 3473755)) (node (node (lf 4362330141) (lf 1135002771930857502) (lf 4362330141) (lf 4362330141)) (node (lf 40136939708425) (lf 1130538758749208632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 8707800060372300988486) (lf 15906726059) (lf 15906726059)) (lf 918820090991370268))) (node (node (node (lf 10000343173) (lf 1135014321366990912) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 7822230230848925761582) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 7674737322161552801800) (lf 6510223437) (lf 6510223437)) (lf 7986913337)) (node (node (lf 385039) (lf 8264916047727113371672) (lf 385039) (lf 385039)) (node (lf 12953526455) (lf 1008906379606097974) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1153022669206519822) (lf 680011) (lf 680011)) (lf 3211559)) (node (node (lf 819738705199775878) (lf 7895990175650529263644) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935550638) (lf 698136016963354636) (lf 105565935550638) (lf 105565935550638)) (node (lf 7315726437) (lf 1153051257985663012) (lf 7315726437) (lf 7315726437)) (lf 3391859)) (node (node (lf 1368227) (lf 100063074762782) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1130538759688732742) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 9003074071839315427408) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107215269134366))) (node (node (node (lf 4764917767) (lf 1135019264605519939) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 9298077843139431333934) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 9003074032256896827400) (lf 7852433477) (lf 7852433477)) (lf 14020088509751603462204)) (node (node (lf 663565) (lf 7896026202248525037592) (lf 663565) (lf 663565)) (node (lf 11584834534455200006170) (lf 9298113881832055013440) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 9076842997451894620174) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277113)) (node (node (lf 204821) (lf 864776897878818844) (lf 204821) (lf 204821)) (node (lf 1663171) (lf 1130494775867523092) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8560226100085774745656) (lf 16443547813) (lf 16443547813)) (lf 3441023)) (node (node (lf 100617059360903) (lf 1008918473160097822) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 1108015261108060268) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946257) (lf 1153056760912593012) (lf 62129856946257) (lf 62129856946257)) (lf 13087146014))) (node (node (node (lf 13490004103) (lf 1135030259721961539) (lf 13490004103) (lf 13490004103)) (node (lf 34638441930791) (lf 7822284277342989189172) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986667591) (lf 7674674273965792755724) (lf 7986667591) (lf 7986667591)) (lf 141304157438144)) (node (node (lf 117108525670547) (lf 918817894384107544) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 963882477960216652) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1153011674626949142) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 237595) (lf 864785690750451742) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 1130504672680280102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 8560181070686570725444) (lf 16040911047) (lf 16040911047)) (lf 1008913529116033048)) (node (node (lf 3154468875) (lf 8264925065921484406828) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082829) (lf 9002650693891923230728) (lf 114912724082829) (lf 114912724082829)) (lf 8389566565) (lf 107214061568046)))) (node (node (node (node (lf 1597579) (lf 954868685058244672) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 900814490990870572) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262754050555918) (lf 7674674271766769500168) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 7986667575)) (node (node (lf 95118293049477) (lf 900803493189894168) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 864791191529979958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712777) (lf 1153056753933271052) (lf 712777) (lf 712777)) (lf 3522833)) (node (node (lf 47832447000599) (lf 1134992876326076444) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 1130517864806744072) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 7674674287159932289060) (lf 1876131) (lf 1876131)) (lf 3162467)) (node (node (lf 6510092319) (lf 918833285130780702) (lf 6510092319) (lf 6510092319)) (node (lf 4899528713) (lf 1044942876092203076) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1153035867104346182) (lf 1941613) (lf 1941613)) (lf 1008913529384468508))) (node (node (node (lf 11074117765) (lf 109958679560227) (lf 11074117765) (lf 11074117765)) (node (lf 1581231) (lf 819750797209681966) (lf 1581231) (lf 1581231)) (node (lf 123709085556937) (lf 9076689871766028861448) (lf 123709085556937) (lf 123709085556937)) (lf 958569)) (node (node (lf 95667109314694) (lf 7379481339386699038744) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288703129) (lf 7822320312737077985344) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 8781532962685419290638) (lf 1810635) (lf 1810635)) (lf 3391789)) (node (node (lf 963870386017198214) (lf 7379508363183486566428) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 141300197744825) (lf 1130531059214909452) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 8560226090190170095654) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 954868679756480542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 1062963871671484496) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 9003074085033454960744) (lf 1957999) (lf 1957999)) (lf 112161125400606))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 8265105211006091182126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1153052355618258952) (lf 117112149942421) (lf 117112149942421)) (lf 9445872513900345131228)) (node (node (lf 10134659219) (lf 7527136356769936703512) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 1008911877164236864) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1153051256509267982) (lf 8389402717) (lf 8389402717)) (lf 3506491)) (node (node (lf 204809) (lf 9298059818845317169180) (lf 204809) (lf 204809)) (node (lf 97926681115941660810297348) (lf 1130533258775068692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 9076734934150581715000) (lf 7449944167) (lf 7449944167)) (lf 702645109250031640)) (node (node (lf 1368201) (lf 1008922871206674462) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 1130538762775740532) (lf 1679437) (lf 1679437)) (lf 1657386792662171728) (lf 783720904101576748))) (node (node (node (lf 13490135177) (lf 138551552344176) (lf 13490135177) (lf 13490135177)) (node (lf 93696104730989123407855638) (lf 9298023803242437673012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7305793435686459179020) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 117108525703317) (lf 963853890657894424) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1008922872280514644) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 8781478923887937257494) (lf 15101321431) (lf 15101321431)) (lf 3457357)) (node (node (lf 1269899) (lf 963864884028997662) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 1062940781927301158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 9076689904751377694788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1134996726496591896)) (node (node (lf 8633859947400709554314) (lf 7379508371979579588652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 8707529810309797806088) (lf 114912724033677) (lf 114912724033677)) (lf 68727329169461) (lf 954862087988478004))))) (node (node (node (node (node (lf 1106053) (lf 1135006073083625524) (lf 1106053) (lf 1106053)) (node (lf 11068316684945203691532) (lf 7379517379178834346028) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132676) (lf 9076473698983914684424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461493)) (node (node (lf 11476787339) (lf 7379400274593406222360) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 9076689873965052117004) (lf 122609976533143) (lf 122609976533143)) (lf 3482023)) (node (node (lf 117108525670533) (lf 774704900767727644) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 1135030259722092640) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1153030366324899862) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457359)) (node (node (lf 990878240020267148) (lf 819750793317302302) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963880284776317062) (lf 1130512370469748792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040712) (lf 9002947964452679057476) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 774708756574732316))) (node (node (node (lf 1409359877) (lf 1008911876090257472) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 954857686519414828) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965257) (lf 7674728314962298044424) (lf 7583965257) (lf 7583965257)) (lf 135805928259766)) (node (node (lf 918828891447050372) (lf 83570400149528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543159) (lf 9298059833138968330294) (lf 4362543159) (lf 4362543159)) (node (lf 696393) (lf 7231952417295469838350) (lf 696393) (lf 696393)) (lf 3490079)) (node (node (lf 100615582834835) (lf 7379472334386467536924) (lf 100615582834835) (lf 100615582834835)) (node (lf 516151) (lf 1071941932593037320) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 8707800041680603316260) (lf 1990891) (lf 1990891)) (lf 3244397)) (node (node (lf 532505) (lf 1135006070465789982) (lf 532505) (lf 532505)) (node (lf 4899512329) (lf 1130538759554515012) (lf 4899512329) (lf 4899512329)) (node (lf 110016382146554406048989228) (lf 1153051260267364422) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1134992876326379548))) (node (node (node (lf 1105927) (lf 954875276826345539) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 9298023799943902789678) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9002947931467330224136) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 122893) (lf 9297942723055982067736) (lf 122893) (lf 122893)) (node (lf 499755) (lf 7822338327135587500096) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 8781587005880947834894) (lf 2056415) (lf 2056415)) (lf 3457327)) (node (node (lf 1677910037) (lf 8264961085922410414108) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231151800) (lf 1130511268139532302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1153051258119880742) (lf 16443580645) (lf 16443580645)) (lf 3441021)) (node (node (lf 8412526040113556504708) (lf 918844280247222302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 1130538761970434152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040935654) (lf 1153056760107286632) (lf 16040935654) (lf 16040935654)) (lf 116561319460894))) (node (node (node (lf 13355901063) (lf 117658683834454) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 1135002771931398190) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 8707502790911056789516) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 210014640652350)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 954873079682203720) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1153055654555844622) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 101715094462601) (lf 8265105201110486532124) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377215173) (lf 1062934734277804054) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 9076861034940148318264) (lf 7986798631) (lf 7986798631)) (lf 810737553325326360)) (node (node (lf 12416491657) (lf 1135024762163740702) (lf 12416491657) (lf 12416491657)) (node (lf 100344827939109294114947140) (lf 8707493781512778776584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662547) (lf 1008900880973979692)))) (node (node (node (node (lf 1597573) (lf 1135007172595253302) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 7527136367765052981292) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449747527) (lf 9076536749378697986056) (lf 7449747527) (lf 7449747527)) (lf 1135041812513980596)) (node (node (lf 1155085) (lf 702645112269930520) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 9298113875234985246772) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 9003056020057410568204) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 864776894657314844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058221) (lf 828747552714588168) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 1153035863883120662) (lf 140752589668560) (lf 140752589668560)) (lf 3391829)) (node (node (lf 2080563215) (lf 963865983540641822) (lf 2080563215) (lf 2080563215)) (node (lf 1646665) (lf 1130533261190987832) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153049061109858372) (lf 7449976939) (lf 7449976939)) (lf 864776894858919964))) (node (node (node (lf 4630683653) (lf 107215269527616) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 9298167914032467279916) (lf 11745452175) (lf 11745452175)) (node (lf 62127843418185) (lf 9002893888271801679880) (lf 62127843418185) (lf 62127843418185)) (lf 1112522164304265398)) (node (node (lf 1171471) (lf 7379472332187444281368) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 954863184077553718) (lf 106115288719541) (lf 106115288719541)) (node (lf 598041) (lf 8781478919489890746382) (lf 598041) (lf 598041)) (lf 3227941)) (node (node (lf 118209782161559) (lf 8264916049926136627228) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953575607) (lf 1130538755527983112) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1153035864822644772) (lf 1990819) (lf 1990819)) (lf 3457393)) (node (node (lf 319523) (lf 954863182198259742) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 1130531063107223622) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590605) (lf 9003056057440805912656) (lf 139104127590605) (lf 139104127590605)) (lf 98960543219742))) (node (node (node (lf 4764803079) (lf 1008918479804039244) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 9298059828740921819182) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9076842994153359736840) (lf 14430134419) (lf 14430134419)) (lf 1711436585663037500)) (node (node (lf 663567) (lf 8264952076524132401176) (lf 663567) (lf 663567)) (node (lf 516123) (lf 9298077853035035983936) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 8707908115977032499214) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 31337759301641) (lf 7822284264148849655836) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 1071941932995690510) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8707746009480191049784) (lf 15906676933) (lf 15906676933)) (lf 3359103)) (node (node (lf 12282355879) (lf 1135017065582231582) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 1130534364192292972) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 1153055660864077932) (lf 16040902830) (lf 16040902830)) (lf 123158389325854))) (node (node (node (lf 9740205143286557491204) (lf 123152819290179) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002839869819446395028) (lf 819754095744565300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1153003977374351372) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224555201)) (node (node (lf 99516071190675) (lf 7822338305145354944536) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056347) (lf 8265096220299510841420) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 9076861015148939018260) (lf 15101304989) (lf 15101304989)) (lf 3293509)) (node (node (lf 101165338640520) (lf 1134992876326748188) (lf 101165338640520) (lf 101165338640520)) (node (lf 8412670172896167502018) (lf 1062939682415673380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 9076897063737167347768) (lf 15638257863) (lf 15638257863)) (lf 918817891968114712)) (node (node (lf 1044936279761125512) (lf 7379481350381815316524) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114897932) (lf 6789041405042750504968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16309182643) (lf 864786796906020910)))) (node (node (node (node (lf 1597575) (lf 918839888039215168) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 7822320301741961707564) (lf 15906218149) (lf 15906218149)) (node (lf 1504262754050588742) (lf 9076545756577952743432) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 2023543)) (node (node (lf 42334217805837) (lf 810731499300306968) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1135006070466281524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167561) (lf 1153051256375050252) (lf 5839167561) (lf 5839167561)) (lf 3375377)) (node (node (lf 7822230220957885309060) (lf 963856087935860764) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16980091053) (lf 891797947497889800) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1153055655092715542) (lf 1925349) (lf 1925349)) (lf 3490139)) (node (node (lf 253977) (lf 819754091852234782) (lf 253977) (lf 253977)) (node (lf 5436416071) (lf 140754334187576) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 8781587036667273412678) (lf 16040943787) (lf 16040943787)) (lf 963856087936163868))) (node (node (node (lf 11074084997) (lf 918844288233209928) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 8560181037701221892104) (lf 7583965261) (lf 7583965261)) (lf 974953)) (node (node (lf 3154370575) (lf 774702706307989528) (lf 3154370575) (lf 3154370575)) (node (lf 106115288719513) (lf 9298167919530025418806) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558296054108602394) (lf 7305793436785970806798) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 8264925057125391384604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 7674728331454972461094) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 1400995) (lf 1135007169977434142) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 140754334302278) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 9076861048134287851600) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 109962102112286))) (node (node (node (lf 4765048839) (lf 1135019269370642508) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 8265096203806836424750) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 9076861008551869251592) (lf 5704818709) (lf 5704818709)) (lf 141304224719085)) (node (node (lf 663561) (lf 8264961083723387158552) (lf 663561) (lf 663561)) (node (lf 1564861) (lf 8265105220901695832128) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1153049057485979662) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 1677893641) (lf 9298023790048298139676) (lf 1677893641) (lf 1677893641)) (node (lf 1728707) (lf 1130504671472320532) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8707800052675719594040) (lf 15369543845) (lf 15369543845)) (lf 3473791)) (node (node (lf 8486322024707295297670) (lf 112157702848542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 140754334613612) (lf 13758980235) (lf 13758980235)) (lf 62129856913489) (lf 138549404860446))) (node (node (node (lf 10268778629) (lf 1135030264486920288) (lf 10268778629) (lf 10268778629)) (node (lf 31339772698647) (lf 7896071253637961613364) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 8560117989505461846028) (lf 5839052823) (lf 5839052823)) (lf 17248813248)) (node (node (lf 117110136283283) (lf 9298077831044803428376) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 9298122895628379537484) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 7305658333195195957270) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 253979) (lf 900814488306286622) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 1130511269750145062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 8707755023276515573828) (lf 16577781959) (lf 16577781959)) (lf 89620399128600)) (node (node (lf 7181033515) (lf 783720900679024684) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871749) (lf 9076437670186895654920) (lf 130305886871749) (lf 130305886871749)) (lf 8389566549) (lf 1135002774548742190)))) (node (node (node (node (lf 1597587) (lf 954868679756505152) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 9298059827641410191404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8707691939896383438856) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 112710479093893) (lf 918817891967811608) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (node (lf 5839069209) (lf 7674521152677973508110) (lf 5839069209) (lf 5839069209)) (lf 3195157)) (node (node (lf 47830836371475) (lf 6420241642551826022428) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 1044920334828765192) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 7674728330355460833316) (lf 1925351) (lf 1925351)) (lf 3178857)) (node (node (lf 237593) (lf 954862082686615582) (lf 237593) (lf 237593)) (node (lf 57729259986953) (lf 1130531062973005892) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 8707908146763358076998) (lf 68727060930637) (lf 68727060930637)) (lf 89620667564060))) (node (node (node (lf 13221601413) (lf 109962102440008) (lf 13221601413) (lf 13221601413)) (node (lf 1581229) (lf 7379562416274619760686) (lf 1581229) (lf 1581229)) (node (lf 14027423944) (lf 1153030365385375752) (lf 14027423944) (lf 14027423944)) (lf 7852597305)) (node (node (lf 11678113930) (lf 7527055291976643887128) (lf 11678113930) (lf 11678113930)) (node (lf 12416622745) (lf 7896107289032050409536) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 9002893891570336563214) (lf 2056413) (lf 2056413)) (lf 3440941)) (node (node (lf 963870385950048390) (lf 8264952078723155656732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559295) (lf 1062934733606715404) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 1153035864956862502) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 963875879145439262) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 1062977065811017832) (lf 114912455598217) (lf 114912455598217)) (node (lf 925807) (lf 9076861061328427384936) (lf 925807) (lf 925807)) (lf 112155286855710))) (node (node (node (lf 10134610055) (lf 116559172206676) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 963865985285799982) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319253) (lf 9076897037348888281096) (lf 134704470319253) (lf 134704470319253)) (lf 9445872513900345000124)) (node (node (lf 12013707411) (lf 7896071238244798824472) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 9298167925027583557696) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 9003083042754686468110) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 466969) (lf 8265060165114212745244) (lf 466969) (lf 466969)) (node (lf 97926681115943859833552900) (lf 1130538756333289492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1153035866164822072) (lf 7047274567) (lf 7047274567)) (lf 89620398456856)) (node (node (lf 1908903) (lf 116555749425182) (lf 1908903) (lf 1908903)) (node (lf 59928820162629) (lf 140754334679156) (lf 59928820162629) (lf 59928820162629)) (lf 1657386792662138960) (lf 864785697394393132))) (node (node (node (lf 900803497552822404) (lf 702645106767003672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107957927) (lf 7822320306140008218676) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 7674728317161321299980) (lf 135804116164807) (lf 135804116164807)) (lf 3219847)) (node (node (lf 99516071190661) (lf 9298122867041077215256) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 9298167936022699835476) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9076626829067826954262) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1286173) (lf 1008900880973791262) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 1130537658029604902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1153030369411907652) (lf 1908841) (lf 1908841)) (lf 1134990677303123992)) (node (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1153002877594271752) (lf 130306155323533) (lf 130306155323533)) (lf 139104664576213) (lf 963869282075697204))))) (node (node (node (node (node (lf 1138821) (lf 864791194952532022) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 8264961094718503436332) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8117504253868195217548) (lf 1153003977105915912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664330421)) (node (node (lf 13624270987) (lf 7526974227183351070744) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 7896161325630509187124) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 1153030365653811212) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 117110136348821) (lf 783712100156686364) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 698134917183275016) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 8560226081394077073430) (lf 123709958095056) (lf 123709958095056)) (lf 3490127)) (node (node (lf 990895282651873428) (lf 864786790262095902) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035937878814244998) (lf 1130517868027969592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 9076734940747651481668) (lf 15638257865) (lf 15638257865)) (lf 783715955829489692))) (node (node (node (lf 2483101701) (lf 1008913531800387648) (lf 2483101701) (lf 2483101701)) (node (lf 11142328842320922066958) (lf 8265105209906579554348) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 663625) (lf 8560172030501967134728) (lf 663625) (lf 663625)) (lf 135805928128694)) (node (node (lf 918828892453707914) (lf 1134990677302820888) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655833) (lf 7822338321638029361206) (lf 3825655833) (lf 3825655833)) (node (lf 5704851481) (lf 7674674275065304383502) (lf 5704851481) (lf 5704851481)) (lf 3522847)) (node (node (lf 118207768879251) (lf 7527046286976412385308) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243487) (lf 1130534357481406472) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 8781587017975575740452) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 794649) (lf 864791188308672542) (lf 794649) (lf 794649)) (node (lf 57729259970569) (lf 140754334285892) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824868412175078228012) (lf 1153056757825585222) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 94568939094046))) (node (node (node (lf 1006706695) (lf 963882476215304259) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 7896107279136445759534) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 9076734907762302648328) (lf 14430150867) (lf 14430150867)) (lf 2056435)) (node (node (lf 5435940877) (lf 6715425574329711493144) (lf 5435940877) (lf 5435940877)) (node (lf 499739) (lf 7896125303430559924288) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 9002947934765865107470) (lf 1826971) (lf 1826971)) (lf 3522863)) (node (node (lf 1677910025) (lf 819740901605031964) (lf 1677910025) (lf 1677910025)) (node (lf 565315) (lf 1130517865209397262) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 7305793459875714990136) (lf 15638241477) (lf 15638241477)) (lf 3473789)) (node (node (lf 1368103) (lf 954873077803057182) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 140753058881640) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 9076870070726705397868) (lf 131407344877742) (lf 131407344877742)) (lf 117653516083230))) (node (node (node (lf 13356032135) (lf 117655261069379) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 7379517383576880857140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 8781289767206029213708) (lf 990909030104334484) (lf 990909030104334484)) (lf 25636552766)) (node (node (lf 1220629) (lf 8265042148516679974936) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 1008916275210747976) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1153003977911222292) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 101715094446217) (lf 9298122869240100470812) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853765) (lf 1130538756467507222) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 1153051259327840312) (lf 6912794663) (lf 6912794663)) (lf 864780748853870616)) (node (node (lf 1515657) (lf 123152819290142) (lf 1515657) (lf 1515657)) (node (lf 100344237589254090412032012) (lf 8781280757807751200776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515) (lf 1008913530458210348)))) (node (node (node (node (lf 1138823) (lf 900825489529700416) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 7896071249239915102252) (lf 11611234445) (lf 11611234445)) (node (lf 5436399631) (lf 7305658325498614562824) (lf 5436399631) (lf 5436399631)) (lf 1135041812513849524)) (node (node (lf 3020136461) (lf 9297861658262689251352) (lf 3020136461) (lf 3020136461)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1153049057351761932) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260681)) (node (node (lf 7822230220957885309074) (lf 900805692213149724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058205) (lf 1130504670667014152) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 8707908120375079010326) (lf 140752589652176) (lf 140752589652176)) (lf 3359067)) (node (node (lf 10551816850382935736334) (lf 1008901980485435422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4899528773) (lf 1130534360702631992) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 9076861041537218084932) (lf 16040960235) (lf 16040960235)) (lf 878307490923020316))) (node (node (node (lf 4630814725) (lf 1135012670153392192) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 1135001672419770412) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 9076680864566774104072) (lf 5436448841) (lf 5436448841)) (lf 7986913385)) (node (node (lf 3154370575) (lf 7527046284777389129752) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 9002839848374808018958) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 118209782145171) (lf 774704905331245084) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 140747891343368) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1153049058962374692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 352291) (lf 963870381587218462) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 1062958374113345606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 9076843033735778336848) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 105564055535646))) (node (node (node (lf 2617368583) (lf 112157702848579) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 7822338317239982850094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1153049057083326472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711436585662906428)) (node (node (lf 106505) (lf 810731503327019032) (lf 106505) (lf 106505)) (node (lf 417835) (lf 7896161332227578953792) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 8781695092272004923406) (lf 2056395) (lf 2056395)) (lf 3408183)) (node (node (lf 1677910025) (lf 7896071240443822080028) (lf 1677910025) (lf 1677910025)) (node (lf 1614019) (lf 1130534357884059662) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 7674737348549831868472) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 11745419399) (lf 954875276826345502) (lf 11745419399) (lf 11745419399)) (node (lf 630859) (lf 1099008061853302892) (lf 630859) (lf 630859)) (node (lf 131407344877742) (lf 1153056760375722092) (lf 131407344877742) (lf 131407344877742)) (lf 10939662366))) (node (node (node (lf 10268778631) (lf 123158389456992) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424645268) (lf 7379562419573154644020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 7674584201973245181964) (lf 1761367) (lf 1761367)) (lf 17249042656)) (node (node (lf 117108257235091) (lf 7896125281440327368728) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150015983770) (lf 954875278705459276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1153051256911921172) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 101165338624136) (lf 783720896249823262) (lf 101165338624136) (lf 101165338624136)) (node (lf 7822338331541218279556) (lf 1130534359360454692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 1153056756886061112) (lf 15638257831) (lf 15638257831)) (lf 963853888912908312)) (node (node (lf 1400875) (lf 7527055302971760164908) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8707502788712033533960) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 1008901984982138926)))) (node (node (node (node (lf 1204363) (lf 918839882200670272) (lf 1204363) (lf 1204363)) (node (lf 12684992653) (lf 7896107278036934131756) (lf 12684992653) (lf 12684992653)) (node (lf 1504246260973486094) (lf 7231952413996934955016) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 974935)) (node (node (lf 95118293049483) (lf 819738698689265688) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 712789) (lf 9076870017950147264524) (lf 712789) (lf 712789)) (lf 3408145)) (node (node (lf 1237015) (lf 1008892084880654364) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 1130512367248523272) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1153056754604359702) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 532511) (lf 864790088797028382) (lf 532511) (lf 532511)) (node (lf 44535120453641) (lf 891820488761327684) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 9002947965552190685254) (lf 15772246187) (lf 15772246187)) (lf 1008895937198424092))) (node (node (node (lf 13221568645) (lf 963880277192015939) (lf 13221568645) (lf 13221568645)) (node (lf 1433773) (lf 7379517380278345973806) (lf 1433773) (lf 1433773)) (node (lf 7583965257) (lf 8707754990291166740488) (lf 7583965257) (lf 7583965257)) (lf 7986815033)) (node (node (lf 95667109314694) (lf 9297933715856727310360) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639129) (lf 1135007169977909302) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 7674728318260832927758) (lf 1827037) (lf 1827037)) (lf 3309863)) (node (node (lf 963870386017198226) (lf 783712104586002460) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1441187619047702584) (lf 1130504670935449612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 7674737338654227218470) (lf 7047258149) (lf 7047258149)) (lf 3424633)) (node (node (lf 1466531) (lf 900825483422728222) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 1044949473161969744) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 1153052360450097232) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 109955995164702))) (node (node (node (lf 9597689991) (lf 963886874261880899) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 954858786031042606) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1153051256106614792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304224719037)) (node (node (lf 1225023080049508360) (lf 819738702581776408) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1548467) (lf 963875880890449984) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 9003074035555431710734) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 3825410069) (lf 7527172387765978988572) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 1130531059751780372) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8781587028970692018232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506559)) (node (node (lf 1368229) (lf 1135019264605519902) (lf 1368229) (lf 1368229)) (node (lf 15772246155) (lf 140753461166107) (lf 15772246155) (lf 15772246155)) (lf 62129722695761) (lf 138546787147806))) (node (node (node (lf 110511187370117) (lf 138549404860528) (lf 110511187370117) (lf 110511187370117)) (node (lf 65424767508519) (lf 8265006135112823734324) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 8707691942095406694412) (lf 7986667543) (lf 7986667543)) (lf 141304157438144)) (node (node (lf 86321931657349) (lf 954846691403137048) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389140541) (lf 1008918474234003532) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 7674593214670058078230) (lf 14832738461) (lf 14832738461)) (lf 3375437)) (node (node (lf 1286299) (lf 918828887084204062) (lf 1286299) (lf 1286299)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8781541999571487998020) (lf 16577781927) (lf 16577781927)) (lf 83570400452632)) (node (node (lf 15772000427) (lf 9297942734051098345516) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 5534689829625983565832) (lf 112713566560397) (lf 112713566560397)) (lf 8389566517) (lf 819754099167117364)))) (node (node (node (node (lf 7158066364012550996100) (lf 963875884313002048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 9002839845076273135624) (lf 6510223437) (lf 6510223437)) (lf 135805995245751)) (node (node (lf 112711552966797) (lf 954846689523646488) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558581) (lf 7822320307239519846454) (lf 35737953558581) (lf 35737953558581)) (node (lf 712729) (lf 7674584203072756809742) (lf 712729) (lf 712729)) (lf 3277079)) (node (node (lf 47830836371463) (lf 6641602571436743295004) (lf 47830836371463) (lf 47830836371463)) (node (lf 532543) (lf 1130531058946473992) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 7674737337554715590692) (lf 1990887) (lf 1990887)) (lf 3309929)) (node (node (lf 532509) (lf 963869282075574302) (lf 532509) (lf 532509)) (node (lf 5436416069) (lf 1062957274601717828) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930605) (lf 8781695123058330501190) (lf 68727060930605) (lf 68727060930605)) (lf 85769423708188))) (node (node (node (lf 11074183301) (lf 109958679560259) (lf 11074183301) (lf 11074183301)) (node (lf 12886327468) (lf 7527136368864564609070) (lf 12886327468) (lf 12886327468)) (node (lf 15034097868) (lf 8560226073697495678984) (lf 15034097868) (lf 15034097868)) (lf 958521)) (node (node (lf 11678113926) (lf 7895990173451506008088) (lf 11678113926) (lf 11678113926)) (node (lf 12953526425) (lf 8265042170506912530496) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 8560181040999756775438) (lf 1810587) (lf 1810587)) (lf 3457325)) (node (node (lf 1253401) (lf 810733702350274588) (lf 1253401) (lf 1253401)) (node (lf 12953559225) (lf 1130533258238197772) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 8707908129171172032550) (lf 7852564517) (lf 7852564517)) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 1008911876090232862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 1130533264412213352) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 1153051262549065832) (lf 7584210991) (lf 7584210991)) (lf 112163272884254))) (node (node (node (lf 11208351879) (lf 116555749425219) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 9298122879135705120814) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 1153056753664835592) (lf 134705007206597) (lf 134705007206597)) (lf 9445872513899808129212)) (node (node (lf 14161191059) (lf 8265006119719660945432) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 1135012667536048192) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 9076870019049658892302) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 3825410057) (lf 918820093407363100) (lf 3825410057) (lf 3825410057)) (node (lf 117111747322053) (lf 1130494776001740822) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 9003056044246666379320) (lf 7047274535) (lf 7047274535)) (lf 83567380250648)) (node (node (lf 1515685) (lf 1135023662652096542) (lf 1515685) (lf 1515685)) (node (lf 44535388872717) (lf 140753998102555) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792527921232) (lf 918841537910636588))) (node (node (node (lf 9597722763) (lf 6346382606463792283672) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 8265042163909842763828) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 8560172032700990390284) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 117108257235077) (lf 1008889886931681304) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 1135023662652325972) (lf 4094009373) (lf 4094009373)) (node (lf 794705) (lf 1153022669743390742) (lf 794705) (lf 794705)) (lf 3539277)) (node (node (lf 1946329101) (lf 94565516541982) (lf 1946329101) (lf 1946329101)) (node (lf 118210990497927) (lf 1130538757541249062) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161895) (lf 8560226106682844512324) (lf 7584161895) (lf 7584161895)) (lf 89620666892316)) (node (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 6124994647185017716744) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576181) (lf 1008905279020490804))))))
set_option maxRecDepth 524288 in
private def p22514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3afa287ce771d85143628784b70a193ace11e8eb29d8f1d6436ec2d30dce1b72368c7390da13b161a7855106ea13cc2318dd69d873b04445819111453b060ca819d122d3afe2aa834f013e0dd475a8eb789e6375a759c34f00e601e403d8eb31d5a05dc04f83131bae062404b82371d6e007c07983751d7b144c2e34eb78a46171a75ac34f0aaa3994079837491bf3ad446f81a90332226246fceb51146065c46f4eb5832a069c0d289be9d670d3c03c807b1d663ad41ba85131d6d3aee3128623051e123275cc28709193ade11b85c69d6b027c2748e749d6713cc2738e749d6305dc0c44eaf865e171a73ace750352069c0d088829d5b3ab40d28197033e21f2756cead1106064444c4ead832a06744864eab80fe028a754c17b02ee028a753c07f01713a9604b8dd701ba007a751c27703953a86009852e9adb18ec3208d6c9d3f15cc2e24e9d869201541bd4e9b846202fa74cc24505dd3a5e2e5868a85b70b6c2694e958e7a1a32749c6ef0e761a2a748c011002e02e2747c52f0c8e17a4269473792d206444f346838d061cda1acc34706b13a3639d86ee9d1706ac0dd4e8980b201f2743c2fd0c993a162b4858a842308441774e838c0e1972740c0db0219029e0538007015539fe277835f080d180e30185fd0a5d198e30b86629cfb0c042d1865087d30fa425783ec9cf713842ce8de89cf322340ca89189cef069c0d0819910f939d673a888b033e237a73ac19d034a254232fc4f50cbd0456322865d0cbe178c2a5852e821f043c00481148cfb01041b7467b8d1a000c33e867a9ce7020c1f980a4871701941a884890aea0e2a22fc5370375116622c845f09a539c612682ee9cdf09141494d5b9cde354c31a8d5a9cdf190431c8dae9cdb07f411f4e6b81b604e2734ce6719a619046584e678c7218d465446d38e4e1b4a732c34f0362010c00f4e63888e134a730c54d07fe0dd272fcb4f169a134a72ec55500860dc2376c7170dd91aae39e86aa9cb7178c3144e59876a395e2b68e10811705ec0454e13810e02e21c2c351070938461a883869bfb0d4470847059bfa1c12708c579070d376e0d981d49bb30384099483f81b604ca41dc43b0a0d1d362768dd88e6b0c4c0c34105820a1cce079801e8e4b03bc07f801e8e471494306418789e6061a38dc4ef08cd1c062ba86c586a20e2a34ac3510af20e2a2d3c1770b4d16060bb85808d131d3c38046858e6a1c92340c5e30c1519e6322865e8be71cf437545f18d0a1c122f0c7430d7514460bb85108b4f13dc2c0c309031115fe37687170d5d027e27b809e8a2313e42f043d182f602e20fac43b083a1a541ed85f107a219b41e885a707b616fc19480b30cd21d343a887550d121a0434287290e7e1ccc36287050bba176c114841b083215fc2c082c503ea12bc25985110c76193a2d3ca4d0b4e16f46ee823d13d90f4633883db07a1178618b818887a3169c1e8831f065228f22d3c0b3016226221e8c5bd0cd21d3434487290bb617742c0857f0eaa1a1438286c50ea21a04399864b0836106425983d10a22384c51e4511869208ac11481ad00aa0b3c0f885a70e4619e4358871b0396144430c863b0bc117c652580b30652170c334874d0eaa1a24342873f0d8a1c1420d8419095e0f442f88e11158117c641f883b0cda2ba411582290ace0b140f8864f0ca217cc2f885a50a22376c3914e558bee0bf43274e5381623772728c58f0b611a5611d86949c9f38f42ed4e4d8ad6162a725c5450c1a147c2c54e498a261892723c51f0a4a1712722c5130a2a1712721c5710c4939062de880f1c7f177471ec74d0e9e1ca2717c5bd1c4138a6344874d0cd13886710859f0e8e38962ed872d8d0a1cb2710c2ff1c49386e33388139bc21cfa407c5bd0cc50bee17d8e2e8d2b10ec28084e90ce21a540cf8e1a8dcb16f437246958c8a1074710880f10262b044a48e290b7a05dc18b81891bae38d404683f301320ff426986610bca117406f844f003e26dc0ca832b11b219a407c812b0e9a1d5430886890d0a144c34a4e219c22388404f81a5032e25d470c8e3b8b7a0c7c17a82a90dcb1b943344e39853638de17282349c6b02740c44e33836a06dc1774e3187aa134a717c4e50bee193a70ece1d066d38b637186cb8e861b2a715c35306aa134a714c0b1136d379e6f385de9c3f167c70f4e278b3e082a712c4e51c47167c3284e21832e243a70fc2a90bee0cdc3268e1d9bca1b8a70dc191136d3776180859f0bb61ca439586890d021c043a08ddc9c33243c44d89991c2f0c3c70ac0f91bad384e0cb89889c23065c4e54e0f8312061418781109c1b090c13d4e0b856e05b2704c4e50c9d381e080816e9c0b15142c54e038aa20dca2e6c6a90b971cec35840bf8b9614742e640bd817a003c05f46958d2a1c1406b841b00d20ddc0b68493056e1892372c759066e1a1e34386e48d8f1a1c3634e018b7e18643324dff8b7a18643314dfd8e5e1d526fdc2b700de37e6094816c9bef19a46fac2290eaa37ce39786c49be316f43344def8b8219a26f6c2290e521b063a786c09bd7111c2344de98bb619446f3c72b1bcb1d0c3a04de38eae1a9638c86a49bc31d3c3a64ddf8e9a1d5434486850e7e1c146eec651095e10626edc73b0e35027e0bb809f1bb30c4c0c4418782ee03ec0c34dd782ee061a6eac07b02dd) (q (ReplayFast.packedGroup 6 0x3b7624284d29d2b3a543754edb805214f276cc1ad0aca09e40e54ed78bc6188a76ac1ad0ace072a762c3491d8a0dea2b1c3490ac611cc1bd4ec588de189a10bc55f029e01b434986910dbe1c5c39086b70b0a17447628d26841f085c10782ee9da717cc3784ed18e2e1ada767c4c308093b160d681cb1cd207241388d2b043e173e2b88e430a4a173a759c5250c1514f61a3853d08a60d6a249c2510c21124624884c109253a960338dfc9d2f111c2474e7988aa0d6a701c34f1c0500060248123000201b2734c2791b59399e320863b1a360984694447b8ac611ec1bd4e2f80da0a6638b8690852f0a5c16f82989c1f182c12485b89b5b06b46ab4d93801200140994d5d800a04d26acc1ad03923a5c0364d578abe01440e5438386a20e0a6a9c6b51a7b1c9c34f426f80c20e1a136c26f05ae09b267bc4e719a313ec2834ccd81f613cc2344ccb8876183a501c3bb0a8e162a09dc2f705e60bd450141378276004409b461381b6042a307c4e70a0d16e630985170c1d16d62dc85150b69330e27080931cfa168c1058cab8e8e1afe39786be912f17dc2fc8ad28e67061406d8e0e815701ec1de87330156079c0ed88970a1a0d047568317168f19c4286489785e2237c11d830b06120d047528897034e06845a34897817e3a9444b80cd1a7a36dc6ae822102ba2302654c555038931e622d84d2912f225c0ce81a712d624b463ac5bd085637723a0c1f10b7e08a43a087430d85318e2c785c6968f2204445887f111e16fc358c43909b61ac244bc8970342240445988e1885638ba44bc88b10fe223c21c85bd1bb91d9e03f80a08dff178c30645d78bc616562a8860c87db13ac33841898bae23840cb88a481570ef41f6873307660efc039807900f6079c0f081db01563ab40bb84ed0312375c28384fb1d4e06ec2ca823e8d63167c6f4469b8d361d9c0cb875c8d3706540d287ae8baf06540d289c08bab0cc414845958b2a154423185d50c4e178c198861104be0a422eacd5b019a39a22e9c52d003d165669b80cd0baa1ac20ddc0db026902ae286823b067a02f4286866d0d36141c05f84c5098e13ec05581890376375a1b0c42b168d06ee2e98e3306c206ec28b85130aa2188c2ca41bb869e0e342eb835f0132007c06d80dd01e20a4430986270376356c0668e671961175e1a78ec506ea39e409a81bb0bae0334358cca90c7632ba2ebcd591aa506ee2ea80cd037605240c688a48bab190431f8cd08ba7153420185b886c30d3c2eb85d50a2e144c31183610ba6356a2ebce3305de020400f81fb0bae036c292851d0ba60a443168d5a8bab175423183610ba6356431f8dac86c310ac44b40ab91721ac405580a106be0d84201808105de175637f8897019a32b42ea8ca8912f354c6ab85d11aa91bfe2e98d5b0c7e19042f5860b1b59174e0668641199e174c66646b18d621bfc06680d30c82318a37fc6b10c8232240628cc08d631ac463980c5194d1ac606680d318c11a6e27684e91d8602ac2a8869b18f231840668c728d3703140698d5919810fb639983b3077e0ef4039807900f601a40f381db0a1e0fb463a41bb99e232746838cf71a0606ac29b81bb00aa161438e873b0d6202cc0e446978df21d0c38145959ab603347338d6d19a50fb61ab88df04763afc73a8595067a0fb446f832d05c639d420184010cbe375c41f8697032a069c75b89e90b3e05746b34697992210ac69e8d0d1aba332c13a80af112d165673a8ebf06ae0fb420085951bad0fb6648808d195610ac1f68199015e3adc47880d70b421a6c1f486e70dfd0fb6655889d1146224426c85a10d2e0fb2655c195034e274c75b84350b420fa434bc6f90e861a5c05980d6992332340ca81a7131d32364608b878332224a5a3c0b30b8233122cace7502ee0d3c20180990bae02fc2158595168e2e1c2e884131b212e1e2098d92968f19046d54595998633045a385d11c6633142ca801e8baf2e1c0668ca90bae32aa5c3cb871aa6355471985d1003e355c2cac0dd05de16540fd4c758a1e05dc63a4c8b84be042a35dceb30d7531e6320863f191931d61a7818909e613e427b8e611d8a34dc0698c75191618ec63c4c8b81a63b3c31e8c9098eb31d46458ecf82ba13fc45989010b4623c269bcd591b5a18fc6a941bb8aba157c69b402b835600ac10181ba9ab3190431d8d589d9b036c0884ebf80fe02da315c07f0149189e313851f0c553ade459819512f91cce11e87329d671d0c3a84ea59d4a23fc0d0888c9d4b06740d389689cf303cc75b4e759cea23fc0cc88a49ceb06540d389e683ab15dc0ea48b99cf20674446819111491cce03d873306263ab2399c3bd1d661ccc1a7807300f201ec76684b7098a131c75681891d4e027c7628ebf1cea38cc75288b89ceb01e4039807b077a1ccc7598ecd096e3ab426381891d7e027c7628ea7098a0b7c45cc2370432079c33082691d9e22e40ca89971372270c4c38e75138122e644c88e111b622e42df8435015e3312767c1a5032e229c44988a5113a0bdc7654ecd8a0e13b47564ecb8b7e3b2621a8e7a9d6701ec46f4e758846170c17e8e7a8e670ef41a7807300f201ec75985290a2a08f47648e7502ee027c189837509e606246eb80970e653b261a78ec30a0e3ab4263809f06261d3404b8dd70e660dd2761c34f09ce13a41ba4ebf812e) (ReplayFast.packedGroup 6 0x14fe12c853e9e2f019472b4f158a820d6229fc53f03793c4e0ad806c9dbf3b7c788cf0719253c3e12282949e1b39e462a804b1e1707746a14edf83d235940ac8dc703ba350c2b08e7918aa012c0f18d3103d2359476f81ad1dea087c1108d131e16336276fce7918aa009c35b829900da0e3476f8f0d1b453b7e73c8c551dbe0e4c01e8d8e9e1b39e462a856d04de3c12785c05d1d7d056673c815918a93c262068dc69e0f39e40678c549dbf39e462a838d072e0e4c76f4f0581923362781c41319b13c0673c814718a900b6016825703793bd6028827503953bc625b848e9ddf04046f54ee98982141a772c4551df53b7623f8edc9dbf36d46c785470e193b0611780bc9cf307ac7608dbc8ddf39e43778d429dab03e41878ed389ee375a760c1e71d693aee1188ebe9d6b19046b24ea38c76372a367c55f03590956346868b0d56172c0de8e8b035a072c17c825503e20c8433f86cf04f53a0e0258ef69cf3159c02a85cb1dd206b2735c0531de1399e2c98e389cc309141334e5d88c60dd272dc51d0b5d38e604081fa9c6b01447514e2789ce119a704c4e9080937f607a80e49ab300dc6abc54706e1354e1848dd69a5b15ac76b4d2b9da60722694c4c30a0d349e1b8836f0aa211a2692c4631c05347e02d83848e73016c39c4d1d87aa022a68dc3311c71346629a858499873b4464f4c8b8a9a0dc23a7ce47042d1d0e2768184871315e41c447398ada0e22108c54b04211cce2bb8eba8e5f012c6ac471982ee1cca38bc30119851c560218eb48e270c04713470d869e1c3223dc05508f51c4602a8ef488bf037464541ab8356117a383c1a71d811b9e3228e8286f713dc71a41bf835606fa0dec1ab03790d761a3835c831f05d40c741c986920dea0d6c1ad03911a9e37386a68db71c6436d46fd8e321c1a36fc7190df91a4e36f869280071c5c00146f38e2e1bca37dc72f0df51a6639786988d9b1ce436646d98e861b6233fc7430cfd1be63a186f88e1f1d3c38744b58e2612d2387c70f09691b6e38a84b48db31c4425a42d38db60b4a36bc6d905a519fe36b82d2800719fc0014cf18a4a16c2674c1771ddd32a62b98382993f015476a428d87360a32137c35104dd302e0d88ca8805714ec015465f8c8a197a33ec34f0cf91d361a78e608e7b05dc3a640e582f203920fdc1b503f50f661a983d8830705dc0c1418582ee06120c5c177031507160d881c486df0d3c1b74375869e0dd22ccc6490b311976322865c8cb7191432d438986a20e22127c1b7049d113e1aa844e8cc31914330473b860638221b8c34f06e10db61a7836c8e4f15d43934721869e3972386c3fb06e11bbe11780ba8dd7111c245412380a206b40918d531aad1b561d186ee8d3b15d470846918ae63842347c05b1bf910062a6840086b712e4245427d84fa0bba06ccd1b03ce036210bc5710c45036660586d5075a0362074c7430e19036660580e91a32012c0748d1906b6346c3488c0b08de1b5431a863b1a5634a469684890bc633c406c8ce91cce3b9468e85350052085c692854b0caa1832074c1d91a3503660a785e30daa009477b868f01b21a3434982710e7a1b7c72186eb0d3a1c84693855b0dde34740748d250a6617442c240e98aa23b7c32a84510bae094407446ef868e14d473c435b9a361a442378c0b0daa347c1a4855d009a0dec37886ef0e7a1cec375868b0c7634a477b8ce90daa18d46958ee51a3a14d4014806d09520d6a348cd1b18161b542be86350c7634ac6948d2d0bc63bfc68c81ad0abe012c7808cf1050e396c72185751a4e347c1e48413193e01747358ce902aa3bdc34986910dbe1c5c39086b7039217042c285330a6a349468e865511d20af42eb4f018daa18d4695863b1a523bfc68c804b029e3c0477b806d19d200a47728d1c9e031b5477f8d190abe1a4c34886df0e2e1bd435b8dad04e2396c2ba8d1f1de30d247784eff8aee0a1472d469580ce1a5263cc0df09a511862308c789dfb06b411081c89df70d1c1ad41cb835a072a751c1ad0abe3a8a631c57118c5075603181b3051e075277cc54b1dbd346e68d86d48d1f012477b868f02453bde0128d229de311d41bd4d1b8c82346a772c5e30aa23b92773c5770c4516462c884d29a4705440364c6f8caa16ba0a2ce9500d9048e06c81450245196624186588e4f0d44032848907110e1e1a883868dab1b54691856d1de20e341a88727070f016c1c3472798161b547738c6e8183005c06046d59a3e3bc4691839b03d6302a34fc74f0daa0b4a347c69f0e4e1a3a778cc6f1de2016c6058ee780c23b9a770c56d1dc13bc66918c6f03d23bc2116c22d01793bc60f58d1b1a3e011460581dd1a323bc4678805d1dcd3bc623a83490ace3bc477ac2751da93bce019807c98df31bc60581eb1a4511b62f1862488d711ac25c846c86e70d3c1b94ef19da20dea777c4f303093a8e13a81ca88030d3c01e840098df03240678c9f1d4e31ba2d2c1ad1d4516362c685a49ddb03640914eeb8a42148c00f4ee9843e02ea23dc34904f211ec76a8ed19da21bca773c0c9193d1006201837087ef10041fb84d29dc3151c770465988fa134a2b1c12d02d90a36026856285130a2414682ee842316bc2d9865904213b9623182610c213a8e2b28ea29dc7163c2d94ee18762162a735c1631cd53b7e2f186550c15))) (q (ReplayFast.packedGroup 6 0x243c0c389c69e03154c2a786608ccb3d1c3da89b70616197c27a865d0bde166c7ad86a312ea26242e181f11d761ed44db8f5d068a0cb44d486190cca1d443aa85e11be63c0406282289ebb1ed44db829d057e0ae4159889b133226a430c82430cca1d44365815304b53d6e11d89b69e8f1ed47ad89c91e8e26da7adcf5b138f12844e34f5b8f6a26dc18581a1121e061c0d3889a9e9307c41054f01868a0cbc7a4820a8f6b1a8c780819f027e06a448789c909da386415487b49eb3168c27086529eaf0c5c33c4f5588563d4e2cf89c49ea3138473e47b592ea0bd43da4f4f862e061a7a6c2f51e761b8c19b82cb0592082c12d86cd0d793cee2f086cb1e753d260f889888a1713ec2854f3b84160b3c12d4f378a963b8a4e2c31f1e751ee619b86e11bc23cb2351cf491e023d2479b813f0d46067c0d4890f139213b470c82f3053a1ed618f86e513951a8e79b86a3139a0c547a489cb027e1ee43da819f0352243c4e4873509da3cac4e38e191bae0bcc15485f901ce0c7c19b86e10dc6378436086cb04b60b3c1208243135204a43a589890b7e089433281c70c2a0a5a3a5c1d30ba91a8e79b813f1e920bdc0cf81a9121e2724189809f0e6a13b44e289c71c32375c27085f505523954073874b0d461a1c16483369e97185c18f86669e933cdc11e89b69e8f19b47864f37832a08f40cb88d9157e3cdc276809f0e6a2aec7998f45892e2af27a1c32b1e593d0639f8de11e7f0cac6f84f2f8c2a3cba79ec54d06e51d2636d87489c3b0bdc70e864e9c2b13b470a4f3b8b7a393a36fc6df07c93cae276873d1bae00e404b80eb003d2afe0cc8abe8d470bf4795427b8646048430d818f04f61b443514f398aa20dc279bc19112913cd62768dd68d070c8c321c6190cce1a0c3214f3389f63cc621e85069e5f04b424740e588920392796c6170ccd3cae12d86cd0e8a193a794c2bf00de05b2793c51109f2086433c4f2581f209aa791c44709192b9e0cc8ae69e4306444ad4f1f9a521022788c5bf1c9d3c3621e850c9e17137c72a4f0780ca20fa727ce4f0cd13c060cb81a511353aee194832b13113ad62ba838288f302d42e184190e061c242f886d90d4e1d540c784790cd53a5638284149d270f3c70d4e798b8619a270dc6690e0a10626e5c4df0bea193a1f5c3cf07d51cee2fa873a9b7b041c6eb4db58b8624da4b6c5a312d9368e409864e8d071a0c3a94d659026344a6a1c4ed1aa534c630e86669a270c9430c866699eb13042324cd989f61422649c4e70a11315619286191c363952363c6c70e11303e2ba83868dbf1b7c3a44c0188d211945ffc04119152f462a5860d0e7314942d7453d8be2105a1dcc4ed0b0109f62768eb084e701941c24233865a0ad41a24231866209f411a4053846208cc02a805317fd08ce1188c0f00a23002118c0490096013467a41ff80960e6c2b3806d1d2607220c0c161037505661dc873880bf00e408981770302134a010c0211b6a017c118853d1b4605642b38f0a82b307fc68980211b6a08c429e8da300be07740f481591a86359434585cb0e2107fe62a8cd9046600846da82310a7a368c6de805f015a16ec5e8805d02b21a3434586ab0b963a2c0de82f903ba07a475d8d431aca324c64f81ad04a607fc1398e94872f37cc1144159872e08cc02f81e902b2359262ac2310042017c2b485310b150e5e0108db5046214f46d1805f0ad239e41cb8c5499b334c4010823100be15247424231871a36f41188f230467017c73c8c55004e078c698423180be08c41d88da30d16172c66c8dbd1b6a008410f82331a86363e2b381ac8e171c3c249c70b08ad08c602f8589071a00842b48db51cf231546c78029046207a40f18d651a6215042e4852502b21a342f986ab1df614fc0de84510926372a0accdbd1cf231540ac806c9b7b3c3402f46cf81ba093a02fcdbd1d6a017c0ef8d3081830174060813c80bf36f46da80ad004216ec73c8c5517a2009c7838da3009a0e74788805f1a861b3c780806c8d9f14dc013868d0d161aac2e581ab037a1b3c17c81f11e413c066da805d1e02344a788cf111b6a3aec0104f079b6a00840308f071e3d3c8e73c8f1318a93c862af804b0d9e072c12183211d293c7e75d8c929d2b19fc36182288a7b01843484145828a14f236ac0251dee3a5436a4f098be212d2782c21f01793c0e29286109dbf1a7c35c820a9b6b39e47828c548d2715543494397872e0e4c6da8a031b1d3a8e2f3824e9b9f00f41b74485890a1b126e3c55500860dd2691c02900d933b606f844e99b302fc01047158a4a1454308469380860dca010cf111dbe36f473c8c55075a00846d186931cf2032462a46ef84421b3a349ccd900c23a9a010c693004200f401d80391b1e34c43778cec8deb050c03646ef9cf2315402686ef0532348a377cedf1b7a373c29a86b70d5e00b40d58d6503fa0d0c11f81d9043e1b3c6a146939b8e3c0c6e38edf1b7a156c73c8c5500fe3c246da86930dde009c01480251a62363c67683fb1d561c5402e8e6b1a251bbe349807f1cf231540268dc71dbe36f42ad815b1cd601b4689868b00ba1bba349cf091b6a39e462a804d0dea1a4c7898edf1b7a39e462a8027005200946988d8f19da15541fd837508c63a8a78ec54707761c32692c0411a491c3601e870c9e370fac78cc6fb0969) (q (ReplayFast.packedGroup 6 0x2b8e2e68e8a9587103c5de8ac302752af601e8abc958710345dd839d07222c845cf8031157b0fec754440f881a2eec72c81eb175e2c8420781eb16422cf41e880c31695103e78e8b9f072604ea206c40d1696103c5738abd167a00f457183b300b62b0a571c40d15c62d2a631c17902f606cc033801e87630ec47424ae98062028a573c41d097e1344202840d16962af459e8ea900622b8e0658b20881b2b8c2064a97952e3a2a206ce9b175e10345e54ae3957a2cf420e8ae302f60184572c237016d2b8e2688177097e05ec05380a1007a1012570c17702f6084c0504abd957a03445904abd818e2af45a5440f881e2eba561ca4b1c212afe2998584957b015c1e84abb89ca0c0c32841ff829e11d40ff4ab995760e8c55c4abb972e0e645cd4ab9871e2eaa537c54d006e0ef45374aa582f205ec1a78037003d2a7e2de8e5e8e471c8c2d84a978b9a06b251ec03f1479072602681c8950309940894285850a18922e9c17902f614ac2e94a6f87f20dc2533c04d02be01b2525c17902f63baa501c5691405050e02481431dd91b9e27883110dcd09ee0d4827a949315342a58464948f144401c8948947b099438b460589b20faa2ffc5ff0c0a14ba153c1f101660a9a46cc51f0a261842169c3cb078a15b436242a78652170c6fb420d8aa234941b9809d0315082610682c5041109ee0d08199121904ee13d82d302760a9c0ca88d8946f17dc6e64a1d862e1972442c32b110904ee16982a70276065c55f4a0b89f23d5a4a4c4f91291262670782668e2f154c0e2423189f208c2351c0fb19d11a3e1878988827704ec16982a70d461c5c13d868e9283167c4cc468f9416256453782f90656250456185f7143a1cfc6f08d130cce2a5c30a86170d1e2af250ec64d0b3e2b024a0c4ed062e061c4a08cd1157a125c55d4a1b8b7a37424a0c511062e250421e4a19839a0a5a50bc4ed0a11281630a829293f703ec23349ed825605b2347c12d092205b4347829692b7168421089c482770a9c169813b0e2e25662768e16846303e44a4413b85a60a9c351813b032e08c24a4c3171bad1d1618b87450a2108c653784eb0e2e0c5c6eb818701ee2aec1188cd11e8908c656083170a22250455c841d09d60cac2fc8dd701ce02340bb8a0b05f2191414e862b014a16840408e4f1e223cec2dd8a3d0ea208c43338619152d25060fa874587fa197a09dc2b7027509ee0cb82a682770b4c15386a3032e04ec5058a6f152e090c1918ac11586167c18084ed053a05d42fb8e870e7e1d143a3869f0d9a1cb40f781f104b62d1c51e80e7083a375c2ed82d50b760764056827b157a24ee27d831d8ce214220ecc1d9046904ee09d8a6f15862a5c4a484e518a904ee0c9831d027624944ac893b1c3e256a474c243107b02c413d47178322065c4a4466b815e170c502466589d623a21bdc5c31bea19aa169c6a3054e19944a08a1b05a60dea36bc1f10e2d0dee5738a81060a064470a895885a72b9c169832b0cda2ba441e884105f20afc0ba833d068208ec525819103e2256445d871702ee061c27683b915462b845728dd706f6026478580eb003e1cfc09481d10d3e090414842d395ce0be40ba823b14960644057832703e22564184818709da0ee41198ae51bae023455180e704863b7c34f82d30dae166c36486a51be626dc0c7822315d209d42fd825a92830a9c35189410332286411d8a4912af0c9c0f880af0b7e27ea4a0c2a70cca1a8c4f6894112ae1a8c153866513da0c042cf82a713330cac058842b1331255e4e489571e412726185866d0465255e18482330cda08ec1958a4d139207c42df80af1be9250615386a30cca27b44ab819112820c240c384ed0772375c54f808d01f2299c50b8a1d15491b060578f4904521b0435c4a1d8cda26dc50a88ac942f0be42cf84df0ca21d1c35f8f49047628da4abc5bd12ad28561fe850c92af1a8c153866513da28540588956936f0c2c33c49578322255c3a889c692af379450b84fb136e135427684e909d6256c73e8956936f0cac28485070cda10744e38e4f0eaa167c39689b6942f226c11d8a46942b0a9c351866513da07c40578a05865627ee1148df30eaa271a4f6c191124a0c240c384ed1bae285407c89fb143a08cc5718a05065e27b405785bf1136336450b489b8656187444d4a1d8cda28747a08f0a95c70afc1a249cd860a0aec1a249cb8eaa3cfa4e4c9a91499271e1958668936f10740fa85db0b422b8a4d4c3271bdd26662de8ddf1be1262607c8182921f16742188e4e91d702d4363c2290d8e1062456c66d0cba19e43dac54b1e0616ca332c2a70d461ed43328195115923a6336867891cf138432848e58bc2082a45dc61904863b1c33348ad915a066447348ad915a0c2427683b9117623ac33686790a1a23261fe843c91770ee4046830909da0c042cf88c90e8e1afc7a4823b117523263268dcb0bee23946de88c88ccb1994153489b824219ac442cde3031d1ed64748195054d19960ca819111090a9e15389ca872f139c66c42a78f6a26dc11d86a312ea26240f882a7139a167c75d85bf0cd20bfe7278755019a0e5a153c7b5136e1a8c4ba830b0cca0be417f8999121e13e470c82b9047626240d389c90cda19e41a285c3065a26a415386191ad6318c6b746658f6a26dc332866d1392069c44d830b0342) (ReplayFast.packedGroup 6 0x197c4ae4f5b8ea227ea6b5c329064a28e268dc1cd1a35292e1258a4a8e47152c3914bbb97761d1a115c5bf1ad5089e11582cb044d3d66289860c9eaf15143064f47876e12327a2c13d02d1030e6398c1b0186329a7a0c31f1be13cee002810c9e57003c00280a49e4f0c4430384f10cc13c9630c8e408e370dac084871a9e4316f4215859f1c9d28865108af69e2b168c57b4f13864a3a6a788c35f0e353c0e2a585b08c5315dc3144eff8602167c3898cab0c99015e02b8ea68a9f153c2d84e9b8b7a3a6a729c42b1ca53bee28e85b097a7191c5e94e6389de398a72fce5f14393bde2f18e490c153bb62d08e5c9dd7071c1484ee58b3e16fc5e648499092213400f4edb9bca372a768c2670aa609aa363c3290166170c21183cf0d8d194e180820b1956194a5accb5905be273275dc5ef0c993a8e019810c9d4316fc1948e9b8856393a5bdc1f1065216fc6fb85bf03e22dec6f089fa96f7167c35c872916f538a61948e289cf30ca473c4e838b7e0ca47414e87865216fc1144e83845237cc3aa89fa9cfb13bc2024b7b8e26031c2ed4b0786022c1c6558b7a9cd715d4312467b8cf601b2732c4cb097a119a068c0d117d9397e13089489cbb10d45b24e2f89f2252413086609c0313e428882190cc11d2e094874a86430c847004d6f8c3235ba711c2450521387e30582689c3301640994e158ad61892707c4371beb160c2ee4def889e134a6f3c6a50eae2a0209cc0590271377e17b864e9b7b0ac40aa4d8f897212322efc5830bbd35b6095837f0921102e25c84c9081535661f18d48840f167c0f8820695db2bb45304c63888e3332081c60b04d503c60788103003d2eee0488c62975f13bc5dd4aed815e279a510c8e714422ebc5764d3190d621bc2974d2d8b3e2882695c4e10b46024c7a88ce98e8e318e37d83ea95db2bb47a88a2283f70f4c1ea81fa9817375c7588039014918ae7588dd7007218aa05dc40d0a5e006c05d4bd384920bba0fbc2ef1c6607dc2974bcf807a0dd25e5c5cd03792ef62f4852e97770d7c2024baf89be388a1f5c42307d52dee2d18b7a973f10ac2ed4ae7861e2b9a5c5c59d086a379c473c59d11cd2dee049820a96db03e4187818a96cb0ca47884643864a190a16dc4f505b507261c881c88ab7159c2ad4abf8abe2afa533c39b14cd08362a8820c93f70ca46f743b18a8e0ec2302c44713f5107e20f860496b30c3c7924b4b862a3c9a59ec3ad1d051bbe02586ee96670c946984b21805e3c5202ac0551b1d2c261d28eda890b15cc242418180b20602583c3011eb12b9e2798dbc95c318d46b64ac38612061a10dc54f0435037612f80dc8dab154436a46658616199250ec4f914390e261df8d5880cf019c1c44abd8086302a16dc64507f20fbc16d8678952f3ac452380a495030cac3334a4b839a1752106c36d09ee08323cbc3131e5514d6187818687ff0bdc6e5421b8076086c0e243f587ea0ffc26941c9805214d42ae879700da1a3434585f31d1a3bec24b81c88f2f157401485350952127c6958efa8f1f0b1c25a40dd81ba3a8a36ac0411cb9156e7358ed11de911460028e10881f00bc2a08e8a881b005475043599c5e1aba016c541005909561a1867083cb08641fe80a682e303240678b3282cf2c240628b0682ab04b40b5406182ee01843d9819f0f0501860c881970f1d011e3cb81910f9100d61cc813a804701842068bbb008e2c841db8baf07822ef42ae838d02f2008c3748e8d1cd618d45b28bd30c8201645c5828702ca04ca011c061081a2eec0238b2107822ef40118b9f006a2db42a0802f071a05e40bb8efb1dca11445ac8033021a059c12a4047808e2ebc0268023173e00d45b6802f00c20e3426384cd02aa2d94246814f00da0184034804700460f1c5d78b9f071a1a3434585f31d1a3b6c1468bcf1a5a2f4a0aac0c9169601741e8404780462e7c01a8b6d005e01841c680471e2605545ac803516da10345dd8061076a2ef40118b9f0a8200bc1c682ed09a205e426384cd0d1a17cc3558efb06b206f40d5845104a2017c0498b3c82ab10345dd8061076a2ef40118b9f071a1b54023c045008e156a01ac155006a2c8401d80cf167905560aa81e3177905560aa8b2103ca09520aac0cf15c22cf2011c40d17762b0c2068bbb00c20ef4590840f16b205540b88b6d02f605e47328023075e2ebc02683bb177a15741c6806d0d16172c74681c91cd611bc5b2806316f6327c13881df02de04da207c17116da010c2068bbb00c20eec5de817902ee18ec5e78463150105c62068bbb00c20ef4590802302e22d64020840d177601841de8b2100460eec5de840f0c762f3a207c17116b210345dd806107762ef40bc817708c6044c13082558c822e2a0b8c40d177601841de8b2107762ef429b83af175e01342ae838d02e23bdc345863b0c8218d47468bcf17162f4c0e48e6b08de095477f8b7a80c3103c09d8a4b1696018402b8a969497292c5cf840d17762af40628b3c95872af459e4a97975e0e6c5904a4b8276292c1d28b209497103c02d838f175d103e2078b3d07a203145a5455b87a22d2a207c40f177a10345dd8abd173e156c0188b21074e04ea2adc40f177a10345dd8ac3175e1a445e5855b06a22af45cf853502f205dc0bd8a4b0142318c00f826f03fa2dec0d88b4b16da013c110802f152d)))) (q (q (ReplayFast.packedGroup 6 0xd12664c46509821422659c66d0cb929262738dea8b2329242d786490b211b9618f86e497eb0a7c19b4bdf8ada0e0a5ebc2f305521b725e7c1f11d8e27ea5dec32b031d0c5618a8e00839301340e44a67804e299a3a0c3230e81239615b88e4890b01942424b59804e0362456c4eb115922ee19288ba88f30cac23c4b0784d23494133410d802e0432054c00f000a02a2582c0d5019a2fd2576cc4701923322031c06303752b262bc852e92bb13e44a482651555100e201895c95570c443304a6385be0b541344a4b802e002405240df81be0432390c4f90cc10c36224830c81e303c46eb426d8e420db433e855104d928e627c851100fe2a5a2dbc54b1d6616da51ac5450a9209a2516c54706e528861888e2e94231264503c4a113b1092612382e9049237ba4f9c4f7080926fe23384690c120dc24d8c1b1036607b24d0c2bd020237524c4c09112090c361238dfc83ef0c340fb49759ab235524b5c6d504d125a62a6836c92bb15345e74951861a26224a2c093011e244249ec51f0a26182a48bc1b1036e245a49ac4ab0942227a48bc52d0a36387a46ac975094a25e2466c6d712e509ae27e88de820709ac2f18ed102051ee6008800502251d06090818e8bbf10b42ef46dd863e1ee2366c52b0a32184235dcf490d7627ea361ca1d1e6e282a360c4f10c06197235ec2430cfd1ae60cb89a083a704a40e982968d43061c308469f8aa61832302c4f30c09197e66a8641196502ee05b80ba8ca7017409a428b8f9a065c413409b813603dc0c140e1851603822e7c0311d550c86003800501710a867158bbd09a503860708228849f2b6c0cf8968845317ac127420981663af2069c0d30542282c2cd8209063e065c74d89e68413034c1048b4b0541082606982a104122b6c5088317045226fc17fc32b1d350a8610486c88453166c2d0865f1591082611e823b01a60bfc2888a1d061608a4119894901ba282c0bb86451cce0bbc19c80d3061608a41198d6b05fe14440468a0b0b3628741188ac304120c8446c846d0b9e27fc1508a348b9f0a8c6b74321940e28e453589b10b7e07c417c86c085ff034c114820904760c2c17f832104661d0446a82a183e216fc19282a08643166c4ae85a10cbe06444e942ff925a06444be422981a608a45a5850e8457166c74d422981a60824115823b0a2202344a480e71416166c50e85ef05fe397c3618eb7119a0ca411482b30d7108ae11d80d30d42082417f869f05660ae42df832903e2194c11586190642090c17c87590dba2f5c2e78bde85ff0c2c1a28319065a0cbc361850f0d7216fc5058b4b0b363adc0f882a185fe0c82114c1f104860be476f8f4902ea1af445186cd05410826069830b1cea08cc5598325057e0c2c1198ab3068a0cbc39b89e714c2282c5a58511046205d42cd8a2b011a2a4c0f882f904863b7a103c32b0b3a3a6a069c0d3040e2b740cb89e8840f081c06982090d92027c114819705ee274c2de8ec88453082406986c9013e081c4df8ac9065610d47b082288413034c1038209032e0c7c790897c830b13dc07b818491cb049452546c98d92067c0cb89168d9325440c889be845316f47494209942208242cf85bd08560b2c2ed8ddd0e560314111c5e10e2508267908a10840f034c56d819713cd034e11e86c9057e1b2411180d3145a27a40c8832b12d60c241198345065e298c2df81f1015e08a46f987551ecd034e364822301a625f40c8832b125a0c24561834514460cbc4f985bf015e27ec3a887551bca37cc785822913fe0b1476a8ec91441034e3648223040e034c19789cd068a268418488e481a7167c180893506120d1416f80d3146a03e43478b5904ce023475d81b904111d064a281911361081e103822306021b2411d8d6b126a2b0c3a080d314aa35947854741936228e455580af0e8124d618080d311a9081e364832d046627341848207134223960c8893c841332ac10442078d9208cc18482230b3e08ec10388d5931e064449a46c984463adc46a86c8919b26840ca88cc91ab0c04069823b0d851b26480819513d11b0e4c7819511811ae64d8819511a9094e472872a845723340ce893c81a716fc2cf8e290d721ca47a480d30bb5081e194822b040e3d6a115c22b04a6359a350c8b3033a24b234fc935033a2302329c945033a2352111c23d160a28ac39b83091cea0afc561823b04662bec5308aed156635ac4f384df03e2088c549868f16b23b5404685ef1a5a194a111c17503e20c042fd8243160e1a7c33f8af70d921a8436184f7031e088c6eb82751ca119362cf864c9e2b0bcc12d4185813a0612747c5751d1d19fe0f882f90cfd19362fb864c9d7b170c20c4e5181ce096a150c2a104b512c619682b30689081e2cf83011bca081c258865084a739442c78ebc840f07c418085e10cfe094c1034d2d9e2a16746964f159e2a28aa6fac72d1be93de62a88610816f006400980b69dd70b3c1208eeb04453dde28a860c8bcf179c3064f758072042a2f6c5ed089a093a7b9c24d05253dc629185290b892ad600b800901452aae55a8f0b155510661e7842308313dbe2e185bd14c13db62ce8e5c9ed7092c14a4f698abe072a7b3ca63156a0c845824f6588561052397c39b0ace1cba7b1c38d08813d8605889be9ebf15b42974f5d8bc6236431246c783e21b1a4aec59b0b42) (q (ReplayFast.packedGroup 6 0x28f21aac65106a20d3c1aa81f50b910d563288351069e0d542e4c3c302750d5633685270a3216bc290841d0a02140c1aa863d02ee008c54f87df047217241a987a18fa606443d04a9f883a21ec3ec885486ab140c280866d0ece0d523efc7df10a2168c3f447df8b3a167c3ef4355883a149c28c85af0a42005400d85c5017214cc1a987d301622d0c3208b4886a7006c00a80b906a60d543ec87bf01622a7a3ecc59d0fb22b261e785bd06562ae60588e1a8a6714cc5df47678ece28f6328813a8ecf0d441a781e7078d1c7627d848c8ca32c2c3288ac9069e0d4438e8ab916161d9c1cc8b9d0c7a3d8a3b3c38d15922c2c1a78351172e2e643b38b0b0ca319440f58a3c96170e7c1d1838f159219441c68351069e07ac55c8bad0ece3642564c651069e07ac564838f07323632564c351069e35f41d18da0957f067c0cb8782947b0d441a78a3d1ae60ea46b84a3d87320e546bf484d8ac23bd23b3c63d088119461a783510ca21bd438ec38d0c651bd61cd83ad074a35ca377c38f0732309a369c5270a4214642958d31109a167443a46518a3214841c683510da60e3c32846d38a3214841c6834f06a2308c1cc858b184d1a7e1d18c348ca30e8c2c58c348c7b0d4c1aa85010a06134a319c5210a32162a317c4e50dbe2aea2c2c5130a3a16ca29bc5370b0918b6180859f09b619422f9c4671e7211a22bdc4eb196515de23a8b688ae707d4284455f972a15663208bc8873b077c1ce4555898a132c2458b0b165a2c5c13b847315410e761ce8bc28a6719045c6447b8766347a209c64504a90e7631f8b88850b191c2bb828487270e4c58b83ab17510e4e1cd839516350aae58f839b1759085635a86d3032e0aaa109c3a9072a2eb20efc6410c762e4203fc6490c8e0d44564400183ae0002021c6471dcd00060ef8000804b191c735400183c6010c01280010c92191c0d8807f04260d442978553178608542448622842b18cc5e2421383c6010c03f8e0116f207845d68393042a06b632386230c4a11bc13881c280ff06b402181e30002148428982150aea15c43168bc1175a00ec10981c500fe104c5a4407f842600ec16e84bd0362017403f80f10ecd085602181e3004a07fe31c8bc4839308f433841c39986159a0d6c04303c2078c58f41458c92191c1a88f5e80871904012c00103c22c3c5b98025170638040a28b850ada15cc5c48b8f08f638042b98b8f0ada2e240328043069e06c40d6871d0e3e172c14c86ef16862cf45aa80db003e01fc0e441ad9c0215b45c483ad035905160a281e3171105160128b831c0215640f08b0f16e600040e18144835b2afc10a4145873a192432281ad157e05145c641ad80961c742e581ad043e02fc5c784131686017475f81c9819e2cda0e1c5f3171a17445c785711bd500960128b8503c62e240f081c9161d0096324864703620d440128b890a923d7a012cb73000207845878025172615941a883a7038615cc5c781ff1a3211ee2e882158be62e320ffc04b0e3e0a640ad857a8387192432381b10a5e070c23d40258c8e12242ba86228003078417182e90522078c0008b0f16e62e245b0804b0abe08545c98533004a2e0c0ff871f0532053c2bd41ff8c8e34642f98e430c7a2e32012c1e1161e078c5c486470c8a18ec5c8802503821a7a012c4c503620d3c25e8649099e0bb42aa8e8f170a28f45aa802503fd14ce1d3839d17062e142ba8e00842b07840008b0f16e6012c5b081e3171239a435b8299042a0eb43178b91147a2d5401286f488f7191c322862f0d3e2e4210ac1e300022e240f08b0f042a2e341d6853316e62d8473485cb0e3a18542af847b0b0a153c31ec5d1171d000631c80008c5b033c59d45f38c9219140a2454f8c923a7a0a2c2150a9d00060f182e905c60a440f08647000205147358b2c828b0d4432484cf05da131425e81b1028a2de45af8b7f009205342ba8e8f1c02154c5ba8b7d0be615ea0a2c04b028a15d45e28b671c6a053435b8299075a18f22bdc3a71a45051602583510c92191c0d88e010a5e154c0a28e2f0c5a191c26284cb0c4a123a0a2c57b16c62e745e1814d005205122f9c68d0be62c222bdc3ad00a70e945ce400183c60ba4171829103c215ec7008b1300a6191c0008625165900065a0800116692d06323862516cd000613a814d00021c4471a8bac8003191c35a86b71a7a0a64000806d08de00a43168ba4966b191c714457b83c2014c0f182e905c60a442ac857b16f22c2c5af8b7716fe0e7459a868b1d1a3b1259ac14d073a033c0368b35004a084c5a98a3d1bf915ee0f0805303c615ec2b88bc5165a2d9c5d9839d1c6a053435b82990c7b033c036863d168200945ed8213147a2d722bdc1e305d20b8c148857b098a132c728447b96e62d845c2847b17252c4e7338b1307362e62733c38f074a2c5a70ac6471c29394624686269c5f18f45ed46c984f61b2231bcb950c6e2f82714c62516fd387e28986229c03192432381b1069e15542974dfd8c7a2df26f7c6411bd718d45c94393975a2e741c98b1e9bbb1a4c21d8dc68b9b17342074cb3861632ca664c4e7199137562a88a489adf120c75a45678ace3a726b5c2591b0906fe01781be9ab3068448c488d89f63c8a04ac8f3116a02544464d2d89de11922bfc0111e750d76017853f0afe0d7266ac30514c6) (ReplayFast.packedGroup 6 0x12f4174817f02c2099c5ab850704ae13fc53f82130e4e2f140ed8b79052609dc535417f898a04ec0248159177200045b58b8905ba12f4174817f173a141c0b584ff1a4a09a45e18259086e2a4a0bfc39f177105660008b6b17120b74174817f0a9e2f040e1815904d2099c692816103b62e745b18b790a8200bc2b08bcb1de9070e2a78bc100b600045b58b890c920b8c32282e904b2095c5e18b571a4a05845ce81db16c60a445bc82750ac23bd435986ab081e07f47818bbf00562cec0e1818d1d4e2d220e1c9b30b3e26d20acc2dd097a132c0e1816116ae375c0ac8b9d08ce11542de8a8a838704fc5c482e305d22d8c0ed829116f209d42b08ef5042a26520bfcbad00022dac5c482dd097a0ba426581c302c2099c5ab8dd704ae05645ce8467071e115453e415996ae00045b582eb05ba00dc5378159177e0fec59d821d02fe080c48f41c3975a00045b58b8905ba131417182e909962d8c246816b027611d41c781db173a0a445bc8d2504ea09a45e1825914d106b606480cf16922cec13785130e1901262098048835702c44b74159897a132c693407f8b8616f452e40678ad6188a024c049179207a403f4049853201245da839900fe0a145c081ad0a26019c3138271050e15dc0e1406780922ed40ac8bd9073200045b8855d00fe11bc2b381e700ce009c598415980922ed432384c5099605645c087330531056614c83990ae1019e0008b710c92191437886f30d561c7c0d5853703fa17442d88bd4809301245f084c505c60ba4265828f174e0a545b4848f08ee019c5c0829b04f22a841d183a517920564598429580922f8431a8f1717910a3e024828f0ada0a5214cc63517c10a5614a8be0851f01245f0828f052b18d45e4428f8c92191c2a3840d1c21012609d8049179215d434e86490c8e016c2068b310a8e0e945d340498aea01241c38b3080931c9c5b4807f00022dc40138049029e0eb4036868b0b960a140128b8104e23da203fc07f172a157c70a863917c101fe2af829903660a3c5da807f172a00045b885591662009c2a2854717ba2e9c29f86af0dda2c22147c299051e07745e4428f86ee0a6432384c505c60ba4265828f0e660a52147c299051e18da14cc271172a00045b8855916620b8c1748b8105260a443938bb5193e1adc14c8a668ab32e540f585588ae315c40d64651888e119231ec4031ef21982030c0091ab900766f08f4a803717d46e6400d803a018400d800c85170cb414545c9855a39ba145c2ad1e1d00761458061003a0032145c061001a0a2c561819909421f12295c329179d0a2e030828b001905960b284908a4f0ca42e180b31c3514666e186351ba5106616188e6803706a400d428b834206643c1401d8332069c3b0401b83321eca00ac2ad06890036145882708321e6c31e8ac310b6149c28c801d002a003400d886f0b92212421a865f10ea14ac2d786d30ca1197e145882708321e6c31e8ac30612006c27c8231152e1b3418a45c990de0a2c41384190f3618f456183090b4e3b5404f84f7011a200436687e705f2197c43a86610b361aec2e4465f90de0a2c41384190f36027c3f3863d1586216c76a88010bf2169c0468eff03e21722295c5190a561834573860a8ca317d421f8db28c7b1dcc0ca87cc8c67183451b428b866a0a2a2e4c23b0fe1062e18b818a8b8b239c2ce87470df60fa2290c67501a510660c887cc851b0914156832d0521059e263850880c319a4146864500c218cc1e0843b0832059c334863308760a34275801b0f420c5c5a58c0a88330a3432286690c6610ec0b3800d0036106400d80150172149c29085c50b7a11e623c8be70192319a23cc0cf018a2fc220cc0a51696028a0b3c015001a18f4754816686a70f3c211847886a303140648be4869f2fbc0678c6482cf0f440b88166851b0a3443d865110820d441a78419078a0d4c21d85c310a21fcc69587e90472197a20cc28d0ca2210420c807b0ef110660ca87d286a70a3443d86511082149c29085c506a200541a7801b078a10ec4288d2b0fd2072462d80c915ca3382146c5270a421714030857d0ca219a420e85c9051a210c42a83c10b7a10641a98b25164e18f220ccc5b06a703242ee84190dfa1cc2146c01b0ca2018429385210b8a19a42e485190b5e1ba400a813b01720f0420e85bd0f7e14041a9828d004638aa3dfcc5b01923382374c00d003613b428185bd1b92167441a83c118b6028c0678c98851b000420e857d0ca20d441a785bd17622e8c5e68b6f0b3a2c840f586e91c822c9c746828c8b9317243344767816210ac662466986a20d3c31983c503d60182319c63300c10d5627d848a80c328f41aa85270a320d441a783c3087601842d7865f0cd22064419859d0046149c29085c50b7a37245e6863c8cd310ec20e8669153e2712334c19705ee16f476487be80c30d54030865f905a065c3e940618b7a149c1a78351078614842e28645083a0d5400a801b00c218f405c8ce10cbe02c43d9465f863e2afc3348a0b0eaa166c712435580360d5400a87670fbe02e429385190fb21994185859b0b660d1411c83190cbe3a6c3e980af0fe51f663ef801b06aa00542868767017210743ec4b0b992a031466d47d98a4e14642d78b0b0cbe2c5c3ec80b10fa52c5e05887be9617359c3208dbe8fbf0d5428685c98876))) (q (ReplayFast.packedGroup 6 0x146c29485b10a5a065c0d283330c1a149c6e64333861e1d7205cc00b097d00662c181f480271574005c04700260c1c18483410476146c29485b10016006405085230a5a02ec2b38b0a8027011c29485230a360ccc009823b017238cc2e3823d0b621ea477287a68173011c294851b0172008c11e85b08173004c2cf823d0f4d004e29b83330026006405c81b3036a155229fc1770ace008a29bc333008e14a4291851b0a5a02ec29b85290a46171c05781910a7e38cc0bb869d169914fe2df8b4e8a6f14dc0cc87ee8a6f06440ca87870ec605dc6a1866901f61a8471984550a7e2d42199c52d0a3614a4291832f01760ccc19e8047047a16c429b87a90f4e16fc2cf8dc88a6f14dc3ed86fd8602250229bc0af0b7e3382187c30f01f214dc34746f38552387227ac4f50cc11bc603286c48ddf083c05246ed8a4a16ca374c43b1cf91b8e18b87208dc30ad4313428f89ee0a3a369c39b0ddd1b36273850a8b930cb42e4465189ce19420dfc541037d1b0614c894685930b24775468b861622b2006c30f0019092617382488c9b0be4326437b86520dea321c4010315153e2248466897f011c33843338a52148c75740b78b7e3742023c047016e1aba14fc29f04863c52023c0b7008e153c25f832f063213e4185851b0a5a06640d387a90f9e1d742df8439030e08c4727859b066512fe19e80d2808f02dc02381a103321dfa199c6110cc102de05b83350d3602dc36089590c8602dc36083170d4212fc2a78335066614a429185c7030e0aa40cb87cf0f521f042df85f9056e35a225fc6c10a9e0cc405b86c112b20c5c0c38643097e065c3e04643832e1eaa25fc0b70d82256425f83170d4213ac330859b1292039c288808d0bf2065c7a683150f4d02de360854f06320c5c27586cd0cda20a43708959030e1a843fc881b0cc217e42cd87af016e0cc440382a30486190c41e8583103e04ec668843b0d1502de3d785290a461fb405b85c70da602bc66e46e18d9a19b434d46cd8d820c5c50e86a10d361b0450e83170a9e0cbc19c86a10d9a1b843d481950ec51b8629485230b8e02dc1b085a58b4a1dd2350c51b0a5a256435046cd8a46146c00580130d9a10ec2c5807d13611b4e41485bf0fd91b36294851b0cca08f42d946c19ee2004c00c80b9036606d43608235065e1572360c55d0cca166c1a882ff1d421ea2357c6af0f5e06a43e446af8332065c411469d8f0e16fc3ce468b905220542de84211c9d19a615d8668897f0aa415287f682cf12fc0b34669836e06c41338101122d197e30784e719e9062e27c818a8c6f170c05a889a8c3720143ea880d0fea180e17c824302ea14aa293c5f70f55115629385f708a917fe0a9815b02ba2fe22d2c1950f9d16560a9815b02962fda2b8c815034a1daa2aec55d0ae21eba2bbc4e91e3d15c60cf877e8acf159c0c887d50b3e1e9a2b3c7a30b3e1e121a8c7cf03221e721a7c351069d156e0ba855a8abf10ec282455d832e06443c542ab89ba0aaa2adc3cf1e35156621d850c8aab3dc411a454f82ee191418b8e328a7f02cc05887a88a6f002c00c80a11da60292297c7650bee1dea293c8050bf2218216ac2d5052111562fa87fa881f0c24719440d8c0e3bba203c6390c62358a1c9c6ef18450d4e007800501450c8e09082a30c360c8c70642d189be1b6214dc09f047d0a664d98299032e2a6a14cc2d115660a6c5618aad092e2ac427d829885a306644d942ab82ea0d4a14cc2990537235c0ca89b285332ab4276850705322aa421d84a515450a66276829b12b229b40bb85070a120f3c14c8a0905f234ac55b8645062e19b452385111292061c54d8e7301ce2ab418f84d3055217e426e8443066e1b84371870f0d960b4478a42998532149c51d4299853208e454d429b883a141a14cc1971365072e27d8a16804f009c0258ae3039501de03b8071003d0a565828aec851f0d8c04e8406850b13ec37540f1807a100c1ba85510cc1003600680f083ef00340fb4277801a1b0213ac00d0f2d095e0068724842b00342ff4105801a0412109c00d0c050456006811483870034297401f801a007a0d6ce110a3a0f620bfc66f01a5057e01b836e8293191c26284cb0e6637ba029c81315010126607848c80130024024814900a505662dc85d708cd052617480010c8e0b7432286410292099c2ca800105d20b7413384bd0c8a132c23385b8829334945c18139874604ea029c04903be002600481eb001201240298b0f0002191c16e82e30c8a0ba40ee813916563d5c70282670ad615b469282931626155209cc63f161d014e09d800900a62c4c1c98f1d0736033c59c4053801215b4770826f074a03245a2402d82be1cba012c9d7060225da004c00902762c7c1558053035a0eac5dc40098092056401281db00022dac5c48b791d120024019803716ae2e7401686a90b963a340a4813903fe11bc3938bad071e159a0a4cb7905c60ba41388293193e1c9c5d6402580022dac0248b8905ba0b8c1748b630292094413482671a4a2e740ed8541005e0a445bc8051037a1aa42e585a50e222f140128bac82932d8c0ac800116d601245c4814904b2095c5e18b571a4a00cc5ce81db16f201f402d8bad071e156a0a4c1590092076c5b18b8905c60ba41488b7904ea05244634159809205645dc800116d62e2416e84c505c6) (q (ReplayFast.packedGroup 6 0xdd42a686e28823125409d43e58e8a1432163c3e5058e10921f2c3e50f8e0f9416388370822219a212c49b0275105e1a6834b0e1d10461a4834b084a105a091c27902450ffe1a3834b09c21b7c7a843e58a360b1c27d83e509da3cc21f2c51b09f60ffc1638347069a0d2c26a83e50f1a204440b8173085e02442af43e589f6146c163852307ca064429684110fad0f9627d851b09aa0b1c3c887930f3e0f942cd859d0cca1e921f2c42f068e0d2c1f286f90e56177a291c4eb0cda142226ac4d50a120ffc291866d0f1a138c40b45238a461e9427188528a3713ec27485090a0e16a428d853f07fe0d341a587b10cda1e043eb81730ae214f228dc4fb0a36159c2b9451b89f613a428485070a3616a22b3c3ff0f620c242b3451b883a146c2f889ca8b530b1c00484e909f60ffc415866d10f214b43cf81770772354c1f980e70fa2134c0ba84470aba217a296c1910fa10ffe2d8863307fe18cc29684a50c96126c19a867110be0e5c433452d82fa21e44a4865f0a5a16a232fc4a50c670b1c09d457389d215cc283462f89f63a5a1b5c1bf003e0dac23343ff884a0ffa30dc00909a50ffe1a4834b07fd171e1c183850a2600141b845c586e219422d8c19f032e1e022d7c4a5027516a60d287768b4b00dc02d807c8acf12b4252875f030e1f0a216c421082910461a3834b0f6e1ef43c0842d08210d4666883ed0a190b1e16383510fa20c7c293455583d2079c1e545279be21c1429e440f8db2149a1f4c4211c350b1e1f4840f058e0d443eb42c7858e13940b98351069a0d2c2aa87c30e921cea2aac351069a0d2c67b87c70db6185c3e88757101d0b1e1a882c709c2137c3c087bd0aaa1f0a163c34d06960b1c38786db0e7e1d5c2b382c30b490b1e16682c70ace1cfc6f085a586a21e042768cd11e5a1f1a2b3c3510f0239546e587ad15ce1f0a29ec349069616f47b2440f86a21ec41a887d108560d443e886650b360d241a585bd082a1a2439485da87d30d4420e843b0ace13ac2d286650b361ef41f481730a790fa61a885a9068e0d241a585810fa202342de840f07d116a61a887808b4b0d443d845678ace1ef22b8c4e51e11159e1a3834906961f5c3e884e10b3a16f41f2840f8d2e10521a8c40f06a219b4195834b016214a40cb882a8a5316f42158e1a86a30d44195834b0a1a107421d8529109d12fe2de8e1a87ff0ffc7a044179e7e0ffe2de8e9486a30f6c20784eb02ea0d241a584bf0162105c38187090df20d4435384e309ba06540cb85670cda33641ff45678ed220747a7878c8abf3c641f3453d869a0d2c27180911e35103e0ca840e8a4f1d4479644b589d2157a207c40f032e05d425a85270a7a350c04f80e70aaa15743f080b118ea217a2aec347069a0d2c26f85f50e15155604f8537098610ec573835f175e1c8c32f453d8a7a14fe79f87550be210ac28d453d83221e7a293c40f032e12d421d8b46896b12d425fc4230856213a25ac175069a0d2c25a88170eda149c28d84bf05a21c0a25ac175068e0d341a584e10e1e1bdc1f283e70b3a023441583b9096914de274883a8a5f05d41a6834b0e1e1b6439f87511bbe18c4540452d90be03ec3cf440f881e13ec4348f430eaa17c41a4834b0162105c21588788a5316f455c440f8a52141c26a840e8a530d2c20e83490162105c2f887551e7e21e2207c175069a0d2c20788788a4f2b0c25ac4b50a4713942708792896b05d41a6834b096a17c428dc349069602c420b44bf82ea0d341a4834b108a1384058853d096911562ce8aba88231674317440f8db61d5c79f43ff868e1994185859b07d202341dc87950eb61d041198788874f0c1474c4359816602c44c8402784f2009a1a8c34b069a1b6219bc5a903610cce2ee8e3d138d0c3e275866085ef0fe44b442a185ea0cda13bc317147109d61898eb084af0b7c71b40779be210ac71f400b801601da0a2c00b02890036005800c842b002c1504213801609da0e1c00b154906fe0058256836f002c10a4105801604120dac00b04e906ce0058212822b002c08a41b18016070a00fc00b003d01460288ed881770ca46fb40b989da3342025c41118a1011e1888610803b07c4743401b87fe007439f40139b463d0a005c00b002620a40cb87ce8027002c1a8800b008e21dc00d886b0026169427681b3036e2b0c42e8dcb0e7e378424b886509f61f3c2848d1315020d0c19e8a051015006e0cc87ce8027011c00588770a52148c28d852d05e20c0c17e879d1006004c69881a70cd21dd2009c9590b49002e0058047002620bc0cb87d48027011c005801310e206643ea40138016011c294851b047608f42d887eb0a7e004c19687d5032a06443bd87a312b2186a009c047001608ec3fa85290a46146c29685bf0b8e02ec3ea80af03222d3c20787a28017011c005867100161574023800b002607f4294851b036a06c4189809f0b5e0874357851b0a5216bc00d82f7011a06cc0d880b904a22b9c4ac891703ce15c42ce8435171617146998d4518ae00bc0df81a500960e9c1ac40b9803602e42ce81970f7502e628d852d0c1a37340d28455030e14ba00dc51b0a5a20542ce801b15ce12fa00dc51b0a5a206c305801a8027002c023801301720ccc3ee859f0a3614a42d8852d061e12fe31987f8861f0c3c34d43338666167c0cb87a68667) (ReplayFast.packedGroup 6 0x267a074c08f1292039c2198ad7137a065446e89591e9e29d456785f90656177c21580b10b7a3a6c79f8e1b00ee166c3a883cd095e12cc2c18a0b01d207d422b835713e5177e17989bd0656283c56385a11d350bce21985df032e06944f188a112b2267c17982a90dc9177e04f8ad7137a2b1c2d4c435159115c60e682b71ee514fe21d835f0789000e00186b681e7112407944298126168410544178bd2038c22743eb8c322ac2144c1990342245213ac2890bd618a2047c08f160609d451483eb13ca255c11d8a5e84eb0fac11c808f04ea259c0c889e484eb023c13a8a5e87d7023c56c819713c909d604f820915e9023e13a823b011d0b4e28b8cf0844713a4280843b0c35023e1118275047a0644169808f12f5088e13a823b085209d41118933054e08f4495434b8b7e0cca111c223158625642dc8959158614fc05e852d017e01fc66e427584ea067c13a822308520d2c20b809f0c0a065c2ef434b863e105c4ac85a90e6a15c41a542758abe09d4111842912b2027c53a8a0f05fa0fac56b4275958e09d44a784e515ad09d65638223085209d456b4605832e278a2efcf5512f516a60cb89d11a5625ea1f5c59f133226f213ac95914ea0bf427684e10b3a239c3a386fb1a560fac13a8a0e89cb0c0c272859d1776239a1a5c197069515c626f84e115d5159e0cf84168abf253c0c889bc8abb16f424c442988660cd411d84288a7f17dc2fa8a86886710cc29f819713c114fe0d4843281370c4c04d434b8696267a219cad5033226f2214c429086605fa26accab0e2510ce0cc81a1122a06641118ac3086626344bd89d9060207c46e584d50e8e169c35f808d0e26278a297c09d0b4d128e15f81ec8867027c219843f0cde02fc03f8db68853290c2518ad50342253c2148a428a5b02c4059898c89ab26344e886d712f5088e11188fd032a2792111c4d50446065c45045278c8e39c226ac1a50445060e0c1867a8007060c0014417832e2452111c22311ba135420b88fb0a4e222411c88e11161149e450809f0dfa22c220bc22311de138447d859d082e22240488ce91575105e11188fb082e237447784ff8772023420c44d5844622fc26a84f39112064445044d5841223bc04f82a71161088e111819d032a2452255c5bf0b3a10d473d85db058a0b0c6f642238956105c26a8195013e0ee404689e312f6167c21585bd1d36176c16582230e550b4e4f1898d12f60c0416944d98776119226ac195082e0ee404689e313a210662ce84e107d61bdc37d8de10e8e10646f84275811a09d2255c1951379128e1538a0e8853027c1048ac6882f105c21488f9034a2b52214c417034e06a446e4417882e05fa104c5670411105e2148417034e23ec2de82391162126618086b089272f4c3114429882e069c45f83290342222421488fb0b7e2d94487859f11de027c4584433887210cc5794417834e23f21f3c36313c2065447c43638332069c450434d8c3226ba1a5c5f70de50d2671c82ee80c70a2c03185c8868f170c2d842d38b3e1aea168cd651b950b1e6f2864c81e703cc788425b86c60b4a121c55106d9060e0c181a10485084e185821284870b1c3e5832b0a4d060e0c182c70f96060c163825b0ee2090c43982d1104a14bc26f84a310b1090e163818304b61dc4121879914160d1c41c849b094a218c42c860501f6190a1a3c243058e060c3cc8a1d0bde282c18b84f904b61dc41a38349032e20945618e1710b214444a48233092e100c07380eb10123d74431834d0c3213646bd837f0139096e09f84988487060c163879904860d2c4398317030e157c3b84243858e060c3e5834b10e61e6442c84a9092e1dc443189490462090c07380eb0ffe0bc42fc84d90699090e0c182c710b2129441c849710c612a43b887cb06560d2c43987990a22252411880e701d61ffc2fc834d09b2027c04e83e70fca0dfc0b682f909220a7430a86670ea21b2c20b825b0c3e090c4044417858e060c42c87ff0bf2129441c8799062e13e41a383490c7a0f1c6bc82cd0c210d361a3834d082e124a1a5c183058e1f2c163864b0ce61264168c183058e1e641a6834b1586216424b88630f9605d42ae82d101ce1d446a98d13150212e425b8f2f1011128e16381830f322b0c0cb882489330b1c0c181950ee10a7e716829e830714b40c185de87ff0fec24a420d862e15c4106853f03150bc609582f087cf01c4178c511013b026404e801e859b15142a186e28307060c16684ab0efa2b0c26a42cd9e9e16a20c1c2f10932060c42382cd034e06a43b7882115863b5442b8f0b0ff90b3626d834d06961cfc38781750f8d060e27f84db068e0d2c1ff87e303061d1c37d83e7011a09d427984a110ad060e27f83ff0fc60c4c26d834706960b341f3808d04ea060c279885709463c2c3b780f90ff90b3626d834d06961bdc37d8de10e1e1e3c166864f0c62199a178c5a909b60d341a585df1586061c63182f10bde193c39f870f02ea06a43d845df894206643e145a9895616a22d8c1f101750ffe2d183fe8b5306643af45718082349479e86e28acf17c43aa8e788abf06543e54527858e149c436453f88061b8a29ec4f9088e181c08384688a5b06643c0451b88460f9a26cc2c709b2216426e884a89b3135c26c8844882f05d420b44d5835220c224ac31709f203c40c580410daa))))) (q (q (q (ReplayFast.packedGroup 6 0x13fe04f89fc86d713bc1b544e5824a3daa1d1c4e507461c5a272c39f07520eac6134399987e0e6461944af80820dc222ac0650269042e002810a883305b4130816886f707c430b837a85ab0b5c16a40e5849603bc07242538b7a16c201dc31709f23c0401d420786521cba076c0ed01fa007a0e5c4f91c2e3d3c50587b5143902561298723039611540e588b9012a0c0c193820709ca21f2181c4fb0a45072e04a830311e6227419581cb0cda16f40588f3f11ea31d42948751115e12bc6f28e5511962b9c4768dcb058a02ec11c88bc86070ee40468095039619b41e7820909fe34ac20c8303116913fe48188a7065618da179c0b30162224a04ac095011e0bcc47988f509fe1154573889d11960cac2fe84af0c6f02c429444ff812a0bcc047849711d91156443819111390bce04a82f312061c3c3a443038472230a179c09505e60c9c04786171eda13fc43e88930606115439f87471bc21afc33382cb085208dc44844ff9eda064411d888085e7025427f82f28bfb17dc17e801285e70bcc11e86e885e708ec1794327914e064444742f39cba231204ac6650b36025447982ff113902563368665012a0c9c45c82f3047216f405e80bf19c2031410c8c9885e70c9c2bd85fd0cca152c33685850b66029c38986230b1e326c64c861705e50c9e3368b4b016e0ee42bd86650a9619b4275830b18163b8c040871f09620c9c31b4095847a1b1c2bd86650a9619b42c285b30a4a188c11d80948d8f19b45a583b902ee15ec332854b0cda13ac1858645181616cc34580810b1e0e9c38f83270d8e22d2392c303060221fa31bc8a5118618dc46b43278c4e16f46e880b58c2e1cc2054cb331bc61d0204ac0bf064e23ec45280951186185c2e180b5192e337c0548ebe864f16f46e886170e4e1c9419388a0881f0f3c0ba832b081d1cc630c88d28e471cc439143e9879e16f41f447318e62236c0c4843515922262398c73b041208dc39847499a5622d2363c6c711851c8e39188db0e77065c44e472383121c8c45588990b420bfa391c1970e451cc60cb8892881f1374207472f8b7e0f3c210872e8e47229444c895b1121094e478852104a60824391472f816a386a129c8ff11e222cc2d08435012616f474d85db05960b0c129432788420c9a393c61711611c9630b88be888b0b640fc8c0a881f111420747238472230235dc0930b421aea390c66504320ee238fc32f068a18ac0ec47179afe0e9461f43938dea0e4a389c093012221fa387c2390e1d1c4604683b88e1f0824461470d94963cac09a4705855a398237ec1f90e091bde5238ecd1291107e20f86fc8bb30c0416844318b422b7a20fc199034e0f9c4488093114a168421885bd083e1bdc37c8de10e56203c31a85d88e1725fc2d189ea8e1307340f6470586623a62381c59d123512662e084988dfb06640d3889c864f07c419383cf0b8223aa37dc1a7170d1bce2d0896c8d7b0ca435e46ed812626222cbc59707b11ba62ce85a1116d1b962ce85a11301169679f89068b2f165c1774571866215c2178c12705e10e9e19683a687670d7c374418b8766169201dc1c5007e00ec0c546df8ada122a00ac32d00291b6601b83748acb0b342c540278aca009a35bc6b7092106fe0df816e8daf12dc76746cb8a2e392235bc44b0c4917b622386af0bda01f2358c57508d91abe01b803308cd17b602c805b1e45123e7528c0f052d05660ac846884530bbc2f68229091d1a9e0b786d5078d1a862898e5a899b13342f6c4cb0bda0bba1d1c3ad07463092206c4f108191a7607a8f108c0b1824302469b888e122c0328e968d2f15b42484689854a1b0233dc037191519ce28983748cd3017441f46618626375a32fcc3f1886174462045ab8b561c54371464f83da371c1e34643826204bc00f45f5912e29ec2fa8a728c6712e477846298a2615ac1ba83c68c0b0da4696455f8256157a301c3d90a4a147431245f982563ca21f3c3e709fa08f436443e787ce17e411c826a8bf30f9c11c81990352177e18981870acf12844dd455f824e007a296c12701d605aa1f3c199034e027c1f38893041222721f3c3e71586066404f852d0942273a296c3e71586066410484338942262a1f5c01f001627b21f3c199013e06a44dc82418412261a10dcc0f091d07466078e96825302dc04780e90cda04a44b2819113c104a614480b7811e04a450e80e909f226dc05b8ac31c2e074410d83e50f69086e04781291695074656183eb01a504a6074823b016e03a421982b5065a023c27c8581148e385c1f3821b0cda2524075817706161914094809d003e0204177824103a205d40cc8b01151e296c51382f90a5507464f1897b131a3bb44e8412980de04a40e88291052e07b4033c24d00cd10ce1f3808f01d219b427c80b71c2e2b0c11d84328967302c04082ef01ba1b3c37185170dd910ce1f58b01151e296c4f08a270c062aba1f5c199140d0f9e11e80e8816f023c07484f907ce26dc50e854b09660c2c2588627047602dc3a2852d017a01fc05f843319be10ac1f540b78b3616cc2c780b7032a23ec4778e5d117d02de31389e3069a02dc4c644b3811e2d2c1f3c08f01d219b41f3445780220014088443380fe02fc662421b8e2e086c37142f38b7a23ea074c0e90ace157a074c2f3086603a40cb81a513c625ec45089591c76) (q (ReplayFast.packedGroup 6 0x183205dcbd7012e13b405d8f4f01f61a8c3388adf13862d1c28484c108ce0fec2d48acc817702ec04b849715a6144401d8067800611bc47282b7023e0274037874b03a6019c2ae411f800607344728949062e191419884ed08de05dc3158445181612540e582350a4e020c10b844f09a613542428501030239141e28e850ab902ee11b8002812f0114035c23b0005007633b80d2800701ac4ac8003003a025c56184971465025e001806b12b200745188197130500760358003012e02ec561895906523cb424b8755133a2a2c6f980af0956007427f8a828177000c03580971586256405d8497151902ee04b80bb00d615ec3328ac312b206a43da40bb80d61c8404bc06b12b2000c08f80970175047e4ac85290e6a035e24b8a728177065c1538970812f027c4ac81970412266a036c497133901ae0128003023e125c012806b15862a241188afc80d701b40358025032e08c44f4406d804a2b741188a7680d7009435c4045804a1482009c38d00d9002e288831709f205dc259400397ae000c00589871586125c4c5400b80060114561806b0026002c561832b092e27c479688130c99004e009800a80d7125c52b4013813e2b0c17e84970026293a022c003047e1cd406b4003800601ac5618097008a2b0c00589fb092e1d441638978808b2b0c0228097892e2772022c09f00162b0c17e8ecb092e273a001c18300d62b0c057800b0006011424b837b1449011600580031a8603ac1dc808d012e02740228206812f2b0c057817505fa125c2df8ecb0176287c167852a80072b0c17e809f0006125c57780138bee13840094003836a01141dc8097013e350c07580f7011a2b0c05782fd092e16fc765889b00062a9c15a81c680d7002c11f873500d6027c39a84971eda2b120c2c59f0b3a28320c1c0250016047e325817e80172f5c0058ac30306047c0d481f30016060c08f81a9158606bc05781750652002c0c1811f0352061427b8d5301d6169c04c801f008a023404f8f430ea21d4c3aa87570da237cc3528323177a045c1038299145e0cb415a82c90cfd081e001843b017a02fc1b041a98cda0f920c1c00b1586047c0c181a903e7125c52c41a98016047c0c18ac3035206be24b89de8353002c08f81831586125c57f820715e1060e3368b4b0395047e00580251586047c24b8a54823f009408f849713b5047e057823d092e009457d82531445002e14d800b1386291408f8735047d047e56682ab15a5002e7a78511129203ac0468495023a05d4195806b01ae02bc4d485bf0ea21d5c05d86a5059e063c08f800b012e081c27e411d892e26ea005c13f065601ac06b80af135216fc001875701760e3400586a5035e07cc05e80bf17e2063c65d811d0052060a06bc4971481000e05785bf1136000a035c49715a1000e057832b135216fc3aa8757017604ec34c8df30e5a1a940d781f3086e035c11385dd031e01ac6d6811d0005066626e855a81a7034c012c1a9004a095c0cc426b878e15f47204199847606620d3c617052906661f38199034e224c153836a804b09ec13581990bbe00921b5c0251121095e1f380248087010c12b413580b204d2172c5c30b7a264213ac4ef06d507c615883928087010c0f842258c5a1cda0f8c2e504e9066e2ba862880ef16f403b40258332066c0128ac3093206640cd802515860a9c11d86e8838f002c6fc801e8343101c01040258332136c0cd84a1004a06840cc899d09ae27744ef82f90872167c6f485c10b0d06860cc81a1033625240758511004a00ec250899d05f208ec4c581f113ba10e419489fb0b7e1aec3aa89cf1be61cb404e82250bba01bc0e3857d094506862508199034118b60cc8d5880a7014c6e545878476262a151c2a311d110c62d18430863704b4705429f853e0c6c5fa455d856e1c220cdc19b035206644b9419b833206a44e0819b0aba270a0cdc27b1e9e066a1f1cda91afe0f8c64444bf865612fa072c12501c913be0bd84ee8acf044c0bc8c7889df13bc26983d506d514d668584751b3113f6506867f147d135615b8a18804b009427e8ae709a913f6012827a89ab06640cdc1a90acd00960cd8ae70332094411d802508de28420cdc1990476066c153849883430684489449983422412219c5bd0665107e03d816c881b1bb44a28976872709143a580ed02f61bf20e7c1cf03d90d8e224869c85a33a44329428987261bd4369869e840b161c2c481b083f31adc24641b983f234720d1c4470e35006e44c889f0036229a00ac305002900960128363011e08c41444025804a08240d14025833214d40d1841f07ce0aec182840d12ee06840f8891104622b0c07c868f13ae00944e7808d1b961d1c35f820503720b4473089aa881b3b541f38499081a068421944998342246424c8904883f14d420f81a28933126448d441f9cee0f9c20f830509fa13dc3638eb1011a1bec73a84d5034e224226ac1f109aa18b237dc1a7114d1b1e29e89348a6b03a40cc81a90a6a26e40d186c713860f9c46646c7883e10342b344db894225e226bc4db09ae277a29ac26b1daa09ea219c4a11225068e363819b8df6066c3878ac3033210ca0cdc6fb0e26066c0d189070a6a10ca389c199130d1c3e0cc86e98342241a2bcc2b1025a188414b857909211b1e0cc89828c6f16f42ed45b18a3e3d62294c2a713f1) (ReplayFast.packedGroup 6 0x82e0f981d50cda082a0c7c32b1e5a1d5c35287550be224bc2de842b0162063c115c475083507560ea820b832e248a0eac19510fe075410585b5125e249c498859d09c208ac4e6832f1eda2472115c93103e6247c2fb85fd1b9a24ac1cb85b8841724bc0f9857b0cca27242a585b30b0a2484292858f0c4a186450d41d583e6156449284e90a1207cc27d849b1255074e16781911262167449341ab83e606441004053803208ec069834303a6095c0298025017a02fc3b34053883a095c0e98025017a02fc19980b10c8232b200cc23b03560064332866d0616014c2588985064a08aa00cc1ab003208ec4c941ab83560064029823d0476082c17e8a530b6a16840c881951272231418483b909da302c15f8ac3010629640ea84a514990bf60c88195127223141dc8d43000603ac04785f90139082e02986650b360bfa0d5c01900a608f411d89f70cda02fc2de81ab017a338200cc23b047a082c029896f065606ac05e80bf08563a6c2de807719c20bf400c8cc482af31a40ab8c76841708ec02983010b3e16f42158e9b1c42176c16587290e5637842f085a50e22082a0eac4ed0046000c70b807b02da023c2dc81a1090e12240ea831b0902193c70a84d281f3144c77d4053847a08ec0298a65132213ac3368191032a24dc4618ac30462000c3458a5d0e8a3342029c64b132202f41ac8191032a24dc4618d431586000c07c80eb00a6295c52e85fb0bf214bc2dc82fd0b6a335a17ec2fd13ea168c52842fd8b3e16744f742f5924e167c4b042cf8dca25dc2cf89d6859b1c2c4ea42c9925e1bcc4af42c785d2000413342ab81ba1c541a4406d879601b2154cc8d054e09da152c34301a50a8e15381f88543027c287429f800603e40aa80b6853b0f0421e4299877e00dc1b941cb9346014c0e54025804a3dba04ac025012909ee01288a284ef00944594257804a263a127c02513b508d601289e6844f009456d4217804a27fa10ac0251115081e0128900840300944be41f9804a28aa0f9c0251259074e0128a60836b009457b41af804a2aca029c025152613b40f98a01032a233c0fc8a9109f614240d7866d036a2a5454581d30602014a0fcc1950006233a0f9c06b032a233a0e9c6150b7218645368195119e0ad4096808d03d605b20dac9a3036a29e456181cb832224fa0dac9a3066a06be0cb8a78835324f470241998202181c234418796c611d45d6417f804a2b740ca819111c625540bec4ed1c2e002a08fc4fb0a6d04763238649036103c6012824e81cf37d43aa409786be2ebc32a846480db0e8c09d400b801601b4022408d812e02ea005c94900161444075808d01af01bc04e40bb95c2357c31c8dc0812f17bc3188ae10c7e3582046c003016e011400584ed00f63cca005c003016e05dc02284fb09da1914668806b0a22291c73984d30896110c04689491e9e0c5c20e817d012e0b34308830f0b360ff413b85850aca0ed418d800b0c4a07e418c8163023a02ec15482a5032e265205dce9b0d82186461080c91961025e04b8045062e03c4187851109da000c05b88c919a1025e022851109da0c5c0358003016e3344078830f07fa13ec13b859b1292035c0b181770c8a291c73984d3088602340738f4f083a05f405d8659056e025c18c811d023e18ec74d86c10c3231340648cd2823f065c4e2811e823b3a6c4e08acb03322b42078c94901ae3d3c03580e70bde047415b817f0276065c25288d5133a03c44d6417f853a05fc09d8583094a26ec3418a98830716844dc417f95821294568411d808a3d3c00180b702ee13ec276864519a201ac2888a471ce6142432a85ef1292035c0b1829d062e039c01d841d02fa14dc05d827706ee196415b8097063205fc0c186c1032e04720c1cdf10b7a065c3aa87590be21a1c20a82a1079e25da0bfc17f0d82270453c8a130c3205d405882f91946008410088ba82ff37c42de87550be2105420d83cf016226e208fc6c1023b268c4bf80f185f20a7a06bc04509da000c05b8cd102da035c178843c81af1444523894901d60fac0418f4f09f219140bb816d1dba02ee1e483ff078d026e1fd8dce812f292c0528081045101c6012817e80d708f4022806b00db13b4001893b016d01ae00180b7008a06d418984ed0136027c0c3873d19a213ec07885ab0c8a003c00180b702ee10f41ec8d6d06fe01c40cd83c7059a0852033c025131e08244e9400380ce000c035832f139a08c44ac866e80d701ac0338959003901ae1188067800608ec03680bb00ce01ac04f8197134626947aa897080cf02ec04b806d013e01ac7a785110076035c4b882f50dba0a94033899481af065c05dc06d013e01ac4fc8997017629ec0588c7514f102ee0358f4f01ad01b6035809700da02ec5a3841d023a047c0cb89a31ea625c208fca95150a16a44d240bb80da01ac7a780bb032e268c4b8895b1335047653d8a711a5627e2036c06b0e6a04740cb806c823b1cd405dc99714e2103c539406b80d6185c04b846f0176189c08e864b0ce213b42fb8dd30b7203ec39a86a3168e1424260849b08ce04ec1fd83bd14963cac7a2411d97ae02ec08e8a9d0546270a08ecf4f023a0a8c7a78497153102ee5eb8003012e047c05d864b0ce2047424d85fd0276137c27085591589047e2768f4f01f619c428484c108ce33342a885d70ae2))) (q (ReplayFast.packedGroup 6 0x140c25c806c89ef3bcc279c1e1044912e61568305048a28d4726831583ba1722081c2ad060a10e41c984e7003a0c54122828b0c42040c2bf8ef3002a140c0368a350b1510e61c9812d056210e40b643e585620a340ed816c872700741f24327896e12e4193401d89ee13b41c98095062a065400e823d04010c9e75c848a837304e41a48d9c81e70eac2de83c9066502760658d90810f10ec1af80f3078601b402d8079013a007c73f8087037109de27f82770a2e0064193859f03fa1c942de842b1332388443e432789fe09dc27980190b7a198c3aa872d064e143c332451784ee006411e818f0322224213bc23d077e09da279c01909e5143e2cd8b9e89ff06240788019117113f62f18f78813f025404f84fd047213c227ec0bf017a0bcc45c85bd19c113d61f7846089e3025404f8eac89df038c70c44738a6a11dc2398d0289c3313c09c8c3089bf137c65a8139197d137e1a480351971137662780351879136e26d86390c6232ba26dcce30c7e32c226bc4d719020d2463f44d7806a04e463d44bb98fa04e464444ab8d960232253c93d0119000e00180b684e309c40cb84aa8837020c25343a5874a106a259c5eb0c4512b61a48c2e8957067c48c44a787e60f62252c3f918dd128e27d8e62866b00141b941f9866a069404a817d03f112860ad814b180907ee0fd8e39081112760ca8200893313b424c449b833a065448844998006336405b424f892a26ec127823d12f1093e24c824f13be2dec4ee424f892a26ec12786650b3619b418584b113ba3c4c4d64499892a014c4dd4495866a093c0cf81a5122605f444f4421884218da243c3070465121624883b7036911a6212808e889f18cc66c4445921a02444dc444399b210e625c8633181e1c7221bc4fb0a1a14241db8d8e874b06441d2442f833e07d2213c1f5032e244220dc94d032e244a20bc41707220d246c244179af20e7c6cb441589ce17ca024c4fb060201240da429f89760a7a207c4250b5e2762203c42501d10e960cf89ba82770e9409d43ad885e04ea1d5c43702750e861d0813a87530eac09d439b893a04ea1cac39b02750e461ca813a871f0e4409d4349871e04ea173c3ad027505461d4813a80870b9c021414182a20502005cb6d0015099e1828266833313c40cc404f809e0d221ffc481082d0b1e16e82c68533151c14c43ed862a2aaa12dc00504b507de08e81f687cf347c5ef806c8217151c25740118022042a1cfc39f02750c96253813a808f19e4023865a859b04a407489b7011d0a9e223869b1d2e049c13a427192a606444e041f5937206444a541218b2e134a073c3c7044e10ec36a40a989f60c9200cc0e7114a02c40fa8019015202da00cc095003210ec00480e707720ff43328903013e22d40fa817709f60b342ec88f681cf16f404a8019087604ec20e81f501ce37fa00cc1f504e2025404f84ed0a0e13ec05b81371666189c30e875700321a940908741019a342a00cc891054e0062167c427027507d616785bd012a027c18483bf1152224479f87550e5a12c411d8053017a02fc70781f506c10b3e04a809f077e22d2166c3f31cc5034616782cc818f3b0c66840c38186031c0688c6087c3189c04643dd82de17fc04a42898276122c7268288854705a415143c98b0604ea1bcc3e112e90c56275823081970de409d40c78196031c5f142278792089a188c2fd18e20f746394253851204ea118c23111be143c1d18c9101e2094c4a4831104be0c52188c51101e20c4432283e684a708040ca80af04a609da1f3c17701a60cf4177820f03de08040578e82846308c41f2c6c903570efc0d5400b8b02002a100c053054e08021efc4ad02750f2e55a8f74877f0a9c029436f843216d218cc61701d10a9628c863b0c623712151c59501290a7e261850884af1a4c583423586e237541b74227863204ea0d5c23d03550896182870483f3067c0c741cb816202cc12b41af81120bba078c0f11ce905d6325807081e303c411a819700a6089a078c071046a05d407881af0c322a043a88225046201ac0e586bd03f103c614f8e7501e2089214fce75054a0a7c11240f181e201ac151805281e3002c07842a5854a01121d1c21f00a50e661e7851a87270ac414f434d8c2e0d321c6cc93021d0dee28b8e1e86d716c476b435b910a3cfa19bc3370b890d262b08efc82a305440a38ce682832ff40a08c06866f19440208a4884cf0ae41334329834a17d2192c35b0a11024e0488093031d0c8e2d6833686330c641d583a9072a30d218cc399075a0e6c6c8430f82ba052c67d430189723ba217fc49f13790bf66a68d5507be31da162cf3d06de380c27a4251897634a20dac63319a102ee4ea80bb032a025205dc1b50176072c4ac82fc817706d405d833502fa0bfa05dc251036a2b2c180830313aa2be42fb82c512be2b0c57785b90656137c72a8c550e7e2aa46f082b5025a199c0b6861503d602ea180cacb15e6275424b8aef158606444af42ff833e257a17ec95f058b06444ea420b888e113408841f3876e0e1a0eac50d07da141a0e9c4810c06134a0c7c905032e248c0ea81f30cda24c4497818f1252074c17e891c83a702bc4fd8e830ea20b1476d418f83e6139c0c7892b09f6334420e820b125e0bf448e8b650696074c2c1857285fb0bf411d892285fb082c0ea83350ce1) (q (ReplayFast.packedGroup 6 0x8740ca840d01a22cfa0d5cf350015066e211842b017505d61e3825281a714fc00540458c720082005c0d3033601140d5827b02ea081c0058191042906ae022806b0355066e38380d3036e19d2033c07100ce01ac00c803b03360e6c047419b80ce01c403580191a860ee401c84ed02ee065411e84fb0a12141c73984f7088e0c941274071847a01c2021c74f008501c6033803b00d60064038849f011d01c6033806b0032350c1dc803909da00ec66884fb023e39cc2848f2b0686066c038883f0476014c05f85c3061d066e11d8195017e16d406882e5179903ae0ae8b0e80d7019c6a183b9007213b401d830902ee0d1c24c89591586000c66880eb067a0d0c27d8e730396047c1f58081033601ec035419b800600e40cd84cd02c23d1a0e5c4fb067a13dc00e84cd010217e400f41b7807619ba0cdc5b91ce605dc60585b5087a020426684d305d200040cd848b076a0df41d785570239066e365819b023a18942f4812081e3185c250407189f60ee46a1803909da05dc269820f041501ae00182b50ac5019e038803b8016034c5058511142a002c18484b10016034c24c89490a2200ec52584f90612302c04086c31e56006432e864502ee037409982ef065e0ce4187819505c900ee5a5800b801600c6782805280170e8c33680f1046213e4322830902ee072c2de80bf00ce01ac01d82a919422b0c001800b00a60d0c19e8949042e32b412c8cdd06c20aac01881b7087d01ae03581f30129019e24e813f0542065403341b78cda08c40f982a9036e000a0f9c06b054106de33682a905e20d0c20f41698a9a1b620aac44d0e3903960728155003a04b420f4155856a19c2072c0d3003a04b421b831a81af05ec0bc801e804b10bc213401d804a05a400480e5006204b427d850306360adc24781551e461c74019801d099211342b3800b01ae10f20b4c12d02d20e5c0f9804482d3039409681b70882126466c844f02d205b419384390c421ee470841b7825a110c0db804484c70b9c09d8d8c81cb0394100c50d01a507ce15a816d036f0ad411981db05a9039609680e5036e05b415a832719a201120f8c3a907220e7c61141b7825a012415b80e5025a124401880f1031a0eac69b40e5825a039415b848e81cb04b475280e5052e0ad40da867481cb00240968621090611f4708800f000a063403680e502da05a415a81b707ea0fdc2bb8044836f19f41b8826d08c106360178e4c81cb03945db82e7163103961d48151163900c60128031139207cc072403183e200c433840e5804a0024096818d0b7100c6012817d09f607c409684eb0caa195c283843d01ca0c6c10081b7006223641c3871c840300dc1624031889a06dc205803102260adc0aa40e5804a13ec2758507087a002407284471bf609d20dbc025001204b40c6c419036e36f2012c12d008a08f4029820101e2110410f83ab017a009405f818c83e3034c1cb81f1056211742dc41f18ac604b4221401d803a336409682b1091e007466884910c3e15e421e81f107ca19c20f8c32307d906de09684fb0562123c24684c90922110c2bc82631df207c415880bf03b6388c14682e10ce216640db44b99a0a11dc6d3445d89d633620f9ccf709f604b415a888d1d2e05b42ba81f2868f25640354217868e085a229c245055a0c144b58224874f11746764121835e0482107c177060a0cb412283a7041e0204605441b9e8216f471f42ff832a069417f42f5805e162a0dcc1b905ea00d46ba434b87560eb405d41bd830a06440684131832e04c40bf40fb81a206440ca818501f60252064c34b01a100be0ee8e450a9212e420d80d903d2151c2a285890a2614c428d838704de3c5c01780c9037a14a42298ca7198a213464e452982763042229c04f0276310a0decd351b06013c65b40c98d661aac0de84530d661aac0de80c90276306a064c259188a0324663451b8972151c2c481eb0a2d114e6b58d4885e70f7c179435d82760d7428d441b8b1207a42a385450a26106c137845303d6146a229c1eb0a2609bc21e85490a8e114c09d83950c7e351a229c51304de0f6c298835d0c7e305a1aec34908a630241ae8c18883716240f485470a8a106c29481eb0a5604ec31f8ca48a5718fc5f64529997a07ac09d8bf2883716240048441087a13a40f485470a86151428a81eb018a03242948c1f0a362fa4594863917be106c32c8c5c8a530024220843d09d21454212863f0c620b345868be3182e308420d83490cb23062290c521072a04ec6be4521987a0d24618451b8a3630b41a48c388a370e5409d8d788a3316bc12745178a2e30941ca8d708a2f04ec1a48c328a1f196475a44f78a06186a25cc589059d0636662818d1a11051e6868147189112be25784610a2609b40078e108327064c4b144319aee0e5461543938caa30021bcc379006a0b9c61b437998960e546ce436986d230a409c8c4a86d304ec1738d8a830725cc0c189c0835f06bc2694311862230dc1a48c28862304ec1ca8d7485fb0f7433e806c85eb06e46c540478a3e144c2c28046805f03645ac802f18490a26365848109120a22164c2fd06f20c42136c51506d20f620c2c2c9031e168417a4131830a284c2cf84310175040e0818d89075230c2081c39f0276312200ec39309d210e4273801d1d5a0cb418282ad04da040c09884f7068a) (ReplayFast.packedGroup 6 0x5520b2c06f0ad604ec1ca8d7b1e3a033c642415583d20f72037c06f0ad60e441d480b383d630ea037c56b1b320e540f58c46809f002c1bb8215030a0c9402784470d5e0fd4142800901dd013e0f5800b06ee01bc02780b30062137a059c04f0166014a048c0910692352a048c377071e0242077c2150abe120410c406f806e0dcc7018299003a002c1bb86cb02ca0232005c07500de01ec00e800b0386055407782bf05320dcc70184aa82ab01bc00581c300f6013c077c2550542111c21e83ef0445036606c8d50801707ac03d821503ce002c0e881f303a205fa005c1eb00f601d4035800b02aa05fc075c07b042a0d5411e85b5037a06e2005c00b03d603ac0ed807b00de03bc0bf823b00a602fc05e84df03fa0f241ac41fd9a7208846cf40ef842a111c1e380ef04e901ae035817c83e70d541f241d180f6085422383c702c207420bfc07b009d02ee1e48270809f05f41d2400b801601ec064807b04a2030c1dc804f057e0d2c6a486411afd013e03d825501720e92005c07b04a2030c1dc834b009e01ec10a81f30186095405c800b03d602ea064c301036902ee12883b9030e105401280bb047a0324029404f80f6094406183b904aa02e400e857d07420d440058025057e013a06cc1391a8d024e049815106a1024e0498391073e35ca049c1fd1afd024601a8d46809f34dc3588d5a801707ac03d83ad07b6057c037800b009e1a441a8408582fe270a027c07b07b6057c1d6800b00de35fc1a486911b21002e03d83ad07b6057c00e80c30172002c02780850b9e12ec1f18093012204e46c18d8103c20b22027c07b075a0f6c0af81e101b2086c0278ea506a207f61a48d90809f0f6c09c83e31b5634ec66080a7009e07f42e6421b9afe0d4460786351b0d002e03d806f00ea085400f855f089a086c00542c98ba2087418381e712a61a241644351806a04e46b8429588562702063c547018d08660c2817b1c6106d610a82f5031a1b7a0b4c447078d052617a818d0d2d030e21182b7030e06140b4843904aa052421386a105ea16d410a8219018608e40ea40c3878a05b41c580bd018618e414a4169856e09540a4842700da0c0410a814902c212340da8575056e06140c380e50d961ce431241498292152c1e18351085e0adc0c2818704aa05a44a885b682d307841a8414986a210bc0b582b7030a09540b4818702910f0e1a8842f02d60adc0c2825502d2061c2dc814988721a841e18387029218fc20b44398d4201ec17a43c3878610de244808c885f095405c807b057e0e921a8c16f04020d0c1a8442780821d32211c2bf06a10e962d783a4883f085422c4149883e0e440a4441f9a920d246a744199c060232207c40f02a200d46ca440f9b3e0e446d54193881e10942d78193159d10566c5839f1b510f961c38c0f094d05561fa844702c20f92005c15500150d1e1a3800a882713dc005440b8932002a1fac88d00150fb6242800a810f021c00541f983f2002a1f5c71d00150f9620a800a878f389c00543c18946002a073c0e70015047e08f800a8033006400540498092002a1dcce0900150a7e14f800a82cf059c00543b3896a002a054c0a9001508d611a800a817302e40054337866e002a1c6c38d001506d60da800a8747142c00543038606002a063c0c700150c06180800a84a30944005439d9926002a0eac1d500150e5e66c800a82fb05f400542238446002a1b0ca1700150d56291800a86a30d4400543278c5e002a192c53700150c8e1d9800a863b1b340054285850a002a187c55900150bc6328800a85db292400542eb9a86002a174c57b00150b8e6ee800a85c3332400542c592b2002a15bccd100150ac64e4800a85571994005427d84fa002a154c3b900150a861cb800a84f73c34005426d968e002a12cc7430015095667b800a84a7332c00542319d86002a10bc60f0015085627d800a841f139c005420b8cda002a103c43b001507fe284800a83e7141c00541df8a0a002a0e5c50300150726280800a836f13b4005418789d6002a0c2c4e9001505261cf8d4680e30d5400540018016131425e8509099e0bb426584f7000201c40058645098a12f418e40018016131417684cf099612f428484f70c92191c000820501d7002c32284c5097a142417684cf099613dc338822301d6052403483430d4e0e720a4c00b01d6191426284bd0a120bb426784cb09ee19c41118343030a0ef40a48b890c8e1314171864505d2132c31f863917862f14399818682930b8c32282e903be37bc0a48187830e0a440968161058e0daa0c3c6451dee1b2c73281010dfd061635381df163d03ae00584c505da133c26584bd0a1213dc1db841302da0e2c6f781ff171100ce7ab84d88003002c26282ed099e132c25e850909ee088c0db80eb076e0f040e482c700660614740848d0252061c00082e904d20bac17682e30c8a37bc49e8492830b002c04a84c5097a1424176864509961644338823d030a14ca0e4c00b098a12f4209850881d7002c26782ed0996131425e85090446025432281c904aa03aa0e4c00b099e0bb426584c5097a1424111815b012906de00584cf05da132c26284bd0a12088c04a81b70396002c26284bd0a1219140e441cb8c8a16d40e58185833a06120e5c15316b506de04a84c5097a000417582ed0c8a132c1e5810f0b22)))) (q (q (ReplayFast.packedGroup 6 0xbd423f806e806700fc1818045041e00dc12a8447076a0eec01980710bc60bc2022c2bf0089020605f802a808b047c1818045047a16d2022c23d007e00bc08f807b02da0c0c02284c907fe112c102860b0342034411d80bf0b3207bc3358052808b011403d816d024e05bc08f8145042a020405380391ce60b1402f4081860601ec08f82a9037a08ec05e834e808b047c03d816f033605b418180b90186031c244823d037a01146aa403f807e039c2058309068e06dc0278c0b055202041758161057e14b41628177028a0854072833d0451039618180e481cf00fc18180e700160ddc10a820f006e111c37583f502c20562073c03f00160ddc02780eb009e01ec0af403f857e051410a816f02da04ac01f8037060a03b40738185023e08641cb847f01de05d416f825681cf03dc01f803701fa05bc07381751b8e298c0778cd481ef00fc01b80fd06fa05b4244812d025605bc0468265020100fe01f816d02de036c0a28303042a16e407f82a901b20d1c07b8e7300be0ffc04640ff8b72036c0898041086e05d201fc16b02da04ac0b780db028a0854297811f007e03fc0a1403f8226010401f81751d4a07b2080c23b1bb607b207ec43d05f903be0b7816d025603b407e8305025a05140cc8101023e03bc20c419982f608540ba806d08fe12240e5808d01ba06ba0b5c16d025a05bc08081750912023406e847f0256051410a820f054206fc0bd8199067a0a82080c16d025a05bc36a8041011a12040b5820f02020a84070833d02da157c0bd8145042a06661a081ae82d701043658374828b12f400082b6806f268401b405b80f60a8a025c6a103ee16d201bc04b028a016c01b804f084a04a2025c04b006e3c9c0cc83f906010516080816f057619c402d414381de0a9a02dc20f072e1b9c234404b8202083c1e384c103fe11ac303867100b6040415e816b00b2012c0b484f30279016e08082bd02dd00de21e820f04f6016c793810104da0c0415d89bf078e00dc703413b82ba33f2000c2dd0001014622381b500a1031e11383c50082031a091c6730d89042e0c382b6820b082c10040d98172000a052c661014a0962059c195033a22e4381891080a301b410380b302ea05a402882f1088e083c10a80d907a60f541f883f3020a00441c081b3055219c4150410582d20bc40ba8e11020a16c41558eac80a30bc43008447041e03d408086050346085410385ed036a05d402880d9016702cc173813b173502ce58e8139162101461e983d503620e0400f404b841e03d42a7402b88f2008617281910b7a36d2003c00706f2001c0108310804700ac17a4021800e00840678f1d072a320a010c007004207a41bc4021983a057401084ff009616f46284021800e0c441bc802107de06145918c37004602cc1e080cb0599012e003837914060c42010c10b07b9001e003835702320da2003c0070246051402581a9035a3a9469f818500460ea46d483ef038600840288273059a11dc6874051804611bc10a84d308fe343c13c80510d6a34f40a1863119d634946dd41ad8352001c091814500462f7c72b8005145a0f041f782548353048c08c8d8a800f048c0a2804b0046001c21e83a91b01001e2e38215035208d400380051c2206b4289836d08b20cda0a2cbbf1742151c0a2404b824630a462585470ada012c2288370809715b42a38b2300462f7c72b826f000a2fbc1b983c107de31041d8804a8247008c1738c2916460544620863b18a634945fd81f1030a0fbc0e18ea50042304c0dc846f042a134c23f8123180507c62a8824306e2001c00285c7035a107a0e8cd6f038615d475a81a91c22001411a41c3830a0fbc28741b9859a09cc23b8c02835312bc33e4193870a0e0c289833482ff05fc6d782e7188d05fe0a883a918990276444809d1285037e22380de82cb059461e8391189105961d483951b35055622381b48263061c08a411b8a4204662b682f481f3098c27040d9882607fa04ec11b02322452049c9490cc216d2048c0bb013901d62888eac80b7024402d820b0d420bd403a843d070e01b203ac05b04161a8417a809280b702441a5805b0a86393417a843d0ada1a8418080a9030e19540da8c01025211cc0c981811291016e04980d9012210f4036805b00e9024e048843d01250366048843d0126030c1f3409181220d0c21e8969041e09b4180839281232ffc33d83dc80fb024406c407580fa01d41ef80948193085410785ec815307c428b407f82620342015c02b0ad601bc03f861701d219c405440b3945a0a64020816e80ff01bc015818700fe0adc18c407f80de05f403781eb083a00ac2be82711e4a185c219841b01d20c6c4d3406f80de15a42b581e903d6078c11e823b00a601fc14280c9060606a407c843d017a055417280af815e136a03fc06f03d607a40b6823b047a078c2b4807f02ca05fc059820b05560ac410083fd018211e20bfc16505d203e40aa4165869610f428b415588620c4429c83db06b902ce0598e4a80ff08ec212807e8167381c49e406f83d207ac0b78d2505d215ac0208a2d050a023c30b802a80ab16f4138402b82ca15ac01581eb095a30ea015c1650ad602cc037816503d63c742b58beb0ade30542b48c5902aa0fe401083db0056078c606402b8a7600ac10186a90d5a172c34280550b7e16320aac3890216) (q (ReplayFast.packedGroup 6 0x89c03284550376005c0528eac80ff016c10a8137050e01fc152405b842a12dc260846700b605d203fc09508c63ab44a4807e8017002c23a84b8811f0854386408d898e1314377407f896e1984049807f02a633ba009c14b0025014e0d281950529013647188991ca622aa011c04d0129007e1078037042a0954000808d011e007c0298023023e20fc00781d30d35008e223820f042a134c06d80910d36008a048c2150d960a2427a837080a7007c046808f006e19a4783809102aa014a048c20f042a00dc08f80951d5200cc0b8815d1619007e046808f04aa08541508447041e05a41768609012205ec0bc84d1003e1a6c032846d0a3a15ac2528053064600cc1ee409180020c1410784d307de0f7419d825d0241023e01b8d92811b09540008447042a0c1410782ad065a09140468643034604241ee408d82f606ba045c25500020c9c1fa8575088e08541868305041e0dfc08f83af05460bc4084846d04be007c196817b0241022610586e6810705f40fa4081810200b4010849f016e067404e4081804204dc313800b005a0d0c09d40699c26134a02fc1c9009d013614d8eac806b13fc167865f02fe11dc1738d06805301e4039801e804f0f3c216400981be0faa003c1e7000e05940818083001236c41d48c4e80130b9c0a88c48800f00a4003800909ba0b9c1ca8da08013009c07c800903a1009e59782e7178d001e1ef802901f2002c0268477006a08542488e9705c60bdc04d80071d4a009c31a8c4e804f0b9c6978c8f1a8214ec1018026809b317c1738dc4805300a41bb8521009a05046928041145a0fd41cd8042809b00a40058475029200d601680e88053002c0148c3d029e052401680e9031a12e2016c02104ed00a601480051cb100a608d85471aae0fe411881190292063425c82cc801702046868013040e002c688802902323412014c0811a1a004c1038029072a301a014c00b03d63442005c0811a1a004c1038139006a0b9c6808d05180e11ec005818a802700a460380131a2219040f38cfe805301a415180131a220204686806900be05d436a863b1a29004e0408d0d053a301c0408d0d087a056c04a8021010234341dd8d0100520ed4682804d03ba07a40f1801319f233fc679868d005a1504355821f1cda3a2a041ce5717be001418e8a2c807300e408680a081031074100405f980e0b9c60382070546017c0678c6c80bf00e402f8c0701aa343202fcc0705ce2da410380811a2e18ec68a8089012a102c320835301462ad467f87010106098410a82a108fa017a044c15b180d02061da86351a2101f632c870080df080402781931a3e03e202ec2150765016e03281ba808b07ac022405380b600d4029405b963a0e545d5405385ce2c52027c0e9008a014c171809b05ee127c074809f01963694208804f049d014e074804504f60fe41fd849f013e3ab4074804515ce2af40658da51a42321c02782031121013e0658d21190e080c0cb88aa808b0114203404988920f1a022c1750042079c03e815d04ed010e07482e9011d00fe14b85d505aa010a019c34303fd00c613e8eac805f0f14054402b82c201ec01583770016347a015c02b087a013c010840680570124017802101d203640c6802a805f008402480e9059e11ca015c2cf0121008e00f83d50879008601580330046000c0f5807b0476347c05f8020805700bc011820b057e0c2c1a2832f017a00cc00182ab03ca29bc0f5807b1a3e00aa017c02300f600cc234402b89be031426b40218042103a011c2bf0056008c019816d04e605d4113843d030a0fe421282cc805700cc00180230056089c0ba8207005e0d0c1a081c903961a9c0b7816d0082036c018811306ca00fc11e81c4807f008c0158175005e0d0c0b78033000605b406d8041044e081c1a081c903961a9c018811308b60cf4105800107c2071c0bd846102421644041808901c2068410e81bc806300cc01b8dc706ea09a4229851504920f64007813c805f0a7c011802b044e081c0ba8033000600bc15a8487046605bc0b680a705b2010409281c70062022a017c0330c4e008c0158227040e0afc353808c805700cc0018023005e080418783af008a0aec15a805d00b6014c01586cf01ba147c170803e80a700cc370402b86720cfc0b3820100020bbc11680530d8a0d4c3dc82e100de2f440408e9f069e00ac11c80fa810314947bb406f8556164c10940538672080400081670a3a014c17085b104220aaa02ec2b5057600cc011816300ca0e2c362813d01c60f1c029c8d90549011601780330d2a05bc0b680db00ca0e2c09e832d05260b5c119402f80660d0c0b680650d8a0e2c0b780db04161a5409e80230b9216c404640238066017415a800302de0cb4022806f09ca0ac418a8023005e08f40ee805304760a4c2f380810b6a02f40d080af01a1020610380d304b6044a02ec0450066008c0408207061e0d0c094816f02da036c09e816d00ba01bc0d340818066000c11e823b014e0afc0b68033000602fc060802a80df00cc0378003031a081c11d80bd047a029c040406f8ad600cc1008105031a189c1bd8ed70c461b841e2832d0a4a09340b7816d1bf608f4001804101b60b4c2e982310682078c11d852704d202f471c81fb022603ec1a740458ada00cc15f86f102d900fe3dc86c4806700fc01981b50292) (ReplayFast.packedGroup 6 0x441078255088e00041ef8031000e0f2c0238bd100560d3a00bc0330027004c09f8061002b019c02040138082019c009801500820ab4036401580be005c0208013027e15fc0dd80190072014400a802300da3b5c00d4019847a010200bc04100260f7c09f82e9047a017c2bf803903760c3c00ac00d000a103406885b518d62f940a68c7680270f7c02f8041027e15fc0098015107d004e02e8012800b011401f83df000a0ef4178849f00850016006803b07be00bc00c85e3008204fc15c8049000a18240258029002e03d4123836315d201a42da80588053111c107807300f2035c014804d03620474032404d86fa188409983f48097041c17540058082019c00c80490d02154c020803b07be1b2c1128079027e3a040024049801a010401d8089001d00ee1ef802f0032010401d820f088e012403c83c70096082c0208067027e00bc1ef8041003200ec2d885e3041e111c03c8049078e1894159832d0c26117c0ed829080970f7c09f83a300ae184c031402f803200bc1b58053008101261de85d704160132017c00d07be013c02080190c4e0cb42f1813f0112091430482ad1dce0a3409a8181002e05e4224804906c60bac03482c7009600bc02cc40d01a2055a027c0410032189c2f1803b009e3b9c146404f8082006401d8627030213ca01dc8d900dd0066020813f003201b4196803b026a092c15981db052500ee01d8041003201b414580530b7100ee00c820f009e00ce24f812880330f7c00c8285076e00fa00cc3df027e006401d810b076e00cc248403b80320f7c2dc83ed008204fc02c8dd9107e07841334019808200ec2dc828b025e0104156830500ce078400c8e6080770f7c020803b0556042c2a583b7092201c409785e5003213cc308406f8b721c54185820b026101b6040800d06990106022804100620f7a020c00d034a26e4020819d121a011417f853d132e01b411b824080db00344dc89c112e6060c17c8e9b08420b2c036872a808300340d280410ce2014618783de808b0034007c4a9049d00360c8804501e6065c0228195001a02c419583e9001e0254441811f0059003e01a800e808b065400684ff004209c2006c06b02ee06dc0588195032e002c27f809509e210ac25f832b0b7a01141e683330c8a252474d80510792166c08f800d0dc501b62f0842880d30704133406587ae0142019c4ef00e1000e001803280c7000c7a3406180060e3202fc0030739016e00181d480af000c1b0405380060d52028c00309a5013e00181fe809b000c0ef404780060f44034404589fe238c63a88aa8083270c4e08009137100fe0018216807b000c10580210192111c18e82db00a100de05e82f3199d00d600183248063000c129402f800600f41fb80a2805702cc04a4023830e011a00dc02100c500660158ea2801f0084041400d8bca0e9a005c021003100262de84350b3a3a6c1618e7a800f0bb41788367075e184c00440038006019c0018215047a00b40ce83bf031d00160ed828c8007002c0028007042a000c07484c3096e130413880550cc61d443aa87571bca17c40068425092e093c01b899705f6021400789b9061e081c04b400f82e6138c1e7802708e21b6a006c19f001700140038215000603a448689190c2e10ac7208bd70792125c48489a10929001e10a8005000603a41388055085602c41958df106b61d542f8822a800b0014003800e800b0014003c0b1000d001600380351bce002c0038005177a065408b8023039a085401f400b817a08bc005821505a202b4003800501d20a5c0ca80b515021d5c35287410019003e003821501d206240ca85bd113600360cb88d0801708541688321017a0014313837b06623b042ea82d51c4612cc2b58237038a1c2402b8030800f3ab410a80e9000e127c44c4007800e0c7c10a80e90312069403b80950036008c2be80870791001e18f8005042a03a425b8189034a144421589c500ee02540118bd70b3615f41e482070132225436b895d001a02ac0e740059d5a0014003800b042a001433881e900dd002e10a820d001607241f38045005d002e100874504f5001e0038005001609b428884030aa9002e003820700160c5c18985b4801712dc003820701260724002821501d209f41b78e5f143a1bdc46c871508ae0454362800a800f001c10a8137055e0014003800f008212dc10a80610e3204dc14082d101d23b340d5866105b2023c103823f03b216ec027801b09fe065c026404f8b720ca46dc80cd19c901060028007001e0724136400f94421bda003c005042a03a426184b7000e081c14784050812003c3388949062e2884371863d0222115c16084fd11b2391c74886c51a3611cc0298022801f0c3c003c095000e07240094007800e0abc00281e703d208541518555044e115c0208122800f02541608a2103ce066c3388146800b079c02d80050392001c00281c900b6017a002c00503d2016c036800f06be02542508035842a0c62007c21501d203c41138215195201b4074826d006a100403a400583d20854313828304fe013c113806d1d6a0d7c11384c3098e12dc262807d000a003c756826d011a1442027c215096e13040278eb50aea0ebc76b8464809f08540e481e900b6013c02fc2070026025202dc1e9042a019402d835f04e6017c1134065842a018425b807f0392))) (q (q (ReplayFast.packedGroup 3 0x2264035890d004a138c22289c1083a0154407807b0ea21d5437c85f10732009c1ab837704d5002610383c91c81001e001805a800b000c000800d09fe106c44c40038002008404a8035001a00040168003036a111c28c40038002003401084ff07920eac005887d012a00b42d7824f007a229c2de8e21112208e405f8036800301141078001000a010400185fe80030f7c0068001000e003c0028041003e022a003c00d0082004c1058015027e001c018819d1172126c004891a800f0104009800100da006c1bd8245055a0054182820b027e15fc34081bb04d2075c14640018082019c00b80410026082c002813f021e) (ReplayFast.packedGroup 2 0x1352002c003001a001c21e80010012186430b80e9003a002c4d340018002001c20e809509fe081c0024009800e000400680030012067c005809500d609c4488820912b6241c11b81f8801710741038001001601ac27f800587920012005c00304e202ec20d4009801a000c20e89c1001210f40008003001a)) (q (ReplayFast.packedGroup 1 0x185400282070c32185c07480250412003c0cf890b0016241a007c003001a00040358007000a081c01282090012185c07486190c2a269c4c3800b825a) (ReplayFast.packedGroup 0 0x3001a000403580070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22514 : (runProg 6 (evenMask 217) (s22514,get4 s22514 0) p22514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22514 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,(R Z5439 u120 120),Z1102,Z1102⟩,⟨Z1968,Z6770,Z1968,Z1968⟩,Z2982⟩,⟨⟨(R u65 Z226 65),Z4907,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R Z5613 u120 120),Z1392,Z1392⟩,⟨Z2231,Z7003,Z2231,Z2231⟩,Z3331⟩,⟨⟨Z501,Z5049,Z501,Z501⟩,⟨(R u29 Z1509 29),(R Z5853 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,(R Z7361 u64 64),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z715,(R Z5220 u79 79),Z715,Z715⟩,⟨Z1811,(R Z6448 u64 64),Z1811,Z1811⟩,⟨(R u60 Z2639 60),Z7743,(R u60 Z2639 60),(R u60 Z2639 60)⟩,(R Z4123 u79 79)⟩⟩,⟨⟨⟨Z35,Z4531,Z35,Z35⟩,⟨Z1167,Z5476,Z1167,Z1167⟩,⟨(R u39 Z2033 39),Z6837,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z3045⟩,⟨⟨(R Z294 u72 72),(R Z4931 u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1416,Z5666,Z1416,Z1416⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7091,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3462⟩,⟨⟨Z531,Z5090,Z531,Z531⟩,⟨(R u29 Z1564 29),Z6010,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z7538 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3800⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5242 u79 79),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1830,Z6552,Z1830,Z1830⟩,⟨Z2750,(R Z7786 u64 64),Z2750,Z2750⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4576 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6858,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4974,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1462 u124 124),(R Z5713 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z7146,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R u16 Z566 16),Z5128,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u88 Z1647 88),Z6096,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2532 49),(R Z7622 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩,⟨⟨(R u84 Z920 84),(R (R Z5264 u79 79) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1863,Z6660,Z1863,Z1863⟩,⟨(R u39 Z2797 39),Z7840,(R u39 Z2797 39),(R u39 Z2797 39)⟩,(R Z4226 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,(R Z5577 u120 120),Z1349,Z1349⟩,⟨Z2180,Z6890,Z2180,Z2180⟩,Z3209⟩,⟨⟨(R u65 Z446 65),(R Z5008 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R Z5757 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z7169 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩,⟨⟨Z593,Z5163,Z593,Z593⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z7721,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4056 u79 79)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5298 u79 79),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1940,(R Z6712 u64 64),Z1940,Z1940⟩,(R Z2916 u61 61),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),(R Z5450 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1974,Z6797,Z1974,Z1974⟩,Z2992⟩,⟨⟨(R u65 Z239 65),Z4915,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z5633,Z1401,Z1401⟩,⟨Z2235,Z7010,Z2235,Z2235⟩,Z3341⟩,⟨⟨Z505,(R Z5060 u79 79),Z505,Z505⟩,⟨(R u93 Z1529 93),Z5958,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7373,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3688⟩,⟨⟨(R Z721 u80 80),(R Z5225 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,Z6512,Z1815,Z1815⟩,⟨(R u84 Z2670 84),(R Z7747 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4538 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),Z5497,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6843,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R Z3049 u124 124)⟩,⟨⟨Z298,Z4954,Z298,Z298⟩,⟨(R u60 Z1426 60),(R Z5676 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7122,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3488⟩,⟨⟨Z546,Z5095,Z546,Z546⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6018,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z7543,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3826⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5248 u79 79),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u44 Z1835 44),Z6572,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2768,Z7803,Z2768,Z2768⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z5546,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z6862 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4981,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u29 Z1473 29),Z5720,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z7150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563⟩,⟨⟨(R u16 Z571 16),Z5138,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z7689,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3878⟩,⟨⟨(R Z959 u20 20),(R Z5272 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1869 u108 108),(R Z6672 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7845 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4234 u79 79)⟩⟩,⟨⟨⟨Z141,Z4687,Z141,Z141⟩,⟨Z1355,Z5592,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6912,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z483,(R Z5017 u120 120),Z483,Z483⟩,⟨(R u93 Z1495 93),(R Z5784 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z7207,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5183 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1755,(R Z6292 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z7727,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4079⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z5305 u79 79),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1947,Z6728,Z1947,Z1947⟩,(R u113 Z2933 113),(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),Z5459,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1987 39),Z6810,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u8 Z262 8),(R Z4922 u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1407,(R Z5639 u120 120),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z7028,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3357⟩,⟨⟨Z509,(R Z5064 u79 79),Z509,Z509⟩,⟨(R u93 Z1533 93),Z5990,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R Z7387 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5231 u79 79) u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z7770,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1184 88),Z5510,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2044,(R Z6847 u64 64),Z2044,Z2044⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4960,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1442,(R Z5694 u120 120),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z7126,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨Z558,Z5100,Z558,Z558⟩,⟨(R u93 Z1590 93),(R Z6028 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7559,Z2522,Z2522⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5253 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z6588,Z1847,Z1847⟩,⟨(R Z2782 u120 120),(R Z7807 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4211 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4608 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z5555 u120 120),Z1307,Z1307⟩,⟨Z2136,Z6874,Z2136,Z2136⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u8 Z366 8),Z4991,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1478 29),(R Z5734 u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2326 109),Z7160,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨(R u16 Z576 16),Z5143,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z7699,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩,⟨⟨(R u84 Z970 84),(R Z5279 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6681,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2841,(R Z7851 u64 64),Z2841,Z2841⟩,(R (R Z4239 u79 79) u120 120)⟩⟩,⟨⟨⟨Z176,Z4702,Z176,Z176⟩,⟨Z1360,Z5599,Z1360,Z1360⟩,⟨(R u44 Z2191 44),Z6982,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z491,Z5024,Z491,Z491⟩,⟨Z1500,Z5800,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z7312,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3644⟩,⟨⟨Z618,(R Z5209 u79 79),Z618,Z618⟩,⟨Z1761,(R Z6400 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z7733,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4103⟩,⟨⟨(R u29 Z1044 29),Z5424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,Z6744,Z1953,Z1953⟩,(R u60 Z2947 60),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1137 88),Z5468,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6830,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z282,(R Z4926 u79 79),Z282,Z282⟩,⟨Z1411,Z5656,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7033 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3395⟩,⟨⟨Z518,(R (R Z5069 u79 79) u120 120),Z518,Z518⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7493,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5237 u79 79),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u44 Z1826 44),Z6536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,Z7774,Z2731,Z2731⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4571,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1229 88),Z5527,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u8 Z2050 8),Z6853,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4968,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1450 84),Z5708,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),Z7131,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3527⟩,⟨⟨Z562,Z5113,Z562,Z562⟩,⟨(R u88 Z1637 88),Z6068,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2528 49),Z7599,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩,⟨⟨Z883,(R Z5259 u79 79),Z883,Z883⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,⟨(R Z2786 u120 120),(R Z7816 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4655,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,Z5570,Z1322,Z1322⟩,⟨Z2170,Z6879,Z2170,Z2170⟩,Z3202⟩,⟨⟨(R u1 Z408 1),Z5002,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5741,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z7165,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3594⟩,⟨⟨(R u16 Z582 16),(R Z5153 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,⟨Z2575,Z7709,Z2575,Z2575⟩,Z3886⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5292 u79 79),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1920 u103 103),(R Z6700 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2861 u64 64),(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4715 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1380,(R Z5604 u120 120),Z1380,Z1380⟩,⟨Z2205,Z6989,Z2205,Z2205⟩,Z3318⟩,⟨⟨Z497,Z5042,Z497,Z497⟩,⟨(R u29 Z1505 29),(R Z5812 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R Z7331 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5215 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1770 39),Z6428,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),Z7738,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4108 u120 120)⟩,⟨⟨(R u93 Z1082 93),Z5432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z6753,Z1962,Z1962⟩,(R u60 Z2962 60),Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4454 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨Z1969,Z6774,Z1969,Z1969⟩,Z2989⟩,⟨⟨(R u65 Z227 65),Z4910,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,Z5618,Z1393,Z1393⟩,⟨Z2232,Z7004,Z2232,Z2232⟩,Z3333⟩,⟨⟨Z502,(R Z5052 u120 120),Z502,Z502⟩,⟨(R u29 Z1510 29),(R Z5858 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2475,Z7362,Z2475,Z2475⟩,Z3682⟩,⟨⟨(R Z718 u80 80),(R Z5222 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1812 u103 103),Z6496,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2645 60),Z7744,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4124 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1169 u24 24),Z5489,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6839,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z295 u72 72),(R Z4932 u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1417 60),(R Z5668 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2255 44),Z7093,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3463⟩,⟨⟨Z536,Z5091,Z536,Z536⟩,⟨(R u29 Z1565 29),Z6012,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z7540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3810⟩,⟨⟨(R u16 Z793 16),(R (R Z5243 u79 79) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u44 Z1832 44),Z6556,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2754,Z7789,Z2754,Z2754⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6859,Z2083,Z2083⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u8 Z354 8),(R Z4975 u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1468 29),Z5715,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z7147,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3538⟩,⟨⟨Z567,Z5132,Z567,Z567⟩,⟨(R u88 Z1650 88),Z6128,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2549 113),Z7625,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩,⟨⟨(R u84 Z924 84),(R Z5266 u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1865 u108 108),Z6664,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7841 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,Z5579,Z1352,Z1352⟩,⟨Z2182,Z6895,Z2182,Z2182⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),Z5010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5759,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z7170,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3615⟩,⟨⟨Z594,Z5172,Z594,Z594⟩,⟨Z1751,Z6272,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z7724,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4066⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5299 u79 79) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1943,Z6720,Z1943,Z1943⟩,(R u113 Z2921 113),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4498 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z5454,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,Z6798,Z1975,Z1975⟩,(R Z2993 u124 124)⟩,⟨⟨Z244,Z4916,Z244,Z244⟩,⟨Z1402,(R Z5634 u120 120),Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z7022,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3351⟩,⟨⟨Z506,(R Z5061 u79 79),Z506,Z506⟩,⟨(R u93 Z1530 93),Z5980,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),Z7375,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3707⟩,⟨⟨Z722,(R Z5228 u79 79),Z722,Z722⟩,⟨(R Z1817 u103 103),Z6514,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7754,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4539 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),(R Z5499 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6844,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z299 u72 72),Z4955,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1434 u20 20),Z5688,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7123,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3489⟩,⟨⟨Z547,Z5096,Z547,Z547⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6020,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z7544,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5249 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1836 44),Z6578,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2769,Z7804,Z2769,Z2769⟩,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4603,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),(R Z5547 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6869,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩,⟨⟨(R u8 Z360 8),Z4982,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1474 29),(R Z5721 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z7151 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5139,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z7691,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3879⟩,⟨⟨(R Z960 u20 20),(R (R Z5273 u79 79) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1870 u108 108),Z6674,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7846,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R Z4235 u79 79)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4694 u120 120),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1356,Z5593,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6927,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z486,Z5019,Z486,Z486⟩,⟨(R u93 Z1497 93),Z5796,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z7278,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3633⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5185,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1756,Z6380,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7729 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4086⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5308 u79 79) u120 120),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1948,Z6729,Z1948,Z1948⟩,(R u113 Z2934 113),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),(R Z5460 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z1996 39),Z6813,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z263 8),(R Z4923 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1408,(R Z5643 u120 120),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z7029,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3359⟩,⟨⟨Z510,(R Z5066 u79 79),Z510,Z510⟩,⟨(R u93 Z1534 93),Z5992,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3738⟩,⟨⟨(R u16 Z780 16),(R Z5233 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1822,Z6528,Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z7771,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5514,Z1193,Z1193⟩,⟨(R u8 Z2045 8),Z6848,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4961,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u84 Z1444 84),(R Z5698 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),(R Z7127 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3500⟩,⟨⟨(R Z559 u79 79),Z5109,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6030,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2523 49),(R Z7560 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3835⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5254 u79 79) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,⟨(R Z2783 u120 120),Z7809,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1309,Z5557,Z1309,Z1309⟩,⟨(R u44 Z2150 44),Z6875,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4996,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5736,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z7161,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3585⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z5144 u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z7706,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3883⟩,⟨⟨Z979,(R Z5280 u79 79),Z979,Z979⟩,⟨(R u109 Z1905 109),Z6682,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2843,(R Z7852 u64 64),Z2843,Z2843⟩,(R (R Z4240 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4703,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1365,Z5601,Z1365,Z1365⟩,⟨(R u44 Z2197 44),Z6984,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z492,(R Z5025 u120 120),Z492,Z492⟩,⟨(R u29 Z1501 29),(R Z5803 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R Z7319 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5211 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,Z6408,Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z7735,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4104⟩,⟨⟨(R u29 Z1056 29),Z5426,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1954,Z6745,Z1954,Z1954⟩,(R u60 Z2957 60),(R Z4408 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4526,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R Z5469 u120 120),Z1140,Z1140⟩,⟨(R (R u39 Z2002 39) u47 47),Z6831,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u60 Z3009 60)⟩,⟨⟨Z290,(R Z4927 u79 79),Z290,Z290⟩,⟨Z1412,(R Z5659 u120 120),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7036 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3399⟩,⟨⟨Z522,(R Z5071 u79 79),Z522,Z522⟩,⟨(R u29 Z1554 29),Z6000,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z7514,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3765⟩,⟨⟨(R u16 Z787 16),(R Z5238 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u44 Z1827 44),Z6546,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,(R Z7775 u64 64),Z2734,Z2734⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4573 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z5528 u120 120),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2067,Z6854,Z2067,Z2067⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4969,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1451,Z5710,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z7133,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3528⟩,⟨⟨(R Z563 u79 79),Z5117,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1639,Z6080,Z1639,Z1639⟩,⟨(R u49 Z2529 49),Z7606,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩,⟨⟨(R Z906 u20 20),(R Z5261 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1856,Z6610,Z1856,Z1856⟩,⟨Z2787,Z7834,Z2787,Z2787⟩,(R Z4218 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨Z2171,(R Z6880 u64 64),Z2171,Z2171⟩,Z3205⟩,⟨⟨(R u65 Z434 65),Z5003,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R Z5743 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z7166 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5155,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1736,Z6216,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z7710,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4051⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5293 u79 79),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1924,Z6704,Z1924,Z1924⟩,(R (R Z2864 u24 24) u64 64),Z4314⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4716 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1383,Z5606,Z1383,Z1383⟩,⟨Z2209,Z6992,Z2209,Z2209⟩,Z3319⟩,⟨⟨Z498,(R Z5043 u120 120),Z498,Z498⟩,⟨(R u29 Z1506 29),(R Z5843 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z7349,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5216 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,⟨Z2626,Z7739,Z2626,Z2626⟩,Z4114⟩,⟨⟨Z1091,Z5433,Z1091,Z1091⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,Z2965,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1116 u24 24),Z5444,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1971,Z6777,Z1971,Z1971⟩,Z2990⟩,⟨⟨(R u65 Z232 65),Z4911,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,Z5623,Z1395,Z1395⟩,⟨Z2233,Z7007,Z2233,Z2233⟩,Z3335⟩,⟨⟨Z503,(R Z5058 u79 79),Z503,Z503⟩,⟨(R u93 Z1527 93),(R Z5864 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u108 108),(R Z7369 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3684⟩,⟨⟨(R Z719 u80 80),(R Z5223 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1813 u103 103),Z6500,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u20 20),Z7745,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1170 u24 24),(R Z5490 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2036 39),Z6840,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z296 u72 72),(R (R Z4933 u79 79) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u60 Z1420 60),Z5670,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7118,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3465⟩,⟨⟨Z541,Z5092,Z541,Z541⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6014,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),Z7541,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3813⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5245 u79 79),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u44 Z1833 44),Z6564,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2757,(R Z7790 u64 64),Z2757,Z2757⟩,Z4183⟩⟩,⟨⟨⟨Z88,Z4595,Z88,Z88⟩,⟨(R u93 Z1281 93),Z5540,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6860,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4977,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1470 29),Z5718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z7148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩,⟨⟨(R u44 Z569 44),Z5133,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1655 u80 80),Z6132,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7626 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3876⟩,⟨⟨Z934,(R Z5268 u79 79),Z934,Z934⟩,⟨(R Z1866 u108 108),Z6668,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7842 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4678 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,(R Z5582 u120 120),Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6896,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z455,Z5014,Z455,Z455⟩,⟨(R u93 Z1493 93),(R Z5770 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z7171 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3619⟩,⟨⟨Z599,Z5178,Z599,Z599⟩,⟨Z1752,Z6274,Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z7725,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4070⟩,⟨⟨(R u84 Z1029 84),(R Z5301 u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1945,Z6726,Z1945,Z1945⟩,(R u113 Z2927 113),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),Z5455,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1983 39),Z6804,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2994 u124 124)⟩,⟨⟨Z247,(R Z4917 u120 120),Z247,Z247⟩,⟨Z1404,Z5636,Z1404,Z1404⟩,⟨(R Z2237 u108 108),Z7024,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3352⟩,⟨⟨Z507,(R Z5062 u79 79),Z507,Z507⟩,⟨(R u93 Z1531 93),Z5986,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7376 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3708⟩,⟨⟨(R u16 Z729 16),(R Z5229 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1818,Z6516,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z7758 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4540 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1177 88),Z5501,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2042,Z6845,Z2042,Z2042⟩,(R Z3051 u127 127)⟩,⟨⟨Z300,Z4956,Z300,Z300⟩,⟨Z1440,(R Z5689 u120 120),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7124,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3491⟩,⟨⟨Z548,Z5097,Z548,Z548⟩,⟨(R u93 Z1580 93),Z6024,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z7545 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5251 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1838 44),Z6580,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2777,Z7805,Z2777,Z2777⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5549,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6872,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4986,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u29 Z1475 29),Z5723,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z7158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨Z573,Z5141,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z7692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3880⟩,⟨⟨(R u84 Z967 84),(R Z5275 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1871,Z6676,Z1871,Z1871⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7847 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4695 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1357,(R Z5594 u120 120),Z1357,Z1357⟩,⟨(R Z2188 u108 108),(R Z6931 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3306⟩,⟨⟨Z488,Z5022,Z488,Z488⟩,⟨(R u93 Z1498 93),Z5797,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z7285,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5188 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1759,Z6382,Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z7730,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4087⟩,⟨⟨(R u84 Z1039 84),Z5421,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1950,Z6737,Z1950,Z1950⟩,(R u113 Z2939 113),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4518,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),Z5466,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6816,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z2999⟩,⟨⟨Z267,(R Z4924 u79 79),Z267,Z267⟩,⟨Z1409,(R Z5648 u120 120),Z1409,Z1409⟩,⟨(R u44 Z2244 44),(R Z7030 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3392⟩,⟨⟨Z511,(R Z5067 u79 79),Z511,Z511⟩,⟨(R u93 Z1535 93),Z5994,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z7396 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5235 u79 79),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u44 Z1823 44),(R Z6532 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2720 113),Z7772,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4556,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z5516,Z1200,Z1200⟩,⟨(R u8 Z2046 8),Z6850,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u39 Z320 39),(R Z4962 u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1445,Z5700,Z1445,Z1445⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z7128,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3503⟩,⟨⟨(R Z560 u79 79),Z5110,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7589,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5256 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R Z6600 u64 64),Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z7810,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,Z5567,Z1315,Z1315⟩,⟨(R u44 Z2151 44),Z6876,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3195⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4997,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1484 93),Z5738,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z7162 u64 64),Z2329,Z2329⟩,Z3589⟩,⟨⟨(R u44 Z580 44),Z5146,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z7707,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3884⟩,⟨⟨Z988,(R (R Z5281 u79 79) u120 120),Z988,Z988⟩,⟨(R u109 Z1906 109),(R Z6688 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2846,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4704,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1368,Z5602,Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z6986,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z495,Z5027,Z495,Z495⟩,⟨(R u29 Z1502 29),Z5805,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z7323,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5212 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,Z6412,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z7736,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4106 u120 120)⟩,⟨⟨(R u29 Z1057 29),(R Z5427 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1956,Z6746,Z1956,Z1956⟩,(R u60 Z2958 60),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5471,Z1146,Z1146⟩,⟨Z2030,Z6834,Z2030,Z2030⟩,(R u63 Z3018 63)⟩,⟨⟨Z291,(R Z4928 u79 79),Z291,Z291⟩,⟨Z1413,Z5661,Z1413,Z1413⟩,⟨(R u44 Z2251 44),Z7060,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3413⟩,⟨⟨Z525,Z5088,Z525,Z525⟩,⟨(R u29 Z1556 29),Z6006,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z7523,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3793⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5240 u79 79),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨Z2748,Z7782,Z2748,Z2748⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4574 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5532,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6855 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4970,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1453 84),Z5711,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2316 109),Z7134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3530⟩,⟨⟨(R Z564 u79 79),Z5122,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u88 Z1641 88),Z6082,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2530 49),(R Z7611 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R Z907 u20 20),(R Z5262 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1857,Z6654,Z1857,Z1857⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7835,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩,(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4658 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,(R Z5573 u120 120),Z1337,Z1337⟩,⟨Z2172,Z6881,Z2172,Z2172⟩,Z3207⟩,⟨⟨(R u65 Z440 65),Z5006,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5745,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z7167,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5160,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1737,Z6228,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R Z7711 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4054 u79 79)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5294 u79 79) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1936,(R Z6708 u64 64),Z1936,Z1936⟩,(R (R Z2865 u24 24) u64 64),Z4326⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4904 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨Z2229,Z6993,Z2229,Z2229⟩,Z3320⟩,⟨⟨Z499,Z5045,Z499,Z499⟩,⟨(R u29 Z1507 29),Z5845,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7351,Z2435,Z2435⟩,Z3677⟩,⟨⟨Z671,(R Z5217 u79 79),Z671,Z671⟩,⟨Z1799,Z6440,Z1799,Z1799⟩,⟨Z2628,(R Z7740 u64 64),Z2628,Z2628⟩,Z4115⟩,⟨⟨Z1095,Z5436,Z1095,Z1095⟩,⟨Z1966,(R Z6763 u64 64),Z1966,Z1966⟩,Z2978,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),Z5449,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,(R Z6778 u64 64),Z1972,Z1972⟩,Z2991⟩,⟨⟨(R u65 Z233 65),Z4912,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,Z5632,Z1396,Z1396⟩,⟨Z2234,(R Z7008 u64 64),Z2234,Z2234⟩,Z3339⟩,⟨⟨Z504,(R Z5059 u79 79),Z504,Z504⟩,⟨(R u93 Z1528 93),Z5954,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7371,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3686⟩,⟨⟨(R Z720 u80 80),(R Z5224 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1814 u103 103),Z6504,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u84 Z2664 84),Z7746,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1171 u24 24),Z5494,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6842,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z297 u72 72),(R Z4935 u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u60 Z1423 60),Z5673,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2257 44),Z7120,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3467⟩,⟨⟨Z542,Z5093,Z542,Z542⟩,⟨(R u29 Z1567 29),Z6016,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z7542,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5247 u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1834,(R Z6568 u64 64),Z1834,Z1834⟩,⟨Z2759,(R Z7796 u64 64),Z2759,Z2759⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5545,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6861,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z357 8),Z4979,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1471 29),Z5719,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z7149,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3543⟩,⟨⟨(R u16 Z570 16),(R Z5134 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z7688,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3877⟩,⟨⟨Z936,(R Z5270 u79 79),Z936,Z936⟩,⟨(R Z1868 u108 108),(R Z6670 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7844,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4679 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,Z5588,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6897,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R u93 Z1494 93),(R Z5779 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z7187 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨Z605,Z5181,Z605,Z605⟩,⟨Z1753,Z6288,Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R Z7726 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4078⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5303 u79 79) u120 120),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1946,Z6727,Z1946,Z1946⟩,(R u113 Z2928 113),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4514,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),Z5458,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u39 Z1984 39),Z6809,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z261 8),Z4919,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1406,Z5638,Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R Z7026 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3355⟩,⟨⟨Z508,(R Z5063 u79 79),Z508,Z508⟩,⟨(R u93 Z1532 93),Z5988,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7383,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3733⟩,⟨⟨(R Z750 u47 47),(R Z5230 u79 79),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u44 Z1820 44),Z6520,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2708 113),Z7761,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1180 88),(R Z5504 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u8 Z2043 8),Z6846,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u8 Z308 8),Z4957,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1441 84),Z5693,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z7125,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨Z554,(R Z5098 u120 120),Z554,Z554⟩,⟨(R u93 Z1581 93),(R Z6026 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z7556 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1845,Z6582,Z1845,Z1845⟩,⟨(R Z2781 u120 120),Z7806,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4210 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4607 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z5552,Z1304,Z1304⟩,⟨Z2133,(R Z6873 u64 64),Z2133,Z2133⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4987 u120 120),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1477 29),Z5732,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z7159,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3574⟩,⟨⟨(R u44 Z574 44),Z5142,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z7697,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨(R u84 Z968 84),(R Z5278 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6678,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7848 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4238 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4696 u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1359,Z5598,Z1359,Z1359⟩,⟨Z2189,Z6951,Z2189,Z2189⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z489,Z5023,Z489,Z489⟩,⟨(R u93 Z1499 93),(R Z5798 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z7286 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5208 u79 79),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1760,Z6388,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z7732 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4099⟩,⟨⟨Z1042,Z5422,Z1042,Z1042⟩,⟨Z1951,Z6743,Z1951,Z1951⟩,Z2946,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),Z5467,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6829,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z281,(R Z4925 u79 79),Z281,Z281⟩,⟨Z1410,Z5653,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7032,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3393⟩,⟨⟨Z512,(R Z5068 u79 79),Z512,Z512⟩,⟨(R u93 Z1536 93),Z5996,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R Z7397 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5236 u79 79),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1825,Z6534,Z1825,Z1825⟩,⟨(R u113 Z2726 113),Z7773,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4567,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5522,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u8 Z2049 8),Z6851,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4964,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u84 Z1447 84),(R Z5703 u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2313 109),Z7129,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩,⟨⟨(R Z561 u79 79),(R Z5111 u120 120),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6060,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z7597,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z6606,Z1851,Z1851⟩,⟨Z2785,(R Z7814 u64 64),Z2785,Z2785⟩,(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R Z5568 u120 120),Z1321,Z1321⟩,⟨Z2161,(R Z6877 u64 64),Z2161,Z2161⟩,Z3197⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4998 u120 120),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u93 Z1485 93),(R Z5739 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z7164,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩,⟨⟨(R u44 Z581 44),Z5148,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨Z2574,Z7708,Z2574,Z2574⟩,Z3885⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5283 u79 79),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u109 Z1917 109),(R Z6697 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2852,(R Z4247 u79 79)⟩⟩,⟨⟨⟨Z182,(R Z4714 u120 120),Z182,Z182⟩,⟨Z1369,Z5603,Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z6987,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z496,(R Z5038 u120 120),Z496,Z496⟩,⟨(R u29 Z1504 29),(R Z5807 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z7324,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3671⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5213 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7737,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4107 u120 120)⟩,⟨⟨(R u93 Z1077 93),Z5429,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6748,Z1957,Z1957⟩,(R u60 Z2959 60),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5474,Z1148,Z1148⟩,⟨(R u39 Z2032 39),Z6836,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3041⟩,⟨⟨Z293,(R Z4930 u79 79),Z293,Z293⟩,⟨Z1414,Z5665,Z1414,Z1414⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7087,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3427⟩,⟨⟨Z530,Z5089,Z530,Z530⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6008,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5241 u79 79),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u44 Z1829 44),Z6550,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2749,Z7783,Z2749,Z2749⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4575 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5533,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6857,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4973,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1456 84),Z5712,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2317 109),Z7139,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3531⟩,⟨⟨Z565,(R Z5123 u120 120),Z565,Z565⟩,⟨(R u88 Z1643 88),Z6084,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2531 49),Z7618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩,⟨⟨Z908,(R Z5263 u79 79),Z908,Z908⟩,⟨Z1860,Z6656,Z1860,Z1860⟩,⟨(R u63 Z2796 63),(R Z7836 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4659 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z5575,Z1343,Z1343⟩,⟨Z2179,(R Z6883 u64 64),Z2179,Z2179⟩,Z3208⟩,⟨⟨(R u65 Z441 65),Z5007,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R Z5748 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z7168,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3613⟩,⟨⟨(R u44 Z585 44),(R Z5161 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1749,Z6244,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z7720,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4055 u79 79)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5296 u79 79),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1937,(R Z6709 u64 64),Z1937,Z1937⟩,(R (R Z2866 u24 24) u64 64),Z4336⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4906,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1390,Z5612,Z1390,Z1390⟩,⟨Z2230,Z6995,Z2230,Z2230⟩,Z3325⟩,⟨⟨Z500,(R Z5047 u120 120),Z500,Z500⟩,⟨(R u29 Z1508 29),(R Z5848 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z7352 u64 64),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3679⟩,⟨⟨(R u16 Z682 16),(R (R Z5218 u79 79) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1800,Z6444,Z1800,Z1800⟩,⟨(R u60 Z2633 60),Z7742,(R u60 Z2633 60),(R u60 Z2633 60)⟩,(R Z4122 u79 79)⟩,⟨⟨Z1101,Z5438,Z1101,Z1101⟩,⟨Z1967,Z6766,Z1967,Z1967⟩,Z2979,Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22514 ok22514)
