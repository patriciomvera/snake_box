import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 17181376568) (lf 57349)) (node (lf 127005338443943) (lf 105557948629016) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200121478) (lf 698134917183275016) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986864231) (lf 6124949611188743929864) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209028) (lf 756694358199435294) (lf 140748628820006) (lf 79791760605869320014209028)) (node (lf 130303739125901) (lf 10603839518) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 698139315632504846) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 8560226073697495678984) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854089) (lf 5235081283) (lf 1153052360450097232) (lf 26939175854089)) (node (lf 134702859493557) (lf 8265006130714777223212) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 15838961772) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014103650366) (lf 135249460641806) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48932092846103) (lf 9297942718657935556624) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 12080234548) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 936849887965347896) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 108861718052886) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 127557845188696) (lf 1409359877)) (node (lf 57728185999399) (lf 1135019264605519896) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1130504670667014152) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 7305586267904576503816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 1044936275599491120) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8264916056523206393896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262711230484) (lf 1130533258372415502) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664461493) (lf 1153056753664835592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114358941237388) (lf 138546787237955) (lf 114358941237388) (lf 114358941237388)) (node (lf 16577405095) (lf 117659287601196) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509781) (lf 1044925283906158628) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 8560181040999756775438) (lf 3326211) (lf 3326211))) (node (node (lf 156136825651220) (lf 9664315408) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592303) (lf 112163071557696) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 1044943975603830854) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 7674674279463350894614) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 747687701318516772) (lf 1006706695)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 140747891343368) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 94568939372588) (lf 1108016358136594480) (lf 774698310208405636)) (node (lf 35737416622097) (lf 954855485617012776) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106488855) (lf 1044920335634071572) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913385) (lf 6789140486433576091660) (lf 7986913385) (lf 7986913385))) (node (node (lf 3556974613) (lf 810727101253746704) (lf 3556974613) (lf 3556974613)) (node (lf 35737953443865) (lf 963865983540854830) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 7674521155976508391444) (lf 3162383) (lf 3162383))) (node (node (lf 303139) (lf 810740295393411096) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 639048) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1098992668690514000) (lf 1925349) (lf 1925349)) (node (lf 3293515) (lf 127554355527716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 89620801110040) (lf 8560118002699601379364) (lf 13355835527)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 891797947766325260) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 891787497708060680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387275) (lf 864790095440904244) (lf 8560262136579375169606) (lf 96216999387275)) (node (lf 64325255864371) (lf 138549740404776) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 1107970730551590934) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1153035863212032012) (lf 2072701) (lf 2072701))) (node (node (lf 17044108140551) (lf 6641584550441164013584) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548459) (lf 123156980039726) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 138001997414448) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 936830091722620948) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 1135001672419213336) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302557900) (lf 138552156323916) (lf 15302557900) (lf 15302557900)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517)) (node (lf 3359063) (lf 13288128560) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 129755660517446) (lf 1138821)) (node (lf 11745419399) (lf 963875879145439256) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 698139315229851656) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 9002641686692668473352) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174032212100) (lf 86866250981406) (lf 7969885243834116915238) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 8265105202209998159902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 738675560569667598) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 589891) (lf 8781695132953935151192) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 954857684640268332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 16510050422) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249042624) (lf 6789140487533087719438) (lf 17249042624) (lf 17249042624))) (node (node (lf 48932092846089) (lf 7822230214356251344912) (lf 48932092846089) (lf 48932092846089)) (node (lf 499765) (lf 8265105214304626065460) (lf 499765) (lf 499765)) (node (lf 778271) (lf 1130531062167699512) (lf 778271) (lf 778271)) (node (lf 3391789) (lf 130851950936086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 17181638744) (lf 2483200005)) (node (lf 57727649128485) (lf 639000) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504266) (lf 1130517864806744072) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638249700) (lf 8707538817509052563464) (lf 15638249700) (lf 15638249700))) (node (node (lf 3020038157) (lf 963862690173468712) (lf 1044943972181000240) (lf 3020038157)) (node (lf 131403384938639) (lf 7895990182247599030312) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1107970730014720014) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513849524) (lf 8707529812508821061644) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675923) (lf 1135023662652096579) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270054) (lf 138550008840236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15034163412) (lf 1071946881670430756) (lf 15034163412) (lf 15034163412)) (node (lf 3514795) (lf 1153035863346249742) (lf 3514795) (lf 3514795))) (node (node (lf 1288063580368977934) (lf 123154966773776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516143) (lf 12885540928) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 1130534361642156102) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375425) (lf 8707800033984021921814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 8560036937906308562980) (lf 1543626759)) (node (lf 128104447385737) (lf 774706002158518302) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 11543273516) (lf 7969930289725995352120) (lf 918828891447050372)) (node (lf 35737416572945) (lf 1134999473396187176) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 9002749775282748817420) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704687637) (lf 79170071887888) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 112161863598126) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 9932505108) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1008898681950502936) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 1135024762163740744) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 140751448268880) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 135250937036836) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 105557411520536) (lf 8560181053094384680996) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 7896071241543333707806) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412305) (lf 972862741059141644) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927759) (lf 1098953083654111240) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 1008905283517022260) (lf 8707908146763358076998) (lf 96217938911371)) (node (lf 64325255864357) (lf 7822203208151649861676) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 16845684774) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 1153049057351761932) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118208171532435) (lf 6420241635954756255760) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 138003205521456) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 1098959680723877908) (lf 3440927) (lf 3440927))) (node (node (lf 125905692565637) (lf 95662746484760) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358554316932) (lf 1135024762163740750) (lf 125358554316932) (lf 125358554316932)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3539287) (lf 15838576688) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 17181491270) (lf 1204359)) (node (lf 26940786663461) (lf 5235081240) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 16845438984) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 639585917098639368) (lf 15638257863) (lf 15638257863))) (node (node (lf 92368641532036) (lf 954849988058832926) (lf 8707800042780114944038) (lf 92368641532036)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 85221681004558) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1153040260990173192) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035389090457605750792) (lf 1008918477656555596) (lf 1153055659521900632) (lf 10035389090457605750792)) (node (lf 9002857884217955877012) (lf 112161729380396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 747687708499165220) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304157438144) (lf 7969741115451901263886) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84628054252196339615170568) (lf 7527136352371890192400) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1024061) (lf 9298167918430513791028) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1130537659237564472) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 738672805482364950) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122437) (lf 3506557) (lf 17181769832) (lf 1122437)) (node (lf 31339370061833) (lf 14227767320) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323595) (lf 1130531058946473992) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638233256) (lf 101164197019656) (lf 15638233256) (lf 15638233256))) (node (node (lf 81000834017446539126980612) (lf 783720896249823267) (lf 1044949469739221040) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 810740296735686696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564368533) (lf 738675560972320788) (lf 14564368533) (lf 14564368533)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 8264952088618760306734) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778323) (lf 1107975678689460260) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 1153040261392826382) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777367054) (lf 810734797835190296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 117660629778496) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 1130538759688732742) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 8707908120375079010326) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 918823943845543952) (lf 891802890870849572) (lf 4764917767)) (node (lf 1044928033423917192) (lf 783713201413275678) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556239) (lf 738675560435449868) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 747672308155727880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 95668450951214) (lf 8707908139066776682552) (lf 43432789811215)) (node (lf 1466419) (lf 11274928168) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 85222217875478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852466233) (lf 936825693676109836) (lf 7852466233) (lf 7852466233))) (node (node (lf 98966046916740) (lf 6346391609265000529936) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532881064) (lf 11677581358) (lf 105565532881064) (lf 105565532881064)) (node (lf 9224371956932425629850) (lf 1098969578946330662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 810742494416699416) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 954875276826361932) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1071975468972752984) (lf 1990819) (lf 1990819)) (node (lf 3293523) (lf 114360350015526) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852274697) (lf 116559171977240) (lf 8707836070477622345764) (lf 40133852274697)) (node (lf 59926672416781) (lf 954849988058873886) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 1130533258238197772) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040935654) (lf 7969822176946659196936) (lf 16040935654) (lf 16040935654))) (node (node (lf 783705509597364358) (lf 918839888039215168) (lf 1153056757825585222) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9297942734051098345516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 13288824902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653501) (lf 1153002877996924942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429708439) (lf 94567664025616) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 963869282075738164) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 138004547862576) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 8707800032884510294036) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 1135002771930857496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 117661971955796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 1130537662861443182) (lf 2007269) (lf 2007269)) (node (lf 3490139) (lf 2097200) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 130855843250256) (lf 1335443)) (node (lf 31339370061863) (lf 138546787188760) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101460473106039095304) (lf 1130494775062216712) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 1134993975838007326) (lf 8781623047872106397734) (lf 11476770955)) (node (lf 61026184060943) (lf 774711499716657192) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262711230546) (lf 1130517865209397262) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 8781713103371979554824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 1135019264605519939) (lf 1153055660595642472) (lf 114908697059465)) (node (lf 16577405107) (lf 1135001672419491884) (lf 16577405107) (lf 16577405107)) (node (lf 6510288969) (lf 828752501791981604) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 1044913185855242254) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 963849490866438160) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1008911876090298432) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 936857584546742342) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 8560027923010472411158) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 17181818990) (lf 11074183301)) (node (lf 101716168335525) (lf 15033171992) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 1098963530357309448) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 810742495423397932) (lf 1071975465952673840) (lf 95117487743109)) (node (lf 35737416622125) (lf 9297969753449839362088) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416725) (lf 828747553519894548) (lf 16443416725) (lf 16443416725)) (node (lf 7986798679) (lf 130851279847436) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893651) (lf 16912449603) (lf 1677893651) (lf 1677893651)) (node (lf 4362543157) (lf 7896071250339426730030) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130504672680280102) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 1153052356020912142) (lf 3178765) (lf 3178765))) (node (node (lf 999903581552459926) (lf 86866653331480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 138551351017536) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877)) (node (lf 3227975) (lf 101166076067876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 1071946878650023972) (lf 11208302727)) (node (lf 3154485291) (lf 8264925058224903012382) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 85221546786828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 8707610875103090622472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43433863667727) (lf 95668451000366) (lf 8560226107782356140102) (lf 43433863667727)) (node (lf 1466515) (lf 117659019165736) (lf 1466515) (lf 1466515)) (node (lf 135804250415315) (lf 972862741730230294) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693417238545760312) (lf 8707691942095406694412) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954862087049461892) (lf 711647910793822224) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 9298113871936450363438) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 140748629696550) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 135249863294996) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 954857684640038936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 130853024677926) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 1335320) (lf 972868784883105830) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 8265060166213724373022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15034097868) (lf 1130537656284774412) (lf 15034097868) (lf 15034097868)) (node (lf 16040902830) (lf 8707754990291166740488) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 12886237248) (lf 1153040265822011472) (lf 1187857)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 14496784472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 101164599672846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759301653) (lf 783705505234534416) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 918833285265195060) (lf 2056347) (lf 2056347)) (node (lf 6510338127) (lf 138005219033136) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 1153049057888632852) (lf 3309861) (lf 3309861))) (node (node (lf 10847144907794660253730) (lf 963869282075574296) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 1108019659154571380) (lf 7449944167) (lf 7449944167)) (node (lf 3490145) (lf 127555697705016) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 114362497499206) (lf 90119)) (node (lf 11342766215) (lf 918839882200645656) (lf 11342766215) (lf 11342766215)) (node (lf 126458200121478) (lf 1130480481410842632) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927751) (lf 630578717843881992) (lf 7449927751) (lf 7449927751))) (node (node (lf 92918464454791) (lf 774708756708950046) (lf 8560118003799113007142) (lf 92918464454791)) (node (lf 130303739076749) (lf 1134993975838097438) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 8707800026287440527368) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 116553870278723) (lf 1153055658985029712) (lf 44531361898505)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 16846258284) (lf 6510288983) (lf 6510288983)) (node (lf 1720439936224313406) (lf 17181032462) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31337759285257) (lf 7084360451406527102992) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 1135006070466002996) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 1130517868027969592) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 114359276273686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 129756868477016) (lf 2483101701)) (node (lf 57727112241161) (lf 116553870327832) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656552321162) (lf 891797947497889800) (lf 128656552321162) (lf 128656552321162)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 918826693899681832) (lf 1062950674377408560) (lf 1155085)) (node (lf 131403384971431) (lf 94569274638376) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564368595) (lf 1071941932995690510) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 78074720927756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114358941237384) (lf 14228414548) (lf 114358941237384) (lf 114358941237384)) (node (lf 16577405079) (lf 9298122878036193493036) (lf 16577405079) (lf 16577405079)) (node (lf 123159866687700) (lf 1130531060825522212) (lf 123159866687700) (lf 123159866687700)) (node (lf 3416479) (lf 1153030365788028942) (lf 3416479) (lf 3416479))) (node (node (lf 156136825651212) (lf 116557896908816) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592287) (lf 954868679756595264) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1130531063107223622) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 7969885235038023893014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 98966985793588) (lf 6789149506826970382372) (lf 1543577607)) (node (lf 128104447402121) (lf 92369580261406) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 140754333794312) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 738665108900970504) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918813498284261508) (lf 963864884028997667) (lf 140753461166128) (lf 918813498284261508)) (node (lf 35737416605737) (lf 963862685005971496) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426915254295) (lf 1130533258775068692) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913369) (lf 7305649320498383061004) (lf 7986913369) (lf 7986913369))) (node (node (lf 5704458261) (lf 864770297587499024) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 1008901980485648430) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 972868789379727398) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 8559964871516177481748) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 864783491727163416) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 14227767368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 1130537660848177232) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 129753378816036) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 94568939094040) (lf 8707691955289546227748) (lf 11208417415)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 44535523155985) (lf 1130512367516958732) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413527748780) (lf 936823494652854280) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87420906365063) (lf 954862087988478004) (lf 8707836089169320017990) (lf 87420906365063)) (node (lf 29140480991253) (lf 6641611587432091074604) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 11007123492) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037500) (lf 8707836057283482812428) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47830836387863) (lf 756683907067609104) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 9298167915131978907694) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 114359611818032) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 972858889278455828) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 864786790262095896) (lf 99517145063557) (lf 99517145063557)) (node (lf 14228750468) (lf 14227767374) (lf 14228750468) (lf 14228750468)) (node (lf 15906709733) (lf 1099005862830047336) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 13959299120) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 130855172161606) (lf 1204357)) (node (lf 15503581351) (lf 1008911876090232856) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 698140414741495816) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 78074452492296) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 918823944785068062) (lf 1153030367398641702) (lf 756683911430455428)) (node (lf 1062952877763674252) (lf 117658348077086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 1130493675953225742) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 8707836055084459556872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 138546787188803) (lf 1153049062452035672) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 11543314476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 16846340214) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 7305649321597894688782) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330428896601853558792) (lf 98965710602256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107765) (lf 117659824472116) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1130533261190987832) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 135249997512726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 129757942218856) (lf 9463472261)) (node (lf 31338833158153) (lf 138546787237912) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249052440094493458444) (lf 972862740790706184) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 128108541542568) (lf 90169080578056) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5167521805) (lf 1008898686447255592) (lf 1062958370958917680) (lf 5167521805)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832836821) (lf 698140415546802196) (lf 14832836821) (lf 14832836821)) (node (lf 1103514964915290292) (lf 90169349013516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270038) (lf 810743595270570030) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778333) (lf 1130534359360454692) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 8560262105793049591822) (lf 3547567) (lf 3547567))) (node (node (lf 1288081172555022350) (lf 138548129792016) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516127) (lf 8265096213702441074752) (lf 516127) (lf 516127)) (node (lf 141302345441489) (lf 1098987171132375110) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 1153035863883120662) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 774698305241579536) (lf 8707610890496253411364) (lf 2617368583)) (node (lf 128105521160329) (lf 8264916051025648255006) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028331806791) (lf 698140415009931276) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639757) (lf 8707601867903835865096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401540) (lf 1135001675037114412) (lf 1153035866164822072) (lf 918828891648401540)) (node (lf 11215908654132681343016) (lf 8265060171711282511912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038939215151174) (lf 738675561106538518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 8560036924712169029644) (lf 7986683961) (lf 7986683961))) (node (node (lf 83418980840614172431630340) (lf 9663873040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 954858784151945262) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 101165002326036) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 11274616856) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 15033172040) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1044953871208480856) (lf 1892515) (lf 1892515)) (node (lf 3457359) (lf 17181212708) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 105564055535640) (lf 8707755005684329529380) (lf 1122313)) (node (lf 24741897609229) (lf 8265006123018195828766) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1044920335097200652) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 140746615554056) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 12080021539) (lf 1153049061244076102) (lf 96217938911367)) (node (lf 64325255864341) (lf 7895990184446622285868) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 1269808) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 9003074034455920082956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 7084324422609508073488) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 127553751547952) (lf 15101305037) (lf 15101305037)) (node (lf 3473695) (lf 1107966880112836628) (lf 3473695) (lf 3473695))) (node (node (lf 6641602578041397330052) (lf 963865983540641816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 15033172046) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 140753058881640) (lf 16443613413) (lf 16443613413)) (node (lf 3359067) (lf 15972810800) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 118761215164496) (lf 1335431)) (node (lf 31338833174565) (lf 116553870278680) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 738675560167014408) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 8559928836122088685576) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 10940039198) (lf 1153035864956862502) (lf 1006739467)) (node (lf 26941189349415) (lf 138549069316126) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089988771796639890) (lf 891797947900542990) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8389566549) (lf 8707908112678497615880) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035389090457605734408) (lf 13691543628) (lf 1153056759033544792) (lf 10035389090457605734408)) (node (lf 9002857885867424645268) (lf 963864884029276204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 1130494776941264932) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 8560036925811680657422) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 864770298527350800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 138550545711156) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1107986673805738040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506479) (lf 6789140491931134230550) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 135255768875116) (lf 10000375941)) (node (lf 57728186064937) (lf 1008923970718318616) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082829) (lf 1130533257969762312) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 783720904101576748) (lf 1062963868517138480) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 7822230227550390878248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 747682760227078164) (lf 134704738771093) (lf 134704738771093)) (node (lf 974963) (lf 114358605185036) (lf 974963) (lf 974963))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 140748495478820) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 8707908115977032499214) (lf 3227913) (lf 3227913))) (node (node (lf 105014031999119) (lf 864777994168942616) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564847) (lf 9298122889031309770816) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 972891879123910736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 1153049058022850582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 918813493921603600) (lf 972867685371478052) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7527055295275178770462) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 1130493675819008012) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863553039) (lf 918829986595848227) (lf 1153049060304551992) (lf 43433863553039)) (node (lf 1482931) (lf 1134999473396236328) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 891797948437413910) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7047159865) (lf 972854491231944716) (lf 7047159865) (lf 7047159865))) (node (node (lf 116558232961156) (lf 6420178585559972954128) (lf 116558232961156) (lf 116558232961156)) (node (lf 516157) (lf 1135002771931119662) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130537658029604902) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 127553281785876) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 864785690750451736) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 13690847308) (lf 140750441922744) (lf 140750441922744)) (node (lf 1089999768121016482) (lf 1130534362850115672) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3342675) (lf 118758396592166) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926016521) (lf 116553870237720) (lf 8707908128071660404772) (lf 40134926016521)) (node (lf 59926403915789) (lf 963857187447832606) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396576851988690042896) (lf 1071941932861472780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407344877742) (lf 7674737322161552801800) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908618) (lf 918839882200670272) (lf 8560262142076933308496) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 16845946950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 90169483231246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 6641611572038928285712) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 1008905279020531764) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 130852286480432) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 1153035863748902932) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 864790088797028376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1108016360619688046) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 108863999754296) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 729663413244969092) (lf 3252619) (lf 134154378182736) (lf 729663413244969092)) (node (lf 26940786663433) (lf 112155421147160) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 85221278351368) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 774711505823563816) (lf 8707908129171172032550) (lf 13624254603)) (node (lf 61026049777679) (lf 7527046293573482151976) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200349672429731860) (lf 972862741193359374) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104664576213) (lf 9003074032256896827400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 116559171977294) (lf 1153056760107286632) (lf 114908697043081)) (node (lf 12819308711) (lf 8265096202707324796972) (lf 12819308711) (lf 12819308711)) (node (lf 53332287234073) (lf 891802896575283236) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 140747018207246) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 1008885487811231760) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 12885491776) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 1130517868967493702) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 7305658333195195957270) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3441023) (lf 135256305746036) (lf 1220741)) (node (lf 92919941079177) (lf 1135030259721961496) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832771277) (lf 1130537656016338952) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 864785697394393132) (lf 140751984590896) (lf 112709673787525)) (node (lf 26941189365777) (lf 8265006128515753967656) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 891797948303196180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279))) (node (node (lf 3556941843) (lf 711647907975200784) (lf 3556941843) (lf 3556941843)) (node (lf 31339638497305) (lf 8265006131814288850990) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 891803996086911014) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 82473304375316) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459918) (lf 963857187447488536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 13690830920) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1130533262801600592) (lf 876647) (lf 876647)) (node (lf 3293511) (lf 108862657576996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 1098968476816900132) (lf 13355786375)) (node (lf 11745468587) (lf 95668115193886) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 137998104920076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 9002758780282980319240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81605370723237347941498886) (lf 11678277678) (lf 8707800060372300988486) (lf 81605370723237347941498886)) (node (lf 1990835) (lf 9298122875837170237480) (lf 1990835) (lf 1990835)) (node (lf 119311441748119) (lf 1044920335768289302) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 8707754992490189996044) (lf 2072827) (lf 2072827))) (node (node (lf 116560313360516) (lf 711647911196475408) (lf 116560313360516) (lf 116560313360516)) (node (lf 1414164371881738282) (lf 8265105211006091182126) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794717) (lf 101165472088112) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 17181081620) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 963864884028997656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 140751985139800) (lf 7047258149) (lf 7047258149)) (node (lf 3473749) (lf 135251071254566) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 548888) (lf 1044926379994775590) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 112160789856286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027423888) (lf 1107970729880502284) (lf 14027423888) (lf 14027423888)) (node (lf 131407344877742) (lf 8781541966586139164680) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 12885450816) (lf 8707908152260916215888) (lf 9346855575561)) (node (lf 134702322573477) (lf 864785691287486508) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 114358739402766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945346069) (lf 7822203192758487072784) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 8265060178308352278580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 17181925424) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 1153055654958497812) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 1008905279020367896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15436792007) (lf 9298167937122211463254) (lf 15436792007) (lf 15436792007)) (node (lf 7986815079) (lf 1130538762775740532) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 129754720993336) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 118760544075846) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 105558351282200) (lf 15503532199) (lf 15503532199)) (node (lf 48933703852103) (lf 698136016694919176) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 8559919828922833928200) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 810737553727979550) (lf 1153022670817132582) (lf 92918464454789)) (node (lf 846771849111306380) (lf 8265096195010743402526) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718232147) (lf 10403037198) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 8781587002582412951560) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398543) (lf 117653516124227) (lf 1153056758496673872) (lf 44533509398543)) (node (lf 134702591025317) (lf 918828887084433452) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 15973179502) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224555201) (lf 6125057700878335901710) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945329673) (lf 810727102596153360) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 1130522266074546232) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 118757322850326) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 130856380121176) (lf 1409392645)) (node (lf 31339370061861) (lf 117653516173336) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 7969669054559328321544) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020005387) (lf 92369916117032) (lf 936857579513495600) (lf 3020005387)) (node (lf 105015105872015) (lf 783718698971414568) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771155) (lf 1130534357884059662) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 1152999579327774732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114358941221000) (lf 14227767363) (lf 114358941221000) (lf 114358941221000)) (node (lf 16577257623) (lf 123156845821996) (lf 16577257623) (lf 16577257623)) (node (lf 14564376788) (lf 1062939682415673380) (lf 14564376788) (lf 14564376788)) (node (lf 3449251) (lf 7969930266636251168782) (lf 3449251) (lf 3449251))) (node (node (lf 1279072875734794252) (lf 9298113855443775946768) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 532543) (lf 963875879145553984) (lf 532543) (lf 532543)) (node (lf 123709890961617) (lf 1130533262130511942) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506491) (lf 1153030366324899862) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 79169333690384) (lf 7305658340891777351716) (lf 2617319431)) (node (lf 101716168319113) (lf 6420241643651337650206) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 698136016963354636) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 7305649318299359805448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 1008900885470511148) (lf 7969885253729721565240) (lf 7527046280383705464964)) (node (lf 26941055115281) (lf 1008898681950765096) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834326425623) (lf 1098963531162615828) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913337) (lf 7674584201973245181964) (lf 7986913337) (lf 7986913337))) (node (node (lf 46732801155093) (lf 79169669234704) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 11677532206) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 1130522264866586662) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 90169885884436) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 92363808899096) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 1135023662652096584) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 1107999867945271376) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 130852890460196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355901063) (lf 95660598911000) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 7527136360068471586846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 936833944040112140) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 972852292208689160) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 954862082686738484) (lf 8781623065464292442182) (lf 96216999387271)) (node (lf 64324987412501) (lf 783720897994670124) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 16845668388) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 9002983962463372509196) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10256777027746147745798) (lf 756683907470262288) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 138002668585008) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 1044916484390125588) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499013) (lf 95662343831576) (lf 99517413499013) (lf 99517413499013)) (node (lf 15302492292) (lf 1008923970718318670) (lf 15302492292) (lf 15302492292)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 14496235568) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 134153707094086) (lf 1335429)) (node (lf 8486285992611741450374) (lf 12885426200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 1130485978969063432) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 6051171642093026263048) (lf 16040927463) (lf 16040927463))) (node (node (lf 92368171745412) (lf 89620801503262) (lf 7969930279830390702118) (lf 92368171745412)) (node (lf 8707709974640019669132) (lf 9298122870339612098590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 747682759824424974) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8781623031379431981064) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 112155421147203) (lf 1153051261475323992) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 1135001672419442732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 2097307) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304157438144) (lf 8781388847497343172622) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330573011789929414664) (lf 9297969740255699828752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499757) (lf 9298122882434240004148) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 1130534360702631992) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 17181098006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 134155988795496) (lf 10000343173)) (node (lf 57728185999397) (lf 963886874261880856) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 1130522262853320712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 91268592222216) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42334217707533) (lf 11275624488) (lf 140750776483888) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 95668786282536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 10403086356) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298262528114529304756) (lf 91268860657676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 1135024764781297750) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 7527082325669036064814) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 761939) (lf 1098968479434702884) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 8707836058382994440206) (lf 3383707) (lf 3383707))) (node (node (lf 1288081174635470870) (lf 774706000279355416) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191888) (lf 1130537660177088582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440961) (lf 8707836062781040951318) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 9002758795676143108132) (lf 4764852231)) (node (lf 828755251310133384) (lf 94568603549726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523106831) (lf 10403020812) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 810743601377476654) (lf 8781623057767711047736) (lf 1171471)) (node (lf 11215841098488869093392) (lf 112161460944936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103366625961301253300994070) (lf 747682760361295894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 828739301008605196) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136283283) (lf 1134986279256260624) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 963865983540903982) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 1071947981182058534) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 108861583835156) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 1134999473395925016) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1135030259721961544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130531064315183192) (lf 1990891) (lf 1990891)) (node (lf 3178833) (lf 11140464678) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 4832387096) (lf 1153030367264423972) (lf 40133852209157)) (node (lf 26941055082509) (lf 105563719991326) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388905489) (lf 1130531059214909452) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449731119) (lf 7305739390291907379208) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 12080930868) (lf 1153052359779008582) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 2056240) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 9003083041655174840332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671546503) (lf 774698305577123856) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 98961281581108) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 138004279394352) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855906) (lf 1008901980485435416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 47834058006599) (lf 1135030259721961550) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1130534364192292972) (lf 1941733) (lf 1941733)) (node (lf 3391835) (lf 16375513136) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 127557308317776) (lf 1204363)) (node (lf 22542605918217) (lf 117653516124184) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1130493675550572552) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 8707502788712033533960) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 10603749406) (lf 8560262118987189125158) (lf 5033287691)) (node (lf 26941189316623) (lf 6420241649148895789096) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 1130512367651176462) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 9076842994153359736840) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 13690830915) (lf 9003074085033454960744) (lf 79724190736521)) (node (lf 12416606375) (lf 1008900880974069804) (lf 12416606375) (lf 12416606375)) (node (lf 48933972287513) (lf 90170355744804) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 1153012773601722382) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 105562780467216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 105558351347776) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1130538758749208632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 7305649325995941199894) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 17181802604) (lf 11074117765)) (node (lf 57727649128457) (lf 14362001432) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 1071941932593037320) (lf 15906480331) (lf 15906480331)) (node (lf 7449960523) (lf 114358336749576) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787531) (lf 783720897659125804) (lf 140751447654448) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 8264952085320225423400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 1130494775867523092) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 118756651761676) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 1135030262339436640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 864786790799114286) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154291384394) (lf 91269867372582) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3293449) (lf 1153049057485979662) (lf 3293449) (lf 3293449))) (node (node (lf 855771350710796430) (lf 86866250678296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564831) (lf 123158187999296) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909264) (lf 1130522267685158992) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 954842291477438480) (lf 1044925280483147812) (lf 9597689991)) (node (lf 1044936279962452104) (lf 783713201815928862) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 747682759690207244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 7674593206973476683784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794827) (lf 918829992434565166) (lf 1153055657374416952) (lf 43432789794827)) (node (lf 12148170899) (lf 116559507521576) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1130512368188047382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862694456) (lf 1098955282677366796) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 116560313360530) (lf 6641539514444890226704) (lf 116560313360530) (lf 116560313360530)) (node (lf 499755) (lf 8265096203806836424750) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1107976778201088038) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 129752305074196) (lf 3408153) (lf 3408153))) (node (node (lf 88253503491431971867082756) (lf 94562832187416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 1135019264605536332) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130537661385048152) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 127554489745446) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 123156241842200) (lf 1153049058962374692) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 10603790366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396644407632502259728) (lf 1130534357749841932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407344877742) (lf 7969885227341442498568) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 963875884313002048) (lf 8707836094666878156880) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 7896017206044386557996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 13959913552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 91268994875406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963857191810515078) (lf 7084333429808762830864) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 12080185396) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 138004682096688) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 8707836061681529323540) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 98960878764056) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298167936022699835476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876133) (lf 1130538762373087342) (lf 1876133) (lf 1876133)) (node (lf 3375457) (lf 114361557975096) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 135253889826896) (lf 1089541)) (node (lf 57727649128487) (lf 1008918473160097816) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 137997836484616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 82472499068936) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 1153049059096592422) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 774711500119310376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1153052355618258952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 117653516173347) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577454265) (lf 116559775957036) (lf 16577454265) (lf 16577454265)) (node (lf 6510288921) (lf 1130512369127571492) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 7674737325460087685134) (lf 3260675) (lf 3260675))) (node (node (lf 156134677839884) (lf 9664266256) (lf 156134677839884) (lf 156134677839884)) (node (lf 16980091053) (lf 918839882334961728) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 972886381565771846) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 140747555078166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3473791) (lf 17181868148) (lf 1351813)) (node (lf 128104447402149) (lf 16912449560) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513101) (lf 1107970729612066824) (lf 15906513101) (lf 15906513101)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 94568939323436) (lf 1062977062656868400) (lf 112711552868493)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 135249326424076) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 774698303697911824) (lf 5704425491) (lf 5704425491)) (node (lf 3825639465) (lf 105564793733166) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 675621311187435540) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 1008893184392282136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 1135019264605519944) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1071971070926241872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 114360215797796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 1134996725959720976) (lf 140748494602276) (lf 10134610055)) (node (lf 11611234443) (lf 810734799580200990) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 828747552983023628) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 1153012773199069192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370723245044590043142) (lf 11677491246) (lf 8781587036667273412678) (lf 81605370723245044590043142)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1071941933532561430) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 9002902897670079692812) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 138001057775664) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 1153012774004375572) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 1008900880973791256) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674957) (lf 117661435084876) (lf 15369674957) (lf 15369674957)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (node (lf 3490133) (lf 17181229094) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 138549404860440) (lf 1071947978161651750) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 963857187447881758) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734800) (lf 1130538755796418572) (lf 123159329734800) (lf 123159329734800)) (node (lf 1990771) (lf 1153030365385375752) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 1135012670153392192) (lf 1153049061915164752) (lf 26939175854093)) (node (lf 103916265447589) (lf 7527136367765052981292) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 15570526312) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 118756785979406) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759301641) (lf 7895990169053459496976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 891813891691561016) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 90170020102166) (lf 3211559) (lf 3211559))) (node (node (lf 10847144904496058220550) (lf 12080021528) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14362927238) (lf 138552827412566) (lf 14362927238) (lf 14362927238)) (node (lf 7047274567) (lf 76974940848136) (lf 7047274567) (lf 7047274567)) (node (lf 3539297) (lf 134152767569976) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1106053) (lf 3178857) (lf 127556637229126) (lf 1106053)) (node (lf 127004935774343) (lf 954868679756480536) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 1130481580922486792) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 8707493781512778776584) (lf 7986798663) (lf 7986798663))) (node (node (lf 756683911430455428) (lf 864780749256523806) (lf 7674737338654227218470) (lf 756683911430455428)) (node (lf 1062952877763674276) (lf 116558836432926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 16845488142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1153035862943596552) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 1335368) (lf 8707908156658962727000) (lf 26939175837705)) (node (lf 134702322458773) (lf 94563235069996) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 16846274670) (lf 5973401673) (lf 5973401673)) (node (lf 17249042656) (lf 738668407435853838) (lf 17249042656) (lf 17249042656))) (node (node (lf 48932092846101) (lf 810727102998806544) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1044936279022436408) (lf 6375989279) (lf 6375989279)) (node (lf 3375405) (lf 129752439291926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 135254426697816) (lf 2483134469)) (node (lf 26940786647049) (lf 123151745400856) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 936833943771676680) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 8559964864919107715080) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5167489035) (lf 954855490918711336) (lf 972886377069330480) (lf 5167489035)) (node (lf 131404458746023) (lf 783718699374067752) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443416787) (lf 1098963530759962638) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513980596) (lf 81373255860236) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 1135023665269669972) (lf 1204243) (lf 1204243)) (node (lf 855785096216887446) (lf 9298167914032467279916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15034163414) (lf 1130533259848810532) (lf 15034163414) (lf 15034163414)) (node (lf 3482023) (lf 8560226076996030562318) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1008911876090347584) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 1071965573368102982) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 7969930271034297679894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 756694357259911184) (lf 7969741127546529169444) (lf 4764803079)) (node (lf 128105521160357) (lf 7084324430306089467934) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906480269) (lf 698139315498287116) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944845590572) (lf 7969732104954111623176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828891648401546) (lf 11544059948) (lf 1153030368606601272) (lf 918828891648401546)) (node (lf 35737416605713) (lf 11274879016) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003799) (lf 1130537656821645332) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815065) (lf 7969732107153134878732) (lf 7986815065) (lf 7986815065))) (node (node (lf 3556941829) (lf 918813493921251344) (lf 3556941829) (lf 3556941829)) (node (lf 3825541145) (lf 8265060175009817395246) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 91269397528596) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 954855485616750616) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 14362001480) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 134151425392676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 98966985670680) (lf 7969885242734605287460) (lf 13356032135)) (node (lf 1417261) (lf 864777995108745246) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 1130517865075179532) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960527) (lf 1044909887320358920) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938927759) (lf 963869287243235380) (lf 1153040265150922822) (lf 96217938927759)) (node (lf 31339638464533) (lf 783720898397323308) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 11141341222) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 8707908114877520871436) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10671546515) (lf 92368640737296) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 864790089333997620) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 118757658394672) (lf 1024093) (lf 1024093)) (node (lf 3408159) (lf 1071938082557001748) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 918829986595848216) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302557828) (lf 14362001486) (lf 15302557828) (lf 15302557828)) (node (lf 1908965) (lf 1108013062084804712) (lf 1908965) (lf 1908965)) (node (lf 3490135) (lf 15570108464) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 135253218738246) (lf 1138823)) (node (lf 1384489) (lf 1135012667535654936) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 10402988040) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 6124958618387998687240) (lf 16577798375) (lf 16577798375))) (node (node (lf 92368641532038) (lf 954852741804097566) (lf 8560226090190170095654) (lf 92368641532038)) (node (lf 1062952877763625100) (lf 123155906297886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1130494775464869902) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 9076770936559321677832) (lf 8389566579) (lf 8389566579))) (node (node (lf 10035244958226898321416) (lf 954875276826345539) (lf 9003083083436616695896) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 7896125292435443646508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 2097403) (lf 6510288981) (lf 6510288981)) (node (lf 17248813248) (lf 747675606690611214) (lf 17248813248) (lf 17248813248))) (node (node (lf 10330573028832560988180) (lf 864770298124697616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107757) (lf 123157382692916) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1098979474550980664) (lf 14967038111) (lf 14967038111)) (node (lf 3408175) (lf 6125057705276382412822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 135255500439656) (lf 11074084997)) (node (lf 57727112224777) (lf 1008922871206674456) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 1044920334828765192) (lf 14027432139) (lf 14027432139)) (node (lf 15638249640) (lf 9127198728) (lf 15638249640) (lf 15638249640))) (node (node (lf 5167751181) (lf 1134999476013858856) (lf 972891874627551280) (lf 5167751181)) (node (lf 1071952929991475342) (lf 7084360464600666636328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449557) (lf 16845537300) (lf 16443449557) (lf 16443449557)) (node (lf 1135041811574325428) (lf 9395634188) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 7896017207143898185774) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761931) (lf 1130537657895387172) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 8781623034677966864398) (lf 3178761) (lf 3178761))) (node (node (lf 1288081174635470862) (lf 783713199668314136) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1107994370387132486) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473729) (lf 1153040261929697302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 864780748316999696) (lf 828752495148138532) (lf 2617434119)) (node (lf 1044936279962468516) (lf 7084333437505344225310) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 16845471756) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 1153011673687425032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 9002983986652628320312) (lf 25840603766799)) (node (lf 11215908654132547092496) (lf 1008898681950814248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 891789696731316236) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136283269) (lf 6198817656675055681552) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 1008901980485697582) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 1130534359494672422) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 783720896249823256) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 16912449608) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130533263338471512) (lf 1925283) (lf 1925283)) (node (lf 3244369) (lf 101166210285606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 112155286855704) (lf 8560262117887677497380) (lf 22541666230281)) (node (lf 59926672416805) (lf 86866653675550) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395921) (lf 1062934733606715404) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503516619794991923246) (lf 7674674271766769500168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 711647915559436422) (lf 1135006073083625524) (lf 1153055658313941062) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 95669054717996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 12349300792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 5534689832924518449166) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118208171532423) (lf 774698305979777040) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 954862082686779444) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 129752774836272) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 1153030366190682132) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 11677319192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 16912449614) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901)) (node (lf 3440987) (lf 16509747248) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 129756331606096) (lf 1335435)) (node (lf 57727112241189) (lf 589848) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 747682759421771784) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 1134996726899245086) (lf 8707836071577133973542) (lf 9597722763)) (node (lf 61026184060967) (lf 6641602578033813061672) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 936833944174329870) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 1153049057083326472) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059469) (lf 1135019267223158860) (lf 1153052362060709992) (lf 114908697059469)) (node (lf 12416606359) (lf 11543363628) (lf 12416606359) (lf 12416606359)) (node (lf 5973385241) (lf 137999715532836) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 972855590743572494) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 79170072281104) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 963875879145504832) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 140749837656120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 7969732112650693017622) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3383707) (lf 135255903092846) (lf 1155205)) (node (lf 57728185999369) (lf 1135024762163740696) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980237) (lf 1130534357481406472) (lf 13758980237) (lf 13758980237)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 1044953867785797680) (lf 112711552835723)) (node (lf 26941189365801) (lf 98967321215016) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832803989) (lf 85222083657748) (lf 14832803989) (lf 14832803989)) (node (lf 974935) (lf 129751768203276) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 864786791201767470) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 137999849750566) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 8781713106670514438158) (lf 3326217) (lf 3326217))) (node (node (lf 999886538786652302) (lf 918821190502694936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 9298167925027583557696) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 1044949473161969744) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162439) (lf 11006246948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 1062939679261065252) (lf 10134560903)) (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1130494775330652172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 7969741112153366380552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794823) (lf 918829986596020270) (lf 7969930297422576746566) (lf 43432789794823)) (node (lf 16308936883) (lf 9298113868637915480104) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 936833944711200790) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338057388088) (lf 140746883989516) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 954862087049461892) (lf 7084261372214724771856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1130538757541249062) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 134150351650836) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044227608610) (lf 94563234840600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 8265096220299510841420) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1108004265991782488) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 129753513033766) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 286744) (lf 828753594659766310) (lf 79790579942186610048679940)) (node (lf 90673421184014633310388236) (lf 1134993975838048286) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556881) (lf 1098963530625744908) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040935598) (lf 8560181037701221892104) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206178758790) (lf 1008911880586788928) (lf 8781623070961850581072) (lf 783713206178758790)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 16846028880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 9529851918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 783705504831881232) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 1135006070465953844) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 138005084799024) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 8707908119275567382548) (lf 3260709) (lf 3260709))) (node (node (lf 10846892702916925472774) (lf 918833285130780696) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768159698950) (lf 138552693194836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 140753461534830) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 118759604551736) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 17181573200) (lf 872488965)) (node (lf 31338833174537) (lf 13690830872) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 828747552714588168) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 810740302842593320) (lf 1153052357631524902) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 7895981175048344272936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623764) (lf 1130531059349127182) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664461525) (lf 1153055654153191432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936828446616682632) (lf 639043) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416508055) (lf 8265105209906579554348) (lf 12416508055) (lf 12416508055)) (node (lf 5973286937) (lf 972867689868099620) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 7969885230639977381902) (lf 3293443) (lf 3293443))) (node (node (lf 156136825323532) (lf 112159850332176) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1130522267014070342) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 7305739397988488773654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3506559) (lf 17181884534) (lf 1105927)) (node (lf 101716168335497) (lf 756691603649003550) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432077) (lf 1130538755527983112) (lf 14027432077) (lf 14027432077)) (node (lf 9224444023324234301610) (lf 135249057988616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 918828892922937388) (lf 140753058463792) (lf 112711552835717)) (node (lf 26941189333009) (lf 92364211814440) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426915254343) (lf 936833944576983060) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 17181016076) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1677893637) (lf 783705503086870544) (lf 1677893637) (lf 1677893637)) (node (lf 3825639449) (lf 95662746697774) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 7305586274501646270484) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 10603446296) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 117653516173384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130534362313244752) (lf 1892581) (lf 1892581)) (node (lf 3408201) (lf 118758262374436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 1134986279256612880) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 15772000427) (lf 7896017198347805163550) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 1130504670935449612) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930401964) (lf 828737101985349640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365067) (lf 1135002774548742190) (lf 1153035867104346182) (lf 87420906365067)) (node (lf 31339638579221) (lf 9298167911833444024360) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 1098963531296833558) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 8707800028486463782924) (lf 2056427) (lf 2056427))) (node (node (lf 17044108140563) (lf 6420223621556246741008) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548467) (lf 9298122879135705120814) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 108862053597232) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 828743699055116308) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 11543085080) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295867525) (lf 123158993305676) (lf 14295867525) (lf 14295867525)) (node (lf 7315693605) (lf 1071984265065775208) (lf 7315693605) (lf 7315693605)) (node (lf 3539285) (lf 12348489776) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605869320014209030) (lf 138546787147800) (lf 1098969576328527910) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 1008893184392675358) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034097808) (lf 140747891376140) (lf 15034097808) (lf 15034097808)) (node (lf 7986913395) (lf 7969930263337716285448) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 112155286896707) (lf 9003074071839315427408) (lf 44531361898509)) (node (lf 103916265447573) (lf 7896071249239915102252) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 16846225512) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640521278) (lf 130851414065166) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346057) (lf 95667175669776) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 1008905279020580916) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 1130512370469748792) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 101165136543766) (lf 3227943) (lf 3227943))) (node (node (lf 11745435815) (lf 1135006070465789976) (lf 11745435815) (lf 11745435815)) (node (lf 15436669062) (lf 138553498501216) (lf 15436669062) (lf 15436669062)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535)) (node (lf 3162467) (lf 135252279214136) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p32307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73412e801aa437011c90d523da256054291dc3af079548e600985d2a46f182c1f9c3d707e548d630b8670a4670f5c02983f4a4630b4c1bd522f86c60dd4142522d83fa48ae33c872ea45304cc26d8492a40f1024903522786c61542912c121011d269611f861900b208324c6c2910ced26264d2898d0d2626224d2c6950d2e2692911c4a32411488603d87738ee62094398479990361e6290fc62703f6486633c88068f2b208c3ca5207a40e486403d521da4021f3290dc3d707e61ede03d87b72433208c3974835906a20dc3ea52178022005407752159aee1b046bc52139b8648463608dc6a41f10542038c24a41b096c155520b893220b43ecc8210fb1482601883e68d13174c36e86890aa1481e0e1877b03f9451e2f586eb0cb2111c8a3865a90531834315472390521c8c902c7f70b2d480e4e58625142d207e41686d50e4b1c9440f520190461eda8ffd1ff24023f541088fc0a40308a410e8fb4a3ff3edc7f382171f9947f600180b0a3f707040ec51f980ae0222371c38b0dc547de3068628a3eb072c30c85d28d0b1b7434251f3821a26728f8c73d0ee947be12d837aa28f1c241ca867722fe451c8c5825b0d4e0c1414246858d0a15428f6d1ed021603f477d51ed9d46041475940cb8d461bda063c0c70012032a8f1d1e30b2d47ae1d380d9035d474e1d091d28d3f1a7c34d85d2a3d31adc37e51e7871e191437351e58b32478e1e091e18ff21fec3d841b9832e06e237cd1a50ed1125e2cb849703410f562b986f882b71b6c37b86f90d0617ac2e9415582aa002c0ad43d3839200bc2f98305048a07c2048c3d506ba0f4a047c091000e023a38cc03b07c51c5e00287190e2d13b603284eca3bf16648eec701236744bc3fa475790421d5a276c4ed23653f862f383e0896b011c08384b51fc1476e2ed81d8896b041c022803f23723f32253c4a7096a154216dc2db06f547662b78448a3af0b4c19451d58076055a8e9c3850781474600a8174a39f072401e801aa39b12242a851cb84b60a123a5c8250e95204e4118812994732946518550a39317d401e83e4a38f20943b951c589c60ff28e1c61107fd470627184008143066c05051bf8c3e0ab28dbc1df00351cae3b785990e561ff23b2d1b70ec946f633282b0a29f1c9c3b547cba29e1f2a8ddc6370ce146e630f83fea36f20dc3fa51b584b60ac28d9c61b080546c630f84028e7b206c39e47c9906e1f223a6c8150e99204640d8810a35f15b41cd91ad8db61be23f0c8370fc146ae3ad87f68e4f1c9c3e5478990561e228d4d13f0fed469e3f08837104d1f9e3fd87e6a34b1c943f251a3872a46123c8c79f10421d72396c25b22d51ca60cb819b01dd03d623b845d01ea1ca44ce8bc1168a034c2c283a90cda1c0441a883d0e5a1c9c3d488270f221f2c22c852f23462e6c16082a106aa0f028d1c705179e467c5ba91a187260d241e5519f8d2a0e2c372519d86660f2a8cdc79f104220b28ccc6150ce1465e12d82aca32b183c3144fe58bca1a9c2e486288c63145c5e1462f8c5e16fc31847299fca1c1407a84770b56168c2b58728a2ff17242e68670a2fb16fc2e08670a2d3447c418490783461b9c051864123091db6306862e8e5326745e08bcf0b0a0e44483917f14ea0eac0d787650eda1cb43948827107e456c8b886ff16ea0d248be49078722159c0cb81b9037603a48b4890710621ca43b081a3014602a45858395087a4612483c391120e456c346869317860f7c00d8133025a12ea8c9c6ff232344bc413518f9072463689f9170a3170e541e55171871245c28c4c33106de0ad28c3c1cd039e0dea7f2cb9b01ea11dc1c18fe522ea460412d8bc1158e16141d2844116ea0ce41df87a90e5a20d43808665230707fc1565179a2f20efa7f2c56b0b5611dc07a87091fca3fb437686eb133a460c05180a91616461612d828aa30710fc7575179a24a1c027f2c68d22e646048bc86cd1fc946064ce82c7161545e68bc8fe6a2ff26745e080d114e945f636286c31fed45ee2108550a2f31a3436d8fe50da21b0c7ef8fef0c1e18bc31482410b82178c33886fb22ef0d841565175859226728b9c6db073a195c37d51718ace1a54372516fa2be0efa8b6c7ab0eb720ac3ad43bda2be0ef2220c39904b607748b58441050d45ae0ee8399050945a607581ba8f3b20ac3ce516787be006a8b2c1a10dca04dc34684baa2c70b4c12d839906f545862b381a0a2bf44fc3d5515d932e03644ac515b8ace1b928acc5e50c51455e2f883e6a2ab1dc433cc8230ef503d623b899d076a03d233bc6770b8e19e207ac39f178229d40688587035e1db4394883f01e9454e16083c081eb0e7c380866d07662d12079c0f3001e03d28a8c841077a1ece39587b28fff161438047158e2a1ffc2de514f903220f28a6c701054220f48a5c8190f2145262c48700a28f0ebc384478d906e1e328a2c12d0035450e0cb81baa283122425d513f905620a289ec3c1227706bc89cc7a9226f20dc3b25135835e44ce41f91318ff61db2897c837106944b61e5835f065144ae1a78393079544a61cc8286a24f0f04892c835106e1ea2891c3a107060ae41e080a90f6244860d1911f8e521d823a3c75b10561d1a1e2c5790b310f0e1e28353078544762ad8383034116762be83a30359166e2ce852b0b3518fe31f83750aa1) (ReplayFast.packedGroup 6 0x3efe410805707fa3efc779921f1f7611345df84bf1f924a2c55f83251f6a08647db528b841e090c97d482180ae0ff498c928b011203e47798fbb089a208298cc057262f0ff491652fb9de63eec7da8fb7009a4af630582950f0b1e1491b529f8bda0f92410cef31f823eec02685fd10414a2e7df86d31f8148b67e084071f75487e7df84051f75481e98a860b052a1e128f4d17d23ed476e8bf92faa28f0ed4824c58d22853c3630691ba906f11342258f0c9057036c94181fa8f0b1ef43c281fa904b209482a82192091209611082332081208e30c820c90430fcc3dc87cf103711d42c8852690331d3400248038c22100a400c609240d125e2ad84968ff7087c91647f98bfe487a3f9c637228d18fe36f863e8fe3011494f47ed80a64af23f5c3d725150be609782f88fbb07048ed40cb8db6032a3dac58123d1075e0e081d683ab07040ea41db8382076a0fbc1c303ed07ee0e181fa83f3070c0fc43f187ae0fc21fbc3d707ed1dbe3da876e8ec71ed43b147c18ff61f023e9c7fb0ff11e9e3fd87dc8e431e9c39047378f4e1cda3d1c7f30f4510763f9841c8e3f1fcc38f47bb8fe61eea39fc7f30e7d1f1e40c87c68e9320643a4479f90421e7a3d2c82b0f491c76415871c8f8720ac3e14535906e14d23e7c81b0f9d1cee412873a8e27208c38945bd900616f23e8c8010b7914d63f585348f831fc429a47a58fda14d2243c7d3090d1e8e3e88486883b1f0420e435b8f4a0d6a38ec7a306b5001638e80048e371c6c00247138e26001238fc71f00091c863908004a62b182c029844d07e54c4e30b83faa5a3013496852778a4249da950c0532541181e2068606a4cb072493249a5839626920ecc5df03b148de029923687ab1b6c1ea51eb8b0e47aa988c3af2315471603291c4a38301948e04135833204d2345c6dd0d1509960e68264841b072c10641f3839207ca0f8c1c903e107b60e481ec83df07240f746f78db61bda37ac6db0de91bce36d86f283d707240f541b7832e06da0dec197037906d60cb81b48df71b6c37d515b8722456a8b9c57322e54c3e21f83e4a61b0dbc1b48328a5c70aa433b527f891213ba147c0df00350a261448361051d205602781c325c6205493f530b802a030290fc21d243d4c2602d93078c2e0ffa197c4e1065d4c1631b8658a57317b495c53038766458a3b0c76106b61fec3d242a78396269415182a725fd1e163d38784a60314e427752ff862a0dea97ec5d10b961afa97dc6150d7d487e0e18297243d486690c8626a3bf15ec8ef52f9810e4bde00480f0a52b4a5431352758c3649d23ebc82b0fad4bd616e814a87eb0f5c1fa52f380ca46c2931c067236112de25b926283fb070c0fe52f1838617fc0fe52ef87360dea976c0fb00f54aae2f592aaa5d700ec00d43f589820fd227bc1c309ed1fbe25885248fcb14d43f288210fdd4ba60308402a5cf041c03d480d8e6e203431352e5901a1cda971c12902f60592275d22b00ed139e27584e68e6b1cd416687f30f3520163c285bd0f4e2012970c56f09754b7e30892dd80b60ffa407c825101d1d0641187408ef71dec16652db81ee0a4416652d9805a023296bc5e7254712c495147a1906e1e841ad52d58c2249ca94fc1c304364a7a969c5e301014b46301845307e54b3e1ca8284a59b036c3a187b88f2b183c315477b8f2a1dea965c3ad064e0d7c1e552c98c26090c958474f90461d3a963c6330c914b160948164a587172c00d52c1862e0dea95fc29101e14af61eb928b25424a5e94b87baa577178c95cc037088e0f9295bc445256b10dc2a844e789ce1542303c0470c0d4ace30892b18bce18b2957c7bb0cde1fcc40b40818c6e197203fc07f00020202956c60d0ce94aae34186eb0d494aa63ad8766a54f070c30481fca54b1a0c35f52a380760f9a950c1c30c1607f2916c1c302fa48b403f529f852a07ea94ec29101ed181e1eb8607097e0fd294dc0070be212bc1f352998962054a94bc7f30f05136e26f84db0aa14a56900880689ef0a5c0fd44f589ea14fc27b529380ce46e2948c48909e54a3e34185f10ba54a362f884af24113b16011801f1d894a2e30384c907e910063f98734865f186c02d8400865b0cb41b3832ea51300ac08a924ea50f17943165285838649fa941c77f0e87206c3a15281800e05d293fc5ff009e07f240ac7810ea720543a9527d8496023a189c06107fd0c3e189835f061d49ee37f9279a26606b293bc5690b1616ba93ac4e107f549ce2f38628a4e349c47a581851fed49c60c181891ea149be93792711f8208ac7fc5271845e08dc7dc526f9c7238c41168e2aa4db40f47e582ed1eb549ae0e4803503d549a61d1857d23c527ce1a3834313e51abe3578f511fee05e47c246af8d5e3d2c0c08f3a8d5f061c0bd8f7e8d5304b40a846638d5e170c354465f8cc6170432f478b90321e2a933c7090a6d49962fa81f2a4c712a42a852618c6e19ca92fc0970181497634186a6a4b717c435341bb86c60d742c681baa4b30ecc1935257825a05d292ac5bf0b8219ca406c7a7101907660e0802704e60762929c12d02ad494604b80eca49f025c062524d8db61c2a925c3af236916de1b482868b6b15a42b583e88a6f16dc29b85b4a4930a1c147825d0185491e1d78672a48b16342d75243812e030a920c09701dd0be617c8150a47f)) (q (ReplayFast.packedGroup 6 0x1d455b8aa315c21a540a0851f015e19147718eeb1d5212cc3314e499c724eec0578e070c8a38663128ae0959b046470483ad08ee2eec77283d101220e4c1ca834d16fa2c4450f8acd277a074c0a080751c923864776c03903d53b9623b8bbb023238242d5870517c2159c772834d143e2b349de851f00ea3a22772cbd30b0a03341d683cb06be0e4c5be919f104e44dc8978ee514f6039c50f86771692147c19f866d219938261d68477277e02441e585ab0e0a0d7c1c983951fca4f0c08b811926ca38245dd8be116fa1a5450f851f067e433a772c3ab1dc938260668fe50cbe3bb470493b50b0e02bc5948af922e20eac4139137225e3b960d886ff1dbb0574358832a9c13443c9dc864516162be434a8ee51c12103476e53b997264f2451e510f9db23b8c3688eea9ddb3f9432f8eed16ea2be45c980af0c8a27f428f8ee29ddb197c77693b52796039c33b80af16162ca49dc89df0d2a147c88753cb815e2932776d3c91dda039c4df4eed8cee28a47768a3ca7930cfc7584eed8d2a3bac776864527714f0e23b937127853cde33b8b3315f22e4c5c080d90cda191479b53c783fe0aaa9e2ca7b17a62f845be858722e20eac413912f0e02199433682b116914f0e95e811ca78320bc3e380af08594efe1a6862ea77b2eec3128acca7772a8c3128b0aa77319b457753b78bd207b29dacb17015e2f4a9d9c0af0c8a3b9a9d8c0d915594ebe03283fc9f371d243b54e1f9f364ebc02980511c3d4ebe7cd8e53009e38827cdc043008a011c7cd493b929224fc06c893aa75b17a49d5c02f03dd4ea6020810100ed4e9e39793a58cf24a828a2c05d22894e8e30581faa5df1aac35282d325dd4d469a8810724414e8604b80c8a73f008c0839221270512d603e84b500fd4e762ed8626a737018498353998bea4c3a411c05f104517362e686aaa72f00d40f753958f520f029c9c2e703a94de62fa9378a723089c2f082ed00ee4e3e3b981daa6df00e49b7538d8b1e450a9c5c5f5007a4cea9c4c0390be60c1c0f853879452118451c5385806e0f8a9c1c5db26a14e062fe840f0046176c9bb537f8b9a1704355537d8bb617e499f9350a5db007c02092eca6f7138c8d85379807a0f9a9bbc80d00f54dd626e84d70aa11dde3bb81daa6e712c438c52958bf2112c94a53718bce4c3a99ec03d2679455e01d9156a61f00dc987533d847a4cf227bc60509ed4dbe12385e926db0c0c0f8536b80ce470a9b4c603003e0424225921aa6cf0b4c19553658c220c4a3bbc77702951d363a68780a6c71814022810305364d8603d935fa45607ea9aec20f0c5d4d6e309862ca6b3187c106535780b2023297bc11925ee02229aac4070c4d4d4e025915526314a5694a83f2a57f015408a8097257d4d46013826d23f54d3e2719188a69b17cc0f8534b85a60ecc19553498b7e0ffa9a3c39923094d1602b808ca6870ebc895533fa38e4cfa23ac44d08e94d0629f85aea67f2024313533d8c2617a499dc20d03e24c0c0f753398bea07c299bc15f0e254cd64cc894502c62562999c39507964cc61b4828aa65f17d40f7532d805e07aa3bbc74d0eed4cae018808aa6530ccc19653218bfe088c0fd47858c16014c14b844b0f094afe30580530cf24afc0fd428f8bfa101c990412d825a0a3c92b48238552208a31dc3b506550fd602883f481330a0431d8098a64f0eb41e653258b2e1e943fb52cd809a4b4414c92cca6470b4c18452fb84c6174a903c6b71449418625c83e8a0bf171c32c4099813209927ccc51d0a0628d27cac60d1f27178c3154f918ada1bca784c5ed07d120961d783ce9043012c903481b8c6e4a3a401cef31006016482f8fbd10422094401881b00b246c47848fba9f1f053409a481b80b2206c7bec0310119206e7cc805923623e542fe804d089a0fcc3dc87cf047e3e4c7c881051035200e7798803104220947be8f099f7a11347c78a1090073c244018fba9f1f2efc0b1906114dd3c267798fbd104220948c48f8f1e1247fc830931e9e1346244128fbd1e12083c97d4f8f9f2a11347c7531f938a2b0c0b18a3ea6330a540fd52258486023282fc243011a00ac912471b8e36036a412c8250c5e417a95ec03120d3179c1f24825a0be092c7dc918920be4c6441240dd820a03727cbc3b103693e4e7cb8f930da63e627c7cf8f00963e547cc8f91043a4af2830c3b50369410e04d80c2904b46248344743904a4184821821d209d1c6e3a1871aa63b15042d753178b1a06da916c129004a487e0498716a2af12e48ab518980b60ff2401c05b100541a690f8fbca0bf3ef498b805b2459411668d8d1d0aa13c2e1d99188904300c44104f09889a3eea410c05710423c24046824b1f713c2602b808d00ae3ef441083fd263a0224090931f1e1608fc784844d20bd3c2e10783fd1f7a3c2c2268ef29e1741a4785904520a217fc90e8679100e189c2eb92b920d54c7e02b83fd011203e4107931f047e3c24830905f009a17f4990c3f30f7248043e7880708e6189c21285d507c94c7e10783fd25f54c7602b9317a62e3ef2941c5fd07e5487602582950bfe07ea7dfc617080511d62fe83f3243a11d206ec04b052a07ec94180dc9043015c7de83fd10424c647df531ba52e4a8298cc3331f7a3bcc7dd844d251a4b5c1878fc71e8a0bac5c04fbf9f7e3ef2945c5e30c51) (ReplayFast.packedGroup 6 0xd8c1ba828b1ade51cc6828c6f0a7a15142a7854b0c7e00746288c010bbe089c8fd87710cf22a5433e8c55008a13da33ec63318a2177c00e822723f6471c40487710e9e4b1463586130482317462881c1001a0d8c1b8803b0bce311c18485d305ce19f445c8ae30cd61c52962c5f90c4e103c20b8c6118d200ec9bd91b1188e312c25e8d25808605dc9624a9586c60dd4145819b032e349454a5481806235baa3ac29901fa0b32a39c19b0332473a6b7c1990336473c6b74d25853203dc6224c6f9a4a51cc6374d6f9ade52041b18375051606641b5819b0036072c1569487291651d4692948518dd349613682711a49522ea458299052a3532a45c54f0a8a14f42a58c8d29130a5c65154878336065c07b4d6fa9020d8c1ba828b03320dac0cd81971ade31646b98d1504e6006c0e582ad1a6a51d414d80f71921521662a8c4518a20a541379474a90706640cd9482a6c3066c0cb80f70e520a4407c9360a907072400d54818332066c00d947f8b96173c338547d87460efaa3dd47b0422089c60b547b9a22086c6095479a8f208a410e8d10a8f334841088d46a8ef172c2e28628a8eb06640cd88b3003551ce1378c50a8e303e439440cb8ae20e6c065538b8c3e019c9c5546f815e068aa36c6df0c7a1542a35c1cd03960aaa0b7c55b279d05a60b4816f003551a634e86a10ba5518612c80d328c1519e1da858f02e206e2a32c5c90b7e1aaaa31c55b28a9518615d83a90cda4532a2fc3b502da06d2a2ec55b28aa46ac2cb545b88d215e4a2cc55b28aa515e8d5859886ab06bc13dc7650b2d09de13d835504ed51561c680a90345514e0ff82aea8670334090519b8106048a27fc48309fe1272825c3ab28650bd672590730446412a159d19b05e90abe1598369055d507e2c1941ea8a307fc196544f81ea11eaa26c3b3289707fca24d30d0559511e35b9430a88b19b41505443a24a1bfaa1cc56d2871510634c82f2826b124409a543f872e46b2a1ec3970e0a0f428a4c3ab229150ee1c381d3067a0bd29f6c13727d9173638286f7235a17ac2e6865ca8731c148d65437875a0f2a8d0c3932341207e35b881f22b550ce89981b0a37b03348de4793a2621e4a0d2d43322d20692704c5691c110bc61ac82f08dc71a5437146738c2a19caa1ac1ed0be617bc37d54338c8a158c37451e78ac6479a216c41b085950c624184fd099d50be292942d8b1616caa15c3a527ff16049ff54298d6e509e1d286fea84b20cc9e05423869a0f2a41ac48309fa1adc24e88350dfd50862c1912f283f0eac9ff51938b060eac35b91932781507623b856b0b5d505e05c9416a837077418454198c2618a2a0bc0b3003550560ee824ca82711dc05e8657263950462f683e6877b0ef4372540f8d620574196420384060c9aa06d15f0dcd502e2a38448a813106c21453f987164fe2a03c5f107c9501610a907aa807082407282aaa8031d8c3ef53ff8d6e1bfa9fec28527f717bc0f853f985e61e7c41686e4a7ef07749f993f58dd60a1a9f9c1dd06154fc61ca91a0a7df122427853ed8d1a0c329f5c4b30a6d4fa620d8458a63b4c7422453e787221b9a9f2c05f00354f8e23d8536a7c3015407b53df824204941428055048a38629eec0bd05154f6e2af919ea29f453c22c53d9872e4682775c3b71dd54f5e1d591350dfd1f2e30d83fa88ab1f2c22a53d58146190414553d38cda1c029e8c1491ef54f3e0a081a0a79b44fc8cf53cba40640e29e4cad10cda2ab29e2c7010f9611629e1c55f0d261b929e0c69322b54ef68c886e4a7771b549dcc72510751f0624187030f8220fa9d9c7d90931480e5e0866d168946861d783d0a21f0ebc15844a5894a1542886c3ed09a538262c58e089dcb3b942154f3782920692775c0e72091382629085b08c63039c15844b388ee0eb47048e49096616ac1e88091072e0d343184ee58f8e1d7a70cc02f011918c6818910d1c3112ce1d684b320923924704847708ba18c43828ee507960d841ca93c50cbe3bac8878ff7068e0cfc55b8a63278e3cda3f3c7e7107d3bae775910f947a158c4fe8a2913be467c20d864527813b9623b8e09096618c438283ad209239241a68ee5221e3bac32f89fd143e272c51e920313be1a540e98645222a41cc2f981eca21f443c77589fd147a28a48b885870756209c89787010cca19b492589ee9dd7147c5dd8bcf0ac63baa887c9bf0a3e29d2772c4771c1212cc318834d0e0a3924772910d20411b6641687250db144369de92030ac63bac3128ea9156d3bae5ba8ea98716467c0a08831223e068270cce19179d18c61d690491c920f440488361072a0e5c1a68eeb0b6215a43188ea89dd741242c58eeb1d53197c7728ea927893b965e78ae10c4a4082754d10b221a19149dd4acd88461542259ce0908ee045c08c8acd1dca1c1425983951d5247242f690cf850a097c32c50cd89763f9601d929e8c6318c450b8513146118c628f86309dd73bac50b850714693bae285851f178d3aa68e48288896711dc704811702322b3472484b3069a472412a4e49875a4682259cee50e0a197c7758ea91fca12cc7244fe5958e0cf45ba4eeb9c920e342598b0a9dcb0eb41e8809106fa0e4c1ca839706660d3432f8ea98aca39242598ac716ea2c2c5e786950282074c05781a50f220bd2724c9df147a480c9d944b39c92))) (q (q (ReplayFast.packedGroup 6 0x198434d868a83830d8c1ba819b033217ec8e782850cfa33ac0cb8417046a105420792ab1b6631947628fbd1b320704136938327363efc3b88779023e325c271840110962544049804119ae4cdc9d4467d8332066c8e7867d0bf633ac0cd81971162300461a8c13184e09b4114938302161dd43cc9475059a3014148812501d922c60cc819b082e08d420a840f255636cc6328ec51b7a3ef46cc826d27061dd43bc879908020b3414b8d3f03964dec00d8cd700761c5e3a78cbe8cfb17ec675801d06ea0d8ca3982851872105c207867d18d2314463080230bda10f47f283e118fe311c2579167188a31dc020939102ee4e0233ecd2d1a0a31fc11a867d1a3e1c5c64d467d98fe08d41b183710bda526421e803b07c212bc188867d1962320438bc26d2706523ca3a467d86ea0dac63f82b1020e007c11a88b104da32240498041053202bc5968717028219f238bc0af0276234c46b87169163007c11a8d51238e34cc644809300820a6445888b515c604ec38b4d51820e007c39887970e9e51d41668c8326f6522a696c107003e08d42a785450a7a152c8228da71b3a09b49c185ed293210f401d83e10eea1de465d84af0f3210046d582cd0e9e1b0414b8cd31b5e0c9469d4c3986c60dd4a3982850bf633ac00e8371180230d4609826d04524e0c3ba879928ea301463f8c23081630ac2f69499087a00ec1f08c09095e30e418882ed15f131fe1ba836b0336065c07b91bf062519f639880768bf706640cd91cf0bf502062f680808bf717ec6758c0f046a31fc311801d0cfa007c0838d2d1ba22b1c8dc82509a5b17f402391b100f6347c200880b0c4e17542ec8d2d195710f44b1c4af07c119f6675823518d231442ed80230cfa470407c872922cd19f66758235260e31cc4b185f901f2189c97294708bf733ac607823518fe4aac33e8c69259a51cc62885db004651c4200880b0c4e17dc2fd8d51195519f60cd8199239e33ac60792ab18fe4df46e88ce3294219f29bec01f046a066c0cb85fd008e486c9cf8fbd26d211346948c8926c203dc1548d109ba308d4311854f0a8a14f42a59045273e4df402280410086369c69d8c9319a6208c18f82548cfb08d49cf937d008a01046e88d430cfa326aa50c23504da4e0c9cf87750082010c3cc82cd05225284a438c82a8e301ec0219381a942312a966c1990336473c8e052ab821a041c63251c198a231848d8c0472701258e3948ceb06ea0d8c1b583710562459c4b189772916187c8d891c109c20cac11c834d050a263c15c896ca2cf04040838c449be704943944d9780a61fe26acc09301fa114c9664d5189c2100a699c229270531fe675801d06ea06641b1819b18fe30042f691cf050a304c114937d186a18dc3668c3918821bac32d4081887a020263fcceb046a00741ba819906c6066c36986cd0d8e473c1428cab18fe31dc6c78d2d273e01141908d50995708d463d8d31273e4df402280411be6355433e8ca898ff066c0cc91cf046a32ac9558c7f1a664e7c9be80451ab132ae0cd8199239e08d425c91671b2e31fc6998cab003e51c49c151678dd6459a655c17f030a0c8c65544b580fe12d40868c64a2cf17b40cc819b0cb6197c2e791669bef37dc30c86151aa937de6f9861d1a9935662f58683255637dc6ac94a58c6e47d2a51c2171a2952860cc819709c605d2a4fc1e50509527602280431a6a0c7c668549b841e08dc1178d5b26da3452a4cc5ed292f10f41f25495808e08ac0c4807ca58706640cd92c2a9270dd41b5819b032e18343099491855a03daa46c5e726b535be3b98076803b33ac00e8d008e9f010c0bb80768c7f177c11485fd081618fa389c09301fa02c231fd33f03b100766b7801d0062303a00ecc4d0c7e35bc00e81070e9e52340238713101a3274a4382910552351c10d860b03f61df48e381d9007a3482406c0470bae08d420785fd26ed1c4e02383d7020e0074049880d007a00ec6908cc10382089c0ec87710ef21c4c200813900ed20362eb8235081e17f440692eca91b0074983810704e2368411a948d0e621df43cb82cd052200ec65d9487192648749d48d3b02ee060c669831f1af952362a781990a8a14f42a5819b238e07648e79044a90310549cd8da0a8e31de420084b498df31bc6cc84131b3931be204840d1b651d3e8f4863e8cfb066c0cb82a901ed18fe29e854f1ade15142a5863f06ea0dac33e82ad0e9e083c6378227046a08c400683710a9600f469094711a3131be3a7820f06ea0dac33e82ad0a7a15142a7854b0c7e35bc0068371290231bc1148225185e307ca38c6130bce0c842e992870d151d3e1ba836b0cfa0ac41488d6f0336065c3a7948d28e200c4600548fa38e1e5aa38c271059a1e5c8e381d918df00f40188c128e9f0dd41b5867d055a0ac41488d6f003a51cc637874f0bbe47ec3ba8799059a0dd41b594710561523607c80ee9173187c189474f803a153c2a2853d0a9631bc62881070e9e0b343cd8401007632c4a428077008e22e2a42c18302ee346418f8cca8cfb51cc33e8ce2a58b15f41aa4a95807632c245cc31320891d3e2fb861f0c26346c69080470bae103c9bb47159826083ca3d8235041a184c690467da90251cc33e820f28f6089c114820d0c2630ba33ec67d28e6341463781d90eea1e64a3a819b032e03dc642467da902) (ReplayFast.packedGroup 6 0x338c1128cee83831e5c0e08797096a4e6c67848b58a9e151429e854b18c209b48224797896a0dd4a39800319d600741b582ab0f2e22d4a4588c112de009c1368a951a661dd439e85ed00620f9421287130e6a324a54acc9d052a351a4b7cd11052a3222460c637255922d6675879706d60dd415584b506c651cc14288b50b9622cc13683ff1a3522d600188378332066c018801a8f2f12d40018c610e6b00c496183fe896b51cc67a800319d60dd40cc836b033612d4155873518aa31146288211020a113414a8aa711b225e4042801a8e6b0dd425a836328e60a1467a800319d60dac1ba82ab0332066c01892c30036173c33a948b1166236413688368e2b113414a8ae6896b0d8c1ba9473050a33d40018ceb003a313425a8199033600c400d8715117a09b4671471586c60dc42038405282234846e584af096209b46f18cc106220bb445b44b5803a178ca49862883830dd41b58c04800733ac1ba836b0336065c45a8d870006309c6cc92ab0e2a36f40e082ad1a7e03dc14b811f192e114c4bc41c1916a000c6138d871b32011c54e8ceb255631940e08dab06ea06641b1819b039612d439a82851f7a09b43cb824125d6360465f8cb10f3735bc9c947979f7a09b46cc84b50c2615142a58797063e0c8427c8cd71b8a132454f47979f7a09b41b183711b024a1c6e0830b05d22a5a39acceb116a07046c38dab0c261c541ba836b047a08346f982b0896b06640cd8227239e3ef222fc21b0c16486a001c00311822a744b7845f19d622d495584250382361c6d5801d0a9e0dd40cc83630a8a0dac29e854b0336065c8e7828525a62c2439a90451b4e089c1368a95089e1e5c3cd8c93238e100407b81d5096a0ab40e5801b028200ec65d47358a9e151429e854b0336065c023844b089a34a4651822704da03dc03d82910e692c265848c60953b06640cd91cf0c0d25be4608d8712de31842048ceb116a4aac00e81c11b562a742fb8603237631ca54ec04724360fcc10d822704621ef462a8c5118ba1cdc9b7831f00f2311c0bb8c4a92df000c212837503320d8c0cd91cf050a4ed2460c003084a33ac0e088b51b0e36ac00e837503320d8c0cd8c011846473c1428c1325a609b461a844b162d000e0cc819b000623048e78c12918333ac0018c011b0e308c0e088b51b5600741ba83630a8a152c0e8826d050a2304107822528f6307c18f8321181613e461e84c91f2a2c4c2258c3491830d8c1ba81d1050a000c6008ceb04da00740e088b51b0e36ac2f1896f181247dc6118199033630d422588c125d525be1b1837503a20a146008ceb04da042c6c38c23038222d46d5836b0336065c09b8715186a112c54e896f1a3e524408f471599d600740e088b51b0e3c346d54003803a33ac0e088b51b0e36ac2f1854f0332151429e854b03364aac38a840918de318496b91cf19764114113826d00062a548fb8da6952b066c0cb9475059a4a746494003803e1e5c3cd873b238e100405881d50006050403b471599d622d4955801d0382361c6d585e30e2a318454a820f04364d6c62a4b09889631ca54ac19903362a548e78c50952b011c00e85e3004601ec39987cf0f9a47dc63947158e2a33ac54a822706c60dd40e8828515322c141b1837503a20a1467588b5255606640cd8b09003604944244b0986c60dd40e8828519d6089c00f88b52556361c01d83df12da2c2408f8cb31976050c0a4807f0ee60752659c227003e066c0cb804726a201ec2dc8731238e075407b9361029207fc6594a95803e33ac45a92ab0382361c6d5801d0a9e06642a2853d0a96066ca399045008e3544118947b1996072c3de873700f2521454a801a9aa3178c9b48d7c8f9b112c2394715803e33ac6c38199033609b438a872f24021f348e78ccb8a9e151429e854b208a34640238d51063e0c8466587eb1a613546023947b1aa11f36675826d116a00740e08d871b56178c11887cd26d251cc6bed1f71a51354668893150c164d8464447cd84da06640cd91cf1a351c56675826d116a4aac6c38715008e01140218d3b1a36334ca41831f007235f465d8231030601fa38acceb04da007c45a92ab0382361c6d5807b00f2086c11887151a76346c6be831f26de334c0bb8cba8e2b33ac118821b04da22d495581c11b0e36ac00e819903361c5423987cd24020fcc30191cf1a2234a46a88d188e2b33ac10d826d0332066c225844d239e34446948715055232226d5cc6b185e36dc6d092ab008e102400f81990336065c8e78d21044e09b403d93510e6616e43cc921b089a4b6c64e4d878382470c67e4d5184823e5268fcc0906c60dc41208c1f06120b9c57c4cb1997e060c6c044eb808a13ac27b48b5838222d467e4c81833200e41818150987308c46c348b5803a0dd41b185e3116a0a1431492c303be18ba615cc551a9a34ec6ac8c8c980b0ab4a4348b5916a0072596c36306d60f2a4a8c97f132a235e15c897091a7180c90d48b18bc622c245ac5e3087a22c632e87b78b8e49ca33ed1f10161181e011801f18a117ee02387b70c0d070600e837503320d8c0cd867d0382473c14280808383007433e86370bf633ac1ba819906c60dc42a5819b0bda473c14281c11802304c613826d004e08a49c184070822042c3ba8c2318561cf430b939b1f7e301408f84e10e26212421285d307c2)) (q (ReplayFast.packedGroup 6 0xfd4634406980f2019c031808101b6340431b800300ba017c930867300d234ec9428cd280d3000c031805d00be00fc003801d00d1036e00180e5003a2672040cd511b6e103c6cc406980f23404034801f010233046a38cdb0fda379a040c5f7081e46c403d872f0802480440586270bb202046668cd710023382040c5f70fd60fd46988d551bae37e43fd84af1b260c14a32406998d6312c62a8c7b081e1fb2031c067000600fc00e80791a0202040318da11abe324c63080930fe24bb439786790e82487469d806901b60a4414c8da7129f186493040699926357c03c8c611a021fc4976872f0cf2487469d8003000e345403447f1882a32dc6cc4069992630f461c8d9880c734040408067000600fc003801d00f201a420785fd0fe2253c00f807b24361cbc20092011016311403194991845018e01f806319061fac65485fd1a0217bc03c86650c6e30ac8fa8ca726a9311600180631a0211342298c2b1a2a3372615c03f00261fac64081f51bee34046de8dc50c6e4a3c6e086cf064236024a7c5fd081e01e46808c4522ce1cbc90083f3089a253a3f8c40f0006001c03c8d010fe2007c62c8c4518aa20844a7d49918c91fc6001840f007e007403c807b0e5e19e43f892a119191fc62078003007e007403c807b0e5e19e41b5837505561fc49508d348fe301e4207921d0cee30aa034c003007e001c00e80791a0235ac6358c9d003e330403d872f0cf201a466d80631a8e182c3f840699ad63274635800300ce01ac0ae894f00d132261489260929f34040038cc11ab2377c30c881ba3763402040c067000600fc00e80791a020dd41b58607010201ec39891c7129e206c10482aa929f36846af88b50fba346a40dc003129e01ac1288207003a00fc03c86071a02019c040807b0e5e480440d8ca323623222651d2611a01206e001806b04a2081c031801d007e01e43038d0100ce020403d872f2402004c6b58d2118d6327466d93511ab21fac2f08ddf1bce206c6f14081a45e000c0038ca30102103c660d499081236da040cda118c2105420b8d99010234b2644cc8925a234a24a7c079003a01ac08e896680cf0074001806b00f2019c030894f04a2330408f89669983000c640c0071873526468046058c0a13dc0fd829b1921253e6808cb700d6000c033894f04a60184032803f000e007461c8fbf1902327420a8c96990301e46808c81082a105c66b8c651a7e50446d9801f052a12c46be8cbf0e5e1d3a640cc6b19b6351c54a801f1afa1cbc640874f19813efe0308067007e01e48df8c6b193a351c54a8fbe83ef325c69f9167052a07da8dfc06100ca019c01f8079237e32346418c45003e01ec39786792509329e2ec8683194d46fe033807922ce1cbc33c921d19cd459e9768c4c98730dac001806106ea019c15580791a0234d46488d6b18b2358c00f841526c607046b9494f8006018400e806b00f2459c08f8c39129d459e6808cb7887a472261cc36b000601841ba80670556070468047bd8c2e19d210ccd3f052a325a03ccd01041e4d7410c8965196e12d40018067041e4d7410c8cb7096a000c61c896500be018c1ba854506d6152c03c82351b42336c64e91670f7a0c841588ddf09f2379c14c91bea2cf36842298d151bbd01e69ae821912ca083c65b84b50006017c0318d5f192201e42298d731a2b18648dd4cb7996e35ac1178d14996f08d41138d208433086460747bd8c6e4d7410783710a96259461c831f00f208d41138d210bde12d4001800723ea07c418283210d151cde21291c880f34d7461c820f194633446af8d6b293a08bc2fe8d1507e617bc25a87bd0006007462c8737000e007c03c949b02ee32da61ccc39046e08d46ad4c39987235aa688cc2b1a6912d601a84b4982700ec604479798261e5c6174c139826351c10a8d209827088c1178d108f2f305c10b8c12896b17bc14181ee84330864673805922ce33ac3cb84b48433459c677821919d5470608a8002a2cf459c8dcc0070056000a54ec19903362a728b3d167041e470402c862f23714706107808ca37f13245a651b9a8f235aca518d34a2cf459c10785ef03de0a0c107837506c64f7c0475167a08a046c0018059041e18bc6055045841e023a3bbc5e105da1dda7dfc1f725d93e5610d829502fa4ea40fbd22b03ed3b1605488b292c717c44b14df3a2aa47ea6e8c37506c6066c06180c7006a0a1a6e5c033018136be0cc819b0396019c00d4daba44247ea6c3c21500f520ae14d8605089e20aa6bec67903ed35be2c481ae9aa31024a404d1f800e03da66cc5d70446189a665cd631b7a13dc69f4cb38ace4f9a658d139077d328e6b5840f1abd31ce55f8aa501b228fa628cc23187b113c2268da6986b019c9ac4c278ace1b9a611c54f0a8a14f42a58c971946112c6494c1f8a12058c66c4aa7889a2a9a23ac40708e9302e6758cfd043a339a604c199253125964b28d35046a351a4b2c21b044635aa4a7c197129e153c1ba854506d614f42a582b112ca257c06c8c91192e328ca45844b00ce324a602cd331803523c1664b0988124da23bdc2970ef613da40cc8190295070630b9260803b000c6758c4d01fa041c6428055181d000e00e8003152e07024a8c3cb12a12a762e2801a952f17b4018949692df34cc2ed933e8383000c0e081cb106d1e5e0179482896b) (q (ReplayFast.packedGroup 6 0xe5ca1c4c6584924eb2630c03d24c9317636d843d085e489c8d64c59875644dc8978589188a06b4358815d09e50bc6178827498ab1594a374c518aca0efc8b6946e9897156c1c4851d0b2e46ac0b74c47a3924ae41424c4587561bfa61ec3910ace1d6c89f81a127da456a61cc55f02860e440d04c2b83fe4962611c581074a1adca218a54983f0e0416383ba95531584a2a481b8aca206a553c57b0b2d2a563fa859694df15dc2ad859694ab0d141e14111835e3e6c08848198126009440c49998b06058c0d6497d8b2e46cc37f495f87664f1a4a9c36f06be07741434951855a0ac404b93e4927f0e149e148d18ace068a45ac65707a9206e05581a28fdb00d414181f2888710d422185508e6b17aca524733876a06e238bc045264119ce01d90608cb31964339823504463c3a339cf1904363c4a32cce0f1c22087470946299c1e084470646079e0e3c3c10a8e108b73313407d8c8486d70bb40ed43078bda32aa0fbc00707fd036e94d83fe80d348640fd406780ba03da031c063181e019c034808180aa4702034c36b06ea3404034806701020164155808300b601e406d8d9d1ace326c6a18a97052a2a9c6d940db9a02019c06d808100b2020c02b805b01f22a5c2a2854b00d213c41b58375055601e468092b9060e36640fb8cd709822aa2183c03f00f2340420284111926318469d8da101263c344158da681b7019c8dc806900f206640cd80db003633ac642836b039651ac468829519cd036e1ba854506d6152c0cb805b00b2015c04182ab09e22a9498f860719a1019e0348d0106ea15141b5854b01b6000c00e805b00b2015402b82ab09e2019c18386291ad6357c6688d670b7213044cc462980d2036c001801d06d601641ba805505560c1c033805b0a8a152c02b84f11a02065c54a85b9266a181e6668295190516e654b81f7080e10446ce430780b615142a5805709e2065c4bb897d12a6307c49f406781b6000c02d85450a9601a402b84f106d601641ba80550556007403c8d011e1a019ca4583070492257a033c36b00b20dd402a82ab00b6357c69a8c5500cd0c1e001805b00aa0dac02c837505560074a45860712ee25f44bc83ed116901a6183806900b61cd210cc0bd0cb101a60318c0f1a02020410c91b900d201e4680836306e2016402a85b90c5234ec6cc8c93243a0a54082877f0f320b342f6928d24124ae413388b5096207bc0f98245061918a602a8c8500f201a410c85b906d601641ba80550556015c01f8d01032e19cc31492b9003919ce1eb80791a02101c69f8cd70bda482495c81c3243a12c4632877d245a32fa314cc73010618168ae89768b730dac02c837500aa0aac0cb8d5f1ac63244203844d18e62cfc5378083019e265a10cca971a0101a60348cfc83ef08646b140699a02178ca0c8d010bc647dc68085e300c601e41ba836b055a01a40fb830700aa522c06d86050b72181e00e837506c625a44af82490509181600e836306d6099c3178083049625422dcc0830c5d0c1e0318c0e83ef3404040d2b9000501a61ba836b055a306c6af8d3518aa019c001802b258618a2033cd5f00a635cc0cb805500ae32443028cd108a60a6c3c18a550f760fdc0b189e880c734040318c3d1a02018c7868d01185601a404085b900ce33ac0fb8297060d019e69d840900cd16e6a4c8c6e860f34046158069010207dc1ba836b055a33ac031806b00f20c1c95c92d70006007401f85b9023e017433987830802181c00f8021188d19ce27b8ccb081234ea303c607081232ec3a78cd28c0f1c5c66b45b9832e03cc4bc8c511846114c6cc43079a0230aca4c41f79b4e1024a4c8dbc810334043f6806280d33404615949900d2018c95d8d0080d301a46758c2b1a02018c2f18079000607dc04083e483ef00fc6cc8daf00c207da040c42500c64b54001803f003a01a4675806300f234046308f0d003e01ec39787330cf21f3c01f8da709ee11cc69d805f18a101a66158063033201a400f80210102181c62392d726de31a462e867302b20c1c2dc467380c60204034801f0042311c96b8c690c0e4dbc62e84b90b731b4463b408180d2008c6718d011856066c040406998563404a4c881b1896011c1f58ceb1856018c03c8d011872311462c867300f61cbc9008069184631449688dbc80d3011c03c807b1a02066c2dc826700d131660e5819903364f92622c23d096930e6023837506d6065c1568c3901e603e403d872f0cf2311261ccc5507d619cc90d8c2318a230e469f4673821a19ca40dc0630c1a206a62ac6030c163532625cd0100c63c340238079003a01ec397867919d6178c625941907d63444a4593a29897011c00e807b0e5e19e4001805f188b341427b8ce68b731cc439791c724020fcc2dc860323f634a2469c44b11a530f6309928a987301140fa810100f61cbc33c920109ee332c98a8da69857001c604c03700051fc600391c28fdb18449454741820201ea339c101192d018e03180dba5723402040c44705060322034c4470191019ea4c8d3e80c7018c033800306ea0dac02f82ad000e01ac680819701e6526409240678006320468086370006018c02e805f00ce01e404080db00d236846a38cdb0fda19cc6f3406980ce018c040800300ba00fc003801d00f201a43c184010f7601ec00f802118c2312c6238c090bfa) (ReplayFast.packedGroup 6 0x333283dc95316491e4e1c992fb0f25383688f883e9a870aec592479387261a3483d83a91a860b4c1d68e0d0576096476b8a91275a35340fa87929daf3b5c6684e0d92a62c9c706929c9c27384c13a507b8d1a254c6ef5055845a41ea3a3c0a90e8d377e5b18ed71e1d1e4e3c9829c9b8b02a45934dc18eb234561d48d11a26e353210fc21f1c623f3c1118ff8999b350c6b74a1d943a0aec15f8aa0943b2aac1628aec92a746c47248dc5236233344a986411a2a0e6412d81dd050a028c9248d1122e628743af87c717be159494c4ccda36239246e29249236237046889173199a34526e2c70f0195333650e875b0f560f0c1998ccc92a703e468a8d11236245cc0ee839912a645749454d11a3621b6c6e28ddf1a2137168d88d110cae39245da8dc11b8934468d883991a2a077466090551a214f168b683be9a2349246888dc5a3621a8c1c18a1d0eb61eac1e183c107423712924ce49176945760199248a0ab22d4820ce490e1d34d638791ac97af15848ae4a1d870628742b08bd69a2b34d48d886db1a2a377e3208063260534166828bb49a2b34d412d8ddf23620ecc68a4d359c921c3c7248d351fe1390e7219055280a399a721ce43044608bc82053b58b0a4f1250ec38317ae068440d814314394e062b0838322bb050c0d04ddf9c9246c436d80f9276a4f1c9c0930322ba33bc60782311bbe2aea9c0c25b2702015402c82aaa78f0ecc9da42fb86de0bec14353b59c9234d47ef8e519bbe2aec1a38a0a9a6b34d455d82bf1675345636d83991a2a0a1c29e83050df5390e72182171ca14eb62c483ab05a60ca49be927b8d62057493d53a38156067a9cfc2bf16c14d861c8881aa36346c49b08bb4a727034c5d353918d6e32429c1c39122c14d861d691b126c22ed293cc3ab0b1249e48a44e4f9d2e08a4727538187324d549c052ed87564bb29c0d49f010d4df61698326a6f701c428f8192a3370e448cd5369837201748a153639f9a3bdc14d8feaa6c30e649acc70707a14d560158086a6a34cfc610823318614cfe60e8d5d046e35b299bc6a506154cd615f8adca65f00ac0445321872245843b194248e8f23443a3810e843f4c84110821f1c714c867ea82371c594c7e1d493fea63319b45f552f980aa4be298ac6ff187a20e289ec39122794bb612d82ab232e033433292ed1add4bee1d883caa5db44cc8a4420382da080a975c3451fbd46c61dc91b0a5b747c45f652d382ba0cc2968c563084e1b9a8d8d0611b8234146888bff04b645ac320838523614b366948acea58735345484d99826e366295dc38307814ab61c286e4a5574934687529d9496353457642578702095a542ca4b15522a1294cc42d17d54a563878ff0a51f15840d0528b83ba0a22943c46317d5095e184837b03a2095c13a52659bee2aa2930c39b27ed49666fb881aa4af02a4757522f8e1e4002916c1e30611489e0f1830ea4432c945548bf2a43b2fb43d491371a51486e1c183baa4330e0c40d51f18b0a4f4a8f6c6250dad474e1d18d28a39f09841bd51c199ba210276ecc451dba06b28dfc75b058e3c628dec1d1061d46e68a491bd1add466e2b3919aa2bb33b48ae51b18ace028c8cdc6e722d223428b3c367061145766759302a27b44fc3ad83990ace30f446886e706de4f52830c70d1fe13efe36f825f06f535362c48d4c9ac70e146b183c09f2b01540454f198f560f02299c5832279115e22b83ed0a661352789ccd114953c3e6688aec88af119c1f684569e1b0b443d04f07874e06ba6dbc56707223b5c0d040eb81d636da76bd16922b5384e3c5875e9c23450c04b8d3e9c1b30f43b34df98d4a0c3a6fbd16d0781379e89c83c09bc70e8c1a28cb11331377e1a183451391375e0b481b89b8b0d144f64dc185822d826dec36f06c20c2a6dbc0e900351a2e16b868a9b670d047ef4da786160c3401c81ee9b4324c42e94d9d8f561d6c6684d998d1a0c426c9c2c9058e2a826c0d18725f60dea6bec2c1058e2bb26b9c03524bd358e3d5913f127d357e1638cd11ab345b41e14d55a3da3abc7f180ff1ded35460848eae9a9b033c0d74bd790362f5a665cccb062134561cc8d149a87350c5a780d114b1351e40d8aca9a87033c0698a7e9a7f06e48a1805d01e134ee01b83e89a6b0b241608aaa9a6311f480f4d2d81fe3b5a132c09d04c934a60688587035d34861638b2483cb07941444d1b9a1a4c0a68ac28705ef0bdc1bd4d1187320b046828b6103ba3302682c2c915b9339e16091d299c30d14800442d88c610b266ec7b3077d336e1d181ae99b31eac66bc75b1035334e1da837a92a70e640ee8953062133462b39454999b0b4c6424ccb86de0a3231dc2d30c75330612d8286997f089c9a84c5d8ae63172275c21b09d520ae025882a997701147ca4475820a11d2655c5ff19b132a620694948bf710342fd4ca784524e7a651c56d282532762039294993717f49aa47fb808a1fea1b5c5e106d5235e16088d6992f03948cd4c938b0a51823a7c0210e9d32462c493d6991b0e249e74c8587324fca641c22f2361320602593188f470f6c3d1448787b6121a20ec3d9083931561c68c54988b162462248d18722234263dc053274531de02b92568fd7087490e405180a21faa639c3b1209131be2298603053218cc33747ed8bde1fb2339c5f10ce531ae01e932e98d3))))) (q (q (q (ReplayFast.packedGroup 6 0x4fdc9e793d4a7ef4e7c57689dd1496078c57b918d0ece47ac58a539f93ba334498a939ea4a30dbc61549dd93ba494492bcdc524ae2c9a7cdcf9b0eb9495e5db83a5058e0e340f18b9122be1eac3ad819d028228ea928c9dd03c60e449288b6915ee0b1c92b53f386722c02928c39124a24fb61d2912da31a1eac6bec339077d0bae1c882ea93bb4a2c4ee81e317220e246e283b1069a35f45b181ff225a1ac451d8bed028216140ce8759225e4fb24eed28b13ba0d341d881e319a21d64897922f19262cc40ff912d0d624fcc5bf4c9399262dfa9f9c58527db1bf433282ad06c20f2a896c1ff076244b24eec1e315ee159c8cf8831223e2772945d28b154146c68d88acea59b0eac96653e785b20dea9f2c25b230a0a1c01a93df8bd207c29ebd17114c14f564139170a7a7234495488c4a79f44dc8978edd06de46e29d6c25b120e20e43b391b88e8f0b143a3539f83c62bdc5308cd107561d6489b8d2916fd4cd63b18833233d4c563b1883322e14bae8c6876685d71d6c89f916105d6456a94ac149288127762b389dca5172b7c0f18ab50d2a4a2a943c3890ac205240d05251a45e2c02483c3910ace1d6c89f8906a3730eac8dc49dd991a33444ee5241805a0542917c6951dad48b62df86a6a44f00f499c521d8eba1e7c17745e58bca1a9a830c79105e5372e0058011010d364e145828712a700d49a64257a66a4e7c55541e392a6078c1a4921c83c7392438781e30736095c16980f912a61b6c1d98d931d7e254c7249061245e0d1451c4d93a44e03046c9819b1b95489e01a8033061148766909294a39f0edc1e5506181522c02789c1031c5d2d565aa87a89b97473c6e54e13800e054a6e5cdcb1c250ac615882ad00be49026d9d28717bd031600780070189364e91680c103360dea6b7c589075606b25a7c39b0d4615c437d48c5875635ba0f1c8c503c6254c78948c58692078e0f193cf176e28ec4a98b27058e4baa0f1d3cf118a4eb49e788c51dae1a346688759225e095c5a78ba70b0a23dc16983b712a641840ff8c2b0652059c35886fd0cca514c15681e301d523164a989dd0ace095c5a78953162a16149e78b01074a0e1446282d3076e364c0ff8c2b0652059c3589427262a20e41b0875b227e257c0d0915b01d604dc34692269b272c046c98db315412d3e5a78e49176e28ec5488953164e0b1c1c083a3068a48741dd50619416494455d4b4f92a639245a78f138696364c8304b4f9c92254c5a78f13149629ac9d6c2c720c13c4e12b83b327592d3e724825707660b4c4a98d9327a6292c5358f13071e2d3a9e9d3d51dba4f4a928c06f1b2649429eacb01070a0e8c1e08edd0f514eb60ff93aca4af367458d52519c5e03e49289256a7a71d6466853cf84ae4f1e1c9923aa72719145ef41138226113c0874d219a422ed26c9cd9327262c029cbc665019a0aba9c9c2c515754c860e681cb05593b36851904f04e63b3289ad1490756162489a52fb81de51aa961c5c70cb505b60b681670035078e0f18dbca45b0dbc13080c1006648b2945ced715bd486e56e82c51649095e12b8349243547362b791cca4cb38e471682171c55497e00380f0a4371c3c4a9825724363fc2928d3550056003c060521b943a0d3c33547e78fce132a8dec4910aa1457e1c083c0835344dc3c681a9053a0574891c1f5064d41ee3b48f9b8eae063a6becd7d164d13fe346813709fd2446488801a9c27384c9cb83089dbb16241d58edc9e1f2c9c15d8b629dbb44dc8978edc9c270c242f9830c9bbf0ed41944d7d99262fb2101c3b50405334e1698cd28cd735f43358b3a9b4f0c2c2f78da699c320fc3814ccd875634a23c9cf9b021d19ae16082bb1601095e335839b04ae254c5b08d430f252eae41f913113312d568978c44944f05c49be466b84ae254c5d58dc5144e35f45aa8953164e0964335878d23622fb25d5c567144e2d548918a2716aa254c6be83a107062c6c66687a896ab254c6be838316c63c3c5a7c75b0f562c6e1d283c0950b34a45a74a2792a60b745138bb716762c041c880a91bbe3342513c95316c2350c1c982570f2741ec054825905a61e4a335c38d0eb21e1c0ce866b04e91e4e1c6830b061a074409b8792937b0d1c03781948f27384c0ce466b826e46f2150c259071a1e8438e87590ece334496142578cd61a8c1cd86db0f26254c16e80f916aa2c6c05482bb137a289c1d082d30542486c6778eb11df233843d5925f076a1e2401982568543289c054838d150a0a845544a85868a28ba513c0a9071a282c5d582a117ad26f65aa82bb019e034c5d389bd28ce289c6118be4937b26f4542916d14a9377e9c982a09637254c5aa8b0116360e0c6be83a113ba0f048b68bd696ab2cec5768b55070635f41d292649a23457c1e04ce19d623be4928800724bd19ae3c9868d12a64a2c6ef8d1101520e3416e82a119a228ec5db870b19c10a861d4825905761d643af878d0e921e2c150829d021e09e413a866b008a08542ef802303b64a763b892998cf207f2688c9530d1a1e4c6ef928b01a63442945cb01164e2bb41c18d7d07420f04924d15f22b548865d391b18752034ca22515d82864c820c9c3470325344676b8bec999b44bc8f88b148f270e4c97d8793199a1a8c4a983a9151e34443ac9220999b41ec3518b5515521d6489b8a590756) (ReplayFast.packedGroup 6 0xe148b74ed39da609cc82949c78a1e271a3b2c57d074616643b281aea4f7007c083880ca4bf140c4ed43558afa0e8c1aa52598fa6166a8dcd12f226e096c1d991b8a2db31548b6915ea2a30e948a893fe853f0adc12c829e984f120427c42ef87221d6c89f88d1184e028c17743598d2e0d6292bc50b02c641ec4cc522189123162840d1910dcd0c561bd8315055517ce2f986a68cd742043358b90a1031a54840477380fa1dcc8fd521d81da174a90dc05d02e946362f781f29e6f002492f4ea98d0e1aaa6ebc009000e03ba22cc58501a61162682c3890ac23cda5d3d3b90dad29062c78dd681d3078c0748b8e84af0e541d793ac81d33aa407488b501f22e9a074c0e904ae34145da8a4117fd095e75480e91fe24fc412b5179842e3a026a6c3a91a99454e2c79290a25b0ecc9e7512395ba074c59250818d262e12754c0e924363fc2747c1d31f6d36ce14d908081d3083c074480586fe0bca0e1c1c3100a07e2062c0c5265d1a2630d86889a8f198c81e4d438d6e3a3a374c259070e1c7222cc66d08b10e2e1c586e897570eac5d593fe99b30ecc0ff83ab0b1230ac93d832899272ffc9c98b24916b0e7445a4bf5866e35646464ba788fa36cc80f4abb802e004c97d4a7f873a0dea535c389225929068c687ab06720f0a4f6c1491ead0d661c48d43250d03b600b801301d90a761ac82d122460a724eec56f256919ae34b8bf485df190414442758712050490e8c8c81d309d4335825b03c603a455a838913ba0bbc520878f1a8e1d6489b92cc85df078c55a838904ea096c3c78d4713920cfc0a082ee8f1f0e7432b8d9322e50bbe36d83b7073a096c0cb837b05a20e243af875d0f8e1e7c17982ef0d1a07448b98287050a2b2c32080a30aca1e3a4eec0e915be078c55a838913ba4fb455d49dd84ea2cec33540e98cd609d44ee80e903c62dec5cf866514c229ac1c483a513da0efc3d4912f0e02161453f4b9f83fe0ecc9764b7b83fe0ecc8cb4201874a45e2074c66b04ea2774100839d0e1a24c407480f91fe23afc0858b6988fe407a498c25b12bd03a64ee866b04ea08041af839d0e1a03a437a83b701f207fc8cb946723b60cc40b680bf005611f45bd46f5876e172c2e786712641080613a866b04b6080414281df039227743878b688403065c33583b704ea096c49886db06f627740f1870f116a1bd4326820101f200dc9214b7b9fe23904086901e92632774385866b04ea24c45bd4b7fa1fa1b3c8814b7b876e07fc8cb917d16d2077c05f930519812da612d8b7b16d108068da820105552dee12d895f05b203aa100c2010ce12da61db81971a1e0dea5b1cea90e01277633589dd04e9287689b912f237127761ca89dc8deb330437a91ad03c21a1c50e4b478b0216145f24b3b8e0e4fc2335c66b15b9282e1bf8aec8cd72d84335827503c60ea45058d4d226e1ea459d8b4716d20b0495d4b4787123534898883f226e1ea48f89153174d2cee1ce8b309417282c5474b31875a508a335ca0b03c62cec5988b6314b245c41d5866a96772cec1d481e314c23534898883f16fd2cee1d48b3b15223534898883f25b52cee1d48b3b25d6353259dc3a903c64f5c413912f167519ae3358826967747c453f4a0b99261c3c649827503c6282c1ce88b516f62cc459d8b47071233645764b7b992609d450583a9073a22d40f18b9f16d22dec8d8c2c117b70e0c92c4b9f87520e7445a8389173e0b041e087a90f5644bc3ad881b263e519c5ed4b9f87120e7445a8b9f10361d64897931f28ce2eba505cc9303c6282c5988b3b16c62ede1c193ec9417282c16083a903c60e0c1e087a9225e2edc98f946717112ede50583a905820e0c1e087ab0f5244bc8f8913f22e22fb2505c1e316d22edc8b885671062447c6468a0aa2c31d6c9435061a50e45a49ed4ea987223aa2787c337278a32325bfd1f116fd3aa641c884105d70bac66e4dc58392072c1274c9399262b7222cc41b08c611626a1c14920c1348698c8b60992709d41d88c1f872a508a172c8270eb20e248b082e522b52c561d88b01872a0f4257bc5671d512bb61d28d7c959f1ea4542d12f27fd09d613a870f15092aae23e8eb2950b09d46908ff093db0ce453542a1819a324213acadd054209d41cb89dd875e508a3c7c42d159d09d613a8b248cd744dc54243cd875a0d341e6427584ea350c5b0427583c62e3c13a8b60877718442e9427584b20eec1d482750ece353454743bb83c62774335878f15ee2bb4580838907422c544f693f3077527b63d4912f074247c23c7c9dd0f1e2cec0f18b3106720e940f18b3101520e3460f87ab0eb606740a089ec8f1f1e3c0f18c928f1f277433583a90f1e096413a87ab071a2aaa3c7c9dd0cd609641d482750f1e4882555c339077509d6054827494970ed49c649dd93ba2c9250ec5710d5527760f180a913ba2ad45558a1d04b20ea413a878f2361277615083970762508a13ac38d0eb61e2413a871c85434a2c4ee8a4b24ae3714150925115210a8659381e317222a445b18f0f074e09641c68d4d05421d9c3ad878904eb06741718274a73f07fc7855251876607fc1a69251226220fc62291490d621994a245251869a0eac2c488c5035a03340ae925112bd292e4ee939f1496078c57b839127aa0e8c89653d593ba4e7c52581e315ee4a2c58083ad069a)) (q (ReplayFast.packedGroup 6 0xdb41b9860f06510eee36f86dd0775312600f8021189136162fa86dd0db6361295ac615186d379625793789b231b6c36094d31b2212bc95a4d9f8d8a1b2c6f28dcd1b0b12bc35241f98db60f2c38441f3847609140f9837306da0c9a0f9c1f3238a09140f984ed298636140f9824509da5324a6141f3847609140fc94c3041e07cc272d34f19e507ce0f984e51b3d07ce1b6837303e60ca26cfc37306da0ca26c2d4c71b0907ce0f98d9f269f102c67d4d9f9afe1b4c6cf41f399e61b7420386bf005e47e407c836506e616fc30a85270a4a5334a6a934f1a8236fc94684b10ef60c3413381f2a9ab00bc8fc8477239153366b2847707c9530e1248cfe83f309240fc94c3299a368aa61c1f90492083ca61867904764a846a454cd84760914a6641f9848a08ec1b68373064e07e42fb94ce83f3083ca61867903f207f411d8ce883f307e4276823b29ad07e611d824503f25354a65805329b31b246d854d799e6014c67454d59afe014c69c534f9a82014c6cd432f8dbe48d20fcc23b041e530c33c832f03f233a2197c20f04760914a61832f0dbe0a449a78d57052e1ef46fa534f848a4d3ca69c6c90d8e3612197c6791a6e35743648d790da635a419792a11ac1530e1228249298635b46ae86cf1aee1b4c9468d68a987092411d820f048a201ca618cfea9a316fc35f54cf8dbe1b740e485f50ba5533636f854d06f2150c1b6853b06e607242fa94c58d120ca2a61c6df0a9a0de42a1853b0392530c2fa86892989530ea6186df0dba07242fa85d30c2a5312a65c6c91aad5316a6294c98da61b1c6ca54c5a98a36146ca928d0d823642a62c6cf298a531e3648dd8a98b4a343648dfaa9870ddc1b682ad298635fc36786d31b5a4a346cf54c3a98636343678df1251a1b4c6e954c38bfa189c2ec94c3052e2d12a61cd391aa61b4c9468d44a90f0e5ca4354c180b208fc04554bf843a014c03454bd84de47eaa5dc04b043a0a540344ec784de3b1aa5cc059005e08ec04554b78be24502399c31f0e6501a62ff8068a96b499411782231f6952ce2c483a923d619b4670d13119c152c60a18f9b17ad520e1d28559290552be2878555154d47961d1857d23c952b61ca8906a95703442348764892f1eac3d8875b227e1f4c24b915aa95316341d881b88ee709bc113877292a70c144a954a780ae4b62389cc810e261cf43bf51fda3fa01daa51c05501114b9e00f821b25cd361e0118d86a943011410d807aa467182c9194df79bee4472891d123171d52762c593eea93714fc2d65497a92652564ce846b133d524e238846f177514365188a390a1a285a709c0111c25524605e8288a91f067c8d58594a91714742cd4a41876229022f1cfb71f82086c2f1935b1f69521e38286f6a28315a4290914099970e640ee8ccaa90b159c2c991a922b54aa664692a91331520e1c28aa712fa1fdc3fe913f0f664ab436283bea9031644387547b8c220feaa3cc59b23c22bb29e7d3cf15d935f61bf8d7ca8eb1644a30c70f11694e8e2bb85030b2d4ca61c481a083630eac0d853218d6e134a92fc3a912f947c62b293a288eb013423a4c7fa73631fa654c02319512d1e2bd8b46a3bb0ea48f8436b80520daa0b7c38902dd42e61ba80630c820d8c145509980463ef22e6c56d0b992546990895085e30e1c17848358b0220d283cc15d265104b602e812c9003014c400505387065182823d04720a53cbe2bd91dd0b2d3c5e28e925e9e2341e47888f2f052e3c5a83cd099217241e2a38c38d034551be706911ca8d7003c00380c8a8c34f140d154538be20fa2a24c4af061945a68b491e6a88b0e8c4cc4f07819e3c1aa21c00f000e0302705c61f0ba534ee2be87590eb644dc3fb81af020a1662516c4471a7512b651684ad1c16043477d5441845e08548475095a02a3f8c11a8e349caf4254744821d1cad50e61cd86faa84b15eca13436786ce0d7418554238af60e948f254198262054a9fbc1c927ed504e72182f71ada30741118d36a6a30e948ef533fa6a24cfa132c26519a53e3e2468f8e9fcf38bc7f382231f99334e0cb8cd298a30e346285351a6a208c411a8d88a80b0e0c0d153f7839a0a1a58dc38516354fce32080629dbf09bc1368edea12b086c11a9094a7db179c1f353d7869e1c2a9ead13922bd4f3e89294268f4f1e9c3d842fb87320bea9dcc89b058e228297dc39b28d21bea4bec57b12f9354697d8d50a0a7414c83c82151cc9411e8238e570422391a823c2270436411a99bc3a704f522ce0e49336909b4724187472b8afa1cac0d548499166213415c884891670b1c16088b2948f315452340bb8176006a7c7c2d51f1d4eb61d183c0895b28b408081051c69129625684a4a7271d6c0d1533783960932879c75b18a9435e86b90f3081e39fa98cc5ed07c134ee2f68d3a9e27000c2a84eb39e264c6499b8eb285fb147417e533781f638d298cc0ff020637f2982c05b005e022a789cefb1d4604247054a2d9dee3c4c7f1427b8afa09ec0d642fd8a06143c51642f785fa0bda4e2c51d0a32271297dd2fb1d66041c71a52fb821604346fe52eb86de0d841884d519fc6354471752db8b92124a966c2131f6d4aee02d81229fb30a6414a8fd8a1330a6414a9098a1730a6c85c52b58b9216fc352528b8392073c9454d11870a3444956528b8ba2171499b516f927e) (ReplayFast.packedGroup 6 0x8462484b52066330c36480391b1526363978679131a31ea624c5f503e6007c624803918bd3086a67861503e6489c61f86c918420c146c24a51a99e17d40f981c9195e31f45288dd3194a30926e9cc1d18620ddc1b68cab0c2e306461b82ad043a3762652c5f3299e32bc63e8a511862175c60e85f7194a306410e8627274a201a652cc7d195e294461881f318d619041bb83650516533c2fa86df0dba47d430e8c37187e112c568933f12a63612528c1f318d619041bb8365051629446e992f094a307cc635864106ee0d941458a511ba632949734dd383e600f46e94a5183e631ac320837706ca0a2c70c8a511b5138660f98c6b260a02f48e44a518c8207cc635837706ca29441454dd380aa04540434a5183e631ac8e480bd260a294263ec1f318d619041bb8365051632bca6785f7007a17cc1b68373199e1834307861318fa4af405e808b00ae0cc2652c44d0896329263ecc25183a30dc60c863308960a5c957923698bf31b463e86c918bd32be657806b0c8211740f98c6b04ce533ca638d912826150c2a4860d0c1e184c2778dd31c3253246b48d611af2112c25f8be6a993011408694c89c33150c2a484ef1a7a35142258e1917cd534e02294c984361dea6e9c5430a9213bc6ba8da91bea374c6a7821b097e2b62a63ccaf00d6190422e8623282717d42f981f30a9a14ec2a491c926f22b1c224933f12a600e497051f380d60ddc1bc836d267e08d4a094caf80d6190422e81f3244e17d463585f306ee15341bc836506da14ec1b981c923924de422484b1095e02f41868caf199e32ac8f99413158d32be0f9854d0c8211748e48c6b0a76112405e85f3195e47cc6b08d7508962f02657d3790962533c2f9860d0c3233fc6748caf19da175c01092e4a9871474a4152e5844617fc08692e4a8930a5c9af53d7987630b636086cd187e30346164b3f8cda2f4a528c02f0cca17cc0f983770a860db4a5c8f95011634f464a82b500ae0a6c59f8977037a0344528536d852e1c5a9afc21b020e01149af94a0a69f087467452f18dbe0ddc1b686710cee186415552e78be62f0293dc04d089a4a0a63cc1f31bde12d463c520f8f0a37b270cc4bf1aad37ee6088d0e807300e49b64d89852e2a922f9c5f303e618ba608c5ab0db61c1a2f9ccff0be63624679840f182137c69078c29081e366a6c4cd891be217cc0f98c6b299e37ec0474e0b889a04144bc4dfb84ce0db41bb805500b20aac02b80f90cee37ec6cd8c951a7a35846d4844f1c3137ee1b68377055619dc7058dfa9c330a545a84dfb86da0ddc15583731c3237ec6b64e198cee38646a08c8f1a9e113414c8b509c3319dc70c8c99194a494e14b844b16a1386633b836d06e638646fd8de09c330a542298b509c17101c6b28c991a82012c6df4d8983e60ddc1b2808f023636246354dfb8c1e0cc26f8c1f31c31362654b828a8be717cc6c481f3005e016c0464dd9852e2ab22f9c5f31b23333c0e485f5195635240f98c6b1ada086ca6145f3882a07cc63594cf1bb21b243608d910be652646e14dd98a86072429d86df0a9a0de42fa868903e631aca4c8dc69b3f1b7c2a683790a8614ec0e485f526f21a242578d959bea1b046f84d89839217d42a1853b0dbe15341bc8689187e333c6188d891af630a26c4d379082230b42578d858d8230ea6bdc1f3293231aa025c21d00961dea6a9c29915dd333e0e485e9077532d630e8d7f29b2368a655c6df0dba382a603c6190dbe113433d82a9180d310e9bc84b1289107ce2fa8c4303e608f411c8d890dba1b6ca67861d1b3e37a2621c1f3299e187462186cf0da61b246ec8d851bf5310e0f994cf0c3a08e46c88d94981b1b7465547ed8a8607242fa853b0dbe15341bc86891aae17cc181c6c11aa507ce0f98ce880a317d40288d41261e32dc62b927b1a9501462f98d530bb2103c02394cf007a327464d810d1a9e201c4058615240210046ab805100f6333c0108cb5060612c492941f39886201c33c81f3269e1fb4a63820f0be630ec3608c3f06464a146064c4383e64d3c3f694c70bfe083c36f854d06f2150c29d86db039217d42f98c3b0bb21b043668627187e30b46218689241e30a42d593d729a532ae30d84e10d7d1fb6a6394c9008a4d3c10794cf0be61fb46bd8d768fdb4d3ca6392f10f06100433c88072992103c2f9804525ce32aca63820f0fda0d2c9a747eda9a6535c64d85d918f21fb46f754d79b761fb46334dd58bea1b7c2a683790a8614ec0e492110bb236b46ea86890d8e37eaa64d2f10cf2201c3c18401298e17fc9a7820f039217cc2fa94c924220d2ca6954d58d8240caa64c0450bae1764a648d771bde105497392b918f1484690884150c4d484636f854d06f2150c29d8d9b1b861a2490854cd9aca1fac27b94cca9a7526463054cd9b7e366c9cd8c98a93300f41bb8365293153262eb85d91bde32dc6e145f38dba1b6c2f94d7b8db6176436086cd1af235a430a8d7b1aea1c1c64e85ab1ac94bc6a63820f25e14b9631392e529414bc602292f09c2338446a845f3860a17caa63d34f048e33faa4cd39929320a2aa61c267299e17d40228d6d0c2e3784a618c6d261e36e4086877aa987533c30b8de104ce01146b681070ef548ce36e86bf097a48ca9a7d34f03e6094a825cc450b12412a98dc6b724674c6c919534fa99e))) (q (q (ReplayFast.packedGroup 6 0xedc318435586aa49a414c8f2ea3e72a9c8f2c7fd0f6620061c188009fb303347ec4b158e0e2c528d9c353034526661d68998a187147465a4db39e3636cc8615083875e465a7eccfd926c532be2bd8caea0ef1fdca455055871a2f5a4ccc34926cd1d0e1d5899884271d0c1098225045208448414213a0ee084c82a518f81523afa8b4c51d0b2d42ce139826d216544e61d4866d01a64ed2391c7230dcd35960288fbd04de35926e9c3771ba542861d6943ca0ef41dc10b90a0a15702ac840c3a520a30d1482942a7872a0a9a826c0e714953e062ad8f2e9abb0e4c6ae4b018af6312a2dbc5b7160132d665a816e994b14446524ee5819a44d2624c0e718913b3e84091489c9b0d8418f82aa9c331d6ca384df5a07e40c4360903c9bd30e841e04dd5a7261fda6e9c051050d0a9e62f82a7262136d60a191f09b5f515c62a4dad871a09c40d145958ab616526d5d445227251f26d4c55b070647926cfc2c322bd36568f083be9b2311842cc4d8d8a3a16526c5d3cd0fed16562ca91ab02dd36161d392a8831f05040c74d83a26e3c1a6bfc051267535ee124862c9af306843ad87ab100135d634b8f56893b4a1ca00849c9ae3145403a819499bb0ce434a8385233e4fe4419835719b9358619e8fb895db0e945764d5d86924c9a661c39319850c361cd830c877b1a4c1de4aed86fe2b3c5764d398e1e03a266ac6b7231e3112667d05b209a086c72643bd870a0ef2661c2d306920c3265ec2d306920eb41934cb5a356166a657c46f0b3132960a1948e98fb46cc2c947298e5216e62dc8c0e89e3162c2784c7b87624e3263cc6db0e11318e855905104e63b3a62fc3af2419316e2ef94bc98af0e5c1c985e498930edc8a14c4385a60e64a0d4c3ba2d23152616ca5126c11c760e281c70e39308689791dc97970edc0dc4b0985a60d2461e4a5181563b924c6c75d0fb2126a400c3a5077d1fee1c887ed8eb644fc96888d08f9f1a3409b8db68f9b1904051919a8ee7177c3b9431b86364bfa32ec5bf0b8e19723dccab30286270207dc05925b101de07d80768e6f0104081841500f51b2602380231b551a261448b0a896b12d48109013080e401230fc61f1f02130c807461f898212fc7c545fba80e12ea2f9d1c9017a31aa25ac4b5202a102c80144b588221014803447381220f2c1cb870687e7176c1148c9a86f3182c204810d0ff508c656e8625179507ce2b69486821300f40288daf2715014608480511af636d4a6781f3244e0de46c183051b861b34361823086f31b2c36982319b8e183c6dc40f581ea16c2084c1f3244e0d941b98c4300a2533c0f99227060a042430e82311af6484a118d4cf0212184c02881f318d652646dc410980a207cc6359499021218bc6dc4109821201440f98c6b2932371c91383050d82370a084c1f3244e0c14a6786150c1e186c02881f318d617cca4c8d651b36370c6a08db91b7e17646cb405183e631ac01e845d00a24724046808f00aa02f4090405194a217d40f98051046200e41f981091b22533c2fb85f303e636946d18cbd096a1834309802118c635846d494491a7904261f981f30bea08c401c9227060a014422e94cf0bee17cc0e483791b5a32f42ec80210212358411a92e5242234f440584010e9e0c7c66a4379839217d465582310fda533c30b81f3244e0fcc0e485f51956188c8f981090a8614ec36f854d06f21a24118830500a2294422e85f718d6099c2f9804518f601ec200880b1baa189c2ec8d9f0ef635da1f9c1f3244e08c41828051184a30ec6678c2d186108c602885f50dbe15341bc854306da14ec1b981c90462309465594c484630144a6782310c26187c65a4231821201440f98c6b04ce533c1f98d911b4635846bf8d3d0c1a08c4022877b1b510fce084805114a2533c2fb85f303e6188c99f83f3096a11cc6318d611afe34f400f935f0d920a5c6d886151b5111ce3118109299e17dc0f98c6b04ce17d42f986df0a9a0de42a1853b03921a2430b8c5f189211cc6ae8d8d289234e2239d4cb008a1b246bc877b1be90fce0f98c6b04ce533c6d28d711a96185c022877b1bd901461f994cf00a2187436f86dd0bea47d43098473267e17ec39b8df50d92363239bc1f308962b422fdca5103e637746f084b5161231b2239c1f3244e0c1402894cf0c3a184c67f921507e6533c028861d0dbe1b742fa91f5046a36540238a51161232742ec8c7887e7117436f86dd0bea01448fa8a5103e630cc60e8c37096a112c601810b024a2682028d4cf0be601442fd810907e635b469b860d1aea112c91b87b90f9e1cdc23943f3a99e01442fd810914a207cc1f9860d0c2a37746a48de9096a086c624880087e7042402394cf0bee17cc4c68d4f08960fcc3dc87cf0e6e1f324c6c10914a2533c0f985f304361e146f68de1096a183c4c68df5003e20022fdc37706da307460c8c310c1a0ab49298c3680a317cc02885fb183a306461b821d0f0917ee3118a5103e6489c2f9804723e617ec9d3810900f6007c4c684b5241e35c2084ca5103e604340848d71096a316a4c6cc5b0f0a31d22fdca5103e6352c6a784b51612315a028c62314a2533c0f992270c2a30848f9898d1a9634dc6ab84b5021a31242fd8d4500a21b2469c498d83e6489c31191f3299e18545288c7b19da17cc086898d294131ee31185f503e6) (ReplayFast.packedGroup 6 0x4647ca436589624752197c5590af61c8a181c03107c507e636e86db24b501a65c98af90c8a2df2026c36d1a1e01341b281f8809b01349938cfe809b01349938d0f00a233b41b9832f00d6094425a806918221b7c3388615060501a69a7837706da0ab403444b59822105c67d4427808a361a197c427264e33b41b9832f096a0ddc1b682ad269e014460c82511bb230da25ac04d06e633b41bb836d065e0ab425a805b25e201446748c4f19ca321c2a492e6896b016c97b4427884e343c0268c1109c9109e6768373009a109c6798ce919da0dcc9a7931a884f4d3c02884271832305461f8c250bb648cc6cb92b4884f4d3c0288d0b19d2109c2ed85d7152e349a213ccf32466365c30a8d0686e7343c026832118220c0e68586c719f50b3e1a68c34851f014468b404d99da1b7c36d8dc31ba60132034cce91b12341a026c2cf00620c0c3028069009a08fc04640698062150c1b68089228600c46e1854306da045406f8aa5037222f40b6404d86064c9c6e38dc306ee0db40268291055a0aac33280cd273601a41378ddd1b4a352c2ed94be80d344d4524404da64e0b3c6e384b50c0a0c0c0188dc3084e01a41b9853b009a0a544108ae504de3692026c1051a9234f4026844d051d14ee1ff86171536480c6a74069991e2afc03444278a9a14ec45f8449154a2c146818cf7084e313a034c4b5193e323c6508c950bb609bc0298069149244cc583460586064c9c1678dc706ee150c1b6805900ae01540de82ab096a28fc0418c8706e6041430244b5845208446a443739b7235042ed94ba86074c9c1678dc71b860ddc2a1836d0606016402d805700aa2a640de82ab06e612d414a867b0f7a09bc7058da48cf72b9c4b480d1148912d66068c9e86e7016c02c8a991b8e0ddc02c836d00aa0aac02b8dc30dbe0dcc344867b0c2a0cc2181d327059e371c0188dc306ee0db41818f7d047e022454c8689096a36e46ee8da304de301c1558715193d12d69938dc3059e371c1818f7d047e12d4018805101122a64344928d0dbe0ddc1b2836d0db60dcc60382ab0cf616fc1f384b10622303414a89cf0f7a09bc2038da4939f2bc45718af7139d303664c84071929301e01886df0a9a14ec08a844907ca16fc338468986ee0db41568a9b022a1a2254ccd491a7a101c6a044b5896a0c0e018808d1b8e370c1bb836d047e0c0c6ee8d4904de2a649cd8de1055a4bfa54ccddd04de35241bb836d193e0aac14a8aee860708fc54c8d4108223514606928d0606355a54ccdc7047e00c46e1837706da2a641558abfa60e2a6e54d854915de2d44695826f089e32822a4c54d0a8614ec2a4829529112a6e3de8dbf1aa6326254cc37706da4e6c1568689117f045404446898a9a14ec2248aa516222bbc14b8ded1b7e109c63a42cf9b864c9c02882cf117e4e3454c8fbd1a461a2460a4a9980a22a6c6f882290bb62a641288abf1012201c8e392010fba00040118c29184a32749418c07186d2afe1148abf1b36300e2fe939c957f08a41f9939d0d6a0c846d84a9b9b7237746188da3021a177c11386c988121b2245fcdc30dbe1b6c6e980510f7a2a6c08688bf1a4e37746418da4917f2a6c0868aa5006e01441378d231a3a08d42eb8c9b0bfa011c4038c9d051e34ac2268c8b117e4a6468948bf8dbe1864154867a859f4c9c6878051271a0b3c54d88bf1a4609bc6ee4a9b80a230541378c32917f343c993938d059e1ef420a823500a24a4c1288ac68f7b35946dd42cf87d6014416787bd1f7a30a41148023157e1f723dec2cf00a2370c3448c1504522a8c94982508d13105458542cf8d124e3402886df1a4636e46ee8c310bbe0434113802323f61dd43bc88110f32100416782cd07720a4445f8425258e1ef46f048bf806e370c1f188bf2742327a45fc0511a46008c113810d00820a5403d8d490826498c6e6852124991a269c68dc30a9a14ec2248aa50d1236e46ee8c6d084e2c42344d38d154a14ec2a684491b8601446338c5304521a246198c03084e31c454d88bf0be232ac1284689882a1a22638caa500a21a2420a93d698a701446938c1518a6109c20a8b04954b01446388aa51a4d31c6137826d18e1319e1f580511f7a30a463382291a662afe3b88679272635040e58cab0be22afa9c9c04529994e366e186df0db6374e2f6865a9b8701441bb8365050a4ae46e94abf9b861b0455f4dc780a2339255fcdc706423502552c27118a528fe51f8aa522662afa99fc045267709bc3bd53398422089c60c4d3780a234dc68b821518394c9e68786db277e1c22982cbe70cda2d72695c0511a5609bc6f652ff852e2bba978c11b265d4b9e07e8c04878b11a41e24d3b87460e0c2ad81a30eb634ec78c52d9866e36aa0cfc143033d46de1458287012e46da0d2c391015e0692968c36f06c20c22957c03d18d64d1c99c4c05845209b4602427783a609da05dc0b501752abe7bf8e3102ee3d2a4e1caaf13860ce44e04aaf867e0d1455747b982821ee22f7c5ef29494a060059280a55311ac2308bc09fcf3f9c9548e3904363f52954c235043a38b2899d1dd226647aa934c37f28f1494e1a182c9078548de163915ea42b156c55387f5225e50a2909c2d31db91f163ec87c4955702ac55552118a3a0d148f9c55b23e5483e1998800a41b039c1db91b4a3eb0dfc19b83be8c63)) (q (ReplayFast.packedGroup 6 0x2b9e8ee88da909311dc424492d839e07243e7c30b0f9e0c22466c3a50706073c0e485671a96366455246bf8b1a06e2135c7a90f561e843ad826b28e118b62e885cb0d7e072c3168333119a0cb2316c3a50c5a2b9c496462d874a17442e586bf070617140e5800d039e07242b38d771a962a943468695026e239c187831106960d744548331268a18b43c94d77874a2b9a6b2c7a91abf44dc8978d489aaf1d6c0b74ce599d23adc087cce5021e3aaa6a9c5592559353e91087a89a9749241df47bd87061ef26a4c8c5272e45222aac50f0aa935162c585210b5935062be851d1a7b15642cb4d2fa70634ae09b91409a4f142c1b34d238a2e52c268bc1cb039a0edc67b4cff8af61c0267dc0a9033914462888554957733ec55d887099f7050c0a088e28e8b23e43a28858999f236c46382b911f10e2e1d6838a993b19946d98299052e3c5232dc4a3256d0e2e4638e490b8a0e2c36d85cf0cb6333c2e285d10db61a9c64e8dee999f17142e886db0d4e072464e8d2f04de35da1c5c38b039a073c1cb837b118e345c031438b8b8a1744667838b07260f243538cfb193a21e47bd814111d90e2e67f838b039a073c1bd8d178392340e671826f19d533fe72485c50ba21a9c67f8d0319f7003400c8150999f231c1e58ccf0392072c109820f0b9617143154ccf871617142e881c906fa0e4c49b8d1d113e159c3538cfb22e2333c68b4d1da8ee371268bcd1704e609c482d4d179d9209bc76a4d0399323d5a655ccab19431a546504ccf814644844184c4d999e313483f82151cd133de07382aa8717018c1c59186916f418c851826d1db10e2e1c58863841e172c2e281cb039218ac8ff438b8726003400c838b116e226c91e8d0310c50e2e1c9800d00320e2c91e8cf7233621f468188ee99ef173c2e281c919ed340e2e785c50282196c7aa438b87260df444f88af0ace340c3b188330d2a0e2a681c8af0ace173c2e281c9034633de32d8ce899e707340e7839527ee4fcc1bd4c9d91da1a5449b4c4f8cae0e749fb4c4d844e084472d4abb8292219a466c1cb002600640e78ddf02e922ce2c68013002e4c5c0dc83b701e121262b5931c8f2752d49328fd5042a3f023a2c2c7118d0d9e2c18163148906a61c48f0e81db156c474408b81f2173c2e2800d039e072400b8cf7193a03b4346808b06160e6c1c980c11d563ac432d8eb719e6043e1378eae811732744248367039e072c1948cf7011601ac45b810f28ce4bf2087c10f01f22aea087c885039e23346818259074e0aec08781a90e890d9e424808b00d603b43468c9d19ee07241d683b507660d9c47088851a06233445b82c70f263532424c0ed193a33dc07c800d0392005c0608eab05d23ac2045c08b193a22ca25cc6c5200103b667b84b9075a0ed41d980f901da072c006801701823ab475188491d5d12e668b8cf701f2171400681cd0ba2005c0608c4f189a4bbc2578cf701f2003400b8d17018231340e685d10b8a313c64e92ef1d6207247558eb509723a9c173818710ce218c3518ed710f9345e67b80f9001a005c0608eba9a07221406788cc9093212414a88ce993b03e4006801719ee022c1a5834d0182327267fc8b70d2a232a64fc8670d2a21f264ec00d003205447538c99193a050468e886a993b34744704c99916e0504431408b918e33dc0e681cf0116340c6278c4d193222841d6837b072e0e4c68b4c9999ee340c68e408b81160b1464e8c9e811703e40458cf71a0631346278cff0b9617142e881cf113a0ecc6c08c99072e228468ec2c71d5d326667f889d076633dc6818c4f066634741a48c991141347667b8d031a2f227c45785c50ba21a9c34a8eba9a0703e400680170181022e162808a99ff33dc07c800d002e0aec0608eae99f7227c34a88ae99ef02a44634cf390c60d1445d4ce999ca3f0c1368fe899cb09cc1388fb6996321f4477833711f932ae4778697124d328634988e28117072c7e681c91f6e083c0068013042a022c7174c9f839607247dc8fcf04223f7a64ec1cb03924b347e642b587660ad264cc0170026003407c80c1039607247588eab1d5a31341a59187010e0e6c6fe8215115e357c44d4c95933a323e23884651341322e0ff91d6990f0d4c6ea4c75929611a45144c718b224e1c50f4c6da95a1fda633c1e31335314e0078007018530fe1d8943c986f32c40d64c358aca02ac8294c318b1a1812614c3a1057245b2612c3a30582379c7834c1982c6141413d4c11876e039c0da4c0d98b21ea2603c50514dd2c161d2834515cf4ffc892880095c70e14a0683c0957f0e0c05491bf28e117be12d91b5055646142f78284954b0e0c6bc4a9b826e1d6c9c14a99874a0dfc2b38f0e949316348249145037129161d18a3fa0f606b24e7c345070a36aa45fc75b227e459245ec39b0ded20661c183450f7b4f145eb4741874a25f224ec561029212720fec023042a01146f981fc8e6b086c27b40b184e202c2391c0970066451234dc2c71ab25152330c141066e35640ce46378e6a18dc34d8660808301043a0471580c20ff2363c7eb24564ea203bc041003e01da2aac5550b2d1a264138831226e447c0d7867ba706206446846398b1649fa302c56b08ee16ca2a6c117249d152601b8a2d07d214ee2f886fa89cb18e425ac09b08450dde1ff85c708450dce38380e886db) (q (ReplayFast.packedGroup 6 0x664a0b90b891bf0e942bd8b628bdf0ecc12d82ab04121b6c1ce85ef282e06649f345ef873a1b6c1d9825b21720b6c2f748db820a2c6a46cc55b11ab0e8c2be851d0b2e09ec3fb875b11aa0e0c33848d582f244722cec3830f521eac89b875b0b3a05ec0d048cda1663b42465c5812641231e681806291770dfc96c419f8ac2067a0d2c565034922ce028938a915b014499e48978ad2351239ac0450e6918e62908638904b0e5441240fb847e03ea449c40724f506c62c481b089cb018463f443988721392446c0511a25222e0288c14862b0ecc18a429d86ae0a7222bc57f08ad17361cb85cc910b07d483c488387224a52438c027197d0bde02882f690c31464934485da7120a2242cd4210fe91ca61d192368ce336542cb4159873a195c9ee4013918e07340e78013072a4fdc320806302b20c0442842e1993a3ce414a909e8527466c46f4159926e07340e48017872a0a1405193f70c82466a009c017118e07340e4872927ee0a24894837d073a028c0ac80130ce223f2009c15901460bfc42c82c10742217405e80131962028c0e581c911a21d643b1883322b60b8417487a105263ed242ec85d0ace0ce482948598ce2237a394c017118e23e4180864100c607340e788510e52236c160885890a31b6c53f472984320df41cc815911b60e8449b85671e1e21e2338c567266a23420ddc1cd039e1b6c1ce93f70c82018c180837a802f173c2e581cb039a0ecc33882ac802700340098019002e414c0dd855b12211a266b2947c8cfb072c0e682ad05561994772462b918a0a648a443c78cda40e210cc5cf0b8a07340e4828504324fda193c0270cfa47ea180c3b50766173c2e586710396004c00b80f711b6084e7ec87288377159482940f18b9617140e581c901e20c04107862b03760f1c10943018db606cc07883c71a3a22b20ddc6db036733cc1c540f1872e030e1d683d08183073436d80c101860edc0e7819706f60e7404540c3836621440618d3b1125030e0d9885101f206ec06181cd0392028c05580a9060203c4445430187060e8c2be8da9078203fc89d41b3837623e2078c883073a0c9a060c0f9037606cc06185cf0b96004c00b830101e219d4a3080f9001a005c06086888603214407c81bb01860c0447c855b0706508a428c1b30b9617442e285cf1b41210e2ad8abe8e8b0ebc67947299dea3bfc14b8ef68d5b0e2440d46a7a7720b2416288ba8c5b128c91442b5868a0ce443340c3801a005c35680c30e890a361c18660837718b435341b3836618b407c86db001a073400981cf03761c141d6839706f60f3404387288377004c00b80f901de51fc15a86ad039a0724045839d051a195c0dd42b58396073415a41bb8026005c07c80ef10863a8c05581bb11e1210ea3f80f9039621440558ead1d720a6c46d46ad839a07243538745073a0a12353c1cd03920e5c142838a83770e941c183c10f5244dc8978ae7111a353446c41b38c5a03e436d81cd039e065c45981bb0d4e0dec0d98d548d4f03e42c6801706ba1bd469f41bba8fe06ec2d581cb1fba40e435382970dea236a353c1bb0b563fc20ddc62d01f215b42c685b10e0a51fc0e680130392005c37a80f103760a143a2868983963abc9b18ec48c5b03e400680170182030e62780c2864f195c146430188de244a0dfc2ff126905664708159092a0bfc47488ef037e327c17f88e9298623ba0dfc55b108606fc6db8d53104e20c441991370fa61ecc9d188e7060222141d1857d1a8206bc2ce804902521a22180c1cb039e0ed40b8920f064d056617f815911d223bc471850f2905056600c800d02b232ac2e285d10d5a27b419c8383124e0e946a542ff801a006431682ff0a42054c1808abb0a4232ac2e285d10d4a3d5a180c3010c5a0bfc29088970b8a17443528019001a054c0e781c912460c42180c62d05fe148444b833310fa0e9418042ff85fe218443886a707720724496835d074a333c46a48978b8a003400c85d10392054c6fc488f876a289a353c8610c5a171400680190ba21a9a438c8610c5a171400680190ba221c4353c6a702a245046558d7890e3218417f8d8690c30bfc31681cf039221f41d2834510c221c494583090ad2122409b888f070607340e483bf0f561d6c6bb819c911f0e942c5838311960efc62887a90f56245c3ad819d0152217423b8d2e90e318b417f887d068a21841d283830396073c1ae83bf0f524df4194912f02e21ac4622889690c321f42e2800d00321744353815111de45040a08cab1ed90bfe199862d0b8a003400c85d1194218b419983831b2e0bfc43e8861074651f48b78d4b0f5621c43468a9a86031ef449342ff874a18b448d838306660efc3d48d970d62162c447848918b2225c46682ff06024502447c383077e1ea489b87bd0b8a072c00680190ba2073c0e481530d4a223c1888d6f06ba4b4a6cbd4670c5936260b89152923718b449b83a506660e0c1df8d4b0f561a343ad913f270604dc8a093c107060efc3d4912f12361614a134d2b8d1a34aa491c2ff0602450443c915d1245328635381512282328455d89270ac22a92697d24518b2225a54dc75b1a5d23562b3838307822a6c688485191aa222c06788509b0f0e644964ca1994235e655d8db69aef028c1424c8b8696322a667c1cb039a333ca3f82ac95371a343d58a9b061d) (ReplayFast.packedGroup 6 0x8a47ac802902120a4414c9037041a40cc62d91c71012090471f81010081090601f902f134a3ffc0a5823d8bfa4e742058646808300fc81780b11f9208a47ac802918b61de420081d71fb601043a78c83082e3e2c491900e841b02c47e481d71fb600fc8178f590052042414c90370c320a4411485db0bda4ae475e80fd012634cc13683270ef2109420083e5000e00c41068e3f04aa1d3c18f8f8a8213042471f8101047a40cc95c92e71d7908f611481fb98b609bc600410983ae3f6c9738ebd0212052e949900e821300c40eb8fdb04524ae48198c5b04de1dc43ba92010f32224c166901d01f24c3ca6085f103f502c6066803f205e3d642fa80b1004a008475e8e3f02123f6c14a87eb0f061eec11e900f11264c3c80e41098bea00f40668d09021102c62fa803d019a34240a58e3f0162042611d8059021235fc8078619206e114c14c823b297217cc0908a97255e2d42058c14b1c7e17d4066803f205e3f6c14a87eb0efa1e0c39d87bb047a403c449901d152e47249879033084a3af407e8093016108f601f902f1fb6087496e8617055e08f47ff832d238a245a11ec2451559052e2fa803d007e40bc7ac8d091a16040411a814b030605dc0c28fff1f16409c18f8fdb0fd61e0c2008737294240742078911201e13749d741d59226409a0a5c23527521cbc90086c71fb604048e49293201e20344499033087a407201fcf59007e3c047f7814b201e4b7c71f802102024dac7ed81d704363f2401e91c326f2019424a8f8b02ee04a465d874f1ffe1cc4123874b25ea4f7a0a5cfef007e3c047ac814b203a4dc475e802503aa3f6c0ec91c905ce3f220ecc1d51fb64dc475e809301fa179c212843d206602c439c873f10261de463790371052083c11e81d91f9107569b88ebd012603f42f3860b03ae3f2465b91c92066109413880b10e261ce41078813105231bc81b414b9fde179c0a5860d03aa4b247ed81d71af63f220eacf591fde00fc7808105089a052c306845d1c7e048c010840908be3f6c0ea8fff101e25120eac2412561052e01f845d1fde3c04082844d0296179c0ea824326b50756780844d1fde041422e8e3f024610244cb414b9e023fbc81b82991fb60abc0eb89791f92048c09082490be500fe7ac81d500ba0154030805f1f1638fc8078fdb0efe3f247f78021025205dc01f800704364de424a83791ffe091c95893df0c1a0b7481b814b0e9a13da1bcc02106f21cf480e41d58bce3d6468481d51f9222b47ed8fef0c5e09241238e3f1ffe0084407873d203a043427587348e7b203c9b88ebd020e13ac40346c9849218ba0eacf590efe3f6c7f781d5203a4dc49b28ebd201e0b9e1368029259238fc1138107008e52341208fff101e1e6a0eacf590efe3f6c7f780290bce1b244109027259238fc113810d291a09047ff880f05ce23a425783e107ce109401b8ebd04da07543ba87790e7a10048fe48e99eb23ffc17381d1061e2502410cf590efe3f6c3648fef104238fc121932a90430434209818512891b2607c845d1fde4b2471f8125044e4ae49b59033201e177c13786c8901f06240c1902725ae3d623bfc1d71fdd07ee0fd8ffe8c8f409c94681fb8d9e40ea0ebc1fb201e208471f92df205e075c780939b206e0a5c32380f9022a301475e4647904238fc0fd900f059700c449641d7904238fc0fd900f25be40bc0eb901d04220a543f592e7020a1dfc75e879925720b34137903283af208471f81fb201e4b7c81785db04224c2454b903720660a5c137863311d23c043f5877d0efe203c8e38799258e191c62d81d70596158c0148cdc91d3208471f81fb201e00c402d81190111070614881c1206d208602281fb201e0844410902f11d213dc3f5903727363c02474c0230efa471c6998c5b10e33af495c9032904307ec96a900e900f47a481b41fb8422014c40381fb104238fc204901d26e23af4136810723d21dec81b482183f6201c30580530422208449a901d080a409c94692d720763d6494e836a9043201c2f381fb00620f9c24a821110424074202902723f249f494692d71f163ffc81d8f59005204a40bc87769043201c2f3805304222a5c9b890331d7a07643b8867909ee1cd68fb903683f7201c0e881fb1c7e208480e8a9726e240cc144810f161507ee403860b00a6008c0fd901d11d23af4438810726be177c39a82912066230481b41fb8046201c305805304221e140869037084e1834398872f238e19e462d81fb191240ca474d371100f40bc403902f0c16084420784071c7e407449a88e90062022469980550ee23c0433c8c8091d340bc75e8807081e38fc49a802b087e314c04448078c16014c10892990bb6201c31348218c1608444108f01126e40bc2ed8c9b11d2201c95f8ebc926f08444108f0100aa24dc75e92bf022a1dc495c932b2066092c2ef8c5b04de3ffc01481d71eb20ba44b7d157207524de1088785206e182c47491e9205d24d630582110236046475e8f0104da009c64087130efa10948e392bd0fba40ba496c05b01111cd6213922b0e69249e2fc81cb021a105446993770c4e403c021880b1f161004391807f1eb20614491d2f309c6409a48dc6cf1ffd245e369902692271b4c7ff491187ca0f9c21dc43b085e128c2a848fd860a4d32478c12902f20592477c02f26ad23a6114896e91c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c953400d90c6003200bc6290436089c782401387524532006c5cf0b9617140e585d1001a0e2c11e839504ce06ec05193f70c82004c67681b30e8a0ec410c9247243a4d8c149400d802e022c06081010db603c4675800d037e0ad2006c0f11fe233ac0dd800d003207240e681511e9232640958ce920a6041c076412b8db61bc409541cd81e233ac36d81be81e31b6c0e48013118e03c40dfc39b02570c048c340f1856a003400c815111da004c0e4810704da03c47a2410787060efc3d5875b20a606742ad814110e9040600b808b01821c2c0e48ff11f96004c136826f233606fc43e855b20a103c60a08878802f005c04580c111ee156c43581cb0a3a15ec4be8c4b0b2e1adc47087f511ea0d2ca338101110d030647c800d0032072417f86db03760c046678fb719d63fc48c386ed07363fb40a88f4915760bb48a088e71846219a045c0c10716022c1d2884f07560ea44438d17119d030600b83a501820eac1d488870dea233a060c39f183d005e07888a1002e211c06088af074a041a00bc0f11142005c68b889d07420e0c08388af0376226c1208c2904b2457c45187a90f5644bc3d0875b0256156c2b088ab114e11dc93b93ff115104ae0e480f1002e06ec1208fb71fe2226c0e781a3034233a409b82e30de21bac188889e820f03c4450801703921b842b382ff04a622ac44d824122be3edc08387ab04e63862078c38b002e0ec40d98267002633b200bc017025603c4450412b910204ac1358012825722041c183a303960f043d49137225e352444e91331149005e4578881039a072412188ab0ab604ac00b88a082570e8c129889b025609ae15c889d076619f2095c385074615f40e48fb71a220f048f18df704d6125c2ce802902561dda129c3850392099c00983c105de1eaa121c243115e07340e48017802e0e2a121c2ff1141090644d88a10d4e0ae44238d17113908f60e681c9259e0e2a11bc51d23c508ae17a822b21360854749422b845e085c72c422198421ea2106c39b0d5507862be8c2483b315641e24101a25e44dc2c481010359075e1a183bc83ab1adc01041c187da38ca0a5c93f104e44bca154109a77a507a083c55915c50406a078c4481f7122429084f281630784660407f830205f471b407d8d6e4ffc2858ba680f7094c017824e808f0124049871a806b00d4921404185b204d2011c24b0c5d00860118e3f008240bc01092c91fb500867f78021008240bc0118e3f008e529c7c581d71f924dbc4428ffe808f010481780231c7e092403f40238042010481792d700463f249b790271ffe455c368903a804701048178023201e4dac03d402381f60084020902f25ae409c206804707d60404011877f1fb602c47c5861f02fe01f4398872f238e48041fa83f10c0640dc0838f01089a40740ec8fee820f0aa47f788c118b640ca058c77f1fb60084020902f25ae409c18f8fff016225ba080c021008240bc01d906881f7089c7f740b18bc2008c65482e904564e3a03fc77f1f910106010915720761b3c0109157207601047e49379096202c2020cfff008200848ab903b0bb200ec03f80fb0efe3f6c11f8fef1c7e008c08084b10e325044212903318b609bc3ba91c71022202432485bb0c4d040603f823f1c7e008c7f780fb204e0c7c7c5804302fe329c3b9887081f701fc03d823f020238fa03fc07f1c7e1dfc7ed80fb0203103c0a540fb8efe3f6c0e580410042455c81d803b01f612c438c83e728222b042df85c10a5215ac349869715924bec55840fb8042455c81d80b18d9a409a03fc02101f601ee3bf8fda8083008410780411ffe01147e4822f042e38fc07d8fda808b17d401c4041841e08dc11682211c7e3f244778fda804300847f7403f8b7e0f92010c0b11f9200840208f0100aa00f4046803f205e0084022928d207602c47e482451235011601f902f0042409c0588fc900f60f4c022407b83aa40ba022c6cd207500860588fc900823c0401f902f1eb234246858e3f004201fc083900f008a105420b93792392407481384ab085e4dd438a40459fb638fc81780450626040430b9036808b38fc7ed8045205e08d480e92e5021a175c03d90330e5e19e49b681c10e2d041e71f807f1fb600fc81782351eb200842078107203a1e1497290370bb2175c81d90330fe640fa083c03f205e3d6401080b11f9232dc819880d020e0422080c5ff008a00f414b87f926be175c75e9033088e0a0c2a6407f807e40bc7ac802101623f2403f90330202403c406810d020e4074084d3991d79040602088b91e0101fe0208f0100fe40dc154894e80ff00fc81782351eb200840588fc91a1217e403f8401101632dc80e8415021a234c313900f0bb222cc81d82391ffe1b4c6f2902680ff00fc81780b11f923d6403f8cb7203901fe11a8415021a1d3c03f8f8b03060c7c7ff40b180823c0401f902f1eb200a40eb85db04523f6c0588e3f021240cc2f681011012471c69987dd06d63af4133903b006e111c516854d0c6e40744939036820338fc8178229041a0404807420d83ae22e47ed41099c7e075c7ed902f045200a462d91c71012040445c900e8203103c60140b183ae3f6c8178229006202c48e388091172403c1f9823d203a3ffc11f836c816308a469987dd18b63af41339033088e4a22020c0b11f92075c7ed803f205e) (ReplayFast.packedGroup 6 0xafc0884647951244cc5f246378ab235043fa87f7226e44bc89f8d4d1ade31148cf815d0d62266459746299a2a1fd40ec8a248bff2c8c2ff8d410c4f0d2430cd12d0fe917fe5918af50ab2362c6a045fd951a297c28e8559085117e628b86930db24f0214cc3b50532025c82445ef8af6118420d91eb01b219b48a745d98732077416987ce8a47148c81445d7a4b220c22e9c3450ce117461d2838123ba0ae48934555a78646a42aa45bb88c219b49a84553a3c20a4a2a6c7a90fea209c1df8d3d0da2354a297c3a305724f548f542e585ca1ba2296c39305a630f425544f785a60d2c66c44cb9ade132c46244dd8ace1d644138dad1965133638293f089970de434a804915ee45c46db88310252051c88f816511a2487c3a844ab8ece20e46228d6f09431ac40ae899887b70eb41a4921287b317c41f0437989420de42ad83db07b215ec992851910d912861bc857b0ab60f6c1ec851d2649127e1a493c686f30de4499449b87ae450a22dc0cd08b5118e247868a88bf0e848d8442b8d861b92214cd8b0b2d1066393883d23b90c9e1bf8697064e0efa1ebc3d301be006a1e9c0e328bd0e2e35b838a873f05141e9438b867e1b521bcc37911f60e7c1c583d70a0e142c43643d78d6e16041ed83d709961fa43b788950e8621ea1cfc38b295205741cf8567187e24e21fac47724890f3e09b8cc287170e2c495439f87b60f642c087e507e90e2ea33839f09f60e2c1e78419028610a21e7c38b08be0e7c290887302823924472438b88be0e2c2b2839f0a420f6c1ec842b1122162429a875926524e0c0d088e512520df41d683490e0a0f3a215c38b0aca0e7c27d83db09361f5420c842b09422262214c4a110fd106620c838b0b1615b4214845d0b6510ae1c5856507b6118a1c5c38b08be0e7c29084fb07b610ac4298855108a15840a1849b0fbe1d8c61c905510be212c24cc705116910ae1cf852109f6162c1ed83d908561814487886f0ac2050c24d87d509ba2432231c3d90a5d10ae1cf8521124a10661cf852108be1c1426684fb07b60f6425084990faa14d42c2892087170e7c29084fb09ee118c1c5842b121e21bc20c87bf0fae12aa215c38b08c60e7c29084fb093e21cc20c87bf0f860f6405585650855127e1cf84fb0aba127c3ed84ab8956126224fc46307b21f1c24f438b88c613dc1cf852109f623fc436890308520e2c48544298aba117c1cf84fb07b60f6463481f30c821a34214446389ee14b423188fe8a5b13dc2368467121913de1cf8521124a0e7c27d84a1093224e43ef876308be1c1445a887b20aa232224cc56108be0e7c27d83db093612640a1868d03e621fa275d149089e23121cfc39f08bf0de447d439f89d6117c212858b073e135427b885b12720f6461644f789d6117c42d846d08c7118c480445f8b162454484856b0b5e11dc22f44eb89664fac93b8705124a24e42a684a089ab15b438285b0873f154c2d88379073e1c142b288f2873f159c2b2891886f30de41cf83a509aa24aa26ec5850a690e7e2c5839f09f61484296439f873e15ac1bc85af09ba117e42d85bb10f50e7e1cf8914864f1e9c19343d38d2e0c9a1bcc39f11fe0de4444858d01ea13ec27584f708bd0de61e9837910d90f4e1cf88ff01ea162c48283d310d903d62b580f50b5d173e89f875b270634ac8ad40fb8b1603ea2e5c3df00351676351917289bb0e7c23b891488bf13744814455809a15421f9c3fb07fa16fc00383e4873f16741d283f3121213541cf43f387e6115422f43f3912a0ee41f9887a88bf242422f885a8b77147c2dd44d58a0e135222ac45d07ae0f6477588dd123e4774336858508a917161f183e1000e4d222cec59d0a5916ee07c83d700e238dc165900489bb1374436459d924a1536289890888bf11b422f441987ae01c420c452f8b1214d2296c87b09ba2492214c4290f8a12621bcc4fb09ba0de448184f78a4224121bcc58306f21be4a224497826e125a279c7a9141513ae1d284d4893b1a5c24e44dd87b615840a1898d270113561ed83d70d6e4ffc2c087e6899b159c2b089288717159c1ed838a8957159c1ed869309310e2e349838b187112862b383db27821a4c905449f815610aa24bc6a32281117e1ec92190aca29421fac3db07ae1adc26a43f38b120f6c1ec85650a6a1ea447d83f1868a20021e9c583288a142c3b491a506f10ef61d18345186d0eee1c2947c873f49dc495438ba7661d721bcc3db07ae058c266436d872648c2193c49f0a5a1282186c30d01a6033c540430d96a2034452d427d84fa0bda180c51d14090bfe89b912f0c550bd6169830c85d3094c297913885cf09048d586ac85c714b429586b709950b362b686fa856b3b7c46642998b1a04b40dc4297887a4c6214ac3b3069a512a149c3a5070a520c2ac83bf0d961b449de942484d715ec2cc4253875211a4121c66d23bd09062ab8cae847b1c4480f423b98ce2dca10cc0e7055d073e0e781410292284a0e7c9f502862dba0e6c11526a9072e11d88ee801b00342f741c9801a238a0dfc00d0e4506ee0068a48836700348db40bb801a02ea0b6c00d148105a600683ba82b7003497d412d801a05b2075c00d01d504ae0068836820f00340b44101801a51a2078c00d282d03b6006812c8183003434f408b801a056a027c00d0ba5006e006801a8033)) (q (ReplayFast.packedGroup 6 0x19c63748c950dd2156c3a5857d074616643fe87b31afa156c2be8765019a0e8c4c289870a320e0c06c867112e60d0c12d895f12c11d2e374874b28ce21844ac474b8dd2519c4aa4749819e2cda374c59108fe1d143744717873a14e424786f70e2e46b23a3c7450b2208f623f823c8e8b11a46478bc08e7f400c80a840f006238d239ec031253d1cee0cc91bc8e730e8c6be4737858227ba31ec63d0e6b027c21147318582296a397c17302d6006a391d4930e2234c2390c343057a0f0a38fc529205119563a0925f12e9193e32a864f009d1c6e35e86bb247103f638d810501fa3b8238dcd2d2169090612083c517a51c5e32986aa8e2714742878a228e1b0b6442846f9811247e402a81b68db30da49b4923e8da711a42378b9c8833106451446cfa3ba28a2314c9a70daa027445a86d301961644314855b0d9e28d45f8857b19491b56058809d0e0a2fe472486d3946a2c045c546d1a5a24fd418746cf81562f72330c1dd22d60a243758dbc82af004400381568c531b3c5fc41139dba1fd2058c9a7176202c454583a317ce1b442c391370f520e0c08986d50781044e1c18a8b07460f043148b9f0db102c65d886f9013a269c5f383a50b0a02c436a8b21070202a48af85d10f521ebc5ae83b5225e1d2451a8701284e198408986b1171601bc6458ad881632f9c2c281970db60e748b986570d1a0e0c05886a317160ce450582010f564c143ce83b704b60dec1688805028228d2058c19717e21c3436986d9076e096c0588cc106f60774754470d946a0d146ac93808df3269c5d88bdd015615948408a348deb0d5c1ac4327866e145c0a283268a470bf429146f182ca00163a980048ddb0e9442146e98e1e407a314cb5d0c522a2a372c6530c9a013a36ac6d516411b6636c8bb08bfb19a433385fc8dab0b1c5d846d396ba0b045d844f3999a44dc27946c78712068a33fc56b0b4611520f0c0c703c23afa33ec67d16b917f62fe92c68aa746449ed445988b216f21bccdc126c1078605580a9161d02765fe8a3506f2078404e89a70cfe36742a9467f884a230c1d283f10f521eac897913f1966456c58985dd0b0a1c04a1386670cd24b1c33f85fc8aa70b1c52a437983c202744d383a50ace2afc3638b0e83c3269c04e837903c2269c36983850ace0e9412d83c115c61ea43d586410eb6501405193470daa154a0f0c1e10cca0e145f383a50b0a2a643808201171620e4199913c83c3065c5bd81e10db30b2456c41e1874a159c5fa8385078234443d5868d0eb64e0c09b8b8b07324c0c16981e085b71b7416d46d587662872369c2c915162e7c56c46d197ce34a454546c78ace42aa353c2c71b3a2c6a110c22119cd192632485fd902217f21bcc09d16ba4c1433b83788cfb47745f34379934e0b047f5404786f2011a33dc3790cf5070e1bc81c2800b0de400245ff86f21c822fec3790fa116f61bc85bc88b30de438f409d946a02745d841d9a61605d204ec1d9013a1164545852d0d8d154e57b8a5e88b331cc0668197134e01345e386c700e24c0c9a18b210e8e2b62135c3af072a096c9609310813b269c0ec809d01e64c1433b826b151502760cb858d076231cc69f809d0cee4c14683836d0d8d09e612c82bb04f109ae77f80cf01a22d32129c10b1d4908de2b38c8c83b3076422c41e180a20c420ecca3504a62ff44d381e1032e1c342fe8d0f046e0edc35381d904d61fdc3ad816f26062e2a11bcbb116ba0b042ac83910af60e9411b41d98722156457f8b13153211a40ec8af528461fd4164912f153e50943588c8a84a7094c22cc55317f5106620c84588aa7269c51981e315ee2e221e7c5791449094e1298553134e0f3c512945b03b231b44ed43cf84a6154c0f089a70ab20ec40cb83cf08d21b442bd851d072a17fa1e7c3cf0da60e5433e46d38da2516c57b8af4879f0e4c1e7825b278e0bdc14387cd05090f3e368857928b6076478b87f7290a1d6c34683cf27051b46589857b0d151b1e57b8b8a84a7154c4d386c713d6154c2ac8253134d1b1e353857b0ab217f459083950d8e166458487f684a7094c51246cf88de2f72363c5590af616643fb875b0c8f05bc5c545fd8af61b1a135c55904d5154e4d38a370aa617f42bd855b093e36345c645fd88d22fa22a9c9a716be2fa4174c46905d107864d385fd03c228cc5d78a8903c62e241d191f50f5244dc6948be483c3191c0f08559134e2a2ca558a2503c22a2c323857b134e154c3678d408aa715642a985988d9f1fd43fe91370f66236c46246478bfa2ec20f0ca8d0bfa269c0f08bb30c8e2c8c1c1825b07462e7c1d98adb143a0b249ca464797660e8c42141e18c8e1b3c4d3855903c22ce46a691370fea07645d241e1870a52ac0f08b4c8d9f191c4d38a6914ae339c3d887d303b229f2323c9a7151a2ecc5af857d0c530e0c61245fd934e17f43148bfb1512095c5fd8b1f03c648bc5c446298c8e2d6a2ffc907240917f64d386290bfe17f2365c2c51d1d1b1ea2c86a788e22f1a2ffc5ff146e15f412b89db28b211c450a45ff875e17fc12d857d0ab6287434fc51d152917fe2be85ff0d171474a2e467d920e41da31bc9070fed18a64d385fd0c6e28dc31489ea8c6f269c2fe86370bfa2d7c8998be88bfb15ec2fe89ba8a5b0d2429645fd9c9217f233cc6652105044606783a700de) (ReplayFast.packedGroup 6 0x1f5e1a890010fa3270c3e2c33b13e51e9e00287a70af6127c6258a628f7f3f1c3608fc08f4f1e9c00247b78afa312a3d3c3af0aae1d843fa87f7226e44bc50e875b1ade311412d8c8d18aa0574358899915f11d862be855722d11bf628c859289431184153446b8af631f437e4441810a0942145c76128a900160028b490ab60ea45e9866d23be090c638425f8cda11948ef4005800a097c145846116a627a42bd85570a3a1102002c25f05160014230855708d6519c2bd8a2b15061474625933724be12845c1447981be05b2235c46108d611e42bd8557088311042cb450f8a3a143c4ec45298cda2a0212fc25f05160014a3385288ee7430c53145298b221c1c3e2425f8ee614a4002825f0ee70a2c002857d0aae16643fa9137074e06b40ae91eb0fee44fc8978c450d622fbc8cf89991701097e0d3825e8e7f29740b789b88a37146428e89b488f31474508428b8aae11e414585290752477c901866d0a3628a2294c51d0a322792145c46b0a3a285a12fc7b713dd07a607886e505160a2412f923f03d2013a23cc0050db6164495484790a5215c4244873f0ee61e9c3dbc59b0fea44bc89b8a5b196a35bc62284a116651e9e2cd87f5225e47743df83ad06921e9a39fc677032e0ec42c7855118f606e480987752032027c271920308461edc39f4529a5521644294418f867e063a3e2c9bf2186357453147bf996a2e023d3c59b0fea44bc3d347738ee628a43fa857904791e9e8ee8a81196a3b741698b808ee744bc36789ee8e2f00ec3d3460789121c5a11ec5571b21005e00b860683e308f407c81f08ecb11843e247458e8a32521cfc517073d18a60438628839b01540e645e3841e178a38dc3a3186d19c6066801286ab0e0c1aa40a78ab2029a2e9c55711a9029e1c2851d0ba500160029211014d001663880048b771fec41c444187221fb43fb431b8af2147433842438a3a3cba053c005174211845d440058ab612f412185bb08820e8c002857d0b321fd43fb87fd226e1d6c3d9831b035900161d1857d13ce21942ab85990eca1fd43fb87fd226e1d6c3d981ad223a50144008129009223c401280a7000911062dd824328ce294c22089ae8b77090c59e431b870644740bc947c8487156c2dd831b048516eea3385bb0aae29948998b9c8b7716ec2bd85990fea44dc8f58ba88b77519c2bd85990fea44bc8ee8a668487090ca3385bb0e36155c8998a1a8e37090ca3385bb0eca036451445bb936e155c2dd89b884bb097412f842288fb15ec6d744418aae0c6e2bd8599068a4792121ca0513c6280c2ab83a9048500b6016811c854f0ea43368c7d0e0108f659e82bb160507c646b82c715dd021e11e808727e208f4043849f047a021c1d7825b054e0e542c894670e0e1b6c988834d0f1e11f4a4a8fe319ea0c5418d8dd71fa21dcc0f8896686db018c3df90b882e70e54169836d1f7e48fc0b9871b26cd021e04384408f9f05547ad45ef845e41721f4c03107d1021e3e782a7047a16443e887070fae4be40438c7b005600bc14486570bdd1f5e3e782a712ce16443178c9508fe42523e8c2a70f9e1f444b347d58a3a3e023e8c62f011e3f9a220c2a7088117be4ae897f134217bc4cf47cf847a1f361ca8b308f0b472462382868c1318240fe42a7847a0a9c9f88784844f08d411390748d773a1c7d581771ee50b861708db284831aec35e82408f8b15e49f4477f8bd60c421fbc60b07ed094e360910281fb03f43bf82531e3516de1ca85b6854f08f43c2825b0b220a9c9888e49069a1e3c38342a7847a1e14988834d1c92519c3e285910e0e11f436d82a71bae490c3b9403584b60e5401a46ef8dde193456642a7a4960a9c25647c580c600743dfc6411ba11eee1048c5e84830c64120427d8a3a271a108c17d1f4d021e02c808683e333d4108821d1f7a40542f4827d03e11e6632b885d22e51e162c8847f047a1e6407983b10b1e1e140478e108f331e14047859108fe12b23c2c23d072a1e141e583b101e6164423f87450f311ebe0ee92d122d51e6e018879b01111e9e94f91570df51e6e02b805b27dd05ae0ee86d0808305ac0204799861a3bea3c2c34d0479143628e850c806b468c01a82868eff03f479447798062514a3bbc17d1c2d1dd61d8858f032e06e40b6809f09b51dce12d839527fa468a3b7d2711c2e38c40c38e368ea316fc82f474da19e0a22286c5910a191d2e03792648e9315642ab8a2081a7033c06989b88e8f381410e8e008e47398c72a821d1d011b4e16d864e8baf44dc6b742419f7e013a11ec241132a520412085910da622d42eb823c8da752042c882410da634c2338c59718421fd22ebc469175113be277874914cd13be06880d3149d090612094810883164464a8b68878b061472042c1891213bc03292908483090433882c10b3a1d1a160c2410ce2164438780cb0e45090612084690ab60f143fb82c10ce20e641c185910e1e407c23e8441116a508c164890715c10b061c1855b04820f143fe87b305821fdc3ad921908d216443878b49116a1d2c2eb8b648e970a4c5ac42418ab616443878241116a2f8c2878aa70fee44fc49f8bee84830e0c2ad82410fee335c5e944f58c2213d2294c52920251ba62b9815a85830b046f445d7a782143c2eb46718dd2156c338898f1306264c23285790b321fdc3ad816f1285))) (q (q (ReplayFast.packedGroup 6 0x3f1467183970db63bcc18a82af08a6098c104820b06423eec060802123861efa407c80d22462b745928b61056e09645f586770b0a19b40099059019a202a406c3370fae2ed2405d26b265a0472404c76d04330c7c10c48058a0e44323c8c69702924a1c3c8943a8faf0e5c598452382c6142c2914337900a0cdc0738a3914962c145fc4337951e0e944028b25077228e419b84f70e1e394406586898f7a2fca19bca8f14720e045c7833707721c3c3eb81ff0d11201e19c871a900b2c945b085d117d51ffe13191988ff70e6c69a46f188920f7c210801a88c71a74231413d827a1bc23fcc6c328751ba61a28d268ca31944374473f94b21cfc53047f38aca06a23d0c6b727764c7a27ec6eb1b4d12765478b6122662faa241c57107120e7499481a3026e028c25d86eb2309071e24184fd093907160e281c70f41034e06989e901a226ba3e0c5810d6e50c48d393c28abb106c336855d0d6e1f022d9c56d0e0a16ca2b1c5631d9d1fb635b89ea8fd315a425d47e781e20a223f2c391117d0bfe1d287590eb60bfc78c47df9bae528a3edc1ff111d19ee33d83fa82d74704a134035947200d4850816a8f931c149ec416b82d628341d289df143e1594614916d18a22afc4f782c30672252c4e589fd1dd613dc4df47a793fa1c8627b89ca82d71e9c0b589ef141a272c3ed872082d71e9c01a8a0d13de0e841ce83830f9219544df858d0fb60efc50583b5066627f482481b90cc206fc0b547db8f5244bc36747c993de19dc1e38a288203081408047a78f4e00d41b68a1f141a252c1ce83a504b61b6c61a83390e7e27f23d3ceeb0f4e28344df89cb068620048dc87a88f4f3bac5cf89be8eff0e7437d8b4f1b251dce1ff8313257519ee38a867a8e1b096c1d9870c8cf7185c94982ae8b77270c19e89f2806b28e450f85bb006a28f461d89de883303445144035943e19ec51e894b26c202ac3ac919b226e19043b989bf18e600d420c47739296095c6a689ee8cf7287c51e84b30cf627bc33b8a2923ba19b441c87fb203119ee7758257137d0dbe3a6836f0efd04a6094867a8c4f0ccc1dd4419883227ba2ddca1f141a28f451c83a51876277c2dd894b2432117c5ed875913de0b2489789cb16f619943ff8a288b7728341d28a3d0c4e26fc1da8eeb209227bc51480cd0836477433685bb2769189e51e8c3b13be283431389ef0cab44cc5144627a3722e7c3d489cb06860eea2cac15d01f5148e2918c8c8a9b1534646458f83c2163c9088ba08b1f07842bd8c4b1c922df22a6c141067e3e6a291c1411f3513fe1a5937c89430d24991419380de064a237c5910a4508e611c93fa86130b4c1a581dd061213fc64241e1a42211bc2ab80050942078405885050af6165c3fa87f7225e1d6c2a68c5512d511be00284a103c202c42ab857b0a0a16442cb87f5225e1fdc3ad92ab08de15340cb8505191a0ed435b898322c61952237c5570af602c428285970fee1d6c3fa912f099615344ab4315875a0c5423941e1894207842ab858f08de301c3fa87f7225e1d6c646898b093e189a2c7c1e10b1e155c3b9857b0a0a127c2ca898a8ee715ec28285930fea44bc313468b826e1a8c17a4627a63e25fa2c7c57b0a0a155c2c987f5225e1fdc3ad854c83c300140f0454d9036150e1a993fe83c3269c36a862903c112862a6858f0c4e15dc28285570b2e1fdc3ad81971752323462a84a116d62c0c59e93030a863122323c32303a9189e2ab85770a0a165c3fb875b0fea44bc0cb8c8d18aa189c6248c111c92150c1358af88c4f392430cd31f16651536002854d1761163e00285570b1e2ec42658a6c8b1f15342ab84cb0c32155c2658e490ee5153628e8557000a15ec2cb87f70eb6392432344a18aae1282265c3ab183110ae28582938d6e497a002c005099508f63d484dd22bd031e1c283a50af6520c149854d0f5644bc89f842b28490016908823d000a021c063899115fa516c5ce40058b1e08f40638627075608f42c8870f0af60014063855b0d161fd43fe9137225e1ecc0d781ad188a1c04066815d0d6219949cf87d726960ccc4008ba08d1715f48b44627a422299211ec23d0997031c50f423d800a08f4063904d0af6021c4cf868b162108f600280c7099629ec11e851d0af6156c62585970c4e2de2265c0c7099629ea31ec1370d46330a265c51d0b361fd489b912f1ade31140ae84cb0d622662265d0c316f911f68b88827226e132a11ec55b07561474121844f2589031e11e949708fa08f4063447d847a18f42ab847c8c7b021c4b845d38c7a174c211423d847a163e2c78c49000908f63d3823d137d1e9e3e4823d0f4e1fdc3ad87c48f9308f43d387f5237200123e2cc5513bd1e9e2be85570ecb31c42cc4277858a09da3b0ca4d0c8a2a4a063c0870b22031c555473f876648c230cc4611501174e13182ac86030384072801a847b08f43d385d306021fdc3ad8a47068a1f7a2e9c005047a1e9c3b087fd0f661fdc3ad8619066631544008b02860315ec2ab85d2847b00143d3859125561c3c11e8d0d26061f5c2ab8b7b12621994066857b0602174e28d859686031fd43fb87c90eb61d9439f423d8b221c3c2c892ab1a1a4c0c11e90010f8a2e7c4e1423d86a207fc3ed857d0aae165c11e85d306011f7e28e857b0aae165c3fb875b23e6291a3edcd5f0fe9) (ReplayFast.packedGroup 6 0x119406c8bef000a02f485c83a70db622d48b9865702b201f43cc86a105f6156ca4880f106d209ec182815d026a05ca159c49d01b20acc22684fb000a11e4238883909121a8c2ad875b25c204dc0d0838d162d0ace24e80d90ab615f42cb87f5074e2c5c12c838d075a0d24159449d874e15f40d79131107e11e4232444d8a3a113223cc51d0d9d11c6899871288cb0e9c2ad92c4819f044c009859101e61d1423f8efb01b2033c4d0445b8226004c4df851d0752156c2948f2e889b44cc515442ba2662e5220dc12502420154046435582424f8409241878b1e28d209ec13d0226061c1aa88d9079b146450b4355874e156c1aa4187827a044c0c3851d1419061e2ad83a7258a03645d4413d80262a2c009813d14da0b54549413d8026044c002813d0b3a29b41d089bf10322a1a09ec18714da04f43d887d30a36166c53a84651501029e51a80a717f90ae611a9030830f29b415c8a4c827b0e848af83c3068a26b2094c859274501260248129034102961c69471014a0684012813c82272ccc009818713de296c2be851d075a0b4c1a4855b0226165a0c3c013030d0f1e2ab82d6830f2cf452d88d913dd021e26480208027004c0c3808716660f5459e8393076216449ac89ef076244ac2c88471079a14745778b57155a0d1c1e343cd876244ac1c98b4f01960b4c1a484fc86370e541e6408780262ccc18d8013010e0f562c789ee810f27bc04383d508361fdc3148393085616741698349187a2d92215c7f70eb61fd489793ff06a62f5c5ab43d587aa021c1c98969134e156c603838d0fee0b4c1a4875b187a41540d089810c7a25ea1eac0870726106c3fa87f7225e1d6c1ea855b28c62bac169834927fe30f41a98af10d16068220dcc0716b90f563fa87f7225e1d6ca318ae915d6150c5eb4087810e14744bf845b0b361fdc3ad946315dd0c6e0098187167907864fe81e116f90c2e2e4922c85fb2be45be91e71725004e0098b8123ba20fc3e9855b08562dd215bcf3729450a7e127807b231909f63e28a1e84cb51744ef41f58cda2ea2099c55b04c9004e185855b030e0f5420d831b141a15e48ee883f0fa61d941d8912b23ba20fc3e9883d229620ec8d2866d075215e42c884710266272c4ef82b7053e096400981f5089a519c65e8f99146a05744654133876244ac2c9813305fa143c13e8c7b04b20adc338413389f61a8c09983df07ae31ec7cc4471a2e6195c378949088370f540c3831b08362832215c57908ca1bf220dc3b1072616449ac431b8ab60c6a1eaca290ab610ac1d4824328ce4c121e3c38d20aa52c43ad815d0fee06e42ba851086170c2c17483a90cda1f544a5430b945214742bd855b0b2e0c2c2bd945d13410c2e3fa8b17225e4c7c31442db8bba1922149c47128b1061e149818716650a4e1dc85910e1e061c33b83c7170109962818292830f061c13280050b1e0b6c18589ea85b7147428189ea84cb099420d921113d509961dc859104ca0b6c23c42658772164438784790db60e6c1ea864b04ca292a23cc55b2422031c4f84469a25e08f2099cf8f029a04cc9704187877216440c3870f019611a4002858f05fa156c92f86b7146911a60c383b90b221c3c45a9211040308044ef41878ab6031c0c343cf8aee0f3a0c3c383074228f45f7866d030d08062e88a28830f156c2bd8f2f040233fc0c3946e88b711a45a8441b8a060c2e2bb921485b715cc32b87fa85af4e8c54287f485ab156406340338b223e642939028805b1aa4019802c85673c3476e42758e8e086c11a8eca84474f6c34c81490565085e02e91d100cd081e7a88f3b02fe385a0f4ce8121ae102c73941e580760f920e8ce8b220e088c84b40c18012347a01cc0c1073a00e432b917303a252440ac836903ca0c141e541e5818200e40e880bd0cae5244999834d244d074606094610071072623c8c7a82a7061471640f18172079203ec39d03ba0d3c33086d1017203c416a807c81e30d3c9308369225501f60a98b4f0d46198464280f105ae020c3728207282900e601c8e4900f9003636d800d260603940e4407d94721c3c01c80cb018201f47288bb5074a1a2203ec2d3073a07741a593230ce60c2a01cc0c1007201f40c8c0e7001901f63bf8039075e030412d8291073a1b6c00680e503921c3416d81e9041601f4976873e80fb28e4060877f00720ebc12d800d01ca072442882d1073a1c34078828503a20b6c0f4820b25da29e419f856504e900e65b08b8f147203043bf849d28ce0e7459883ad07960ccc0a08b470cee0ea45ef8bf915ba2fac2b286b7263e142c2ae807d083619b441c883b107a1e845f987a50eae1c9c34685710df6194c01c823503220574262845b036900e67b390c100720c8482c821720f91e46003815084bb09742a8477f976a28e41d28bdf0fe62e3a39dc3a30fe51bc618284728c5715c43bf45e3874a2062229c8390ece18aa19bcb5510010c5639d80ba84c705047a5420981761bc2060c337176a392419b8bb5072e203c91d880d15ba08240608a8f18220c7c40491fe84132b745c78b25286a15c43c88bf281832fac2c28337176a203c1cb923b101a448c56e8a39171e2c9436d8ce30f222fcc10480cd062a0304151876d23fd08260a083ab067e0e1c0d78c910ece1da43ad879d0eae0674a1d87f919d21b042f181948183)) (q (ReplayFast.packedGroup 6 0x2e4c00980cf0a3a27f2067c0a1019e15ec009945d15f1033e05080cf072e15ec2ad80050c52044c32b85030d6e46142cb897d0146321a089c55b0026163c9d189f70fee02ac3ad91b305ad033e00980cf014207840898af90c5251d428289fe82271bb45b540cf802615ec050945d03c22be4a3a8b928143004c4c5407d8a02141450b4013802614741e68013802604a4002829101f215ec2ad83890b2e1fd43fb875b0d8e4a1c99481470276011c051816f014226fc0738c11023a00c40964047a25e44dc1d588c51ade452462281c5008d00ce2c884bd0e0e00ca009c013019e01f2075c0050c520e5431b8a6e819f156c067855b000a0ecc2bd85970fea1fdc897875b02de1b1c4a680a3015202ac4f08a210c5211843da820b0cf1033e2bd842880fb0014009857b0ab6165c3fb875b02de01f41d291f30e820bac7978333066a1ac4332944d139901f62ad857b0b2e1fdc3ad816f227e004c8cf8a0e802715ec009855b0b2e1fdc3ad816f12960b9c2bd8265000a01f450f40138af6033c2ad85970fee1ff43ad87b302de03ac009846a81d7156c2bd85970fee1d6c99486c702de1ff43d987d3071224f44a183a523e6457c16f826906b5033ea3a858f019e0b9c50f40cf8b1e252a03ec39700f902de0cb83b304b60e548d1837b017e02dc16c80eb0f76006a03ec25b16621e3a009c3a5246e282c4e840058af6004c4f780050af6004e03e8c4b002500160898005019e06ac2bd86cf107e1f4c2ad807d0252165c1ef81c91f3106ae1d4855b129219b463a91de819f01f40678012800b0014089c2e91451001608982d50226001410094751479044e502855b03562802002c3a9025200141e389a680fb143403e8113160226ba03ec50d00fa298c28783a90a1a131467f8d571071143e4df850d8a1a044c2be8c4b13de143603e865522661edc5c043c78b1e0f1c4a344fda26220fc9ff44eb92fe44cc4d044df858e2932067c0cf146111be4a582c713bd11aea2e89d288c3096c1ca91a321721b4a145d443265d096612c828a87ab015c0ba41b587fa4ebc03081b4879f46241fe82e580c20472153c0bd0cae0e748c242198ba2277a0c8c839225e0b92094c0050b1e28d4094858f137e064410c82a68323163c4df800d0b1e0a9c4fe858f141a00142c78a350322163c50f855b000a163c9d187f70eb631541ea4191a41a19940c883ce87ab2bb44ed43cf8ab6163c9a883cf08c2237c51043cf91be28aa10cc55b0b1e11bc60883af0b2211cc002858f146a3e6435b846b0cca0862153c55b07aa163c23780051f320a9a071c0e31f2e015c09142a7875200142c783cf0b261fd489782a7240e1bfa26dc0a3266513162948a5a893b2fdc0a48b9285d70e243fb82eb0ff907d60fa8b3c890f19dc9e540d58ae21c5c25d4047808e114406b80d50a6a17fc2638681090d08262b7820884470e2411144798afe2012238c581288d11be6388034856702e4159446583321c3203ec2dd00f9116e36d86ee84830c74120444d8eea31ea094c55b02510ad615a8fbc88570b147db441d9c1a3112178ced304e23b1a15cc33d03a60b1417842618c8a2ee212fc6350cde107440b41cb88562cd20d5c3a904bd061e5e09133168905363ac875b226e44bc3fb84eb0b3104f69298ac68267186c97440cfa50e1d6c06740f1a26e06bc0e28048817719040318442814f128c221400d814e0b7403e81330b22003424f870b093e4aac68d40a7814e02ec2c7874901e204f49d140f1800a061a05dc0a7000a392407840a784c200cc09982dd00fa028405d850d07be0f74053814d010611ba0a6c62f138a023402c844c814f04cc05d82610a1a032c2ad80a70a3615f47f882dd00fa028472081cb0572407c0918c97082603342e58f8f029a05747ad81ab030a44dc4ea84dd14310ae6050845d08b60334072872b0b9605747c741cb8c5e0ae44e240bb85ba01f413091a11fe200cc09980a1014e164438f80bb08ca072c64b846f8b9605340204465817609840198591014e04cc16e807d23421c7c687856f20523fc468680a10396020c23741cb8c5e40c4232821d04523f740e58fca88cb290c4e588d9157902ee13080330b2204cc16e807d0e3e12248148d0d1a1e11940728471024a02ec7c784df256d11c616e807d0266098401990290b221c7c23280e51a1e15bc68680a108df172c7c7842f09b51196091845b887e0472130c5912081028613080e1084202d4050444da3fe4eac7f343db8b7e170432843a7a42e486a099c5911c921c3c0994305a1f23eac26090de85f71024870427d8a72502a113c27d044e393a13ed0bf0bde39aa0d0c1790eed05ce7d590cb02f23dca0acc38d0ab6068209ec7f70eb609f2053c13d014e12f4019413d8b221c3c1a482dd00fa0e4c8e740a79c9204f40b982fb014e056217dc2dd209a01f2159c25b0732527a053c57917620e940534173827a0b7403e904d01e105665d29211144904f6a3380b08267164423f8745203d034e069893a80fb01f4099811281e3164438780f0826b1d6c255407d8026044c03e8a8b0ab60e9c7cc92c501b22f9a078c0cb08dd033e3fb94ae80fb04f422d80cf0226001403e855901e213ec8998713091215bc28e86cf0fca20e2078c5590afa165c1ed87f480fb0014159807d089a1674238407d8566) (q (ReplayFast.packedGroup 6 0x310c4bf86a3026e0bfc94789a28717030c213838b12cd109e1c183ab0b1214441a182c31b3e0cdc38d91510f561ac40ae89a70eb603ec4d18bd712950e2e27b84ea86db030c7248994857b15b445e427b84f614b44ca427b87460e441b682bd07821eac3ad87a9226e159c42b838b134e160ca22827b035a358c024438b87220f043d585110b9e358c4d1436d874629aa15ec5670722030c1b6875b227e23449c1915b0dce028c13881370d1a19044b89347199625fc15e896686db030c3b383a30f562004199836d035a057441c84530dfe25fc358934a86db161c4d042fd9822039c1d880390e0e11cc72683d085df00e438342b7806e049213dc3a30a65099635885211b11087627e944483cf372c92041cd8a160e2a0c1c5bf258504ee7bc8fb302f2434a077caaf1c3a060c79d40bf8ec229ea00ec01d06c62cc200ec199003a0c040728c0880bf32b46078177199100761b183af0796018c320837503320d8c06683af003a0db485c8287017e0734a39895100be03bc0f38953014620a403186410a7a0d8c37d81971fce04ea077c0630c820dd41b19227050d00760cd819701de0dd41d7805f00aa510c1568c0f003a47a44b28966842b25946178c17043a306a105c34509950806281850f0a3211f406141c1a6f252420dac2e923d60baa0d1c40d042a4e9c21340cf960a27ba061c0cf0186298c05b8b9304be30fc5b540b78722082c5c580c314c6033c12f8b6b2952057405b87c1170d02de1058b8b0d6e033c0618a63295205741c889fd0a1602dc5be81a30402262c61d881b15f21d743ab87cd03262ada0d1c0b704162e2c35b89fd0a161b843f187e1227e207417e81a30dae1f3455b862516e9068e1ca80c314c60ec48ce40b7819e030c5318c73295201742b3839104162e2c0b380b7066606d43f1875b227e32cc3208209131651540d184db15f106d606780c314c62dd435b94a902ba11e45c040b7819e030c5318b7504162e2c35b94a902ba27f405b8757234a08049bd898a816f033c0618a632952059c0268b7518e601741d8856704162e2c4fe882d0eba32cc3208209131651540388af9016e0adc5c081b50381097e4fe820b04bd082623b82088417030ca338a628187030c105425f960a2e2a061c0c304ca2e2c5d589fc8187033c13d898b0966030c2948b9281871b841d580c315f23fc412f84dd150a2e2a061c0c30a862e4c067827b131612cc17780cd0242028c4688759225e099412b86191715030e1ca80c28a87033c13d898b096614a63e485b317022ccc2c594b30d6e2e2a177c0cf04f6262c4628767227e1d6c25988d10146049465982ef0c824ccc1229226800b00146904039800a00e201ac00500690dce00283728477001411d4231800a08c2293c00522451476002866a8a3700146494475800a11d228cc005125d144600289a88a1f00145ff450d800a28ba282c00517f1140e0028a8e8a0300145cc44cb800a2ed2263c00513f511ae0028b8488c300145c8445d800a28e222bc005147510a60028b2687eb001459243cd800a27221e3c00515690f160028aa0871f001456f4381800a2b2a1adc00515b90cd60028ac4865f00145f642eb800a2faa174c00516c10b9e0028bde85bf00145f942d9800a2a4216bc00517990b56002899a854f00145b94293800a2d0a13dc9fd07562e0469487670eb61f0c13d8143170e0a4c12f800509122e3c2c5870518d2190444b845d18ba2df42b2940885270eac5c08d290ed246943b5872701a22e2c0b186b708ae2dd213dc005171e4e0c8f88b9316fa1c1445a8af904d30e3467d4265800a2e3c382825f800a2e4c5c78243170e45744fe4243875616242e788390ece31140d686b10b29082e121820b170d090e5b583a3103227f2105cb6b074a082c531824317164ffc41f9131288a27f2121c0050416298c5c7852109122dd45c089fd000a2e3c2c58b6b068a147c8998c591fee2ccc3d4835128fa2e7c1c08af884172dac10594671715082e58289fc840300145c784b324ee2e2ca54815d170211e45ba41e3981a1ce206ac6a301a9078610383c520510726070872f23b501060aa80410a4906ae0bb8f5a82df3d6c7c681771c8105663d583f0829b002400382b301ed051e1a38d70827f1b7436f804e8277290c9e98ae08273027c25b412d86ba4cc2094c00503c5044e45b826f04e23b02075c0051fee38c47bf817f006902562c083a50ace08f461d9137225e35bc4628c4522921ae42638535012a114412f40e98ad60fd2067c005171d031e28391ec801b003439440a1887e4e1203ec07d15ae1a54559407d8d261a5c55c40478aa63112019c00501d1004e0028d38801b1ea489b91d2800b003403e8013000a011c05086e1209a00cc5c540a1800a011c03e8013014241346088b9317160e5c323923a8143031c009921116d5011e0098a63018e033c2ad8013000a132c023825711d62be40508b80808f031c2bd855b00fa04a407c8013000a0a445c982a715f20e345c0814d02b22f5c0d1813f0272011c34f40cf8026031c531801311b22daa063c01313f902861c783ab0af614746a082430aaa25f413d92c5065e1fd433486670d66057c22886430b7a1e8c29a407d802615ec050807d15f20a4c5ba407d819e031c314807d01d5031e06785590026031c5b540cf8026) (ReplayFast.packedGroup 6 0xc8407382ab055a0b6406686650756338446241b1833a0e5410780391c92118401693b71dda4cb47f383250642115c19d8aae833b083c01c8e4908c200b41d783cb08ae0c8419183190282304416c819d00a206c47f38c0b23de4cb20d8c5e90f290676107846107121ac48ff860f1f264f942148ce9083a0672016c02d007207ac287402d9c920ebca1e802d0362008435b8bfc836312cc93b866302aa28f406181411eae031e34b8bf6805b3924016834d0362031c57b80c283ab030c52181d31499031e01a847724ee3bac19981d5138226c44fc86b7283e20ec39280c713e9075601a847724ee159c1c88eeb03aa042651a86950211075693b81d51375088e2b6803883d700b4724834d0dc21c1c0f58c610a4e3f2a0f5c6e1167506c63708e4902aa198c0d881eb04461474116823308d508b672486e10a3a198c0aa81431ef5039e1d980e71f2e0c7c67b422383623924111822c846705047bd422d8dc2351a111c1b10dc239249f882230cbe1a54034903483d706c4724803503d6088e23b856b285e14da0f5c6e10cc6055428e84c727a214320d8c02d02930f2472486e10cc605542b3833307660a4407c80c30d2a467c41688310f3e447c0d882231106052468282d11ed2331c662837b180a09b412d85f913bd06c611b8a30805f07ac935802f024900b6016923b06c2443c06683b306be0cac0ae8631072e4c4414a8e49044a08b4119838f05b210a42c483ab03621d9c898879d107e0cf4622845702821fe451f423382ba12cc5498ae103620cf4898883f283e2ff493b8155093a3d2a116c225005a48ec1b0910f019a0ecc1af832b02ba18c498882950d2a45c4413882d226e1e7c0d88a4d148650ec0a089be844b3924061411382263b32016c2a3078a0ecc724923b06be0e5c194832b03fe0aa4112822d005a08cc22e8263016e1182131c33b04c508ce1c783c715ee0f32116c47702460484015808c844b39241d9923b06be0ca4154839503fe202c1cb837d0cca197c11682330a361db4112451b8cca48ec1af8397072a0ecc1168eeb0656057493c80be84670ecc19481ff04660e061678aa30c8a2b82119ceeb07660ca40ff82cf15c2158c521422d876648ec1af832903fe0e541cb851b070108962a1822520ae08cc8394225845a089485e451b9c920ecc91d835f06520aa41ca81ff072e197c317880b0a3614f42a1d0a321a208a4831453d868e00d21e2c3b328050e061c783c518760e02151c2a3261914ee1f2803b228114ce0a080c28a530f8498c853a88bf2e6c22f8b4482a73f4c0a98f468a334c042d8417d8a323e8c862817d1ce9146628c8f9f02fe39b228cc18103123882153c2a70d2a0b5a1ccc5650a990dbe1cc828906de0a12288c039162913f63838d5c89d73ecc74b81771ef113767d08e6f02fe432226dc9ef145244cc4df449795a24ec4521449588f2101c744447d9f7a51048bc8e5488f307a417d8411080a39da17dc41508260bea0f4c1e921ae105c20690d886cf187c1b34453a04a38f40bf8f88884f12ec78482cc871714e49a0436d85a60c421acd27707cd0cc69469172864f3e1c71d81771ea90c268ae8bb8846318bc1184207840e0c240bb81851f090c2671b817b1c39075e2af81d685ff17c416642e787ae4c5a12ec37504b908c61189030859f0b3c0ac8ba1043a0e4ca1b42cf843a05641a48ba0843b05645d0803505ce0bfc0ae94a914f6058c5ee858b075a08745f0856d0e0a07cca1f85eb061214842e686ab099a181c341868709f20cc4167832a86130b9c0ac8ba105fe057401a94a914f6058c5ee821d17c2162c26a421d843a030a17fc0c302b22e8417383090e0a0bfa184c0c3006a0b9c1848a7b075605041c48d6f0ece1d6c5eb8bd91c122f7419f92568613030c1738159174230fc17fcbe1043b2bdc01a415982b22f84173821d0b1600d41a283a507e21ef43d48bd9225e148417f8a7b0612509c29581a9154a125c061430984ca0b9a0acc21d006a0b9c8ae8bd90b9e056210ecbdd160a00d20e3c1c7074a00d41738b0517ba20642908bd8838f0b9c0e38a7b1dd62d2459f8677177600d428f9024838f071c10e82ff806a2c141f88d4f17b9087617383a5006a162c10e8bdc838f2f642f180348297335423e40cf8296033c5d58a30819f0e0c0a58583038e030c18486b702d60bfc1a18721019d0c260a186e885ff0e0c0a5827b9bc61adca598a288297052c13d8b05137d09ee58284bd006a1494074414b80720b7c0a5850e83c70e6418441478072143a045c1e30a22022c4ae8147135630fc4ca8b051295078e045895d28ce269a0b5c3a502d5051e0f18147132a09ec4d1915d129509ee2888e0912962c144d341e3828e1b8438441479c92030c34a894b067e022c4ae9467134e142c40f408b929609ec0458af71355022e13d808b132a051c4d183a3064d051e2888147134e162c045899504f6122429081e2828f022c4ca88bb04f5022e04589a704f60cfc1d5814124ad022e13d85110e0a022c70489a281170eb419f8141071214440f987050ada0e5c16e8495250e0d64691937f28ca1d74168815d01161d5c195834d12ce051c4ce427b86da0eac2c48511070609ec4b38343066e1c6c35886b702ba269c07d89a31032252a13dc38b12e2030c169827b13560e0c1a584f7190a))))) (q (q (q (ReplayFast.packedGroup 6 0xe9404a810712da265c2c284690dfd025604a8107827a03c41d28567157e2c2a04ac1070d6204f407880ad074a00141dc896d132e25642c2852f12ee159c11e8095226e44bc05888c51ade1c042c580cd08a205743328f0b0a6a4a4c6134107815a041c4cb80ad01e225b42e8815912ed041e09e80f1020e2c1c1108ae502b30edc002858d015a0ee40dc86b702e202c2083c6a7027903c60788bcf02b2041c12f815f158e061e1a585d882bf0e1407880ad074a00148ba834324a6075c8a8815f0f5505665db813d81e22f3a083c0ad011503c61c180f1015a267453a8589184a2d145e080ad133a00348e98b0b226e2e7c3d4813c81e3065c08380f1015a0e94585918122da0562078c6db015a0ee44ce815908be4c0c0784107874a041c5e081871786206450b41878b0a00141dc80ad0b3a2dd419c8aed030e05aa083c107015a0e9400283b9133a2c2c5e08585246e1ea489793ff0dfe061e13280b0820f02b41d2899d16162f0c2b08abe81ab16340cb91cd01f610841ef8106815b001406a8477006a072c53a800501aa11dc0e380ad179e30ec0c38b0b173e46e456387a906820eea056c1cb14ea001406a8477038e0e9405688191785072ea33800501aa11dc0e540ad815a001206ac00501aa2f3c50b8b05178e162c2b683a510320fc45e187a90a42122462c924514e903561c286e1074a00141dc8a170e120d140d8916f178e225c5e140ad815a428406a842503ce074c5cb41e7815a428406a8425039700d45828bc681ab10942c584890a4231643d481cb01aa10941f8803481ab2bec5b3839d01a9072e29084890b1631643d4875903ce1ce457d85650906072a0f3ce09084a2f1c0e9cbab006902be2c483ab226e44bc6b786ff283e057435880fb016102b62c490f310721d9c3d580af03a608ec16a8a0b1e0e140414980ad0ae249441cb823b05ba0b541338335286a1b2a056c58905aa3c1c14980ad04760b740f382a7105a20bc6a4879f0f1607fc15c833483a702bc01c8c3b05ad02be8798767107210942b280af18aa1d8c41991e703d235bc0ae85890756507c37f86b101f62f240e98b97210200d20e9c1d323d62efa0f4cc550ebe1e2c05790f30ece35bc0ae88390b120eaca0f86ff22921ac433280fb013a02c44d384ab18d23c1c5b88641168209dc14a8ac283cf0b5c11d86450dc5074e01687051c122d020b0c4d90a49057e5e38bc30b9e2f3a078c38310361d6c3d58a0b04bd00961c283a5077e1ea489791490b1244dc66d871b0f5644fc3ad916f2706159c659915b14d623442ee868f004a0cdc078816102be024c35a863308b1073e29c949a8343081c01a40ef955e068407741c99e7a3d047a18f3f08ea3bba0dac1cf0f9d06c62c086b7068a05aa0c8c52101e9051e1f294b707c505160e7938316ed04a61c5800481cf3bac00240c78252022a05bc393094100ce06380c280271a8c9754005816e030c00285030026132c019808b09e60baa019c147000a140c00984cb074602dc53580c2802702dc0618013028e001428180e7036a45c2009c08b000a140c0e482e9000a140c05b80c3006644b492883730eb20d6c1cb92870d5a0cf416f821d0ae2004c1fa825b0f1d004e13382c503a650d48274005876a00cc2398013016e0014265814701862a6422e4005816e051c061802d28ce14441748005168e0fd41d481910e0102de22e8129011600e40f5406f867e030a009c013011500ce019845d00de07a4265406f88ba00cc265806f0116051c1c280390a060ccc6d581eb040101be009803386920d34061845d06b602dc045803306e601bc0a282df0282079c15f82c505d20fd40d8825b0dd618aa0f3ce2f03ce3d2205bc039016d07ae05b8711041640041a5823083d3519c5828504816f143c0f484fd016d07a657b850e836b209c89b81b4828b022c09480c3028a022c09480c308ba145c4de91610ea9072689982ea83631c1401c839722e60b3c0d88641011604a406185650d5a02ac3af87c7085a0baa0d8c039011604a406186fb0ae205040aa8d7505bd069672987151c1d052623b8784827f07a423c82fb092a39d2084c085056d01ee8be83e4805f170ca68402d80f60ebc0738109262212cc112943d1dd600b4724802f027e06940a4869516522b840e98d60834b0c2c95241498292290c56c8cd515c1052619e906503aa074c5948cd5164104fe25986b124ee198c0638047067a3ff2023ca4315aa011c57040c78d2a031a084c02d075e0c840848395232e317c8ed917d003a0902084c0e7044a0ebca1e8109165245c4418911f046e277a084c0e7044a0e1c0e481a50ad600b418c832101ce12cc1128eeb075e06c400e813f055a0d841e8856722e205244189277223e08dc08489be834b08940e48695006a069416741c981ce3bac1d7943d005a0c843588a93054206c209fc3af0c2a476c8be917f285a04fc1e48d8083630aac3ff82ae80f700b41d781ff069a2cc4965836112be460c0e4917d23ee01ea0d2c1410349039e17e8e490072039c25e820081cf039c724845d0362159c28180c30a4614120d8c33305de0242073c03901ce0e3c1a681ff005a1ac41d78b3125960d840ae895f19ee033482582d8833b2234147821b1115039e724803908c200b435883af033a0d841ca842903a606c419785851ac2) (ReplayFast.packedGroup 6 0x26ca11bc2c107fd0766940944303b108ce1c6825884630d2c6de422d831e2b62112c031028d088e0f38159200908868c49004843b15a42fd421188ee14dca0e853f0ad6212437584bb282108360c78a42810b021404540958b021adc0b5406d80da0252039c0730129082e2368094840b119c04a42018a2602520f5c413012907a6284809483cf141c04a41df881e02520e9c40d0129073620580948397102404a41c7880e02520e1c405012906fe1f78094836b105c04a41a3882a02520c8c4110129063e312809482b7063c0ad418b8bce4822063c2bd018d06260c79438814b15840524049872201220c0c0110f2103ae07584dc82eb145404a4153a35a083437941518daa02c4a1f809c829b162c28c407180e202520a4d245000904c62378a0c81df06fc3b7408585920afc59e4061810a020c00d401380720184009839d08ee00c40c8409980ae451c0ba401384460e7401c806108ee004c04c8717013d02e618082ae813f1dbc01a40998132004c01c806108ee088c1ce86db0b56167c8d686f70c821934031809f0aa212943429229092604c40778034813300e42c5806108ee088c1ce86db031212240a840138072018423b8223073a14a401c8061073a11dc3c28223073a052437d803900c21bdc2d1864100c61b6c23b864d013e154424586e50ca614ec2d5814d06d2096c04c827f023a0f3c94f8717002602e435f815d006a19dc04a80f906a208140a993050a1211dc0e1415382a6409471e900b03463f120a4c03900c211dc111839d030216342d191ad0292096c04c827f023a02e40c84181830200e4030847704460e7436d81508313088c01c8061073a11dc29441818072018423b86db0a7e151c2a584a707b1053e5ae8b051679027e21c8423013e04720a6c03909660182097c00b00220232030c14d00c204bc3bc812f029a0184111839d0df6194c1f4412f825e053603080390662328a097c03900c2088c1ce86db006a0b3c0978705029a1bec329814f0b42488c0a8c25d0f09053e111839d0072018401a82cf025e1c140a686fb071643320a6c03924ee159403582230d1a1a8c061853300de0e24946924526521d743ab879f03160bcc0da83570fe504be01c806104460e7437b928d0a6d03b6a3283fe81d706040c48210816713140b19304802b005400880f680c301840e384af01d5018603080ed0166048a076c0390e0a0242059c0b301d70494111839d017a1522059c039044649140598b4f0b3a053494f40b3807201841119245073a02cc91380b9024a02f401a92770ede1f4407680ea817302e40a740b38072088c922839d016602e40e540b38072088c9228061073a049405980bd006a16bc3b785450ce6054437d8011025e0a0c14080f710a20a94126406180c204920e5c1df029f472c06040618172048c030846506010186091814f073a071c8b980b9044600e41c58427037e1bec3298359050202cc922864100c607cc07b80610cee04dc199803505f2214418e845303ea4c141b384c4838f088c1ce86fb0c82018c37b91730072168409280b30a92128c22d414f8be2049405e80b907c9004e0a7801283870b3c1cc80c2836b29b40b18bb083273fe47f98ef91fea11d47ef41819cfe06047114191a53e0bfc1f240c78072031a0c7c2230ada031a0afc05123924de421791cc82b30fb404a414598c60514761826f1db50516136827120d501d603a8094827f04fc04a413d89a614c426840f58a3e0252056c58b0912317444b4095812a2e6c72480c301ea02b49c18141142d02b600280ad187e2f3a056c005214202b209ac38d0152515413c852b1b061e1a06cc70518d2190436d858b112e10c403191cc815b285c07a80ad046e2f3a056c0ad14ea03d4002814516ee04f44c2802d16562db406c8134827b02b407a8b77028a29d40028b6d01a204d664886b704862dc2056ca75026a02b42968a18815b29d409a80ad01ea0eb41a4852d23162f1482a8b0c826b00143e48158815b29d46ae8349075a14b40028705026a02b45de4135800a1c1407a8c5523162c32056c0050e0a28645d580ad179103d600280f5026a30fc53a4135827a1d6489b815f005a04d44c28ccd16d9057e07a8159800a1c1424340f581ea05640af8a75142e04f43ac91370eb600143a1824309562dc20afc0f5142e04f43ad815922ba29c42558b6e82b303d409e875b16ee12ac53b40f581ea001450b815924ee2f3c8ae8bc282b31d643f08005178e52a40ae847102b215a45e14159800a1d6450b8bc70d6e52a40ae850b0fc21604267848100420c94897931f02ce013407a858d07624da46398197248a15440ac809f00360f7c1d88c73013e174c5a240f5800a12cca27800509661d6409e8a17295205743b188330eba1d5c3f0912f01ea13ec0ac8e09013a232c6ae86b70b022ddc4c28021099e064c192848522b632cc3da931f1fba1a44319860303850566a33852481eb00142c680f5096611ea09ec0050eba1d5c09e931502b207cc34687250eb244bc61f815f031e507c50a418f827a00143ae8757262a056439281f30d1a30fc0af8759226e1d0c5e3415f936a07345394159800a28645e4850b031e05740b194a914ed04f63b18833000a04f43829171179d04f616e81b5020f382400240f18e0a0012056c58b0321025609e80f1015a)) (q (ReplayFast.packedGroup 6 0x12192c52100090c862b48004863b1634002431988ee001218ac53700090c062d8800485ff16bc00242fd8b5a001217dc5a700090be62d2800485ef168c00242f38ada0012177c56b00090b6616c90030322401a16cc1c3039a405214bc0050d5e027c1ea9281091a0872103c00508ee085c14b8fe5040e027c16c928085d719740098750858b1adc16240a7814e5042073c5bf07cd033ea3380051762003435b858101ce2cf41d48ba903ea1c0c41d83b5234a1afc0ae80ce85d3185c172c3ff00b60b9202bc05702390b8e1318e650396429a16fd3ed056f00c415b42db8a163e1216cc3230c710b5e105808a85ab06d40c88e6285a3399c85881eb216d0b2638c83e502da12da138cfa5098643c211cc2711bfd08a603a8e2b1c7208a4717407f82fa08e407581cb00fe39c2162c581074a449ca1342c387e6429a160c4b1095e213215fc0e715590af622283148417082c16740d381ea034a15dd1e90e120b341ae9176857309bca6942b180a60fda01ccf91007211fa12ec5ab04b90ab61398e02854f139c3e542a58b7e1dca14ac5a908a900e601c85ab1f210a160f284b704ef16fc0b6800f07fd09a61b6835084c33a3487b81a30396442496a90e48447088c74542399f463e9c0e58e248447072c8714219a2023a7488b81cb28f643b210bd29f0365080e3e59313275e3c2a0fcc6eb2199075e9158076836706cc0eb81cd03be3a2a0ebce79036a438a0d9ce93220e074c87441af8b1a50741da83d3037214940b38208833b077c71a416d8b820f74211414b96060984167413da6e6051c20141359c6e073471940efa216068c87c40d7a70a0c0c09240d5822a03ba067c15903d204f2056c477042e048a052c19d267234da006c00d145202b45068005006a029461880e70e1227bc0098218814b02b450683a5001a00d41c180a5146a2bb4a158095018620e4420833306860b4c3d989cb04060f0409882a5036644f451e40a58116033c5148585015a28341d2800d032e21dc0028035084a05c406a87a90f5644bc89f94270e02477435886010d66199c4f780fb014a28c451e928715521b6c061930313bd03560568a0d0706022c1d288011416494c1e083330186272c3ed82a4819f28a42c2800d015a28343ac875b225e1eaca13942b23ba200492986b1146a27bc19989cb02e25142052d15b1966334416d400d801a277c51489bf019e12f42c380ad141a21dc00284db01aa1ea43d59137225e1d6c6b788c5284e057406b86b101f6029451840d5815a28341d18d9f14161e9a006c00d145226fc0568a0d0026022c66684db226e2e7c3d492531395003651489bf019e02b45068a3d070a136c06a808b199a003489b89df0f522e7c14a93ac81ab28f400281af13be02b450683a3000a090c5189061018613dc4e582c303ad033e5148a3502b202b450681e701aa033c29282a7200a1c5477e40d5945228d40ac80d50d6e40443e5802081ab28d40568a0d137e0e8c01a8aed2856136c38480c3108213dc2ce87b31396367c4ef40ad800a035409a85ab015a05b44df40ad815a28d406a80050d6e0084a5484ed026a16ac51491db02b20a04805808b0cda039c4f74135815a28d40028a29026a26fc6398715044504d60568a35034e4e4426d802d054d035600280d5137e052c9f58a2901160aac66689df0ece02a43ad878911a22aa451e8a3103e631a43518641018604d413b89ef24a2272a0a5c0d5137e00140a5859f02db28a40568a350d6e0084a59927513de0a04016808a829703544df8005006a181404582ab13be28a405484fb015a28d466687670ed21d6c8d2947102b20b8a06ac0ad146a001401a856b0b1a52a42d88a29238a056480840ad800a162c01a814b0c0a519c056808b055626fc09b89df01aa09a20a5c14b28ce26fa0a5c0050e0a28f443b814b01b314b406140ad815a28c400285610b1600d4302808b28ce26fc15589df28aa03563ac9137054e2312056c0d5000a148401a858b0ad616c45068709000a450435180c306fe02b206ac035000a0f7c06c8005006a28f40268243137e065c12f842102d902b65148005228214840fc80350b16030c2c2823901aa03ec31c82c1137e05741ff830b015a1c144038a0c847300d400283dd2282030c358925d015a1c149e78a0c803b0ebc12d83952496420c158801d1bae461414282f704710aae01a88b50556343468789bf147a21dc0a5930301850aae07980d31e050a9e4df841901150a960458737141906ce498825b0cae0e7423281b285473e7426090ac85432b3c1e04025868a009214ac9cb05922832086cff5021a38c2149ca6d0592290a023c04701850a3e14782931e4e070c79042938322073478e428f9e4a3c7c0e38f2a850701cc720426d813609b2140c20502b2400a13fc27f15de0b14556427f85760afc5514279975a0b2456a426d8866108a132c60f24e5098e1318e6303a64292131c1c303d6398212fc58b2399073e0e784f084bb0bbc23f4259800e0f9a120d1890e2a048a11ec59f094908ee5818b05164106be0d783ab047a29ac11d41af8482030c01a83ab0b1202f423b8259286606ba12cc767226e44f43d486268483283411ec1a7005a136a11dc013141e45c48308827140e44bc11d85211412507c98f89b301ce278a11dc0350026283c43480e90296) (q (ReplayFast.packedGroup 6 0x46ea009c06d05d1002e8be81e48007037c02580c100ae003418c91c900da000c004803100760474114801301ee002c06780c301ca339408781290cbe081c18380c681cb2a8c0ff8250819f01b4006831923920cdc16780cf19ca2c0c39d8a4c819f003418c91c9019d002e0368031023a002402b80f70076002c006831923920acc3f380c3019f19040948207060e49b2009c06d000600ec06f800d063247240188229066e0b3c06780e5057e0e8461487f31546030c009836e81cb0c74128873304a9000e03680df0096030402b8003063247241f283e3253e1704190828919ca0394526831d02361cd41eb848d022d039618c91c900da4a7c1448ce507ca17041f1804b001a0cdc58183a306320b3c1c187f30186056c1a28de3165220041b08b2080af003418c91c9066e01b400383e3253e0a2407280fb091212a402b829719ca0ccc5818b21149a0e0c6d54057800e004417383d700ad03ee0728319000e0f8c190800f07ca17c403684bb253e472402680fb05ee0b2467e8cf9039a33c207dd029202240c47f88ebf1f9618fc81a40e58632001c1f18321001e0f940b6832904ba128c6868116818301b4172404b863201b4072804b0c3a4a4c18c85bf01820f840f283e506ba00c41ee40c180960c6430e85bf07c24a4c18c835d018207940d0831f013d030618e8319023206dc04c800b07c9012e025800d018204640c440c180960a4418c85bf00da047407d8197018103ee18c80df0b7e03ec31081e503420c8c04f40fb8632171c036811d0e6a16fc1e783e1065e0c842448116818303041f2404b86320bac06f806d009604648e4825105121e4c6728aa280970abc006806d009605341e783210c36044c5a88337167a00342e3806d06320cbc1fc8003091203ec0ae804d0aa20d142118009043a04dc2c28a4503f2296a0a6c3190b7e0f82089c0f50019012e07a80df0c420abc5a8831905d601b407c86bd16ba056487090e31e3e439484490a723920bc402540df863249cc1758613066e01b406f8119029a003415786c90046044c0c4c0f51e210536939861301be0464157831905d60cdc036802304ba1b2400682e102270a2459e8aef068a044a06fc31924e601b406f80e585f20ca4070c5c70b7e0f841f284a30012001c02684231e25037e93983190c1e18442df80df029a0f840f283e506420684180831d2501037e02682f7066e49cc036811d06320bac2e385bf059e03840cb80cf01be0e9421183e1094e1c240c48565001a06a406140e185ee0cdc939806d023a0c6417586130b8e16fc10b80e501c2000c211804d07c2129c15d4217818241a208dc3b50679045e14a85511bf60c02036c319261e4e148e4803725721704190826d00da0ca425181071bf61542083c36306ea0a1c54e406d8632041c08d8135023600dc18c9371020e085c9c2930f0b7e17041368237001a472408b8e39058201d40368f2b20de438462d8771102631bc8be91088583074c8034107a61e170413685bf257247249c283ff07e60cbc0838489052a0d8c1ba8287850e51aa11bc321046e35b46b58e67216e074c16090a8846f0c8411b8c1d1cca306c0e68e6105830ffc1f98065065e139c9484237864206d40ef8d671ad20b0c853832f09ce08da0fec35f04820c5480f9011095e072c0e3903d1c8240c4132802309720082035c06b0d76068c275403f824a048c04b8013056e0322002c03f000901a601a825d024a023412e812906060894034814ba056405c0e3900880d3472416780bf0aca33945908aef165236144e7806902960d3c1604185891a1492094c12904ba0f340c28129238a04a412e82d70e7a400c71a81df202a472498c84af116249cc3098fbd2036099c2fb8fd10bc207f20fcc3b502ce126a0c2c18505ae04a412e8f830e7a38d49b98f4f02ee00d20c2c12904ba0f32094d1c91fca4a7c2f692b90e7a0fa40d08339025207e40c283c7063e110219cc0f107921d3432f41f988f604a698c8321067204a40fc43e99fca1cf404f43d3a50247e20c2c18507a611ea0c2c0350e7a18bc12e8e39204206147f28f5287bb4a040d043d384ba1cf409a82eb06264ae408e4135826a06d40ef9004879b0adc94f43c785d649ca1e2c32f0f350a2e04e80b1071a0a2a1b4c335020e122423d842f06d10c36186808a8783355404543bb81522c0a1b0c3610f550816102808a83370bbc0cd917a876f49cc13284f4876747fc1c04211865e129a09ec2110671001609e8004835f06bc0024295852a00121ccd1af00090e4e7c8800485770aec002423d847a0012112c22500090e3ea4e8004839f073c002421d843a001212fc25f000902b60568004871b1264002409981320012057c0af00090846108800487171fa4002414d829a00120a3c14700090e2629d8004870f30fc002437fa85a0012173c2e70009082610480048487090c002437da83a0012074c0e900090dce2d9800486db133400243698cfe001214cc29900090d9e26a800486c3173c00242cd859a001207dc0fb00090d7e44b800486bb18e400241bb837600121adcc3100090d66302800486af45040024349a95200120f9c1f300090d0e6398004868331a4002433da092001219dd3e300090ce69338004866f12cc0024335a4ee0012198c5b500090cbe2c580048657168400243298b3e) (ReplayFast.packedGroup 6 0x13403f85f3256e02f418780630b7632e46ad8d8f1a32010c176826f15e501fe001841a80db0f7c02a800309462cb4016804d256e066c1aa812501c6023202ac00300d9010e1dc8351000618bc15b83250006010c046807f00aa064a021c00303fa0cac0268125094633bc95b401f80060adc1f340098012007c71d81cb202d00260049008806f00dc834865b27d9009e00f8009004e39e474181c71d25009e01381a3039643a2013d0fb03be436a00cc2f906524dcc258842f0032045a00fce3b0012007c80481d32045007e12e9034803300eca0c40098012009c04f80432526028484d8019043642f200cd2932136340406091c524ea3ec481980190efa1e048e38753012e12f419784d7064a349495b93791eee3b9c83992a3003e17542df81db07fe0b740ab4097818249d48199293213647147d880190f061004680800b21f6025c38a84b11e663ddc081874e81834a4c84d82ef1a02000488381eb21f610bc062903301824ebc0a884c31f61030668084bd065e15442748fb100321e043a98d250d863ddc8ab911481430024013809f1a0251ec8e1800727da097c21783348013009c04f8d0107e60cbc06081470012001c1ff83770b7e0f842538388813f37742f38168812745541b54043804e3a4c2f38611008607dc1f240438c22179c6198d0128f6470c9498313000e396470a83e704be10bc21b8e831c0e03fc8f492b301263a64107882a804f340431180431866009c0008e8b03223a0c04f8e9b22ae386c06382ef085e031494990331cb2028425e832f02be154411584e9102a38a2063c5f107b20f94004800707e60ddc10840c585de10bc15340a182a24ebc2618e28813f009c3668e8a804f027c271802726e60c9c01a4027813e0c949bc8e4b0bb6138c71484e12066135c1978c330c46340495b8e072526009c72c822b00321df48e381db05ba1b0474d929b01d9027e04b84af013e3a6a021c1a30086028406283f31a02002c04b84b11ee205dc8e28fa8818b010c0d18d0109c603140059016818b4dcc19340a18142010a060c2850e310286000807780e2022a021c1a3036a188c02190f500ee498c0e89263212e4ebc3e583f30e2a3eb4819843f1e5a00640eb8ee280ef06d40d1804321ea373c680832f02be41c41178077064212242a8842f04ee0f94004800706ed01de2e29293212e0284771832f097a373c68082ef085e154427384e920663eb400c87810f061d4c2008d2500ee3dd4796803b01ce0c4a021c1a31a0200d400580c1097a0c9427084e326f240cc7d48fbd21324a4c02185db045e424400c877d0f02471c3a981db1a4a059416e8f71024e0d92060cd01006a002c04b84af21fe027e93a94d4812f0ff41fd85bf04b1002e17c8329085e002c08b84d707fa0fec00892da80533d5419380971f0e05e47fd8fe9013e000c011808f2056083c11f82451fae3f0c94280290efa471c69987dd1d6e099c062409f864e4af4002814a812f3e1c0bd9022800b016c018800480ff000c120407b811e3d847b281c30bce092c7b1928d1ebe3da436291951ed501b619581fc80af06440f58e94807343ac0d18e7c8003000402b91890072000c16c800100ae462401c8003200a40840e390128073000495e80e900ae01b463b803100720994011832c80db01ec00092bd00da150417780310072000c04b8449022a084c000818b257a01b429f92e10046025c001854105de112405e8c6522b21724060807b00fe027a060c34118ae0f2c8b385e4813f003402b814e812f00040c592bd00da14fc97080230006111c18a91590dd618bc0c187af061501fe00092bd006200e4001802d055e045409e407b8c1a00040c592bd00da14fc8ac92e080db00041be92bc80af0004197805706fa0c0a02bc0030669000600180010245014e02980571cfa070c743405783d6074c86f4053a1f23a440e590e68027066424692b68003000c092804b05fe0cbc009813f02924ae404b80cd01f247a4939862f0c26083c02b824700fe019c148809f04c601b4000805303d6070c72281fb1cf1014e00182631f7a01ec0e980531ca9027e00181250096004c09f862f041e49cc30991e9257203e4130809f215e39fc87a908d267e3ef204fc003024a0adc0258013027e41a405e92b901f20b8c11180c104de07ec000809e80ff000c092804b002604fc317820f24e6184c8f482b720d202f417f832f257203e470f806d04c201fc1718223013e09bc060ce470396419a04fcb170ef6112c844407f8006404a036c00301f2098c0368fbd00f6074c7428e5526763a0a03dc00301f2436c73990dd0572421a036c1eb0386069473d8e45267639e202bc003024a012c009800d01aa05f407581c300fd012e19082ef270900e602c92248027000c17f832f0481002e19083290946045a001c0030632002c018807a80170c64001806d00160be4194825d01c2004c92a867507c2128c686946c802701b408e80030632472402b800b04ba004c411804b12c600e414480f905220ecc7f48eb71f8630148154013a5c60942005c06d023a015c18c91c90006002c128825505520c7c92a81e50341002e0018319001645f41f0400b80da0474001882300ae004c02581b30632472414483370016027c3c98351169e0e02005c0030632002a02bd1e90005012e001831905d6)))) (q (q (ReplayFast.packedGroup 6 0x58408b4023865209940c58023064a10ec596804e804f001c013801902de0032013c007004e188c01c803b00f2188c01c806b0a4a138475083ff2536014a03cc1a324ea441436080db220501ae1af83fa8077009c3118039000e013430d806b03463724882803b04a501ae31180390c3601346208ea10076014e3608e9e807716fc2e484af28ca1a9429283e105e60e6421a9374804f001c7c680271d0e3a5c02986130c1a1844307803b1cba3a7473e808d08963f84264802b041e0112029c02724e63a5a01dce870b92184c30686110c1e002c72e8e9d1cfa023422584c90089009e013800d1f1a001c96b81aa804f001c013803526e601aa013c039000e009c93187ef213a01ac38a87cb26263cd488d82190536080c3f640279bd600e4026832f06be138426b92b726f2446c2218ee920ea4a4c01d8026800f001c029807900fe021487e81eb1d2d02160da81911d0d01fe029807901de3a4203cd47b065e0d7c17e82ef1fc1001e003800c807742742ef82730c11001e00381e122ae03d4000804d1bb63a44888910b03be439c23d80c50d82444a003c001000e0fac00681e122ae00ec9f6838f00ca07a403c82652225001e7c6800700fe39f40bf800c80ff1fc403f400780fe001c8e190e680ff00042f39069087a0cc496a83b704ca03ac0a84079899212fc7d74073801e0004058833b087e01cc155901102b225248c789d680e707a4814400f80e6003c031852503fa00342588079018605047a98f4d038e3d3a03cc4b1095e0d2c17a8708801f01cc03a807f0656003a03accf119fa071c67a400f8a4a01cc026805d0062528c044800f00ea128c4ee83c080eb149419084a305ae0f9480f8cf50b820cac56640738a4a0134001832904ba343421d847a80db1b5404e81810196384a032c0b103e6027202dc099013d011695092970561002600482b50396011413782ac808b08e47db401781264a82005d35d001a005c0058075031e03d4744400ba6ba083c015801705de011421e825d26f2002c93780fb06a20f6c0a9400b808a10f41a08019041e005c015937900064d7400580b701d1015e18e806c808b4d7400b800b00b9005e1078017007b018c01e4017841e18bc00b820f00564de47be805923fd005e197820f002e039a01ec001011d006e1c883831771005e001808e802314cc006400b841e4acc107805b25260bbc00580030002029408a84370249002e107805b252602940058641087a10d495c85ed00f2004401e922703de4de42ce864f0056097c30d810301f2041c9d7809d00ae044a008d293041e016c721847d04ea042c045400b841e016c94980110016022c039872301fe4a4c107805b043e0bbc01e937911fa0114015835702061f2c9d7805702a1002e005820f00b64a4c10f930f002e4de401e81ef11fa0114957802b025a0e2c1ab853f0e2a4ebc32c81bd0619005e005930f085e083c02d9293014a0bbc3cb8289002e19ec157832f239a15441f384e91796375a00bce43041e09fc045400ba526083c02d85bf0bea0ffc18987971c86005c03282af0036002c04290470692034a00dce4308fa041404540118022170491a4011a60e001c0089313065e4a4c107805b014a0f9c00d821523990456107805b005614949bc879726e9044e847821b0e45041e07c8103032208d439140f981f20b42081ce5701f242da02dc05b1ef903fe045874b001903ee384822681c707cc071407d82aa01f43dc8f5681f30b5473281a3215d03de15190ba81db40a480884c11f1903ae13890e681d3198c12e80e9205a40340ef8e4081d32624141807c81cf0bbc17f40e58076065c1a181390375038e0198c4c81c304d471c82c12041037e177837e812b439c024c1c7221500960248a25123a2e945f4802514f9012606f80951372012451540df940a2eac5334095868a2eac04a838515050356018808900b2023c12791c926f20bbc05080b10daa02740a8838d01960a7a067c00308f5031e247848b0a4903062488184817b0c0c050c3250789027e29280008133000c0fe40498ace0e442c186b7075633548c9941f192220e441f875b0e3a44c402481ac81030e941c182a080af07ac02b81910986389a02ec05d01010236878910503963a82043c5670aca2f5202ec05d0396068c8034081a006067480a407fa03e40c40e390108033304c00c407780621be2036c3b503f206e2027c003016233240438cf08037107c210804f07f2006a031c02b0a49010e0b1895a8057010c12e802b011e018c01a82d700ee38d2031c02b00c6022c038800c80c700ac317808f1c72010c195802b009a0974047808b07be0c946078e3500c6071c75987151c65018e25183210aa2196c82140438056010a02ece39038e38ca021c00d011e022c0388e408073017401c804303963a5a02ed0fd21be077c7434043838e00e2015c00300ba01b402a8121009a196c001805d0242048c015812f064a0264173806d017a027c1b8836318d6200c25884af00860c44134800d277e33f404680c303920bb466f405d80da01fc0cc806301021904258820900ba017c006407f80da000c02680a1056e01fa050c0550cb5027e0018097864a0902046c22d02c60832036c00303fa04a415b807f23920134190805509460f942e08107096a1542021c05500da0f7c25884a3095e) (ReplayFast.packedGroup 6 0x2ea41d1881917c5008600a8025097a018c5d483831bc609ec5cf89e8802b00740128c790042005467c8ba907460e0c01180571bc60032011cba9010a2f8c40c800c802b0bbc01180f503ce080402b804501c210fc2178be304be139400a40458116288a010c01d0c5e099496a92730c26008407a81e70402015c1ae8a22804300848028fd3041e1adc0224025803a0e340068bef175645740498056803b22d45f788b5003a00341c88589034e45740128243002e2e8c0ae83bc803b22d40d38049104a00748bf800b04ae0c6c5694049834e01dc45a804916a62eac8ae8b4d04862d2a024c1a700ee16240249131107e023c8ae941f0cfa024e1218be2811f22d45f7408d80da050c0ba818c800b36d4002400380060392000c00107a5022e00080a081130eec002408580020da2041c00104090206105800480ff0a04002401d8002007203dc10d000901e613c800480ef00041554075800204c2039c001294501c600080ae80db01c4002406b84660012034c0010fbd019e001837280cb0de4002406183e2001202fc0010789017600186d880b7000479b405780021b5202ac0010161014e0888004809f000c1b3404b937a0012024cf070009011e34d8004808730d40024041800235ca01fcd51000900f655480048077206c00240398002022201bc001011d00be0548004805b0b1c002402981a20012013c0ab0009008e00182fe803f000400280f30cee13bc77f401980061c549d781b6801f0a449e440079bf608f2001c001003e0cbc001809d072e0eb436a83d0800700040458019001e000c00f834d065e00f400340198c8e003e00182f70122007a003c32905ee001a001c32f001a0c74007816300060cac00c802300410066000832f001a0c748ed801901e602cc1868efe8033007c6ae93f101220c74526832f003e00bc1a68a4303aa07b42154003801e00340b1831d15020cbc35b802123b60034007815d0a16404c8128003089e40140998efc801f0004197831d00320e9c2568001003e0cbc18e83a7001e1f34014401980320b6c006401f8002007c013402983b23552013c001000a0cbc05886b7063a00848ed8a6d01020a4c26f8b7b0e61007e19780b11756003200cc32b1f19005600085b90115004e1cd86db0462334a007c0011b960f52004d12f074a161438081c50bf90016000808a8007112c7c484c12049000600080030026005400991c90012001412a800301ae00fc04c834d0e110016000801326e600240148003003200c41128303000a020c17d84a30256013402b8551001e00b41b987cd00d2026c06440158056035a009c0370002004c25185250052151c0268003056e152c053827d057a016406080b500c2031c31682e70016005405c8a43092e4f2489a40158026000401b917d2445004e00080130a4a519c004804d0052009c00182b7006e02ec0099379003e005400681c100ea052c95b810f163a2c0c52683a3103100562e1800b00021494014819b05de000c2268373002a13e43588e4900820184023401580021cbc29240138052013405d819b000200dc013800900060c9401580610026048401c802d035e005201cc00f000100de001802700120172014c001065e015404f40278002000c04b8003054a007a004c00305be00043179273001a4b5c001832500aa128c004802d009a0adc01490690336009c95b8013032e0184056805e804f000c01340098c5e000c004810920d10026000927300aa128c0268029095e0c943098003033600241c982cd05760d8c01b8027835e0d52004c00124e60154251804d0052000c004854f23b21c2401340098002015496a804d0946066c9398029006e1c2400091e9064a18bc132800d000600641ad8017023e019ca268b7b0476091c0048144805302ec17540278002000c0fe852500960dfa011c6b71515005e01380170033000c02d832f06be0d6418140178072009c00c90450062023c16580892946016400b824b0052008c01d937301be1fba014c027011e005c1258031294602241658019253617c40e783e50052269c14580fc8047008c8368f6f21163c8c87790eb008642b2011c023038e3ca47b9909322063ef485a804381261faa011d1191e6a427483a8f79217e0dac3059352802f009c018808900b2023c01c8019002e0d7c0c5824e802f008c013803101120164a5182cb007200648228f8d100600ec9468065001a05cc0b180171de23dbc7ae8159037e071c06e807a802f05e486390d5002e421201dc0190629008e013803101120b2c00c8023017a00d48349373202201b40f480490609008e00c82ef06fe008c013803101120b2c00c806d0fde00a6182800d03d20252011c0270062528c16582ef011200647c692d7039e0bf4036831d01ee0c14014802280730064013803126f20c841af80430076023c1658089096201b4124803880870914047403b804e023c12480d505964de41908019006200e4946803b16fe432a01dcf8d001a04ec0e38f6f02f2431a01cc02729463e3417e828f01ee0c1418e8029820a0814021800c80473cc42608f228033009c1658019152e0cec1778301065e03b40a84019804e2a5c0188f8d251a0ca41658019072601dc01180bd006a41a48e4806500e600a40b185b7017d008e01382cb251a01340118df51a1a10bc17c83290876)) (q (ReplayFast.packedGroup 5 0x261a282670016001400d800f0026005c5fb80790ace0f0c3d487ab0eb644fc01d8cb3255a1a3c348800917c5005e9c0851702861d8c0258833127e2b82009c005001e178c0c38bf68017001400d800f0eaa1d5c3ad87ad17ae0fc45d64005800e003c00b801d14da2eb42b08143003e1d543ad8005191a2f5c16780c306a645cc346869d106a002c02a80131579007e00e8017001e2eb40a185170ac2012c55e801f10761d740cf8c8d0146030c3968ba923ba2cf200fc007003a003c5d681430a2e012c55e801714da15843ec801f03c60154009c1dd032e0e741da82d302e213fc0098fbf0201007e3ec800f003a2eb41cf80c2803b0074008834507e21eb43ab8018803b005c00785e3068a0e741f883a50f52010c89782cf22e6195c34e800b15aa07746608b5723ba2f8a00bc007001e00741c18345002e030c2f18a87163a011c2958565160a05ac1678bf10d6205c4231863b00160d2c56a4017868a005c58e86f5103100760078bad0112050c0cf875d0eae00640078bad0286145c044819f0eba1d5c0258abd0eb21f843c6912f0ac20ccc03782d3003a0154238931f02ba30ac59e401d800e29b41da8b03111e292c0b881ff019a2cf403083a9053a01aa00cc0f50041005e017802d0519003e0078017059e15940139080802f003c1c18017032e021400c4017800e01b45408017009a003c217801d0116303c12f401d870600660d88054802f020c19a8e3500aa462403f400f800e03d4036800f00aa29b400b8ba902b2007412e80192021007602a8159010600748c49002803b020c0368e34802f03d4036800f00aa01b407a8ba902b2088402a8ba902b239d43e58d42800f00740068007002e020c07a806d0029005e00e800d000e00a40d3808301ea01a400b401d801a01b40038029034e39040348f02802f3bf412e8efa802b38d412e8e36801f0c9402f8e36800f001c5f78015001a2bdc06c4007801e00540f9834101e2019c0278d0d019e10c4003400f802e003c5f1801f003a00f2010c06d0329007e4eb915d163100763b1883317de0e449e18be2802f0054078801702ba00742eb8758803b003c6b787690eae2f8c046803d13ad005600a80cf087e003c58b8ba9005e00b47574015802a0cd40114015801e01545d483831bc601d4162400f802a00d400783b907460e0c1a2804310320efc5e880710f51003e00e81a70b12008433b801f01e240e400a80f1006a020418d8b5100a6003a00fc1f5003d008600e836d1751007600a8035010e2ea400e83af04b6095c50e8759093e32345c1401d97de0b3c0328b50802b007401280150042015c1928023801a) (q (ReplayFast.packedGroup 3 0xd240b38343032e0e543e683cb063e0c5c00a805106f609ac02d805c802b198c00280010027038c03e4009868e0022005c66300663ff2004c66300f9001e0038a870286000c000806d1c2d000e03680f5000600040058008802303d40368e368007000c007ce490009000e02680050762000c0aa400b800e020c54040018016003c0458001006e00141a692cb00b200c401c400f806e00143eb800700162a1c003800b22ba2a4a005c005068600c40394009802a3902002c00f000a002c1a2800900222fdc58e8567008d00461a2856127021d8c419893f008e2ca2005c005001e0c245d6400980160d1400480110031) (ReplayFast.packedGroup 2 0x1a001472480030002001c002834d00560042001c003000200143b7809104ba01b4061833f00f6397a003c0050006000400383870686003c00a80130ede024412e803f053201040058009049a07fc02d4013800a001c1c3800f0cc60d24000834d063e489c0094015801e00140038387075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32307 : (runProg 6 (evenMask 217) (s32307,get4 s32307 0) p32307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5002 u76 76) u100 100),Z969,Z969⟩,⟨(R (R Z1815 u97 97) u100 100),Z5954,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2586 49),Z6718,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z167,Z4190,(R (R Z7577 u64 64) u88 88),Z167⟩,⟨Z1131,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1131,Z1131⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u49 Z2907 49),Z6857,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z359,(R (R Z4559 u100 100) u103 103),(R Z7814 u64 64),Z359⟩,⟨Z1346,Z5459,Z1346,Z1346⟩,⟨Z2247,(R (R Z6330 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z575,Z4824,Z575,Z575⟩,⟨(R u29 Z1502 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6502,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3503,(R (R Z7298 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7468 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z998,(R Z5027 u76 76),Z998,Z998⟩,⟨(R u109 Z1906 109),Z5988,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6770,Z2626,Z2626⟩⟩,⟨⟨Z244,Z4270,(R Z7637 u88 88),Z244⟩,⟨Z1172,Z5322,Z1172,Z1172⟩,⟨(R Z2162 u34 34),Z6152,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2990,(R Z6883 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4643 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1395 91),(R (R Z5495 u56 56) u120 120),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2269,Z6378,Z2269,Z2269⟩,⟨Z3327,Z7139,Z3327,Z3327⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4879 u56 56) u103 103) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z6578,Z2467,Z2467⟩,⟨Z3589,Z7345,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R Z7489 u88 88),(R u1 Z89 1)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨Z1966,(R Z6026 u64 64),Z1966,Z1966⟩,⟨Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),(R Z4338 u103 103),(R Z7683 u88 88),(R Z294 u78 78)⟩,⟨Z1209,(R Z5375 u100 100),Z1209,Z1209⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R u60 Z3054 60),Z6948,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4738 u76 76),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1430,(R Z5545 u100 100),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7180,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6618,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3668,(R (R Z7405 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4054 u76 76),Z7516,(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,Z6066,Z2032,Z2032⟩,⟨Z2785,(R Z6820 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z329,Z4426,Z7776,Z329⟩,⟨Z1311,(R (R Z5413 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z517,Z4786,Z517,Z517⟩,⟨(R u93 Z1486 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6460 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3456,(R Z7230 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z922,(R Z4964 u76 76),Z922,Z922⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R Z5812 u56 56) u120 120),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3716,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R Z7456 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z5006 u76 76),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6728,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4215 u100 100),Z7598,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1144 u88 88),Z5298,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),Z6114,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,(R (R (R Z4575 u56 56) u100 100) u120 120),Z7819,Z366⟩,⟨Z1354,(R Z5466 u100 100),Z1354,Z1354⟩,⟨Z2251,(R (R Z6342 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7084,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z585,Z4831,Z585,Z585⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5638,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6512,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3528,(R (R Z7303 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z1002,(R (R (R (R Z5032 u56 56) u76 76) u103 103) u120 120),Z1002,Z1002⟩,⟨(R Z1945 u34 34),Z6000,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6774,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z4290,(R Z7654 u88 88),(R u14 Z261 14)⟩,⟨Z1193,Z5334,Z1193,Z1193⟩,⟨(R u98 Z2171 98),Z6162,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2995 u124 124),Z6912,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4667,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1408 91),(R (R Z5504 u56 56) u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6386,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3337,(R Z7151 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4894 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,Z6588,Z2475,Z2475⟩,⟨Z3614,Z7372,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,Z7495,(R u1 Z99 1)⟩,⟨Z1031,(R Z5212 u100 100),Z1031,Z1031⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z6800,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4355 u56 56) u120 120),Z7705,(R Z298 u78 78)⟩,⟨Z1218,(R Z5380 u100 100),Z1218,Z1218⟩,⟨Z2209,(R (R Z6234 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3061 60),Z6956,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4743 u76 76) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1440 91),(R (R Z5555 u56 56) u120 120),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4947 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,(R Z5777 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2512 113),(R Z6626 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3680,(R (R Z7409 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R Z4077 u76 76),Z7533,Z139⟩,⟨Z1098,Z5262,Z1098,Z1098⟩,⟨Z2039,Z6074,Z2039,Z2039⟩,⟨(R u63 Z2804 63),(R Z6826 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z340,Z4450,Z7782,Z340⟩,⟨Z1322,Z5424,Z1322,Z1322⟩,⟨Z2230,(R (R Z6300 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R Z7026 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z551,Z4799,Z551,Z551⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6468 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3463,(R Z7235 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z928,(R (R Z4971 u76 76) u103 103),Z928,Z928⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5826 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3724,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z990,(R (R (R Z5013 u76 76) u100 100) u103 103),Z990,Z990⟩,⟨Z1835,(R (R Z5972 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6736 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4227,Z7607,(R (R Z193 u76 76) u100 100)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R Z6122 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),(R Z6868 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4602,(R Z7831 u64 64),(R Z378 u16 16)⟩,⟨Z1358,(R (R Z5477 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2255,Z6350,Z2255,Z2255⟩,⟨(R (R Z3316 u120 120) u124 124),Z7100,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z589,Z4850,Z589,Z589⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5645,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨Z3540,(R Z7308 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3878,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1006,(R (R (R Z5038 u56 56) u76 76) u120 120),Z1006,Z1006⟩,⟨Z1953,Z6008,Z1953,Z1953⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z6782 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4313,(R Z7661 u88 88),Z270⟩,⟨(R Z1198 u88 88),(R Z5342 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z2177 98),Z6178,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2999,(R (R Z6935 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4694 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1412 91),Z5516,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2302 45),Z6394,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z7157 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z750 u13 13),(R Z4924 u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1582 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2484 u80 80),Z6596,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3618,Z7383,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R Z7503 u88 88),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),(R Z5225 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1993,Z6046,Z1993,Z1993⟩,⟨Z2777,(R Z6806 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z309,(R Z4382 u100 100),Z7718,Z309⟩,⟨Z1254,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1254,Z1254⟩,⟨Z2213,(R Z6246 u88 88),Z2213,Z2213⟩,⟨(R u60 Z3068 60),(R Z6974 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4769,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2328 109),Z6438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3424,(R (R Z7195 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z883,(R Z4953 u76 76),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5789 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6638,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3704,(R (R Z7415 u16 16) u80 80),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z159,(R Z4094 u76 76),Z7547,Z159⟩,⟨Z1111,(R Z5270 u100 100),Z1111,Z1111⟩,⟨Z2048,Z6084,Z2048,Z2048⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6832,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4518,(R Z7796 u64 64),(R Z349 u103 103)⟩,⟨Z1329,Z5429,Z1329,Z1329⟩,⟨Z2237,(R (R Z6314 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3199,(R Z7052 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4809 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1494 93),(R Z5611 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R Z6476 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,Z7267,Z3488,Z3488⟩⟩,⟨⟨Z933,(R Z4977 u76 76),Z933,Z933⟩,⟨Z1787,(R (R Z5839 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6692,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3739,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7464 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z994,(R (R Z5019 u76 76) u100 100),Z994,Z994⟩,⟨(R Z1840 u34 34),Z5980,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2614 113),Z6758,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4247,Z7614,(R u65 Z226 65)⟩,⟨Z1158,(R Z5317 u100 100),Z1158,Z1158⟩,⟨(R Z2157 u34 34),Z6140,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,Z6874,Z2965,Z2965⟩⟩,⟨⟨Z386,Z4615,(R Z7841 u64 64),Z386⟩,⟨(R u91 Z1390 91),(R Z5486 u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2259 60),Z6358,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,(R Z7112 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4862 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5712 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6570,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,Z7314,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1017,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1017,Z1017⟩,⟨Z1960,Z6018,Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4319,(R Z7669 u88 88),Z285⟩,⟨Z1203,Z5350,Z1203,Z1203⟩,⟨(R u98 Z2182 98),Z6190,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u63 Z3016 63),(R (R Z6942 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4715 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1426 60),Z5536,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6408,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R Z7169 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4929 u76 76) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5748 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3645,(R (R Z7400 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u56 56) u120 120),(R Z7508 u88 88),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R Z6054 u88 88),Z2001,Z2001⟩,⟨(R Z2781 u120 120),Z6813,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z320,(R Z4390 u103 103),Z7770,Z320⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5404 u56 56) u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2218,Z6266,Z2218,Z2218⟩,⟨(R (R u60 Z3078 60) u64 64),Z6987,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4774 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),Z5570,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z6446 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,(R (R Z7200 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z906,(R Z4959 u76 76),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5798 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R (R Z7419 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4106 u56 56) u76 76) u120 120),(R Z7571 u88 88),Z163⟩,⟨Z1119,Z5280,Z1119,Z1119⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6092,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6851,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,(R (R Z4538 u56 56) u120 120),(R Z7802 u64 64),Z353⟩,⟨Z1336,(R (R Z5439 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2241,(R (R Z6322 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3208,(R (R Z7071 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z568,(R Z4818 u103 103),Z568,Z568⟩,⟨(R u93 Z1498 93),(R Z5617 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2384 45),(R Z6488 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,(R Z7282 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z958 u27 27),(R Z4985 u76 76),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1811,(R (R Z5853 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z6702,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3762,(R (R Z7438 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R (R Z7453 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u91 Z970 91),(R Z5003 u76 76),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5956,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z6719 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z173,Z4194,Z7582,Z173⟩,⟨Z1140,(R Z5290 u103 103),Z1140,Z1140⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R Z4563 u100 100),(R Z7816 u64 64),Z360⟩,⟨Z1347,(R (R Z5460 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z579,Z4827,Z579,Z579⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5630 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2395 45),Z6504,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R (R Z7299 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R Z7469 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,(R (R Z5029 u76 76) u103 103),Z999,Z999⟩,⟨(R (R Z1920 u97 97) u103 103),Z5994,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2628,Z6771,Z2628,Z2628⟩⟩,⟨⟨Z247,Z4278,(R Z7638 u88 88),Z247⟩,⟨Z1187,(R (R Z5323 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u98 Z2164 98),Z6154,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2991,(R (R Z6886 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4658 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1396 91),Z5497,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6380,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3331,(R Z7144 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4885 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5725 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6580,Z2469,Z2469⟩,⟨Z3591,Z7363,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,Z7490,(R u1 Z90 1)⟩,⟨Z1025,(R (R Z5204 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u98 Z1967 98),(R Z6028 u64 64),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2752,(R Z6794 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R Z295 u78 78),Z4345,(R (R Z7684 u64 64) u88 88),(R Z295 u78 78)⟩,⟨Z1212,(R Z5376 u100 100),Z1212,Z1212⟩,⟨Z2199,Z6216,Z2199,Z2199⟩,⟨(R u60 Z3055 60),Z6950,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4740 u76 76),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1431 60),(R Z5546 u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z7182,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4941 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5770 u56 56) u100 100) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,(R (R Z7406 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),Z7517,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2034,Z6068,Z2034,Z2034⟩,⟨(R Z2786 u120 120),(R Z6821 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z331,Z4442,Z7777,Z331⟩,⟨Z1315,Z5418,Z1315,Z1315⟩,⟨Z2224,(R (R Z6294 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3180 u61 61) u64 64),Z7017,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R Z4789 u100 100),Z519,Z519⟩,⟨(R u93 Z1487 93),Z5579,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6462 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z7231 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z923,(R Z4968 u76 76),Z923,Z923⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u113 Z2549 113),Z6662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7457 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R Z5007 u76 76),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1826,Z5966,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4218,(R Z7604 u64 64),(R Z190 u100 100)⟩,⟨(R Z1145 u88 88),(R (R Z5299 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z6116,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z6864,Z2942,Z2942⟩⟩,⟨⟨Z369,(R Z4583 u100 100),(R Z7822 u64 64),Z369⟩,⟨Z1355,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1355,Z1355⟩,⟨(R u60 Z2252 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7086,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4834 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6516,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R (R Z7305 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R Z7474 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z5034 u76 76) u103 103),Z1003,Z1003⟩,⟨(R Z1946 u34 34),Z6002,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6779 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z262 14),Z4294,(R Z7655 u88 88),(R u14 Z262 14)⟩,⟨(R Z1195 u88 88),Z5335,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z2173 98),Z6170,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2996 u124 124),(R (R Z6932 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4679 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1409 91),(R Z5511 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2297 45),Z6388,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7152,Z3339,Z3339⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4899 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5733,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2478,Z6590,Z2478,Z2478⟩,⟨Z3615,(R Z7376 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,Z7496,(R u1 Z100 1)⟩,⟨Z1035,Z5217,Z1035,Z1035⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨(R Z299 u78 78),Z4362,(R Z7711 u64 64),(R Z299 u78 78)⟩,⟨(R Z1223 u56 56),Z5385,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2210,Z6238,Z2210,Z2210⟩,⟨(R u60 Z3062 60),Z6965,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z483,(R (R (R Z4747 u56 56) u76 76) u120 120),Z483,Z483⟩,⟨(R u91 Z1441 91),(R Z5559 u103 103),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,(R (R Z7191 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4948 u56 56) u76 76) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5779 u56 56) u100 100) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6630,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3684,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u76 76),Z7534,Z141⟩,⟨Z1101,Z5263,Z1101,Z1101⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R u63 Z2805 63),(R (R Z6828 u64 64) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,(R (R Z4453 u56 56) u120 120),(R Z7786 u64 64),Z343⟩,⟨Z1323,Z5425,Z1323,Z1323⟩,⟨Z2232,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2232,Z2232⟩,⟨Z3195,Z7028,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z554 91),Z4802,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1491 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z6470 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3464,(R Z7236 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z930,(R Z4973 u76 76),Z930,Z930⟩,⟨Z1765,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6670 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3733,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R (R Z7461 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z991,(R (R Z5014 u76 76) u100 100),Z991,Z991⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4238 u56 56) u120 120),(R Z7611 u64 64),(R u1 Z195 1)⟩,⟨Z1149,(R (R Z5308 u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z2133 u97 97),Z6134,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u60 Z2958 60),Z6869,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4606 u56 56) u120 120),(R Z7832 u64 64),(R Z379 u16 16)⟩,⟨Z1359,(R Z5482 u103 103),Z1359,Z1359⟩,⟨(R u60 Z2256 60),Z6352,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R Z4851 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6526,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3542,Z7309,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R (R Z7481 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1007,(R Z5042 u76 76),Z1007,Z1007⟩,⟨Z1954,Z6012,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4314,(R Z7662 u88 88),Z276⟩,⟨(R Z1199 u88 88),Z5345,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6182,Z2178,Z2178⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6938 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4695 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z5517 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6398 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨Z767,(R Z4926 u76 76),Z767,Z767⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5741,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2485 u80 80),Z6602,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,(R Z7387 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R Z7505 u88 88),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z5226,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,Z6048,Z1996,Z1996⟩,⟨Z2778,Z6809,Z2778,Z2778⟩⟩,⟨⟨Z310,Z4385,(R Z7722 u64 64),Z310⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5395 u103 103),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2214,Z6258,Z2214,Z2214⟩,⟨(R u60 Z3072 60),(R Z6975 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4770,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R Z5564 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6440,Z2329,Z2329⟩,⟨Z3427,(R (R Z7196 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z894,(R Z4955 u76 76),Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5792 u56 56) u103 103) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6640,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3706,(R (R Z7416 u16 16) u80 80),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z160,(R Z4095 u76 76),Z7552,Z160⟩,⟨Z1114,(R Z5271 u100 100),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6086,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6848,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4519,Z7797,(R Z350 u103 103)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨Z2238,(R (R Z6316 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3205,(R (R Z7068 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z558 91),Z4813,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1495 93),(R Z5612 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R Z6478 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,(R Z7271 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z4980 u76 76),Z934,Z934⟩,⟨Z1788,(R (R Z5843 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R (R Z7435 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3854,(R (R Z7465 u16 16) u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨Z995,(R (R Z5021 u76 76) u103 103),Z995,Z995⟩,⟨(R u45 Z1873 45),(R Z5982 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z6759,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4254,Z7618,(R u65 Z227 65)⟩,⟨Z1167,Z5318,Z1167,Z1167⟩,⟨(R Z2158 u34 34),Z6142,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2978,Z6875,Z2978,Z2978⟩⟩,⟨⟨Z392,(R Z4622 u103 103),(R Z7842 u64 64),Z392⟩,⟨(R u91 Z1391 91),Z5489,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2260,Z6366,Z2260,Z2260⟩,⟨Z3321,(R (R Z7117 u64 64) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4863 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6572,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3550,Z7323,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3883,(R (R Z7486 u16 16) u80 80),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1018,(R Z5049 u76 76),Z1018,Z1018⟩,⟨(R u98 Z1961 98),Z6020,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2714 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z4326,(R (R Z7672 u64 64) u88 88),Z286⟩,⟨Z1204,Z5368,Z1204,Z1204⟩,⟨Z2185,Z6198,Z2185,Z2185⟩,⟨(R u91 Z3041 91),(R (R Z6943 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4734 u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1427,Z5537,Z1427,Z1427⟩,⟨(R u109 Z2316 109),Z6414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R (R Z7173 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z774 u80 80),(R Z4931 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),(R (R (R Z5757 u56 56) u100 100) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z6612,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3649,(R (R Z7402 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u56 56) u120 120),(R Z7509 u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2003,(R Z6056 u88 88),Z2003,Z2003⟩,⟨(R Z2782 u120 120),Z6815,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z323,(R (R Z4406 u56 56) u120 120),Z7771,Z323⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5406,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2219,Z6270,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7004,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4776 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5572,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6450 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3452,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z907,(R Z4960 u76 76),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6650 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3712,(R (R Z7421 u16 16) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4107 u56 56) u76 76) u120 120),(R Z7572 u88 88),Z164⟩,⟨Z1121,(R (R Z5281 u56 56) u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6094,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6852,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,(R (R Z4539 u56 56) u120 120),Z7803,Z354⟩,⟨Z1342,(R Z5454 u100 100),Z1342,Z1342⟩,⟨Z2242,(R (R Z6324 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3209,(R (R Z7074 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z569,Z4819,Z569,Z569⟩,⟨(R u93 Z1499 93),Z5620,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3498,(R Z7291 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z959,(R Z4986 u76 76),Z959,Z959⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z5855,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u49 Z2577 49),Z6704,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3763,(R (R Z7439 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7454 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R (R Z5004 u76 76) u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1823,Z5958,Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z6725,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4202,(R Z7587 u64 64),Z179⟩,⟨(R Z1142 u88 88),Z5293,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z6859,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z363,(R Z4567 u100 100),(R Z7817 u64 64),Z363⟩,⟨Z1348,(R Z5464 u100 100),Z1348,Z1348⟩,⟨Z2249,(R (R Z6334 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3306,Z7082,Z3306,Z3306⟩⟩,⟨⟨Z580,(R Z4828 u100 100),Z580,Z580⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6508,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3506,(R (R Z7300 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7470 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z5030 u76 76) u103 103),Z1000,Z1000⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u60 Z2648 60),Z6772,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4282 u103 103),(R Z7652 u88 88),(R u14 Z255 14)⟩,⟨Z1191,(R Z5330 u100 100),Z1191,Z1191⟩,⟨Z2165,Z6156,Z2165,Z2165⟩,⟨(R Z2993 u124 124),(R Z6900 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4659 u56 56) u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1406 91),(R (R Z5499 u56 56) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6382,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4887,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5726 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,⟨Z3595,(R Z7369 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3975 u76 76),Z7492,(R u1 Z91 1)⟩,⟨Z1029,Z5208,Z1029,Z1029⟩,⟨(R u98 Z1968 98),Z6030,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2754,Z6797,Z2754,Z2754⟩⟩,⟨⟨Z296,Z4350,Z7698,Z296⟩,⟨Z1213,(R Z5377 u100 100),Z1213,Z1213⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,⟨(R u60 Z3056 60),Z6951,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z475,(R (R Z4741 u76 76) u100 100),Z475,Z475⟩,⟨(R u60 Z1432 60),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7188 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4942 u76 76) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5772 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,(R (R Z7407 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4065 u76 76),Z7519,(R u65 Z129 65)⟩,⟨Z1091,Z5259,Z1091,Z1091⟩,⟨Z2035,Z6070,Z2035,Z2035⟩,⟨Z2787,(R Z6822 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z332,Z4443,Z7778,Z332⟩,⟨Z1317,(R Z5421 u100 100),Z1317,Z1317⟩,⟨Z2225,(R (R Z6296 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),Z7019,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4791 u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1488 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6464 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3460,(R Z7232 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z926,(R (R Z4969 u76 76) u100 100),Z926,Z926⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z5823 u103 103),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R Z7458 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z985,(R (R (R Z5008 u56 56) u76 76) u120 120),Z985,Z985⟩,⟨Z1827,Z5968,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6734,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4222 u103 103),Z7605,(R (R Z191 u76 76) u100 100)⟩,⟨Z1146,Z5301,Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z6118,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6865,Z2946,Z2946⟩⟩,⟨⟨Z372,(R Z4591 u103 103),(R Z7826 u64 64),Z372⟩,⟨Z1356,(R Z5471 u100 100),Z1356,Z1356⟩,⟨Z2253,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2253,Z2253⟩,⟨(R (R Z3314 u120 120) u127 127),Z7091,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4836,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5641,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2412 109),Z6520,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R (R Z7476 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1004,(R Z5036 u76 76),Z1004,Z1004⟩,⟨Z1948,Z6004,Z1948,Z1948⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6780 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z263,(R (R Z4298 u56 56) u120 120),(R (R Z7659 u64 64) u88 88),Z263⟩,⟨(R Z1196 u88 88),(R (R Z5336 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R (R Z6174 u16 16) u80 80),Z2174,Z2174⟩,⟨Z2997,(R (R Z6933 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4686,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1410 91),Z5512,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2298 45),Z6390,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,Z7153,Z3341,Z3341⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4922 u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5734 u56 56) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2482,Z6592,Z2482,Z2482⟩,⟨Z3616,Z7378,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3994,Z7498,(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),(R (R Z5218 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1984,(R (R Z6042 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨Z300,Z4370,Z7714,Z300⟩,⟨(R Z1224 u56 56),(R (R Z5386 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2211,Z6242,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R Z6971 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z495,(R Z4749 u76 76),Z495,Z495⟩,⟨(R u91 Z1444 91),(R Z5560 u103 103),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R (R Z7193 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4950 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5781 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3689,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4083 u76 76) u100 100),(R Z7538 u64 64),Z156⟩,⟨Z1107,(R (R Z5264 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2043,Z6080,Z2043,Z2043⟩,⟨(R u63 Z2807 63),Z6830,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z347,(R (R Z4454 u56 56) u120 120),(R Z7793 u64 64),Z347⟩,⟨Z1327,Z5426,Z1327,Z1327⟩,⟨Z2235,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2235,Z2235⟩,⟨Z3197,Z7031,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z555 91),(R Z4803 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1492 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z6472 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,Z7245,Z3465,Z3465⟩⟩,⟨⟨Z931,(R Z4974 u76 76),Z931,Z931⟩,⟨Z1770,(R Z5830 u103 103),Z1770,Z1770⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6676,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3735,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7462 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5015 u76 76) u100 100),Z992,Z992⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6743,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4239 u56 56) u120 120),Z7612,(R u1 Z207 1)⟩,⟨Z1154,Z5313,Z1154,Z1154⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u60 Z2959 60),Z6872,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z380,(R (R Z4607 u56 56) u120 120),Z7834,Z380⟩,⟨(R u91 Z1388 91),(R Z5483 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2257,(R Z6354 u88 88),Z2257,Z2257⟩,⟨Z3318,(R Z7106 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4855 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z6528,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,Z7311,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1008,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1008,Z1008⟩,⟨(R u98 Z1956 98),Z6014,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2693 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z277,Z4315,(R (R Z7666 u64 64) u88 88),Z277⟩,⟨Z1200,Z5347,Z1200,Z1200⟩,⟨(R u98 Z2179 98),Z6184,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6939 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z455,Z4702,Z455,Z455⟩,⟨Z1424,(R Z5532 u100 100),Z1424,Z1424⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6402 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3357,(R Z7162 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4927 u76 76) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5743 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2486 u80 80),Z6604,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3620,(R (R Z7398 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),(R Z5227 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1998,Z6050,Z1998,Z1998⟩,⟨Z2779,Z6810,Z2779,Z2779⟩⟩,⟨⟨Z315,Z4386,(R Z7731 u64 64),Z315⟩,⟨(R u93 Z1286 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,Z6260,Z2215,Z2215⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6979 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4771,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),Z5567,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R (R Z7197 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z904,(R (R Z4956 u76 76) u100 100),Z904,Z904⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5794 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6644,Z2522,Z2522⟩,⟨Z3707,(R (R Z7417 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,(R Z4102 u76 76),(R Z7556 u64 64),Z161⟩,⟨Z1116,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1116,Z1116⟩,⟨(R Z2055 u56 56),Z6088,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6849,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4530,Z7798,(R Z351 u103 103)⟩,⟨Z1333,Z5437,Z1333,Z1333⟩,⟨Z2239,(R (R Z6318 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3206,(R (R Z7069 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R Z560 u76 76),Z4815,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6480 u88 88),Z2382,Z2382⟩,⟨Z3491,Z7273,Z3491,Z3491⟩⟩,⟨⟨Z936,(R (R Z4981 u76 76) u100 100),Z936,Z936⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6696,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3758,(R (R Z7436 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,(R (R Z7466 u16 16) u80 80),Z35⟩,⟨Z996,(R Z5024 u76 76),Z996,Z996⟩,⟨Z1894,(R Z5984 u88 88),Z1894,Z1894⟩,⟨(R u113 Z2616 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4258,(R Z7622 u64 64),(R u65 Z232 65)⟩,⟨Z1169,(R Z5319 u103 103),Z1169,Z1169⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨Z2979,(R Z6880 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4625 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1393 91),(R (R Z5490 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 Z2261 60),Z6368,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,Z7137,Z3323,Z3323⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4864 u56 56) u100 100) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5717 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6574,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3564,(R (R Z7342 u64 64) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3884,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1019,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1019,Z1019⟩,⟨(R u98 Z1962 98),Z6022,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2719 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,(R Z4330 u100 100),(R Z7673 u88 88),Z289⟩,⟨Z1206,(R (R Z5369 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u91 Z3045 91),(R (R Z6944 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4736 u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1428 60),(R (R Z5538 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7176 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z776,(R Z4932 u76 76),Z776,Z776⟩,⟨(R Z1628 u64 64),(R Z5759 u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),Z6614,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R (R Z7403 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R (R Z7511 u64 64) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z5239 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R Z2783 u120 120),(R Z6817 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z325,(R (R Z4407 u56 56) u120 120),Z7772,Z325⟩,⟨Z1307,(R (R Z5408 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7006,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R (R Z4780 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z6452 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,(R Z7226 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z920,(R Z4961 u76 76),Z920,Z920⟩,⟨(R u98 Z1755 98),(R (R Z5803 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3713,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R Z4114 u76 76),(R Z7574 u88 88),Z165⟩,⟨Z1127,(R Z5286 u103 103),Z1127,Z1127⟩,⟨(R (R Z2080 u103 103) u120 120),Z6096,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2893,(R Z6855 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z356,Z4546,(R Z7807 u64 64),Z356⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨(R u60 Z2245 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4820,Z573,Z573⟩,⟨Z1500,(R (R Z5621 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6498,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3500,(R (R Z7293 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z960 u27 27),(R (R (R Z4987 u56 56) u76 76) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z5858 u56 56) u120 120),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3764,(R (R Z7441 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R (R Z7455 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z972,(R Z5005 u76 76),Z972,Z972⟩,⟨Z1824,Z5960,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6726,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z188 u76 76),Z4210,Z7597,(R Z188 u76 76)⟩,⟨(R Z1143 u88 88),(R (R Z5294 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2107,(R (R Z6112 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u113 Z2928 113),(R Z6862 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,(R (R (R Z4574 u56 56) u100 100) u120 120),Z7818,Z365⟩,⟨Z1353,(R (R Z5465 u100 100) u103 103),Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7083 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z581,(R Z4830 u103 103),Z581,Z581⟩,⟨(R u29 Z1505 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z6510,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3527,(R (R Z7302 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R (R Z7472 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1001,(R (R Z5031 u76 76) u103 103),Z1001,Z1001⟩,⟨Z1940,Z5998,Z1940,Z1940⟩,⟨(R Z2651 u56 56),Z6773,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z256 14),Z4286,(R Z7653 u88 88),(R u14 Z256 14)⟩,⟨Z1192,(R Z5332 u103 103),Z1192,Z1192⟩,⟨(R u98 Z2170 98),Z6158,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2994 u124 124),(R (R Z6902 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4666,Z406,Z406⟩,⟨(R u91 Z1407 91),Z5501,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6384,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3335,Z7146,Z3335,Z3335⟩⟩,⟨⟨Z724,(R (R Z4890 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5727 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,Z6586,Z2473,Z2473⟩,⟨Z3613,Z7370,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,Z7494,(R u1 Z92 1)⟩,⟨Z1030,Z5211,Z1030,Z1030⟩,⟨(R u98 Z1969 98),Z6034,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2756 u56 56),Z6799,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4354 u56 56) u120 120),(R Z7704 u64 64),(R Z297 u78 78)⟩,⟨Z1215,(R (R (R Z5378 u56 56) u100 100) u120 120),Z1215,Z1215⟩,⟨Z2205,Z6224,Z2205,Z2205⟩,⟨(R u60 Z3060 60),Z6952,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4742 u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1433 60),Z5554,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7189 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,(R (R (R Z5775 u56 56) u100 100) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R (R Z7408 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),Z7532,(R u65 Z130 65)⟩,⟨Z1095,(R Z5260 u103 103),Z1095,Z1095⟩,⟨Z2037,Z6072,Z2037,Z2037⟩,⟨(R u63 Z2801 63),(R Z6823 u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z334,Z4446,(R Z7781 u64 64),Z334⟩,⟨Z1321,(R Z5423 u103 103),Z1321,Z1321⟩,⟨Z2229,(R (R Z6298 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),Z7022,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4795 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1489 93),(R Z5598 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6466 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3462,(R Z7234 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z927,(R Z4970 u76 76),Z927,Z927⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6666,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3722,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R (R Z7459 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z989,(R Z5010 u76 76),Z989,Z989⟩,⟨Z1828,(R (R Z5970 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6735,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4226,Z7606,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1147 u88 88),(R (R Z5303 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z6120,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),Z6867,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4595,Z7827,(R Z374 u16 16)⟩,⟨Z1357,Z5475,Z1357,Z1357⟩,⟨(R u60 Z2254 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7095 u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4849 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6522,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3538,Z7307,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R (R Z7477 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1005,(R Z5037 u76 76),Z1005,Z1005⟩,⟨(R u98 Z1951 98),Z6006,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4306,(R Z7660 u88 88),(R u14 Z267 14)⟩,⟨(R Z1197 u88 88),Z5341,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2176 98),(R (R Z6176 u16 16) u80 80),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2998 u124 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4693 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1411 91),Z5515,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2299 45),Z6392,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4923 u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),Z6594,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3617,(R Z7382 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R Z7501 u88 88),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),Z5224,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1987,(R (R Z6044 u16 16) u80 80),Z1987,Z1987⟩,⟨Z2770,(R Z6805 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z308,Z4378,Z7715,Z308⟩,⟨(R Z1227 u56 56),(R Z5392 u103 103),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R Z6973 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z505,Z4768,Z505,Z505⟩,⟨Z1450,(R Z5561 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6436,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7194 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4952 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R (R (R Z5784 u56 56) u100 100) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6636,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3691,(R (R Z7412 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,(R Z4087 u76 76),Z7546,Z158⟩,⟨Z1108,(R (R Z5269 u100 100) u103 103),Z1108,Z1108⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨(R Z2810 u56 56),Z6831,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4462,(R Z7795 u64 64),(R Z348 u103 103)⟩,⟨Z1328,(R (R Z5427 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2236,(R (R Z6306 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3198,Z7037,Z3198,Z3198⟩⟩,⟨⟨Z556,(R Z4805 u103 103),Z556,Z556⟩,⟨(R u93 Z1493 93),(R Z5610 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6474 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3467,(R Z7264 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z932,(R (R (R Z4975 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨Z1773,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3737,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R (R Z7463 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z993,(R (R (R (R Z5017 u56 56) u76 76) u100 100) u120 120),Z993,Z993⟩,⟨Z1838,Z5978,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4246,Z7613,(R u65 Z221 65)⟩,⟨Z1155,Z5314,Z1155,Z1155⟩,⟨Z2152,Z6138,Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R Z6873 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z383,Z4614,(R Z7839 u64 64),Z383⟩,⟨(R u91 Z1389 91),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 Z2258 60),(R Z6356 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3319,(R Z7111 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4860 u100 100) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5711 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6530 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,Z7313,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3881,(R (R Z7484 u16 16) u80 80),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1009,(R Z5045 u76 76),Z1009,Z1009⟩,⟨(R u98 Z1957 98),Z6016,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2708 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z4318,(R Z7667 u88 88),Z283⟩,⟨Z1202,(R (R Z5348 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u98 Z2180 98),(R Z6186 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,(R (R Z4714 u56 56) u120 120),Z459,Z459⟩,⟨Z1425,(R Z5534 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R Z6404 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7163,Z3359,Z3359⟩⟩,⟨⟨(R Z772 u80 80),(R Z4928 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5745,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),Z6606,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3642,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4033 u56 56) u120 120),(R Z7507 u88 88),(R u65 Z116 65)⟩,⟨Z1042,Z5229,Z1042,Z1042⟩,⟨Z1999,Z6052,Z1999,Z1999⟩,⟨Z2780,Z6811,Z2780,Z2780⟩⟩,⟨⟨Z318,Z4387,Z7769,Z318⟩,⟨(R u93 Z1287 93),Z5401,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6981 u64 64) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4773,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R (R Z7199 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z905,(R (R Z4958 u76 76) u103 103),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5797,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6646,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,(R (R Z7418 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4105 u56 56) u76 76) u120 120),(R Z7567 u88 88),Z162⟩,⟨Z1118,(R Z5275 u100 100),Z1118,Z1118⟩,⟨Z2071,Z6090,Z2071,Z2071⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6850,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4534,Z7799,(R Z352 u103 103)⟩,⟨Z1335,Z5438,Z1335,Z1335⟩,⟨Z2240,(R (R Z6320 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3207,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z567,(R Z4816 u100 100),Z567,Z567⟩,⟨(R u93 Z1497 93),(R Z5615 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6484 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7278,Z3493,Z3493⟩⟩,⟨⟨(R Z957 u27 27),(R Z4982 u76 76),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1791,(R (R Z5848 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2575,(R Z6698 u64 64),Z2575,Z2575⟩,⟨Z3759,(R (R Z7437 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z997,(R (R (R Z5025 u56 56) u76 76) u120 120),Z997,Z997⟩,⟨(R u109 Z1905 109),Z5986,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6766,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R Z7629 u64 64),(R u65 Z233 65)⟩,⟨Z1170,Z5321,Z1170,Z1170⟩,⟨(R Z2160 u34 34),Z6148,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2989,(R Z6882 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1394 91),Z5494,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2262 60),Z6374,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3325,Z7138,Z3325,Z3325⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4872 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,Z5720,Z1553,Z1553⟩,⟨Z2466,Z6576,Z2466,Z2466⟩,⟨Z3566,Z7344,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R (R Z7488 u16 16) u64 64) u80 80),Z88⟩,⟨Z1023,(R Z5198 u100 100),Z1023,Z1023⟩,⟨(R u98 Z1963 98),Z6024,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2731,(R (R Z6791 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z292,Z4334,(R (R Z7677 u64 64) u88 88),Z292⟩,⟨Z1207,(R (R Z5374 u100 100) u103 103),Z1207,Z1207⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4737 u76 76),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u60 Z1429 60),(R (R Z5543 u100 100) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩,⟨⟨Z830,(R (R (R Z4933 u56 56) u76 76) u120 120),Z830,Z830⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5762 u100 100) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6616,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3653,(R (R Z7404 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,Z7513,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5241,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,Z6060,Z2031,Z2031⟩,⟨(R Z2784 u120 120),(R Z6818 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z328,Z4414,(R Z7775 u64 64),Z328⟩,⟨Z1310,Z5410,Z1310,Z1310⟩,⟨Z2222,Z6282,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7011,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z513,Z4785,Z513,Z513⟩,⟨(R u93 Z1485 93),Z5575,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R Z6458 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,(R Z7227 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z921,(R (R (R Z4962 u56 56) u76 76) u120 120),Z921,Z921⟩,⟨(R u98 Z1756 98),(R (R Z5807 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3715,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z166,(R Z4115 u76 76),(R Z7575 u88 88),Z166⟩,⟨Z1128,(R Z5287 u103 103),Z1128,Z1128⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6098 u64 64),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z6856,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R Z4555 u100 100),Z7809,Z357⟩,⟨Z1345,Z5458,Z1345,Z1345⟩,⟨Z2246,(R (R Z6328 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,(R (R Z4822 u56 56) u120 120),Z574,Z574⟩,⟨(R u29 Z1501 29),(R Z5627 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),Z6500,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3501,(R (R Z7296 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u91 Z967 91),(R Z4989 u76 76),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z5864 u56 56) u120 120),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u49 Z2579 49),Z6717,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3765,(R (R Z7442 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32307 ok32307)
