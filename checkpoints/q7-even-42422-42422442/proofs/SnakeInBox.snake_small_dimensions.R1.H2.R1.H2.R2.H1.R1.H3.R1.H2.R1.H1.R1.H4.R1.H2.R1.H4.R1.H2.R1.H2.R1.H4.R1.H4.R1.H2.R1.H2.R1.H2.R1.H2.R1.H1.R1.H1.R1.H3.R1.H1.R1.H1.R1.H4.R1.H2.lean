import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98960878886964) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 963865983540953134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (node (lf 1080994218401956012) (lf 7969885260326791331908) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624270987) (lf 94567664025616) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 123158187999296) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096333) (lf 9395634188) (lf 7584096333) (lf 7584096333)) (lf 135805122822326)) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1098963530625744908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 14496235568) (lf 680011) (lf 680011)) (lf 3162407)) (node (node (lf 12416360585) (lf 123155906297886) (lf 12416360585) (lf 12416360585)) (node (lf 4362575925) (lf 91269867372582) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 140748628820006) (lf 1925315) (lf 1925315)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 117653516124227) (lf 4630585349) (lf 4630585349)) (node (lf 3825508361) (lf 105565196386356) (lf 3825508361) (lf 3825508361)) (node (lf 57729259986953) (lf 17180983304) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 9003056051943247773766) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049483) (lf 819734302656217104) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695688749) (lf 123158993305676) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 8560172032700990390284) (lf 64327403610133) (lf 64327403610133)) (lf 2056427)) (node (node (lf 14161436819) (lf 8855355975473992138780) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 16845553686) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 134153572876356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424565)) (node (node (lf 1286173) (lf 7084369473998944649260) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 108862053597232) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1153052357631524902) (lf 16443547813) (lf 16443547813)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 15033172003) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 864791189650931766) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 972852292208689160) (lf 1679437) (lf 1679437)) (node (lf 140753663541480) (lf 1153056760912593012) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7527046286980775231620) (lf 131951059927056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 1130494775062216712) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881991) (lf 135249863294996) (lf 122610110881991) (lf 122610110881991)) (lf 3260675)) (node (node (lf 12147925125) (lf 7084333437505344225310) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 13288824902) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 17181769832) (lf 778327) (lf 778327)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 7896125292435443646508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 1130512371275055172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 1044953867785797680) (lf 15503777959) (lf 15503777959)) (lf 107212048072720))) (node (node (node (lf 11208417415) (lf 6346391609265000529936) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 8560181037701221892104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706416615604)) (node (node (lf 11745239183) (lf 8855211860285916020764) (lf 11745239183) (lf 11745239183)) (node (lf 29140480991253) (lf 698139315498287116) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 11006246948) (lf 5973401685) (lf 5973401685)) (lf 3277077)) (node (node (lf 12282159239) (lf 819741999237611550) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 1130494776941264932) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 1153022670682914852) (lf 140752589668568) (lf 140752589668568)) (lf 3375445)) (node (node (lf 55528894341157) (lf 819750795330633774) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1130531064315183192) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 8560172056890246201400) (lf 16040960235) (lf 16040960235)) (lf 864777994370547742)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (node (lf 3825524773) (lf 8855446057362144362542) (lf 3825524773) (lf 3825524773)) (node (lf 15503909063) (lf 8559964864919107715080) (lf 15503909063) (lf 15503909063)) (node (lf 7584210991) (lf 1153030369411907652) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143932939) (lf 8855220860888101011472) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 13690830920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510157841) (lf 118756651761676) (lf 6510157841) (lf 6510157841)) (lf 7986815065)) (node (node (lf 79724123619464) (lf 7896026204447548293148) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 882790748645785614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 16509747248) (lf 1810635) (lf 1810635)) (lf 3424553)) (node (node (lf 101165137297544) (lf 783720898799976492) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 9002839861568947552294) (lf 7047258181) (lf 7047258181)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1597512) (lf 2483200005) (lf 2483200005)) (node (lf 7046897713) (lf 918833285667848244) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745221) (lf 8707601867903835865096) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 8781695132953935151192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112709673787525) (lf 8855301925681393827856) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 14362001492) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 134149948997646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 210014103650366)) (node (node (lf 46731190509587) (lf 10469670940) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 882790749182656534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 127556637229126) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 103914386137229) (lf 7896026213243641315372) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 138004279394352) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1044936275599491120) (lf 7986864231) (lf 7986864231)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 918834384642572342) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 7231952413996934955016) (lf 7315496973) (lf 7315496973)) (lf 16443662515)) (node (node (lf 25840603766799) (lf 711654507863588892) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717953587) (lf 882790748243132424) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 118757322850326) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)) (node (node (lf 30238650327059) (lf 7895990176750040891422) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 15570526312) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 135256305746036) (lf 1843423) (lf 1843423)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 1080958476085788716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 1130531062973005892) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7584161865) (lf 1108004263508508720) (lf 7584161865) (lf 7584161865)) (lf 711654507528044572))) (node (node (node (lf 1122313) (lf 7084261372214724771856) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 1008911876090298432) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681615) (lf 8560262102494514708488) (lf 16040681615) (lf 16040681615)) (lf 974935)) (node (node (lf 96217938911367) (lf 783712101901647900) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 1130493675819008012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 129753378816036) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 118208171532435) (lf 8855301933377975222302) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 1130504672546062372) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 8707836070477622345764) (lf 843811) (lf 843811)) (lf 3359063)) (node (node (lf 810742502000967812) (lf 864786791604420654) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 1130538760896692312) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 9076689898154307928120) (lf 62129722466349) (lf 62129722466349)) (lf 963857187447791646)))) (node (node (node (node (lf 1597573) (lf 963875879145463872) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 8264961099116549947444) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 101164197019656) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194347) (lf 1153040265016705092) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957888517) (lf 7527082309176361648144) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780147877691534) (lf 1080981565829988424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890715664) (lf 6789140486433576091660) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 7852597305)) (node (node (lf 9731932296) (lf 864776895999770652) (lf 9731932296) (lf 9731932296)) (node (lf 65424767508503) (lf 738675560972320788) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 127555697705016) (lf 1827019) (lf 1827019)) (lf 3391789)) (node (node (lf 118759605059720) (lf 6715425585324827770924) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559197) (lf 1130533259983028262) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 8560172046994641551398) (lf 15906709733) (lf 15906709733)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 1080976073842098252) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848202788) (lf 1080962874132299828) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 5973286921) (lf 7231871349203642138632) (lf 5973286921) (lf 5973286921)) (node (lf 7584194609) (lf 9076870059731589120088) (lf 7584194609) (lf 7584194609))) (node (node (lf 95118293049477) (lf 1080943082922901520) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702993) (lf 131955757547606) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254295) (lf 140747018207246) (lf 65426915254295) (lf 65426915254295)) (lf 17248944320)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515577) (lf 11141341222) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 17181491270) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 990895282651873420) (lf 8265006130714777223212) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 138005084799024) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 140749836845104) (lf 16577798375) (lf 16577798375)) (lf 3506559))) (node (node (node (lf 4765048839) (lf 6420169578360718196752) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 12214403126) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 1153022668803866632) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138)) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 1044920334828765192) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 9076545764274534137878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 10256777031044682629126) (lf 7527082316872943042590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516157) (lf 15973179502) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1153012775078117412) (lf 1826975) (lf 1826975)) (lf 3211591)) (node (node (lf 417827) (lf 123156845821996) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1130537660042870852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 1108013059601662000) (lf 131957033582820) (lf 131957033582820)) (lf 85766739353628))) (node (node (node (lf 9731907719) (lf 6420241635954756255760) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674252) (lf 112163071557696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 8707908112678497615880) (lf 122059348295822) (lf 122059348295822)) (lf 7986798679)) (node (node (lf 6420178585566483398790) (lf 95667980976156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 137998104920076) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272279) (lf 101166210285606) (lf 15101272279) (lf 15101272279)) (lf 3490077)) (node (node (lf 118209782210711) (lf 10603790366) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 1130512369127571492) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 9003056033251550101540) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 8412526040113556504708) (lf 105564793733166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1130538761970434152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057873069) (lf 8707908139066776682552) (lf 132507057873069) (lf 132507057873069)) (lf 864785690951942188)))) (node (node (node (node (lf 1204363) (lf 112155286896675) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 7527136372163099492404) (lf 7046750217) (lf 7046750217)) (node (lf 7047028807) (lf 127552476479496) (lf 7047028807) (lf 7047028807)) (node (lf 16175194287) (lf 8781713136357328388164) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017446539126980612) (lf 98965710602256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 16107044936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1107962482066325516) (lf 16309182611) (lf 16309182611)) (lf 1693418338862825528)) (node (node (lf 10134659219) (lf 918820090991411228) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 828747553519894548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403)) (lf 3506479)) (node (node (lf 1286299) (lf 810742496564248620) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 140754334040102) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 9002983976757023670310) (lf 16443613413) (lf 16443613413)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 688163) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 123157382692916) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 9002758780282980319240) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 141303419363561) (lf 1153051262549065832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6346382602072256233604) (lf 1008885487811330064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 16845438984) (lf 62125695672337) (lf 62125695672337)) (node (lf 103366625961301253300994070) (lf 108861583835156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141303352131776)) (node (node (lf 12147925139) (lf 774706002158518302) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 12349300792) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 17181638744) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 10551960965571011592206) (lf 94563637723180) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 1130511270958104632) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 1098986069003108400) (lf 16040911047) (lf 16040911047)) (lf 79169669586960))) (node (node (node (lf 13355786375) (lf 702640711539064848) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 963870381587464246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 9002893888271801679880) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7852433461)) (node (node (lf 96216999387271) (lf 7084324429206577840156) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 1130537656016338952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 140747555078166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 14429642899) (lf 98966650126366) (lf 14429642899) (lf 14429642899)) (node (lf 516123) (lf 2097179) (lf 516123) (lf 516123)) (node (lf 141302345474265) (lf 1098968476816900132) (lf 141302345474265) (lf 141302345474265)) (lf 3293515)) (node (node (lf 1466531) (lf 7896017207143898185774) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 1044943975603830854) (lf 140750441906360) (lf 140750441906360)) (node (lf 16108036324) (lf 140753863868464) (lf 16108036324) (lf 16108036324)) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 7527046280379342618640) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 12885590080) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978770662473870) (lf 1153049057083326472) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 135805928259798)) (node (node (lf 26939175854089) (lf 7527082315773431414812) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 891797947766325260) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 135251071254566) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 14563860629) (lf 963857187447930910) (lf 14563860629) (lf 14563860629)) (node (lf 2056363) (lf 1130533259848810532) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 972868784883105830) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 100617059360903) (lf 11677532206) (lf 100617059360903) (lf 100617059360903)) (node (lf 112163408068740) (lf 140754334679156) (lf 112163408068740) (lf 112163408068740)) (node (lf 132507057627309) (lf 9003083065844430651448) (lf 132507057627309) (lf 132507057627309)) (lf 13087637548))))) (node (node (node (node (node (lf 90117) (lf 12080144436) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1080959575597416494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 7305577260705321746440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1067481769849749676) (lf 8707755023276515573828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 7084333429808762830864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190609) (lf 101164465455116) (lf 6510190609) (lf 6510190609)) (lf 7986913385)) (node (node (lf 3288473613) (lf 7084369465202851627036) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 10403037198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765570287955020955674) (lf 15570108464) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309863)) (node (node (lf 14563844233) (lf 131951999451166) (lf 14563844233) (lf 14563844233)) (node (lf 4362575917) (lf 137999849750566) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 7231952430489609371686) (lf 1990819) (lf 1990819)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 117660831105096) (lf 1409392645) (lf 1409392645)) (node (lf 7046897701) (lf 918833285130944564) (lf 7046897701) (lf 7046897701)) (node (lf 5973286981) (lf 7231862342004387381256) (lf 5973286981) (lf 5973286981)) (node (lf 62129856946281) (lf 9076843028238220197958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093899) (lf 8264961079325340647440) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477615) (lf 131955086458956) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 8560262104693537964044) (lf 64327135043605) (lf 64327135043605)) (lf 210014640652382)) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1130493676490096662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 135253084520516) (lf 1810525) (lf 1810525)) (lf 3522869)) (node (node (lf 10478164998020038606868) (lf 819749695013699628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 138001997414448) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1153056755678101542) (lf 15369543845) (lf 15369543845)) (lf 3219847))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 7896071254737473241142) (lf 11611234443) (lf 11611234443)) (node (lf 5167996997) (lf 1044909887320358920) (lf 5167996997) (lf 5167996997)) (lf 140753663525096)) (node (node (lf 7527046286980976582788) (lf 6346391615862070296604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1466419) (lf 137997836484616) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 17181081620) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 99516339626117) (lf 783713201413275678) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 16845946950) (lf 466997) (lf 466997)) (node (lf 6376054815) (lf 134156257230956) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 8855355984270085161004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 972885282054144068) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076870068535266164902) (lf 1062968266563715120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963877532305375248))) (node (node (node (lf 13355901063) (lf 6420178585559972954128) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 8707754990291166740488) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443539636)) (node (node (lf 96217938911371) (lf 94568469331996) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 10403020812) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 101166076067876) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)) (node (node (lf 14429642887) (lf 100066161770526) (lf 14429642887) (lf 14429642887)) (node (lf 1548459) (lf 90170355744804) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 8560172045895129923620) (lf 140752589652184) (lf 140752589652184)) (lf 3391829)) (node (node (lf 88255274414894044026257412) (lf 7896026214343152943150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1130533263338471512) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 9002893914660080746552) (lf 15906726059) (lf 15906726059)) (lf 86866250981406)))) (node (node (node (node (lf 1138821) (lf 12214362166) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 123156980039726) (lf 2617548809) (lf 2617548809)) (node (lf 14430036103) (lf 90169080578056) (lf 14430036103) (lf 14430036103)) (node (lf 7449960495) (lf 8560262135479863541828) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740957921293) (lf 95667175669776) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 117653516222536) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583899665) (lf 129751768203276) (lf 7583899665) (lf 7583899665)) (lf 7986815033)) (node (node (lf 79724123619464) (lf 100066027552796) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 1044920335231418382) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 2097200) (lf 2056413) (lf 2056413)) (lf 3457321)) (node (node (lf 118757323341960) (lf 8264925065921484406828) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094009373) (lf 1130522264866586662) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 9076626837863919976486) (lf 7315693637) (lf 7315693637)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 112155823800387) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 7896125296833490157620) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 9002749773083725561864) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210993) (lf 9003056061838852423768) (lf 7584210993) (lf 7584210993))) (node (node (lf 95118293082253) (lf 105562780467216) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 15033172052) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 135249460641806) (lf 1761367) (lf 1761367)) (lf 1720439936224313406)) (node (node (lf 29139004465157) (lf 8855401011470265925660) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 1044920335768289302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 129755660517446) (lf 6241820749) (lf 6241820749)) (lf 3473719)) (node (node (lf 846763051944411276) (lf 100067101294636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516143) (lf 129752774836272) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1062950674377408560) (lf 7449927719) (lf 7449927719)) (lf 3408255))) (node (node (node (lf 1543626759) (lf 16107724912) (lf 1543626759) (lf 1543626759)) (node (lf 26941055131685) (lf 963870381587365942) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 7305739390291907379208) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275)) (node (node (lf 25840603750411) (lf 7526983236581629083676) (lf 25840603750411) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 1130511267736879112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804653068487) (lf 127553416003606) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 47830836371475) (lf 95668115193886) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 16846225512) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 17181868148) (lf 15101321375) (lf 15101321375)) (lf 3260741)) (node (node (lf 303139) (lf 11543412780) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 1062957274601717828) (lf 141300197744825) (lf 141300197744825)) (node (lf 925801) (lf 1062977062656868400) (lf 925801) (lf 925801)) (lf 878288799225069596))) (node (node (node (lf 1140924423) (lf 711647911599128592) (lf 1140924423) (lf 1140924423)) (node (lf 846771849111306380) (lf 12885491776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 8707836055084459556872) (lf 14966907023) (lf 14966907023)) (lf 974903)) (node (node (lf 10671480967) (lf 783712102706954268) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 747682759690207244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 135250937036836) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 118209782145171) (lf 105563719991326) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 882795697320525860) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 9002983975657512042532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 1026919682631049378) (lf 7896071250339426730030) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1130533264412213352) (lf 1613893) (lf 1613893)) (node (lf 59930162339885) (lf 8560262128882793775160) (lf 59930162339885) (lf 59930162339885)) (lf 963877533244899358)))) (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (node (lf 7046832167) (lf 8855256909476329340980) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 107761266884616) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090799) (lf 8707908145663846449220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143932933) (lf 810727103401459728) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 14362001480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 7969732107153134878732) (lf 5839167571) (lf 5839167571)) (lf 7852466233)) (node (node (lf 1204243) (lf 7896071240443822080028) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 747682760227078164) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 134152767569976) (lf 2056415) (lf 2056415)) (lf 3457325)) (node (node (lf 118759605043336) (lf 7084360466799689891884) (lf 118759605043336) (lf 118759605043336)) (node (lf 12685058221) (lf 1130534359494672422) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 9002893904764476096550) (lf 16443580645) (lf 16443580645)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786848202760) (lf 12080283700) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 7047028745) (lf 7305658325498614562824) (lf 7047028745) (lf 7047028745)) (node (lf 7584161841) (lf 9076897081329353392216) (lf 7584161841) (lf 7584161841))) (node (node (lf 112710479093893) (lf 9664266256) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703085) (lf 131956428636256) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 1153022669206519822) (lf 65426781003799) (lf 65426781003799)) (lf 17248813248)) (node (node (lf 10182836931262867980292) (lf 6420241643651337650206) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 16845684774) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 127557845188696) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 8117414155484147122316) (lf 8855301941074556616748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 138005219033136) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 891820483057057840) (lf 15638257863) (lf 15638257863)) (lf 3539327))) (node (node (node (lf 9597689991) (lf 6641530507245635469328) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 918834385179476022) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 7969876220142187741192) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 96216999387275) (lf 6420241642551826022428) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 1130531058946473992) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 891795194289455126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 10256777044238822162438) (lf 810734799982854174) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 16846323828) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 828752495148138532) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 1351843) (lf 131952938975276) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1107993270875504708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 140753058463792) (lf 131957033582820) (lf 131957033582820)) (lf 85767544659996))) (node (node (node (lf 9731907717) (lf 6641602564839673528336) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 963875879145603136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 8781695088973470040072) (lf 130855441318030) (lf 130855441318030)) (lf 7986667575)) (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 828747552983023628) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034163414) (lf 107763280150566) (lf 15034163414) (lf 15034163414)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 918821191039942686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 1130522264732368932) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 1153056755543883812) (lf 1876163) (lf 1876163)) (lf 3440987)) (node (node (lf 1368103) (lf 918829986596061230) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 140754334580840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307900154029) (lf 9003056044246666379320) (lf 130307900154029) (lf 130307900154029)) (lf 918828892922937388)))) (node (node (node (node (lf 7158066364012550996100) (lf 112155286896707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606693) (lf 864790090139303988) (lf 3825606693) (lf 3825606693)) (node (lf 4899528713) (lf 129751499767816) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 8560262136579375169606) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 7084369458605781860368) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719405) (lf 1080976068271833164) (lf 3288719405) (lf 3288719405)) (node (lf 1089988771729391762) (lf 8707691942095406694412) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1693418338862694456)) (node (node (lf 12013707411) (lf 85767544700956) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 1044920335634071572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 118760409858116) (lf 1728667) (lf 1728667)) (lf 3195187)) (node (node (lf 1302683) (lf 8264952087519248678956) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 101165472088112) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 8707908129171172032550) (lf 15906676933) (lf 15906676933)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 688195) (lf 13221601413) (lf 13221601413)) (node (lf 3154468875) (lf 131953475846196) (lf 3154468875) (lf 3154468875)) (node (lf 1679563) (lf 1153012773199069192) (lf 1679563) (lf 1679563)) (node (lf 141303419347177) (lf 9076897090125446414440) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7526974222789667537028) (lf 9664364560) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 738675560167014408) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 118757188632596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 99516339626131) (lf 7527046288075924013086) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 16845832248) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 129757942218856) (lf 6510338135) (lf 6510338135)) (lf 3408193)) (node (node (lf 10551960982613777399830) (lf 1080958476085690412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864796144030826654) (lf 1044936279022436408) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911015) (lf 972886377069330480) (lf 16040911015) (lf 16040911015)) (lf 107212047974416))) (node (node (node (lf 10134610055) (lf 7526974222785304559632) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 12214501430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 9076680864566774104072) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443654372)) (node (node (lf 9731956871) (lf 7527046286976412385308) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7231952421693516349462) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 10671546503) (lf 7084369466302363254814) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 2097307) (lf 417835) (lf 417835)) (node (lf 123709958095064) (lf 1107975676205858852) (lf 123709958095064) (lf 123709958095064)) (lf 3178833)) (node (node (lf 1351717) (lf 8264952088618760306734) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1130531063107223622) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 140753998102576) (lf 7449976939) (lf 7449976939)) (lf 13087506460))) (node (node (node (lf 11476770955) (lf 774698306382430224) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 8855401031261475225664) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510190665) (lf 1153056753664835592) (lf 6510190665) (lf 6510190665)) (lf 135805928259766)) (node (node (lf 1140973577) (lf 810733700471226396) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025317) (lf 1044920335097200652) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 17181229094) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 12416376969) (lf 1080950779504394270) (lf 12416376969) (lf 12416376969)) (node (lf 2056347) (lf 1130534359360454692) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 1044926379994775590) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 127005875364007) (lf 918829987132964910) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 140753998405750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497500845) (lf 9076897063737167347768) (lf 130307497500845) (lf 130307497500845)) (lf 13087653934))))) (node (node (node (node (node (lf 155659) (lf 100060390514742) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7231799291609604079624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994217999302828) (lf 9002902928456405270596) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155085) (lf 783705505637187600) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 112155823800392) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583932433) (lf 107761535320076) (lf 7583932433) (lf 7583932433)) (lf 7986913369)) (node (node (lf 3288473609) (lf 819740898920677404) (lf 3288473609) (lf 3288473609)) (node (lf 9002839869819446395028) (lf 1130494775464869902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 15838576688) (lf 1827037) (lf 1827037)) (lf 3326247)) (node (node (lf 14564139157) (lf 7084333445201925619756) (lf 14564139157) (lf 14564139157)) (node (lf 4362575901) (lf 1130504672680280102) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 7305739406784581795878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923))) (node (node (node (lf 2483134469) (lf 131954482479176) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 1080962874132201524) (lf 7046733833) (lf 7046733833)) (node (lf 7047028805) (lf 7305649318299359805448) (lf 7047028805) (lf 7047028805)) (node (lf 7584211053) (lf 1153049061244076102) (lf 7584211053) (lf 7584211053))) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 1008923970718318676) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 8707836057283482812428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210014640652350)) (node (node (lf 1220629) (lf 963856087936303132) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 85222217875478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 17181474884) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 10478164998020038606860) (lf 7527091331768779194412) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 138003205521456) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 882806686598234160) (lf 1892455) (lf 1892455)) (lf 3416479))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 8265006136212335362102) (lf 11745452171) (lf 11745452171)) (node (lf 7315497029) (lf 1098953083654111240) (lf 7315497029) (lf 7315497029)) (lf 7986913395)) (node (node (lf 1171471) (lf 6641539521041959993372) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 828747552714588168) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 8560262109091584475156) (lf 119311441649815) (lf 119311441649815)) (lf 3326211)) (node (node (lf 810733704834072708) (lf 7527055295275178770462) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532537) (lf 14496784472) (lf 532537) (lf 532537)) (node (lf 778271) (lf 135255768875116) (lf 778271) (lf 778271)) (lf 3178821)) (node (node (lf 999903581552459926) (lf 112161729380396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 1130522266879852612) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 1071975465952673840) (lf 1908841) (lf 1908841)) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 6641539514444890226704) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 131953610063926) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681671) (lf 9002902895471056437256) (lf 16040681671) (lf 16040681671)) (lf 2023543)) (node (node (lf 10671480971) (lf 6715398554930970476572) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 16845471756) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 108862657576996) (lf 6510288983) (lf 6510288983)) (lf 3211543)) (node (node (lf 14429905047) (lf 864777994706092062) (lf 14429905047) (lf 14429905047)) (node (lf 1548443) (lf 137999715532836) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 9002893903664964468772) (lf 843877) (lf 843877)) (lf 3424597)) (node (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130534362850115672) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 9076680890955053170744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107212987498526)))) (node (node (node (node (lf 1204357) (lf 105557948653632) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 131953073193006) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575395639430) (lf 91268592222216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 8707836088069808390212) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 6715425569931664982032) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 131948912214088) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096273) (lf 134149814779916) (lf 7584096273) (lf 7584096273)) (lf 7986683961)) (node (node (lf 9731948684) (lf 864776895194464284) (lf 9731948684) (lf 9731948684)) (node (lf 31339772796951) (lf 1130531059349127182) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 108863999754296) (lf 1810587) (lf 1810587)) (lf 3244331)) (node (node (lf 118759605059732) (lf 8855220876281263800364) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559221) (lf 1044926383417786406) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 1153022670817132582) (lf 7852564549) (lf 7852564549)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 112163272949836) (lf 4630814725) (lf 4630814725)) (node (lf 7046897673) (lf 112162266251316) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 1153011673687425032) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194665) (lf 9076843038133824847960) (lf 7584194665) (lf 7584194665))) (node (node (lf 112710479126669) (lf 918813493921644560) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688721) (lf 16107044948) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254343) (lf 1153012773601722382) (lf 65426915254343) (lf 65426915254343)) (lf 141303419248833)) (node (node (lf 46731190509573) (lf 117658213859356) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 11007123492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 134153707094086) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 990878240020267148) (lf 864785692092792876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516127) (lf 138004547862576) (lf 516127) (lf 516127)) (node (lf 6912794663) (lf 1098979471933243440) (lf 6912794663) (lf 6912794663)) (lf 3441023))) (node (node (node (lf 4764852231) (lf 5829873768000938803216) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 1008906378532159542) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 8560117987306438590472) (lf 130305886871749) (lf 130305886871749)) (lf 16577880243)) (node (node (lf 25840603750407) (lf 711654508668895260) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282405043) (lf 1130512367248523272) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 135249997512726) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 47830836371463) (lf 7084360459103108497438) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526453) (lf 15838961772) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 7969741127546529169444) (lf 1827031) (lf 1827031)) (lf 3293509)) (node (node (lf 319523) (lf 117659287601196) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 1130533261996294212) (lf 141300197728441) (lf 141300197728441)) (node (lf 860233) (lf 1071984262045827120) (lf 860233) (lf 860233)) (lf 819740898585133084))) (node (node (node (lf 4899086345) (lf 8264852992934283558928) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674276) (lf 918839882737614912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 9002983960264349253640) (lf 16040648847) (lf 16040648847)) (lf 7986667575)) (node (node (lf 11745222791) (lf 7895990175650529263644) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 1130494775330652172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 17181212708) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 100615985488007) (lf 918821190503039006) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1130511269615927332) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 1026915284114751620) (lf 8265006131814288850990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 1130534363923857512) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016382146554406048989228) (lf 9002983986652628320312) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 100067638165556) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 9003056050843736145988) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217674757) (lf 8264952072126085890064) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071952929991475342) (lf 1080987063388209224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 828739301008605196) (lf 16309215443) (lf 16309215443)) (lf 7047159865)) (node (node (lf 1543675923) (lf 8855301932278463594524) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1130494775867523092) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 135252279214136) (lf 1826971) (lf 1826971)) (lf 3359023)) (node (node (lf 237595) (lf 810742495758942252) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1130537658029604902) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 9076689888258703278118) (lf 15638241477) (lf 15638241477)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 117653516222531) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848186376) (lf 117659824472116) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333745161) (lf 7969741112153366380552) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192107241) (lf 1153055659521900632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 8855355968876922372112) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 698134917183275016) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426780905495) (lf 1153052356020912142) (lf 65426780905495) (lf 65426780905495)) (lf 141303352131776)) (node (node (lf 10182981059645083369476) (lf 6641602572536254922782) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825655861) (lf 1269808) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 134154915053656) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 17181925424) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 972885277557686320) (lf 15638257831) (lf 15638257831)) (lf 878288798419763216))) (node (node (node (lf 10134560903) (lf 6715317483540607893520) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7896125297933001785398) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8560172030501967134728) (lf 130305886822541) (lf 130305886822541)) (lf 7852679221)) (node (node (lf 9731956875) (lf 6641602571436743295004) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 972859988790083606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301)) (node (node (lf 10671546515) (lf 8264952079822667284510) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 16510050422) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 972867685371478052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293511)) (node (node (lf 1368227) (lf 7084360467899201519662) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1130538759554515012) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638249700) (lf 140753326932016) (lf 15638249700) (lf 15638249700)) (lf 963856087936163868))) (node (node (node (lf 79174032212100) (lf 7084324422609508073488) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062952877763625100) (lf 1008911876090396736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 9003056017858387312648) (lf 130856783528078) (lf 130856783528078)) (lf 135805995245751)) (node (node (lf 26939175854093) (lf 7084360458003596869660) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 882790748511567884) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 127554489745446) (lf 778333) (lf 778333)) (lf 3359007)) (node (node (lf 10134659209) (lf 8855355976573503766558) (lf 10134659209) (lf 10134659209)) (node (lf 2056371) (lf 1044925283906158628) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 828753594659766310) (lf 1876131) (lf 1876131)) (lf 3490139)) (node (node (lf 3691372583) (lf 95663149350958) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 1130537662727225452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057823949) (lf 9076843020541638803512) (lf 132507057823949) (lf 132507057823949)) (lf 918841537910636588)))) (node (node (node (node (lf 1089541) (lf 112163272884296) (lf 1089541) (lf 1089541)) (node (lf 3288637449) (lf 7896071253637961613364) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 134149546344456) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 9002983994349209714758) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 819734301850910736) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622125) (lf 13690896460) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 7305793435686459179020) (lf 64327403610181) (lf 64327403610181)) (lf 1693417238545760312)) (node (node (lf 14161191059) (lf 10469572636) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1130531059751780372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 127556503011396) (lf 2056395) (lf 2056395)) (lf 3277107)) (node (node (lf 1269907) (lf 8855247897879028072492) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 138001057775664) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 9003056034351061729318) (lf 15906676901) (lf 15906676901)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1597524) (lf 11074183301) (lf 11074183301)) (node (lf 7181033515) (lf 864791188845625398) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 882780298319101960) (lf 13758980235) (lf 13758980235)) (node (lf 132507124990184) (lf 1153055660595642472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7527046280383705464964) (lf 117657408552976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583834161) (lf 1130493675550572552) (lf 7583834161) (lf 7583834161)) (node (lf 119311441748167) (lf 127553281785876) (lf 119311441748167) (lf 119311441748167)) (lf 3219847)) (node (node (lf 10537312389) (lf 774706002963824670) (lf 10537312389) (lf 10537312389)) (node (lf 466999) (lf 13154607172) (lf 466999) (lf 466999)) (node (lf 794719) (lf 134155988795496) (lf 794719) (lf 794719)) (lf 3473729)) (node (node (lf 10551960982613777399822) (lf 11543314476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1130531062167699512) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1044943972181000240) (lf 16577781959) (lf 16577781959)) (lf 918841536031588368))) (node (node (node (lf 11208351879) (lf 702640712344371216) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 8265105215404137693238) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1153029265873731592) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 134706416615604)) (node (node (lf 96217938927759) (lf 774704903452196892) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 140754333794312) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 9076770944255903072278) (lf 53332287348821) (lf 53332287348821)) (lf 3178773)) (node (node (lf 12282224791) (lf 819741998432305182) (lf 12282224791) (lf 12282224791)) (node (lf 11584834534455200006170) (lf 2097403) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1153045214564942040) (lf 140748494602276) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211601)) (node (node (lf 3557138469) (lf 98967723868206) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 1130533262130511942) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 7305793459875714990136) (lf 7449960523) (lf 7449960523)) (lf 878297595452440606))) (node (node (node (lf 13624254603) (lf 7895981161854204739600) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 117660629778496) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583932489) (lf 78074720927756) (lf 7583932489) (lf 7583932489)) (lf 135805928128694)) (node (node (lf 3288473615) (lf 7896017197248293535772) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 1130531059214909452) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 12348489776) (lf 778323) (lf 778323)) (lf 3522847)) (node (node (lf 14563860617) (lf 10603888670) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150015983770) (lf 1130537657895387172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 1098969576328527910) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 819750800901554310) (lf 8855355985369596788782) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125357547602052) (lf 76974940848136) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080994218402152652) (lf 1153055657374416952) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 864790088797028387))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963870381587324982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 117659421818926) (lf 3288653861) (lf 3288653861)) (node (lf 12027736550504384708614) (lf 7305586267904576503816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 9076689904751377694788) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 8264925050528321617936) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122169894) (lf 1080976068271767624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7584096329) (lf 108861046964236) (lf 7584096329) (lf 7584096329)) (lf 7986913337)) (node (node (lf 79724190736521) (lf 819740899725983772) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 137998239137806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 16375513136) (lf 1810643) (lf 1810643)) (lf 3375401)) (node (node (lf 14564139145) (lf 7527055302971760164908) (lf 14564139145) (lf 14564139145)) (node (lf 4094074925) (lf 882796796832153638) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 8560118003799113007142) (lf 1876069) (lf 1876069)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 589891) (lf 4630618117) (lf 4630618117)) (node (lf 3825606665) (lf 12080185396) (lf 3825606665) (lf 3825606665)) (node (lf 4899512329) (lf 7969732104954111623176) (lf 4899512329) (lf 4899512329)) (node (lf 62129856946225) (lf 8707908156658962727000) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95117487743109) (lf 864770298930003984) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703087) (lf 1080981565829988436) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 9529851918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 210014640521278)) (node (node (lf 29139004465171) (lf 1080949679992766492) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 137998776008726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 118760544075846) (lf 6510321741) (lf 6510321741)) (lf 3408183)) (node (node (lf 85837127663780156267462668) (lf 819749695819005996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 127553751547952) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 972878680487821360) (lf 7047274567) (lf 7047274567)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 140746615554056) (lf 5167947789) (lf 5167947789)) (lf 16577896691)) (node (node (lf 17043571204107) (lf 7084261378811794538524) (lf 17043571204107) (lf 17043571204107)) (node (lf 3557187603) (lf 1130504670667014152) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 108861718052886) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 1237015) (lf 783713202218582046) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 16846094424) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 17181802604) (lf 15101321431) (lf 15101321431)) (lf 3195205)) (node (node (lf 999903581552459918) (lf 963864884029325356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 1044942876092203076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 860263) (lf 1098997064119550000) (lf 860263) (lf 860263)) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 6715326490739862650896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 105558754000960) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 9076689871766028861448) (lf 13624729743) (lf 13624729743)) (lf 974963)) (node (node (lf 11745222795) (lf 7084333436405832597532) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 738675560435449868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 127554355527716) (lf 5973401673) (lf 5973401673)) (lf 3277079)) (node (node (lf 100615985488019) (lf 864777995511398430) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 828752501791981604) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 8560262117887677497380) (lf 876647) (lf 876647)) (lf 3539285)) (node (node (lf 125906229502117) (lf 864786790799114286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1130537661385048152) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7969885253729721565240) (lf 1941613) (lf 1941613)) (lf 86867056287774)))) (node (node (node (node (lf 1335429) (lf 105558753960000) (lf 1335429) (lf 1335429)) (node (lf 3825606695) (lf 7527091336166825705524) (lf 3825606695) (lf 3825606695)) (node (lf 4899528773) (lf 9127198728) (lf 4899528773) (lf 4899528773)) (node (lf 13503521126143666995246) (lf 9002983993249698086980) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42334217707533) (lf 7084360451406527102992) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458745999) (lf 688200) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052548505616) (lf 135249326424076) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7852597337)) (node (node (lf 9731948680) (lf 7527136358968959959068) (lf 9731948680) (lf 9731948680)) (node (lf 31339772698647) (lf 140754333843470) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 118759604551736) (lf 1827027) (lf 1827027)) (lf 3375405)) (node (node (lf 972878684649324680) (lf 95669054717996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559213) (lf 1130531060959739942) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 7969876236634862157862) (lf 6778560549) (lf 6778560549)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1080976068271767619) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606016802824) (lf 1008905279020630068) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7047159881) (lf 6789149491433807593480) (lf 7047159881) (lf 7047159881)) (node (lf 62129722695729) (lf 8781713147352444665944) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552868493) (lf 79170474934288) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 123159664394326) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 828740400520232974) (lf 48934106488855) (lf 48934106488855)) (lf 17248944352)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 16845668388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 135253218738246) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 990895282651873428) (lf 7896071249239915102252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 138004682096688) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 1107986671322202160) (lf 16040927463) (lf 16040927463)) (lf 3473791))) (node (node (node (lf 2617434119) (lf 6346382602065745772560) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 1080963973643829302) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8707691939896383438856) (lf 112713566560397) (lf 112713566560397)) (lf 16309182643)) (node (node (lf 9961448974183116652550) (lf 8855148809891132719132) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 17181098006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 47832447049751) (lf 810734799177547806) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 16846258284) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038111) (lf 9002758795676143108132) (lf 14967038111) (lf 14967038111)) (lf 3162439)) (node (node (lf 352291) (lf 8855446056262632734764) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 1071964473856475204) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957033582820) (lf 1099005860212703280) (lf 131957033582820) (lf 131957033582820)) (lf 864776894657355804))) (node (node (node (lf 9740205138888510980100) (lf 86871082516496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 7896125303430559924288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 1153040260990173192) (lf 130856783528134) (lf 130856783528134)) (lf 7986896983)) (node (node (lf 11745353871) (lf 8855220867485170778140) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 85221546786828) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 11140464678) (lf 6510288969) (lf 6510288969)) (lf 3473693)) (node (node (lf 118208171532423) (lf 86867056328734) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 891802896575283236) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 8781695104366632828964) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 1026919682161262724) (lf 8855301942174068244526) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 1130537662458789992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507057873101) (lf 9076770962947600744504) (lf 132507057873101) (lf 132507057873101)) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 7046897703) (lf 864790089333997620) (lf 7046897703) (lf 7046897703)) (node (lf 5973286983) (lf 118756383326216) (lf 5973286983) (lf 5973286983)) (node (lf 132507192058031) (lf 9076843027138708570180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217805837) (lf 8855247882485865283600) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 15033172040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 972854491231944716) (lf 14430134419) (lf 14430134419)) (lf 1693418338862825560)) (node (node (lf 3422740499) (lf 105563585773596) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 137998641790996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 17181376568) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 253979) (lf 7527082324569524437036) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1130538757541249062) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 8560262118987189125158) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 131948912214051) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (node (lf 141303419363565) (lf 8781713156148537688168) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552966797) (lf 112159850332176) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 10402988040) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 107762072190996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303352131776)) (node (node (lf 10537312403) (lf 7084324430306089467934) (lf 10537312403) (lf 10537312403)) (node (lf 3825655861) (lf 2056240) (lf 3825655861) (lf 3825655861)) (node (lf 123160135041180) (lf 135254426697816) (lf 123160135041180) (lf 123160135041180)) (lf 3350935)) (node (node (lf 10551816850382935736334) (lf 918828887084433452) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 882806692436803640) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1044942872669356080) (lf 16577847527) (lf 16577847527)) (lf 864770297789153296))) (node (node (node (lf 11208302727) (lf 7084252365015470014480) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 8707745983091911983112) (lf 130306960629901) (lf 130306960629901)) (lf 7852564533)) (node (node (lf 87420906365063) (lf 6715389547731715719196) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 1130534357481406472) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1107967979624464406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 12282159251) (lf 8855247890182446678046) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 16846340214) (lf 516139) (lf 516139)) (node (lf 141302345490649) (lf 1062939679261065252) (lf 141302345490649) (lf 141302345490649)) (lf 3342663)) (node (node (lf 1400995) (lf 7527082325669036064814) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 1130522267014070342) (lf 140750441922744) (lf 140750441922744)) (node (lf 16108036326) (lf 140753461166128) (lf 16108036326) (lf 16108036326)) (lf 1008892084880957468))) (node (node (node (lf 1006739467) (lf 774698305577123856) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1080969471202066496) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 9076842994153359736840) (lf 130856783495310) (lf 130856783495310)) (lf 135805189939383)) (node (node (lf 1140973581) (lf 810733699665920028) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 1130511268005314572) (lf 103916265447573) (lf 103916265447573)) (node (lf 761939) (lf 134151559610406) (lf 761939) (lf 761939)) (lf 3408159)) (node (node (lf 12416376981) (lf 112160789856286) (lf 12416376981) (lf 12416376981)) (node (lf 1400987) (lf 1062939682415673380) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 882796790993518630) (lf 1925351) (lf 1925351)) (lf 3539291)) (node (node (lf 88859811120685952352403462) (lf 1008901980485648430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125358017388738) (lf 1130538762775740532) (lf 125358017388738) (lf 125358017388738)) (node (lf 132507057823917) (lf 1153049060304551992) (lf 132507057823917) (lf 132507057823917)) (lf 11543273516)))) (node (node (node (node (lf 872488965) (lf 5637734467) (lf 872488965) (lf 872488965)) (node (lf 7046832165) (lf 8265006135112823734324) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 135249057988616) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317913796782) (lf 8707908146763358076998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112709673787531) (lf 7527091316375616405520) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 117661435084876) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 7969876222341210996748) (lf 48933972254741) (lf 48933972254741)) (lf 2056435)) (node (node (lf 14161207443) (lf 918820091528314908) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1107970730417373204) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 129755526299716) (lf 1663131) (lf 1663131)) (lf 3391797)) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 138001863180336) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1153049059096592422) (lf 16443547845) (lf 16443547845)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 7527136373262611120182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 891787497708060680) (lf 1663115) (lf 1663115)) (node (lf 140753663541484) (lf 1153056760107286632) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7527046286980976582794) (lf 123154966773776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703057) (lf 747682759421771784) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415315) (lf 134150351650836) (lf 135804250415315) (lf 135804250415315)) (lf 3227907)) (node (node (lf 12147990677) (lf 94568603549726) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 16845930564) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 135255500439656) (lf 6510338079) (lf 6510338079)) (lf 3506497)) (node (node (lf 86441664369572064459407374) (lf 918828887621337132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 891820488761327684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 1107994367903711280) (lf 16577781927) (lf 16577781927)) (lf 79170474893328))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 8855401025763917086774) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 7969885227341442498568) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443654324)) (node (node (lf 10671497359) (lf 7895981168451274506268) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 1130481581190922252) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 91270471270436) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)) (node (node (lf 14429708439) (lf 7527091324072197799966) (lf 14429708439) (lf 14429708439)) (node (lf 1564861) (lf 747687708499165220) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 8707691955289546227748) (lf 140752589668572) (lf 140752589668572)) (lf 3244369)) (node (node (lf 29140078338053) (lf 7084369475098456277038) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 140754334302278) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 7969876246530466807864) (lf 7449960491) (lf 7449960491)) (lf 878301993499017246))) (node (node (node (lf 11476787339) (lf 8855211853688846254096) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 8855446067257749012544) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167980561) (lf 90169349013516) (lf 5167980561) (lf 5167980561)) (lf 1112522164304265398)) (node (node (lf 26939175837705) (lf 8855247889082935050268) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778267) (lf 13153894448) (lf 778267) (lf 778267)) (lf 3326245)) (node (node (lf 14564139159) (lf 117658348077086) (lf 14564139159) (lf 14564139159)) (node (lf 1548349) (lf 1130538757407031332) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1107976775717486630) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 112161863598126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 7969624018563054534664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994218402152620) (lf 1153056756886061112) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 98960878764067))))))
set_option maxRecDepth 524288 in
private def p25173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186431e4f61824a06327afc3e509860cb2734c5050a1211c217bc59b05ed1cce1da8e688de31bc41ae87810e653d7602b87a08e0b1cdc3824f5b8876117a7acc5b70cf13abe0ea83231d5d3d5e28b84d89eab075419085bf03fd3d4e21d846e8f4307543d047638f4a1d8a7a8ce77077d3cf608e85209e533ca433c43f387b60fca79ac5991d3d3a660ea8e988ee7039c00d476b896e140c3b5879d0ee53a6618f8e988f4316fc79a44cb89963cf2373c0630dcd11ae23585208f170f9403184cd0819001600280ce88ef1e8c3c5447388e6144423b46d78f421b5a7a1c2530b16112c7a14f318b2a3cc21fec3e300760ff2397c7a90e5e0d7279fc5b31e7d3d3e323867885c70b8c25181348acb15942014f4d83aa3a6275dc1d51d7522be24f88ae9e970f8c1fe4f498806033c36d87529e8f16d479c46e38056127c08a83f302a61d141ffc7a10dc50bde1f183fe85e30bdc178837c9e8b10ec23a4f438bb617b20e2c1c51e093d0608a81528dcf16cc1f286e688a715ec2be801a87ff00ec1ff444f88a6113c2904f3f8b2a173a79ec4c90a41080e0ea82029e7716cc79cc5950ba93cde00c80c09e6b0c841014f3187c63cc2773c46d021d1d1e77387469e6706a40a24f31807e0ff2797c5b51d793cb61f1859507f93cae28884589d0716dc7418f298afe187a793c5ff1db715fc32d44d787ca3b6a26ac4d50a1e135a792c0d502193c8e2cf8edc9cb70f8c72d432d8b7a0164206432b86560da41964f21805e041c3404f1f8b26175236dc7990db51b9e262840c86131e4c373430586120d841824e9980ca3a6278ec5490abd3c6e5108f1987020e0c4cf4f179e2e3c6467382211a213c66112822d19c53c5e60c8c110446302a78acd4b19da0b946614f1383a600e40f44663873e14fc766465f887611c2302c6630ae2197a300c6050ade1802389c7970e253c4632c8a789e1f01e405c4f0d81ca006a785c60708dd3c261da83249e0f15b42b7861e9caf144c23842899cae0a22782c07901e11a0603c80bc8cc3191c330467d8cfa15e43404e71833639c429043ff88aa0ffa102c1d50b7e0812781c5311d9d3a9e1d88ea68ac714142b14f018a92156c2b1c50908dd07162a881c48ac3158c28285609dff14cc76747358f660d743a187349dfb0c643d687298f3a1ca277dc3e30b3e0ffa77cc26d04ea090c05d41c78772071a0d8c19903613bde1d8861e9deb152c2ad4daf80f202ea6d3cda71b5d3bce0eb824300353bc61d883ce9c67036c0874dfb8b5a100e1ee840287ef0f8c1fb4def9bf61a443478dee9bf737ec34a8e32880b0f7402884049ddf0f8c01a83fe9bd70b341be46858d0e1a146f54eed83aa16ec2c24eeb8a9211c2774c8990cb222ea773c7a30d9d3b960818c8c8f4f1e9c3d487609dc72ec4770c68317653b7e12082908ecb1e743b24edd87c63b6e01a83fc9db3161434f864b0a411926324865a9daf0e741e0479b870a0f0a364c6c90f350fc61ed83f08e9f1e843a74ed59daa3b5c67a820719cd3b5e10f821319bd3b566708d03041a33ba769c5af0b9d2d165aa8b450d122d22768c3db0b1210941f84ecf8a92156a03fc24100fe03c2061c10301fa31f205fc0bf0016030a72ec3b71cb93b3676685548d4719a43514ecd878a3b2e3bf87810e7d3b260cd81c49d8f12ec762ce950df10f660e980330b420bec0f743d787b20d7c1eb46bd807e0fe235dc0070d7a1aea761c6a91d8339343bd4daf9b8236a43468dd09b4f36bc6d3868b1b9136be34a86891b5d3afe2ca83f69d7b075418f82029d7716d41014eb985aa0df275bc3e303a6010400d4eb58b3611441ff46df8f461b7a3c8c7a10f211d362d1804107f51bfe3bc874c8d8f1b1c37f4083833e020a759c5311d5310ec22d46f59d521bd2758c607052d3abe2df82029d5b075410243c98a660f22755c0ef052d3aa63d4877a9d4f090414b41c78aa2066c07781c69d2706647494ea583aa17041024ea387220f5236ac7990da93a460cc8e909d431d2c370c7930dc13a7e323865a9d3b2acc2fc89d08e4714c422d46cd8d9a1c8a74dc7a30e8d3a662e082028ed31ea43b44e978dd61df2388c7a50e211db63c0876c9d2b1b243b54e938a6a3a461c881b09d1f0e3c73e46cb8a6a1b2a390c7210f3a1bb24f3c3a10756279a746c5e10bfd3a2e12082929d1316c42e74e878ada19ea2ecc5d90d1e1a4468745d99a221a4c69945d78bae15b42ec4e859a2634d434a8d3c9d0716dc33d4e81871e0f3a725c34d1c9539fe0eb81d906f939f612082709cf71a1c3428d0e9cf31a143418d329cef1cec375c7a50dd539d61c189bc9ce703a40e34e71823e071238fc7a50e3d39be1f383e90a4139b62708493095139ae24984ba84e702d40f282729cd30b347324e67870a2472732c24107260df2731c3951cc304fc0d74e5f858a0c6272ec19b02ba071272dc59f07f91c063d087009cb31ecc1e087418d9a1d0272bc6a90f5e1c5e3cb87168e2b1ea438a41198232006a72ac19b038d394e39c8e518f521bd2727c7b10df71e0437d4e4d8f521e9a725c38d079d39261e28e478f4e1ea439c46cb833202dc1e4c39703610f1e1ce8385032a0a741e2808b0e7e069436586f0835f06640d7435187920d441e34e45832a14a41c281a29c87065c29f839f037517962f283770a41) (q (ReplayFast.packedGroup 6 0xba2842c61901c211d2841c49309c212ea3cfc5470abd1b36366879ea0d310fc834508183f23c2271ac6051c6917c62fb85f10b0941fe0398110a09f1504827507d8cd241ee1d086a684c30ebc13050798a7a406283bc397015606ac09b813d00e23bcc824507589261e9e270866909521e9c35350738a62156a835c0a720d541c619f82bd078141be7d9832aa0db1824354506b813a006a834c0d50105419e1668302a0cb1ac42b0506388861292830c59b1e95417e3328147065541762a29018a0b702bc08843c98a660f240d78037014204dc00d505983e60c5a37cc7290df1415e2dd81fea0ab14cc0d7505380ba0a5a828c66b0d4e409434c500f872e403a3b3c6f30ecd413e33486a6a01f14cc807504d89d6246a824c0ab035609c4135813d2091412e13590498b3a07ba823c38f2041411632c869aa08707d418b5041858a19ac0fa83170e521eb480c4a4b8cd6292a81fc659151d40f62838ecea0773ddc22f5039824a0c1281bc4f11d9d40d627890338816058c26a503184f20c5a816c533205940be2fc80af04e140b63568f1ca057152c72e494387560eb44a150138772404a814c3ad0d4e393c0de50278d36409636487aca0471c6c3d8502187620f5280fc3b1052d40762998f8ca03719cc3535019874e19ac3535017870e14ac04b9015825e069a809c0dd0f2540463b687b0a01f02ac0d8500d8b3219742bf85fca01700f40f45009828e199419450078b2e07aa802c5331d21400e29981b087a70ebc1a583d2a00300cc0f6411980b604627ffc11b05b13ab602e8eac87e7128c1f94fb380ba3eca7fec0371e66051473f87989ff700e40f64fed807a3fb27fcc00903dd3cce01b8f329fef080439982029d7b018475e42fd807a168417e81ee9feb00ec1fc4ff3875e392a7f8c5a300823d2a260c4c1097a14827f7c03f1cb511ae233846a9fdb165c7f5c2f903dd163e2c783f09e87163c7a14fe9859a0ca27f3c5b31e3d3f962da85970ba93f8e2da85d49fc317041004fdf8b4207ba7eec2cd076a0ca27edc50509a53f661c98e7c9faf165c7eac5b30ba93f4e0ac81229f9b00cc02b8fcc9fa3165c0f64f818b5e3e027e7c03304dd3f362da8597040608040f7873303d93f2e2d181ee9f930e3c1e78fc786d609c27e2c5a303d93f0e01a83f89f8300cc0f44fbf8a9a3d127dec05900e93eee2a88ec89f7304fc1ca8535035d118e2a986b688bb117428484629f3700ac7cd4fb78bf218f27dacea9087614142374ead851a16ec7564fb3851a1dfa7d8c3b70651178e24c864d024509861a583ce80f709842f1807a87a30ebc1e84faf804e111c2b24fad8aaa1c343be4565891e1d743ad8e9b0e9e15927d5c2cd05fd3ea62df82009f4f0a5c1b882450036048c7d2c50f0a2e11d27d1c5150a3e11c27d0c40108e5091e2bb85fc80f701ec1234f9f8f52111c7ba4f9d87660f523bbc3b30eed3ca62d78f289da33b447bacf75091d3e6e24f83ee9f3314c422c47a9804e1ea21f9c58d07e53de67bc80ce9f2f00d47cac59507f53e4e288855e9f2316c42ea4f8f8c3208027c6c391035d3e2e6718ce7045233827c4c47508763e1e03e80ba9f0b0b3c0914f838c32175a7c0c6390b9d3dfe02b80749efb0b4c0914f7b89462a127bcc6db0d7d3dde288855a9eeb1d643a44f738a96070a7b8ccdf19c6085c6734f6f8b363d6a739c03500b239ca7b6c0590ee13dae01a8f2c96e310f40414b6f96de2dc42904f698aa2070a7a1c44707e115962b283f09e53164431a85d29d0b16e42064e73881a15b47a54d6f8c6618ac6b747a9888e3b423d2c50f0a2e11c23d1c43f00351e763cb85d68f33026c00d47978d5a0f5a3c9c54b1ca91e1e29981ac8f0b18e42eb47819d9e15247b2477f8b7608023bcc5490cbd1dde2a88e548eeb170420647718b6610323b7c5b71e51179635085e48bb31764742475f8c4e3d0a342c6830d091a8e2a086a2834706540d141b7832e06da0dec1970379078e0e581e2834b06540d241a7832a069a1f7c3db07dd0fd61ed83f4837f065c0df41bb832e06ea0dcc197037107de0e681f68e870ee4739440787ba101a37ec7430df91bce3a186f28e371e0438d47378f021dfa362c7370d891b4639b86d088731de421c46c38ef21b0a3aac7790ea91c2e3cb870a8e131e74384470d8f4a1c321aec7a506b91c763d4871c8e4b1ea439246c18f261b0211fc799047d1d663cc875e85971e8c16546d38f461b4a2b5c7870ad51cc63c2856a8a071ddc281471d8ede140a38dc7750a051c363b8850288731d6421c435d8e620d72165c71b05951b0638e82ca847f1c3411f40078d82001a35fc6bf000d1b0e36180068d8b1b140034f278b323c9a7b3c57f0bfd3bd62998ef4865b0f941964dfb80a237ea35ec3e30d793a061d88e809d6b0f8c75a4ebf87c63afa1e4c1990791048e0ce81228ca31a7c328424783ae091a100c1d5040107fe0ea81fe835706640d541ad833206b20d9c199036507c60e981f083df074c0f741eb83a607aa0f6c1d303d907f60ea81fc87f30f8c1fc440d87ca103216cc1d905b1126e1f4849a83d3074c0f441c38336070a0e4c19b039107060cd81c087f70f8c1fd4eaf80c23aba3c5c5bd0f153cbe0308f2e9d4b0194752474d87c61d3213ac155003509be137836304e93d9628484749ec7) (ReplayFast.packedGroup 6 0x3adc22d8bc71232206440e8087003600f458d83ef0d9e01ba1f7ce9b0d7604a41f7474795f62b445ec810515c2012420d801f0a3e06740cc850d033e08745ba81d31d6e116c5e38919136e207400d803d03ca2c6c511812f00de1d1c1f74ae1833a067c2238bc71d6e08745ba49c18eaa27045a44ac984d61802562c54520512afe7c884d2957718ec2e74ab58b2217524e0c00f0b223f524c3c227177521fe1b2836d079d1fce3f9887d10ea0a84454487d853a0aac43f47f390e2222415b88828f2301dc7a4478f8522187a3c4c09710e11d5659a822b156d1c0e2bf86028d8f147c28a846e808f0124023804517422e0474c8b2488a706740cf84528bcb147c28a85af0b6611ba230c5770c05101e3818755080d003e0078b3483d7040c2238878801f003c5a6409980ee03d404c400f86ca0ddc13887f3001e07ac55b85e5006a2cf4286851f006a1184018803304a6112c0f18b110c62270c1038b130b763e3a0f1c1e3006643bc7d98073018621e20f1c0330062078c2d78f1e83c7066446d836506e60c1c0f189968bcb2ad401a803300622bfc573821f15f616bc78f8ae115ce2bd41b283730d8d07ae571851f0a1a117c07f825300d20d941bb82710892044443c41e3825e26fa007c7f3001e00441b2837704e2147c28a836d0a1a146c2f289870526078c10e822b044e1e241b9851b15ce2bec57985970b6a1e840f547898a1a147c3f985150a3617941bb836d130e0a4c0f1821d0456089c3c48461052e0d9413880ff21da094c07088788f1b1e3437f83f083d716140f586508f13003c00883730a3601045ba8b670b6a16543d085851e3e19420f1c37706da261c149850d0a2a147c28d85e50fe6003c008837303c61e241f58abb043e086c5688ac50b6a16543d085850ca23f9c237478983c62ad4129836506ee09c41b68987052e147c28684611592112c0708abf10f1078e1bb836d130e0a5c07087f300662bfc286851f006a11841b2837704e20db44c3829316a2066428a851b03c62aec57a821f04362f1c5db8f5d1e5e061c5e98b291786134c25888df1382023443e41e386ee0db44c387f300662bfc286851f006a1184018829304ee00741b2827103c62b9c225810310f1078e313821b21da078a363cb01060e128c172899883c7162c2ed819911b617b43c4878d0f1e1e4437f86c70c1e0fd40f185a50b5204bc1018b1906422c7a55fc10315692aee55f8041006a2aea55fcac900662daa4c3cabf165a261c55f90f1043a087c10085b515a12d7e29f90ca930f2b8c286851f0fe600d4230836506ee09c455f8b5115fe00d43138b7716d6112c4c389c304fa2eac5af4b77806a087c1038b7708962f1c5758b8696ef261c152807310f12afe55f8b5095d716d41004abf8a1a147c0cf819d1d6e11843f98033003a0d941bb8271157e2ad41088aeb040216d41158afa957f189c1298b770896162c3af898713861e3413e86ff07e22eac2138abe975708042da863c96ef2b241088b87040216d41158bc695ff2ddc8748afe96ef093c1298b768fe70d941bb82710a3e14345e58bab15de43ac22f8b6304aa1fca875c36506ee09c48794bcb86ca0ddc1388bcb21d6147c28690f908be43da879c19d033e43ca87ccaeb040e084c5738fd115f543de12987f388921fca87ac40f103943ce0f681d30ae6006a3fac39f07851fce0ce819f0fe61fd400d50f1a1e2081c10e8abea1e32d7c1088abaa1df43bc10f821316bd43be5ba820717192f2e0ce819f21de006c8788bcb0aea147c286845f07f543c61b2837704e2074c5bb8aff049e147c28683eb08c2111c3f950ef86ca0ddc1388aff0a3e14341f18461179643c48778b76a1e315cc0f650eb8a3e0674286819f03aa006c1f1857308c243ac57f90f103da2dda878c3e3179643be12784470fe943ae286851f07c61184875850d0a3e0f8c23082510fea43b6224844515e943ae2b990eb04a611243fa50eb83da2b9a874c25115cd07ae17d81ea8beb025c0d245ef8bde17d42c250e783ae075414850e582d205bc00d50e38a7a0654294870ca1c3091414b50df87c60f9c22c50dd8a7a41e47608554a1b70edc2a781711d9143661db815d0381435e2a7815f038543562a7815f1d91434e1db816d0381434629490c6a19f14a48638e979d2e15520d9c0b30365433628b851109a5432e0de86f58dea1552864ce4d1ca20eb485281bd0c0e031423c4f578a9a3d5c23c50c78716022c0d250c5881e109c62550c18e760f02280c5050a124212221c383053a430214cc5010886129a14ac29906d60a5284fc395213d430e0708619052d430611c825a8f4f150c1d684930a5619643d341bf818a06fa822c4f11dfd4096353902506824112841c669210542fe2998e62a17b0f0472386a6a17702b40d650b98d5a158285bc5bf03fd42d609b90b3892e048a858c40b0cbd42be0188074a15b01740fe50ab9e9a11ca854c78b0eea0c9a853c609214b0eb42a286a8a147172c1598dd285db0e1c0ee834305d9428621f8082a13f04fc0d5509d8b3a07b284dc3b11c953ffe33582c50e6a1a9a326c64d1ffd426634d90250d4d3ac60628eb0a12f01840fe50959aba3754849c59d03d51c6637d8718a1231c5c847c1f5050942362998f1ca11702b4749508984720a8412d508788761162125c35b0496))) (q (q (ReplayFast.packedGroup 6 0xe4c1dc909f1cc2028405885050a161d0c074801a9d63429475887909e93057c0e44f4396b63cde5ae87329e671ad46854f278a46398a5dbc545176d3c3657d8b8c84eb056c13a4eef80a601d2776c0eb1e193b46392871503ea0ce4768428186b60a0418b4e65875206f23b9c0ed0ee503a60ce82cf1cc9038e07480e28367050c0d94caf995e42b46ba46ef8e261bba768d04306b60a12763c65b06013af632d83029d6f39dc1e24e9982ba0722729ce53078939ae2d0865a9bdf394c0de40e381c6006a6f6c139003535be1808303007a07b25ecc2cf00352f4e21d831c979f145c2374bcb85262f0c14b4bc780ba1e825e1c05d04051a060d881af006e1a025dfce7706a1030e0618c8101ee329a5ddc2d106f92ede06481bc836f053c0db467f8ae215b433f4af587ce2bd25d5c1e704dd192e32585849743015c0fe4b9b85de0df25c6c741078502de1cb80b704e1184630886150b092e1e1ca81ae9703153423a46178726079c120826c8c27184c30b858496ef0e9c8284b75930e41da27cc40f1f5d0a6627c829884970e1c1254b6f875641b24e0c43b1381179629d85e4960716547c0487d855221f200ec01d160500960128f428d83074436042cb83a20b2a11fc1cf047d10e61ef843896d70e2c2fa4b1b8a8a2c6a58cc3a716312d9e2a48f4496c714c47ad458f805a163a1f9c02b07e52d462cb81ee968b0ecc3c94b399bde1a0c34586891bd91d0e0cd8742839315440e441f18b3a07c23bac0411f8901960328774965b0eb47288e4d16592cc61d990d4965b151458d81bb0cca051c26945f58a5e17d2595c52f078639dc2fa4b298e9a0bdc1354b1b875a1a9a58cc54120352c2e29690c695f715147288e4d03760c4435345158a5e14520e4c3b901de072257cc5bd09921032577c53d0aa927067b7845a87930e5c1e449878156427a3abc77b0aa91d4e29d85290aa91b6e76381ba8db30dac1af826c8da70ce41a8410b81be042a368c5510d8f037c72a46bb8aaa3b0435345e589ba39aa2d3c15d076e0c9218ec31d08e915a602f8f048a3f3fc422e4515811a0692228c4eb14cd0c76782805f08dd07c601c826703e10c6e22684510a410be618e8355063506a601b81a91e6e3cca0f1c59d04ca07b2023c19d033e011a024c63b1e4d011e0e980390035007e5a685e51382078c58c8abf001e01942f289c116322afc00781e300ba270428f851508f217842f283730a36078c2dd89871d7a011c115821d17b22c2c5958b7507ba012407c859d157e003c57d80170012007c03b8eed03de07b417c82fb04922c6c32881151eaa09dc06786d90db61b4c35d8753013215a457c84410e9a2f1a023c5e5130e1b1c5d08ba7008e08942d38b6308062afc3ab80f515de1b4400f806e930f261c116822b1735261e4c38ba6957f00e455f4abb8b222aea592c37706da3d5482987a0800b00140a94b1f96322ada4e0c9c1156d2c66596822516912b862cd83f695a305940c64abf8b3a099c0f649c195a22cc402b8abf166a003c4e08b2495a32afc59c820f16692afe0c38b19157e1e845a281870a2a05ec28d87a109a6147c7b68ad0957f05ec0c385150a362b840f58591157e3db2570cae103d52c66029805700b207ac28a851f1631270613389c096333ca423c4b0396322f62580c009005e003a57fc37706ca06640cf80bb017e00e41364af9882a100a571c02f00e9206606284708f2315140de473d9ca60f0a363cba708422e82286c0651fc10fbe389873c83d72cd45a482131661078e0f18b8104562e320f1c21104322e9a07ac00f166a2b8c07a80ff1606014c55b400f87de2bfc0ea8b1f03c61b1c007801d883210945df400f8d8e078c57f801d0b76080413b8b3515c6040c30383ef03aa2c7c0f9800f177e20642d3804d0f21003e0cf819d15fe0754007801b166a00747d98ae30206147c28683ef163e116c223810d0f79003e59a81e30c66003c57f83ef03aa2c7c00e8f2915c6040c7cf81ea95cf3dd43d446c7966a078c57f83ef03aa06740cf83e5003600cc10f8b2c83d700cc59441e3801e2bfc28f850d07de075458f845b003a3ca47d98b3515c60ddc0ce8365033e2f1c2238fa307ca006c019803104d62dd458d824f03c500761f78aff03aa147c0ce8515033e00740198af8803b2cd41f78aff1602007428f850d03aa2c7c22d837706ca0db413586c71fc20a5c5738b2901c207aa594cbc7043e2daa57cc01b15eb0f94237401d849200744e0c03321e500760ea8b1f15ea00742128afb049e2dd200ec1d5163e2bd40ce819f13822be41f2801b003a2b9c081824f088e2dd46b78ed095cf2b9c10f8afa96032bfc00785911fc52bd65808af4964b2cb410d8b3895ff2cd40078aff21de17962c885e50ba92be628f85150a1a146c57c824f16dd2c7e0ce819f07c600d400d4b19881e2f1a589c8ad10b2025c43b4b11806a4182584c59b1ddd2c061278b6a95ff067c0ce8eb70a3e143422d81d307de00cc00d8aff15c6067c0ce81d30066006c75b8b3d088e43d257fc3e51681270620086c687df270428f851508de270459a875507de3ca40074af38c6a17f240ccbcf10322c22570c51f0a2a2b46794846e90333ecc5c347478b6a17421f7c51f033a0664286819f15f62b445ec801f020a106c1ee804915c21d1c1278b7503a6) (ReplayFast.packedGroup 6 0x27442f48ab286b716742fe42c387120bac8ab42858cda138434d41f386b60b0c0f98284a32f181468351958cb22aaa8c9c36104e14646327849705b1463e1998fcaa0bb391c82e518d858a0ba27b2c5051ec932561d08c948ca31264328518ba1aa19f28c4cd0b020a30828c3c0f91841461600c800d0175460e7288e4d1d6146063579046a2ff0e048b94281858a0a02828c38520a145f61998a6285d704bc175517b805e02ea8bcc56d0c3d45de1698328a2eb0ecc1eac38f07a90a063358280a2bf457c39c5173874245aa8b8c73922df393482750598cd60e9c19b82c5032e151458d8ac51ffe1eb406282370e524164148516d818a2b12844c7ab209d195632a86570ad51bbe2d985848beb422437785f4a2b70ed48ad516b86820f0a16ec35b05ba095a77ec3a70ce63bf458c46c5824e04ac362516984d645762ce915ca2cf07e41485165848239f48b1c26d22c300e45a8515f9ca21e428aec03303dd456e7288e4d1f3e0dc475851598b2e09ba8abc3890a5a04bc0d14fcb87360f0a758c3ad1d611be637581a2808301047e54319829e150c18c86f903751c863908a11067e2912390c3350672287a175c72105d54556138826d00723f7a8a9c039006e0bfa52ec66b14b9454607d8c0ea29f1c9439c514d8706096205ec013001202f27fdc545075a06ea57dc3ad15f51e461d687908e330e547fd45398e3214e20f6c1ed00660bfa38cc34d0e313fee09f8ffb213d17462c9865b0af2174238cc71922970e347784d478c02351a8a4c6191e8930ee10b8c3a96e309140518b70a073194c81c51478b2e164c18247a58a9a1e928a1c607018a0a52855d0ab052932565c686a88ee7091485041d783ae0754149461d8ee6450a30dcdab1aa6095464a41ed85fe44dc0f645778c3618742c2416d8aee17fa0b3c16d02ce006a8a2d11f00c20a428a1c29521c207e400d4313874e151458d831303752eee34f8bbaa25700dc01c8304939f0ac415f89cea23f447c14b50e9983230341068c0a8e3343a48958fe3069a1c621f7c3ef227506ce29a8395036545063238e870cb544fe80884b6a27b125c2905009859a0edc804513b87060f120f9c1f306493fee89b8ffb05fd44e63038fbe9f3f15141d68e511c9a3e7a89bc2ff0b420c0a89ac66509b11c967268b1a84b71bbc12d42818746393439282810e5d44ce11c8256a26300ec78747198e3214e629c8a808b1f11142c7512d8b7a19ea876c5511cb93ebe336849309c2053c25d4719871a43b450583ab225a44c41d79133053e08e44c08faf176e07cc38c5133a1d22742898ca0b14c644b48828980a25f0ecc7254caf83ea32ba6bdc2231af544b606489808e331c6414250f5a1ea304467882191a2144ae15282b1131544a673b83c28db719b424985430db5449e78280091b5d449615d82bf14fd448e0ad8f68a243415c6c0511f8c3a080c148508182c24202179c37105e609b2623cc471b02082c6ae50f1872607948784faf8a8a0eb41668327221e19940a38faea1df16c4877867aa23b0a9415f8a088a23144488dc0a101054466113822b0422361a88bc20f186144567768f688d7f19a4562423f847e1afa889c6af07ad3e8e1d685451f46429252ec66914b9393e1d68e4ea22330ec623821318f1443e166832482870e4c0a180b10355443660781011901442e8848ac704522b4a884cac3173a08b45d4510780fe3c1413851058cd62b12881c54d08dd44061b8826a8887153422150ff8f562c6287ec05300ea002c07850fb8936148287cc543075a2c640a78fa2a1ef43dc110821519bd43de6068209181543d687a8217042a306287accf5045a3032879c3ab209d43be2b885d08b4f057487785a69aa3363461d82211aa1414e2a88ec920a63952877c3290b7e080402e81c0a0ef0ea483b50e9a1d22a041a690eea1e300bc13550efa1de43a47f98a80a1df43bc4c090e915023a048784e4f84820a4474580c50c0e393c3c850f194c6282c58580c9054a32be19e8caea1df43a4540839321db0ecc1e750eb852e0a442dd8dc580ae080a311cdc51b82188c6e150e9877a14e283bc609176e393e72790a4a0db311c5d08d808e8709043a146178bee185a3a1c3b90e8540260b883289d57415c7554fe780c23d5a7d8c5351eb51e963d284d09da342dc75281fd00c21352755cea5215a11ca585d00914c5210e3598b5c8e87186475546a58c0e3f9a140c2810d4914e629c89d1056a3f8a369c15f031914e6585884710860e847d8834914c60aec33586d30e7239348278b1b0d4e2abc4c085390e86057c0e18a0b018a3b427d8c6b3068a345a79bc54d00c92c2e497838507423cdc4e882b5078a1cec3758b0b15553cde3598b5b125e0e147d88a0b20da3cdc531506d87420cec33583c30e7239348278b1b155e3d244c04fb1870a0e8415483c50e721cec7288e4d0dd62edc827851513022abc550815f20da19943358a63059a0d247d8506d84921a94303860915663a7431f505382aa3bb25e7c5f904dd110e5e784d087df0fbc22150519d6e1452814cf3b08b9406e2fc826ca01307d45054fe7818a3d127f1c6b31a153f86029805b03152e365c687b29f8b1acc3204faf96363e8e72781ba9f3f2c6c80481ba9edf154430c8f6e9f1f1bac15a8f818e760f127b7c0ef1e8939860ec8bd88e87)) (q (ReplayFast.packedGroup 6 0x3ac30c86391fe60d3482b90f481d7154c90d80ea8d770e7c3cd450f8a7e0eb435d40eb8aa61acc28780eb229611cc28690f4986b019423947a381923992287c50f01d6154c90c85b30dce44240c48141027213cc90383e51702102c3d1450f81d644248f68ff32296143c31c861503fe30d290ec5130a3a11d261acc011d8e30d4680521b869a1aca90cc63908e548262a684d08a1f44240c981390282064490480eb08e60f9403191ed071a076400d843f17023fcc8eb44798a1e11e290bc0630819485600980090171484e2e08584a42314fc3748e5101fa06f28f9c03b07f5478605e81b09d5f2e042064ca79d5e133a600cca723c204146004c35a3e631a41098c34a41f15b4206520d8a7a41ea905c36906be0c02904c55101d6154c72a83b30d6503ae88480eb240718e48f68ff31d5a43d2884c34d23d9218e4319108a3e3017490151278a261474237510b8a9a2bd2677c48309122462607cc0f1a060864677489f913e437444e50298ac6437a3dec7bd08f61eea431d10b044e08ac5de40eb90c60e4c8f6912701d6483c07691f081d73edc2fc843b0aa2039407583b31d922bd42379209016a40a28f8cfb70bf210ec8ec910723e2017c2b15127a416483c02f856300ba03b443191ed224e18ec9065127869a3f247319126a41f218c8f6920f069a3a02907c86323da3fcc1c991070c7642b4906c34d21e9482e89791eca4131dc42d990e5240f15d42ea5205870a06928fbc6eb0e7647761d083c2a383470415d91dc8c0716743014fd38d1e340a6b7c4971fa532be1c183a1053a0f12617cc2f11b20aa44694c2f856a0a7c47348638aa61acc1c6834d2402392c4318369076247dc6b78c2e90c747541a6838d018a392c7f98caf07320ecc1d88c4d1d8e2d7c4315203a15a3ea47f44d6f80ba35ba887c165221d48061a68e63027e42542b151ff8912120c2758a84a3fb126475e4d6f840215e46b751fb8e9a0fdc35e859f060935be02e8201215a15b4166865b1add47e6570863c995f32bc787489f88f6437444f4edb8b323b6c30151f7a3ee17546b785790cb547de2c98597060147d629290dca3e708441158d96a3e318ec7968458a3df149453c4cdd8cda337288cc4e509d625e2179c39305e520b6293852510591f7e5af90dd0fbd2cae1c58b2aa21b14f435d4c4da39e4432617d119189a084c1148c2e989b446461b820f189943ee294852510b90b3e16790fa8e0715c438151ed8aa61aca87dc37505a243ea613d1ed186a081c61351ed843a08446a651eb82021fd28f4c39b1d99479e04688c2a3cb13bc54951e38152006a800c59d20013f4e1678fd288c315b423051e181fa329a8efc5290a4e248a8eec861055e47028edc527116d4766005800901e143de1c9830299c743dc6088ce3043a33f2814d0290c79475e0c98191027205ca8eac5290a4a24a2826c4ef20994716272892c9bdb00dc6f651bb806237b267fc2cf060d33c61a291ba97fb33c41088c10928b341467f8445128924ce49991c482030e141c188e281f7040407b80fb17f9454602c8c7d806601d2080cc7d02023002653d151194d1bd629f86f50375232e047808b11952e6e0198eee85eb0bd45cd51d39342226c8678902a3a3050409c8eeca39f040c0828bfca39b10342bc849aa3970b3c8e544c9899211aa8e5c139024547262cb8f90a38f016c02e910ea257341c67e86911a05220e293897690e321c44414e7f8a4e29c25ecce7f17b20df284ac193031213142794ec789d622ea441d095130a0ac44414cafa2a644ac32485990b2618f2438c2bb10e1160e2bc856d0cb507660e981d90b05219e275897c90c7218c6578866928b2514657895e8b07160c2ba8ec6a38b250414d8936992f325c12a8d54a38713ac43551c1926e0ac443451bf8e7a06f28dec3a916bd46ee19e895a88a313bc22850438746410a8dcc4eb10f546de2938525153946d62758972a367141c091493385460abc49950cb8a7e0e7c86544798a2e11e2323c3030c8e3af2438c2a3055e21c2890c38311013af689b8ebca14714ec25b5095854a0a6c43a4eb19c9a394412083b51d61424e06f90d6a033005400481449cef2dac73b913a9cb30e8472c904e9abb0edc36845f5812e17a42fa428785360a1a51bd0191aba28dc50890951336411c84989daa12b357451b901914220acc33590a321de376a143c239050d357655990191aba411c5318a0b21270a9c30491209abb2acc6ae89d0a033406419883d69abb07741598d5d212a1dd48498f1308ba1a6a161c65905851b1e2a883b30d8d46c6162919aa35f0d146d851ad9e26402c0d54dd98c0a46546ec51ab8b4219728cad195147145f68be8a38a35302c48d3c13d0355192e737864b0a410c661d28318a02b0e242969014a34b07f45d08061031144866eb81f5224102ce29a813d0165468e72c8b18a24b058c0298190a0830cd41d59040a23b08646c049cf939e449468549cf939e342c823911c9f770ecc7dd4bb787562eda4e7c9cf1a1540661a58d168507077467041c985063602059c0b3035905c60b881c880cf102c03344ff888a2a1a140ce4d050213fc80c51239dda448c00d51a1892e048c1ba85209db316f476c519f8c0a352a8cec49307da12928cdc239070e0d7205bc5f9016d46661c390589f3b0e447ce469b9542) (ReplayFast.packedGroup 6 0x2e540c18f7b162911de109821717622e743478187174910165c98213175d0bee01e83e50d421a7c0e98ad315ae16e42c285a115b21a0c3478adb24562b3a01ec40515861014565844515a6189430385e717ae0de41b7803d0c7a27f42b3829310c6017c3d082fb24622b6a202c6250c0e179c5eb84d703a600cc20284770c7a13fc27c45678c0e0de41b782970a1a27f413f8b0489f30164312860707ca0de41b3836f0a1613e42b382970a1a084c5c44567820e01e46d7801b026e06ba27cc5e706f20d9c1388af70892094c4e144778c4a181c2f38bd709ae2e7c31e84fe880b18942f38bc9088a181c5eb84d70c7a2a1a026c49d153500f613b827d0a1a2b02013c001168500465e6859d17a248a2001c6a10c05000659f8bd709ae1a8434f81d317f2000c2cb85af0b0a00447e881ef004e3b4c008837906ce142c310863904e201342228bb500022c3c7d98705007a2b72026c0110a162eb47f58fb31722084456a803d820e398c6d740278d422bca001cb3f00061114223802717d62afc57e402797f22cfc001844709f1000e5eb84d700060d6c0138beb175218c4543402797ae000c1ad8bf9167e100426b8e571f6610143d487450e921d3c3ac91ab1bf6123c3168b9080072fe40138003157e2bf401e840515bd000e013862117f22cfc26b8acd17d62ea457e8001161a3ecc5c7821115a6041c5cd40018b16013407e848f0aca1d743ad800308ee3a6c3a786d70002033c2b3829b0bd92b365fc802709f3100428e851308e210167d9840500722b345c1822b09f22b02566c0390432084c56184f980a6041c03a440595e2084c576403d880214742898818804f2fe459f803d159a188427c84d70d3e2eb45d48b070b16009c7d9874517061d3c10c8217080a2b0c5ce84ab07b23d647714acd807a2cfc31084f917f2135c0818ae70d3e2fac586858b004e3ecc3a28b8f0e9e101425586691eb22fc201ecbf90c6e16745fc8f23173200f410c8bda807b2e645da821315a6135c109820f177a0f6401e8bef159a2c745f08bf0a357040c59b44f9809a03dc27c4b05961a2c1c1098b049e47100428e85131e450d6e350835a9fd7100472bc51d1cad3c8e7d98470889718e48934027804e112a5fcc401224d2f865f08bc897e71a7c2df83210cf52f861f987450e9e2f842df8dfb171d2f8634f86790cf612ac1908405171d2f6e1088ba8807b00f47f54acd97e61a0c5fc4705973208445da44d78e0a2f6c3a684d70836103c56544d78e0a2f6c3a684d7159a109c5e04bdb9fe22f5e28e850b08b62afc22c47058e0a014c28984d70a3a11c25e2c40f17911c161b38375178a1c147918040978b135c59f8775881e2d0a382c03300ea135c1bc83670e0a1dd43a6902f0bae2f14217841717b52f165eb841917c11c163828423081e2f5a382cbc1082e2f1226bc705235648cc91a84d7244a061c7af922289af46ac26b92329e473c8c9175235a45a135c5e451aba35648b43828ff1179146ae38284351fe21a7c5e28bd123562f525e8c68b0d062ee417d8bd0a4671c147f88acaa4631a0c56c522f8306061c1814705884a48ba0e6c1cd0c8a0c542b5870503ed48be5a5922d83a6165c37752138d421a7c1f292129cd71a7c735522b8d3e46aa896c69f225946ae2de84c30cf10bee34f82fb23551bbe350869f07ca1bba914c6a10a3a0dec289850b17aa2f041f28ed88897112c1f849e38cd2278a913c36706de0f3c3585225885e10945e245a389a219f226bc5a309ad488e5ea868b1771324e1288c9298fb015c63e4fcb918217a445b4403872206aa000c40f088a162c201800107e1337e87482250432337a75bc4eb0a4a2bba6a8c33b1f9530b62a583b31d911e366a88215041230b2202c5ad08091d7e22580270f1a1d7a704c423082e382245aceb71c891e2e1af83610f16019419248b1a44622c423d88b4a44712242418a86a44340648574ae3a42a2b8a456c487091a22b28afd15f06a1487e15b913aa4370e3c13052198682396290bc3ad209d45ae1c0916a8e6b08e439a8b6ea40f14ec2728554a4070e240d1520180ba2baa757ceaf08e53fe61d5910c83ff07fc0fe856d1ff13ebe2a18fae9aef0e146bb41b7874a06da3b9c0e70ee5194616b8650a1cf0ddc00f85e706ca09c27d3d0e71f4d43262a290c8a0eb150483a4fff874e3ffa824c3972091159620785648dc70f6c37150a980c642a2812c3a12049277e1d389de98930e1462451d78efa2bba8dec0df021d3b0e29e8ec30aa944a6262921698a7314c2128c68a22f13bc885c4eb151d3fbe1808fef05fd442686e890aa12b14a43ed4d7f871606920ecc35f065103ae2a9921b01d6480c0ec4d77871626d2075c10f01d535be27588cc83b3154c0ec86b2989344a40d24af5827235ba3efc1f51afd0766075838d069a1b1c0888ff3021e01e406d87df0326475c0ec910b1bd91f7e1c680eb02220d3408780db00f2154c3ef843b03b213cc2a68af508de37b484a47df8aa6480426d838d01d604441a683cf06d2454c08780db073201e47f986c72136477c3ef80c097fb2ff46c1821118912ff61139116928b30f46bb82151b491f7e0ec9153018a01e43ef8ded226e3af417f83fb0af2099c5e18b5f128a2ff4113820f1819399629f85550ef63934852479b819246f2075c5530d66)))) (q (q (ReplayFast.packedGroup 6 0x211e1cf83850a52069437592111f0120f600b83b504820b3439980e9033e439c8a9801b238e459a418c37106c60bfa416c017013e478a3ccc017014a1e62023c017008e003a414c8290892111464f4829994a111c7064825981e209460c821119e9209611582131819208e19f82af06a120761a48fdc902f0cc48ad47fb868a1fe615d83508fdf14f483e47eb896a349a3f2c38120e11f7615a913a8fb70e146a847cb8cd240923e3c0dd21b11f062948aef1d961cd23a7d0cb0cc609fc7614735870a477230fcbaf043a2b5a2fec5fd04dd162e29e8b6e839332c40e48dd68af70ec474544a186963e7a104cf710412086c10f82071b0d082630f82091af5115e6438ce504aa34aa1f4c4e5219d0f961d5873487c7038414a40ef8dd6475a00bc01701de0f94814801707c6179c1f48829003e162c00b87c108ae39bc2a684f287c703bc1f283e31f690f9e1c88260802f0fa4423874f105a15ec00b83e701de3abc06283e508de153407084a115ba250c3f2882309ca2d7a3e1c53d219d1f0607783e5224d1ef60008b7316da12745be47bb830606ba077c0ef108e0fa61f488288c3f35d41068da881df187c41680ee8f6b0d2c740474f8f7a120c244881c87a30e341e8468383de09b230fc3e707c6187c22c852301df03bc303883d0c321fec1d584eb1d85187e341861f0fb62b34077874f0f621bec3f787c7176e18643fd474f8a7a03bc30390a50d520eac30c87dc8d0712841f183e701de179c2fc861f0fb614d422d80850c6e3e743fc87c70c321fec40b83a1056a0fba30fc61f0d0620a2351c08502191a0e24484a10f8d187e29480ef0c6e181c1f283e30fde0eb47618e09105117fe2238445191516061cf921e8ae715cc2c08e3f0d0e37da2c0c6830d2237fa2b9cdfd1c821a2c71e428f803e0a3c59a4567873a0f12147c62f169103be42588250af6160430f80ef0ae60f941f386a30a92159c238828f051a17fc72787ee8d471a8c24688468d4720942bd85810c3e1d3c30380ef09b615ec2b983e507c61a8c3da90a50a8a1eb43d88e950e6e1f2c42385490a6213c43e187c10b9e1eec3348493003a172425b8bc51cdd1f2e2aa85250f811a8e07783e507ce0f8c0708e6908e2116c2a68549015a211c26d86a3075a425476146a38f961fac3518ec10ea520962bd85810c3e0f941f38af30a9211c4070882510621f1a412c825103a12143dd483188fe122c4184af3908e20b42bd85810c3e03bc3a784db0c0e39943f74af1830e043a2fac38b0be92b9e000837906ce09b2077c3e507ce1544077847091630e441e748ad916212044564ae5855e44ea56fcecb07852b76279858a82bb0edc0ae8fe895b7041c0c44ad98a5a19647364ad3a3ee068a254d1570ece12a2566c3e707c614d4056845a950f0bec65d4945874225121e8c34707a1292629a90ba93fb0c546f449f3882a30624a2c38122e245ca3d4c33d03ea362a3d0cd591a9e08446154775869a0f5a3aec3ab1d851d660fa8d8e8e9f162c414474586b63322382c21f040e365a202c4051b751a3e2a384d08c070dac135459d87623b7a2c5c59d082e0f8c2c583e51a3117b628281ae8b3b0f94693857b0ae617541f1859c8bc3104c68d45a1849e32922cec419081e382a2b3c53121bd135e2a4852087d30f9426b856707d2103c5a0456787ca1dd21f4c56709ae0f9c1f4858b0aae1564290458b87ca162a26bc3e507c62cfc6928d19167a105c26b8d1a8b17108c2078d268acf0f941f18d25081e34c227fc349221d13e60e781d106b9135e2ac85571cdd12861f283e70aa2037c238449f8892347a23bcbfd12890fd625183f4880b372425a8cd487e30e44810437ba056462a026c04d1a661064693435b86b6331c2588d2e86b712bc2568ccc85f70bec65b849d197d0bee250849f1a41013621784171a5100f601e8d03044633f201ec21f04363442013c5e122f217f2010c5cb0b9a2a52008c27d1405000e2a986ae80033fc40e980270022484c2c38003245a000426b803d17922ea4010844507e204143188f74807b074c0138011242616847a6922d000201a41158bb110c60c8477040118002009c9168011043208ac5c14011975208445c740038006009c916800103a62ea45d682190b3a484c5c14003804e48b41f2800117ae1a7c0e9822b04222fac5c7835b000617042f8400197ae00040e980110b2e48b45e0803d009a2f7422291270d421a7c2d78585106218e45ef404d800248b45eb835b0c762f7a01ec001002248b45d18bd70c4218c41ad8bdc802300045a181d3007a01340088ad50b3a484c56182131581004600081d300220bec1f28bd70d3e074c735837b0d1e1a245fa8bf706b6000c2de85f086f70f94350851d06f6144c28581d317c62f9c2ce86831db22fa217dcbd709ae0dbc1ba8f5f08ee0bec0be8f4d088e2c845248b33062a2d5a17dcb4f157e2b92026c03d07ca2f5c26b86a106f21a7c1b781d317d62f2455f859d15fa484c2c28ba9088e2e3c2dc8bed052609f44f9403d807a0bec5a58b3f06de0dd42028f4d009a11de7af817d030e0ca2026c405009a074c90985a116a5013620284450c5a179c5eb84770c7a01345f2447788ee12745a344778a1a186454d4405888a0f945eb84d70d421a7c0e984050b7216142d08477172a13e43478b8a89f3) (q (ReplayFast.packedGroup 6 0xc40ea80570b6a3714169801b06e22bac1da8b5516ae3dfc2c79068844f089c6844bb98d2635225dac03f1f29087610e8d0897472e8c6754bb3974633e25d8c181183d2e965d28d08975b08a45d64baf843e33aa5d2cff119d62e9410f8d3e975b061c68a4ba5974a3fc46754ba597463d1c67c4ba3840e34225cfc0351f792e762078d2297330d2c33e4b97833a161c87345e389e2060c2f18678972b0e147664ad986822b7a0ebc3b503ad0dce14e83728db7261c82444b989ba12e2132c00104c9184e1d286da87eb04bc56c43ef80560fd20dcc54503710d560008fcc83e70d540f941d783ae184a1b9c39d07dd0b3e1b982ce85bb0d4c16e42f580020bd25c9c54d22912e461cf87dc816f090405b4adf95be15525c4c33717112e3e0578bce97170d7c368427f84fe32d413d8da097130b1477e4b05960a1e425c2ce850cbd2e0e2978c4896ff2dfc6c0820d1ba52dfe103821f1b3d2df619d8e5881ef0e141cf853f078a03dc6f748b5870a22d25bdc383160d2de6075853896eb0e848284b73871214525b6c66b21792da61a28b2a8da713c43694b6582f6061c2694b3b870a14bc0d14b33868a3962563c3a1158d09565998c8b04aa2cec63f46db829e1b6a5b0c791228642925a9c53d0d5109fe30381c904fe09f465646f18de2405a5a7c4eb22192d1611c8ffe8f431e845a28d7d041631125a5cd4d0426359a5a3cd5f1b56093c64d4b45843a081c61c4b438a623c725a0c53120752cfe66f90e919ea082c6734b3d86ba430259dc25119012cde3438d16966b0ad46404b3384aa33a41278d0484ab09541298ce0965f0d7c192406380b6018c7344b279f962202591cf4d0af52c8614b81d701c502ee009800901752c760a783370cda0e9472f46db89c21b6a39ec73d03752c5e166834906052c56297808d18912c3e68a8d0f0d123442586c39d053a39da583c39f0552394c3d14b0584fe429257ec5e71eb52bde06f8f6895db0ee406e81c095d3051c3038fa295af0e0490c4ad3853a3b5a567c65920e92b2e2c98e9e959313ac4314ac3872214cc8018ac3035d2b1e8278e470e692b0e61689a516892b0629f87a2957b0e140458f8f1afd039e12080a101ce428255cc77b13eb393490b49cf870a2b4a4dbc6b10abd12a6296812f0951099612f826506f9269603c8037002d0c3672a835f03610b2e15a8bbf218d045e08b830d05961b940a948638a4a15523dec545075a394472687910d5203143038b668973124c29d84b88233055c0b0882c802f005c08c478f802e39823afc01723a11bfe00b8bd88dcf005c6f64645802e46ea0b3c01702cd187e00b912284eb005c13a461d802e4452309c0170c3915de00b85768c23005c30845f1802e414a2f7c0171dd9038e00b80e28793005c1e445db802e17c22e0c0170c2516ae00b90e48b47005c2f7458f802e3ff22c3c01720d5161600b8b74893b005c7d34459802e3bca1bcc0170b09006e00b801a86031abc4e7402d805a0de422c830106f21714016886286032d74016849d06f200041b383750602060c17f8ad686030c0420c8b428603163c0328375098617142d581d52426168c2cd800106ce0c042c38ad68b57075490985990b1e168e31e92268b1f0dd403284c306de170489483291d4a186491345878b0e1a2c2128bb88b0f10945ea451d9f520ca40fe44598002147422c8b688a3b0004111821716c1144e2898519225a168a24ec379005a2d1c34a8b3a88b3088c1068b84889728b44cf85e914750de60168379089600045ce8b6504422b0a225c00108962b1c10d8abc8897000410e822716d10de65a58b5d005a0dbc1b383cf06f22d74016836f06ce0f3c358851d0c72144c2378b5d0d6613c47b643798a26142c2ad86b2839716d46e2402d966e00b40e58b4a839b00041bc851d06ce142c22d8ac88397087c0008b2e805b005c5ae80010d420de428e869f06ce142c0e681d50b6a2fcc2c285d715763c7c2c385950c7209b422c844b005a072c59f8b4f00022cbc1288445136d072e285851d08b212745e6858f1e42072c2248af68b1f00045b6821d15951276285851d08b2109c211849d17c6061c56a449d888a2ae40e5c0011e422714128825315d100b60008b65175e2eb45cf8bb11766072c01685db088a0f6c2d486450e621bfc2c783f5084e2c5c0c08ac288972d742eb8639243907365ae86a106f20dbc22581cd0b6611b431c878e839b16cc28e850b039a3cec55d8f1f08b216ac5d28bad173e2ec42228423093a2a122d5c37906de0a4c2d985d50b0e00041b3826d0a16147479d84590b5601647578f210c3e00043738b7b040e2e4a373c0010dce09f410387bd16f22db422289fa8dcf2e445c48aed08461d7a30fc00116e6081c5c545ab86f20dbc1498afd0b56187c2118427159d187e560800116c21ef413e89f48b57000430f8b7a839b48ac37385b300020de41b38f3b15763c7c2ea826d0b0e2c144d28b7b16c22de45bf8b2316da2df413e85ab0bb6013c1ed81cc934b142c28e845906ea0dbc1978207172e2e445c48251088a19ac4d24b058a16147422c837506de0cbc5c18bad17662e7c5938445062a295a57ecb8904222b2a225c44b16b92b06103821d1581112e22585d695e719644e54add8ada19e256bc60516a62b3681f8a2690970474738835f035d) (ReplayFast.packedGroup 6 0x1494293882a89eb13d4845876a81a3035c0684435a1b210d4068c0d100351dae59e881489eb0dec29d8a8b0fda20ec3e28fb90a4a1b2c40187f7070e43b440584f5102a0ad48f444f581660ecc2f841c18772038c0e0443581ae434a1bdc35910890be60fa82f886b31efc1bd843506b214b43ec883f0dde13d21acc435107e0dec270876b06b22baa3dcc7c90dfb065c3b5437f874e19cc582437b886a20d41bd881f06fe1f9a27ac8270fda0dfe1d687b886f70dec37e837f101d0dee1bf880f06f613d2402c5c90d2d13d6402819507ba209c3f684e709ea1daa1bdc8050cd20ecc1bd8024900b10d441a476b87c20f741ef85410cd21daa21ac4f108691f8e0628b66886b10d43dfc37f102910d6413880507b61efc22084350d5a172440384ed107510d669c8d251d7e0fe46a08035086a30823dfc5610d5a1efc78186ad1036172440387e31035201e1ed83dd173920162b086ad10910dfe1bf882707421ee441f437f86fe13c478148018d622d0a1bfc37f10651f8e276882a8fab00ec72d41bb83761f462588b1a8f7f3c0c41747b989ce2baa1bfc82706fe1f543dc8b3d212620fa3dcc47f0f890dfe3ea87bf09da1f8c3dc854b1cba20141d0837f06762c5477a87d08fc713b4270909310411efe3ea881f0fc61efc273909310691f8e23f881e8fab1f5441d880707be0f843f181970a56151438e873909da45fc85f8800900f1f8c40384ed0fa11f8e27687e2900f14ac1bf854516a91f5641d8b3d0a560dfc41f87ed206e15142998b550fb1163e0a38af686ff0dfc3ea430b8616163a3f4c67d00491f5626d84f10faa152c72e867d004a2cf433588068fab2cf43f444f787f20fdc004920e86ff15140cb83a109b611041ed83e107ba0f7c27b853316ae1c7439c8761172e129c09284f10f0e06bc7fa837f1a320f0c1e2820f00ca33ca27bc4f70a5e14ac3e944f78a8a065c1f083df0e3a13dc39c87610f562c6c26d83db07c22cf42788b970faa12943438734973b346c6998f3f1a4d2e5e26d84f1167a20d25bfc1370c392d5e295883a96ab0e141cf819707c20f7c38d871d03761cfc37481470fea068c1988f6096970b048284b3d87422baa254c6590951163e33e858e95d70f841ee8aea960b44fc8274aeb8cd2413c2a0913e95871c3484446fd8dde1f621eac6ad07a906ee0cb83e107be140c37e81ba957f14cc2ad49a59ca21bec39c87b10fea1a3483d44f5934a13d2545c54307c20f7433484b7134b3a543d69216915f1ef439c47058e0a2d2a17ac25d05e9212e29c88be85230a44438483d874208e41c18b3c905b37dc63c82151b3d1e66120836105a609b473e803900351e367288e4d160913de1ef83e10e1908fe0e7824d047d13d627b84f50cd212da2c4c05f0ee1111e223858882cf152c0b38ec8802f154421d85350bde1e341b783671d92005c0d7478d8332212c29047738bf23a3a0d8c39703611d7e1078c3283a715247a9406f83a601ba3a8c1d3172d1d260e989a48233074c08c46ef83a62b0a373c1d310791b8e0e987988dab074c416401783a6005a367c1d30ddd192e0e9864a8c8b074c3af462583a61b9a30fc1d30c89059e0e981668c3b074c30f427583a609d2308c1d30c3915de0e985768bff074c30845f183a617c22f7c1d30bdd038e0e980e28bb7074c2ed45c183a617022d5c1d30b55168e0e985a28b0f074c2c343c983a60f221bcc1d306f1006e0e9801a8afb18943168dcc8aeb06ac0d6835f03ab141476441d38afa15d40ea81d30baa3b522f6c5531fc50a261d582888b1f19b401245898bfe321224fc33f165512760568fb0888f17fc24f43f38f1a36346b0820b18a10f665bf8cec849f39347288545049e06ea1aac66b00490bf63348024849f417c58d42279e9a329a10ec1e50f1d011602580771ef100960128d3f174a348c212804480af17b476440459a12011460f8025045634fa022c0251a7e0114675821f1a11011602280251a7e2e946848229175a345469b83d902f606041ad82fb09aa2a2a022c0251a7e34245d68d091a6e08740228cf900ca12ac79b805703aa2e9469180251a7e16245aa8b571e9a143418583b500ea059440e80e1199a134c655804b092e1b8c00d8cc10b1e1dca10ec0251a7e00cc5d7409985a642ca037c03102ea006c08e84d2808b009469f82131a1100960128cf9174601bc60f80451a6e061c0128cf901323452022c04519823fb410e40459fae34bc022802519f22e946918dfb0ea23a6c55f8f9a843b345417e8bb8808b01146758597043a3f54697421d974a2e7204cc20f1a1101be0128cf904223422022cbb3004b009460f806f008a089a037cc1f020a3422022c025183e3cbc6668045174a348c213821d198200ac2da806f0d9e3a6c1f98bbc804b2e94691821d198200ac5aa835519d612744578d091956323c5d28d23088e093c04c86d504361d2468a8025030e108c69b48af893a323c5aa835519d6015c575821d198234245d28d23020603844578d37030e086c68a48af884622ba24ec02f093a041c7bf449d805e015c57585b51b8a0ed410e8bb11f0612725decf1f1a912ec65aa835519d63cbc68a821b1a112afe22284471a8a2afc647421d977a2ec45de8fed043a33aa5decbbd183e089e1138d14977b05d402b8aeb0b6a37141da8fdd0652))) (q (q (ReplayFast.packedGroup 6 0xe041a0917f0036325439c81630c0e3944726879116360314332837e8dcb00a40a883ad0a7e154c35986051a96153436f84db219615548868ec30dea03143c186650c0e051c3a08f57097a199459b868716ca461c1a846df8d9647fc69c41518d96120c5384133a1ba291a021c4eb12cd00a63e6880d0d9606842a984ab1036256409f8af5213e1acc66180a10036010c0b18ccf022a054437286df026600a40158ced0e9a349240dc6cb12d645fc39f87371d6e120c4b9413b8d9646dc86a839921ae057c2a7880d0276398c09f909f0a0e02841ed801b09b6017c89a910c8fe30cf482147db881613523ecc159003516ae32c816fa0f219ac19b9026828704ec0a186110bde05bc2d584590fb11f3640680e5a1aa0da486b815f01ca18745bf90b28f7f0ec445847bda262421a3dcc4ed0cb21a72288c01508190b7638882dc83c33b2c57740b18162006a0efc1df03c21b0a250c7371591054e0a983098612001a0ebc3a10a522af205bc8bd016e075c15889cc83af075c1c7826106a9075e05b88bd057629f20e0d14f0fb503de3358a4281c719ac52f4057877209041cb880d00ae070407182750a22395202bc155026e015a05bc1d7094202dc3cb834b06a902de25081d7016e22f453e80f712fe27343dc8a0715261fc423f8a9e8f7315145bd40f781ee075a250cab1117a122c54941d7816e273445e8aaf03ae1efc3de892d21a21ba47288e4d0f720ec43e6897f0f22031430c829706e241e42508a608f73273449690d10dd239445038ac10f7225fa3dec1d707ce0d523dcd0ed06a9075e55780b7139a29f41d0913b0e7e1cdc75b8aa8816f02dc0eb838f0f721ab41e983548f73075c1c78ab10f72426c74087b5208e2e64530866b0b9637448b28abb1e5216d42bd41d7816e22f453e87bd1036281c076892d0e8625fc5ba87f1153d03b61e4880d002a186407681d72155206e07b897f0a8a2edc7288739104242fc8bf8a348f7b29f405b88bd15621ee41d0881b125a0e145a583c5153e1ce40e387bd12fd206e3658485153d1ee605b88bd0f7203de8158354816f22f455787bf016e03dc1d882410f9a25fc29e91831035209e1c481a481ef02dc55788bd140e03dc4bf853f1582394440dc77b15922aa207bc38f076609847258a61146a14f482040b78f7e2abc45e8a7d10361d0c4bf8483153e02dc49680f7108d206e40d8a7c904324b41c28b069037281c1ce8aaf10362a7c365892d0a520e1429e881fa3ca3b3240dcaaf090622f23dfcaaf0f7e22f240ac5711ecd05ce02a8172902340348aa480f8cfa1fdc01245c1863a1702406c3972351202e05085070c3a09d4091473196a23d8a361c6c30e61028e33589a8802f15440598535002e3da4051830c900f08b461d4803a32a465a3fbc66b13c5100e09e80b108051fc61d088af078a44ec1c289cd016e24b205cc0b90b810dce2f483728fdb1a7c75c47e78246006a3f0cb8516cd08fe16086b11a1505a60b4823e808b05a4022465582d21952362c1690d89001e0b480068e6305a4398456b82d215aa361c1690d8517065b190611d6503a61dc819b0bf20e4c12086171fb22eec57380b50b8203a459047d9887e446a3ebc60719291f4e16290428f9b120c7b78a9e8f933fcc1aac35514c11f16423810301ed1efe2468ab08f7325fc503907715611e4e8ad877a82cf14cc80181af006e0edc0b380790f251e662ed879883ab050c731909f027e141c050827503aa0da4091861c8f6f07d419c82a31ae9140e1d082ab1c922dba051c0a304e910d68ab86eb0efa2b22189c3ad032e394472683130e5d0f8635683f086ab19f41aa43df8dc6469a1eececb1aa10dee2cf83f68377136c3b5416983760dec29e81690a520f841ef90e3032a3eb426d86f70f560f745988435214a1e447fd8b1b0c0e1ee20ddc5030f6e0dec29e81690a520f841ef90e3032a3eb426d86f70f561f8485281bb0f223fec58d860710221ee606281470cca1daa3dbc37b0a7a05a429483e107be438c0ca8fad0e761eac3dc45038a060dec29e81690a520f841ef90e3032a3eb439d87ab0f6e1ee61c283a1241a1a341e147b786f61edc244880c8a070dec29e81690a520f841ef90e30a061bcc3d5855115ee037c36883990d52181c23a843f04ea01cc0858085014e48146bf87f08a0705a41bd8529032a0f841ef853d0a0513d60428afc82d30dec27a81688ed743345c046fd8816482227ac4eb107510d627587e687bb13941ee41bb87c20f7c0cb902303750f76275883483770eb40dd43db80f2062c7f0802f00350d6609f8af5213e1b8c0b18071031506d60da90d7027a04dc068401781ca005a0dac15f21aa435c2ba836906be035c0d791b30dc505a60da837b06b220fc41d852502d21fb4598881486b30dec1de853d06b20f841ef883b0a4a3eb43598b5886ff102c7ab416987c20f7c0cb853f1f5904ee24b816902763e120dac3db036a1f241bf90ed0f9906d61ed83dd036a1ee21eec3db06b21f5c29287d287b713d41ed843486ff15041f083dd06fd10d61ac87c51066120c422416182ae058437143db89ea1bf41ac83db236e21121edc35907b60f841ee876b024a04f409b87ed108a20ec21a84a710161d843b4867321451dae3f687bf014a026c3b547bf971606aa3b5c27515ed1bf627a837b0dfa) (ReplayFast.packedGroup 6 0x2de6339910c96eb181c7b24aed8c2a190206ec0dd228a2bb25aec67d05f92d6e3348ff896b30e0c1c0899685070acc141425b8bd20adc12d435787060e04439425b870639dc1ab825a96af154c8c04b558256049c0224b4b876a37aa59ec0e12155093e000824e966f0e0c4614b2981c218648554b2381c2186407a4b21821a043c01780c0850f0e8c0fa8286960b0cf417c4aff8bfe18fa12dcb6b012e096a57ec29b050521de23d848310ed2bae1d591b095a7437452b4a8ba1ba26aa4f7c08f23cd26a62fb8baa90a317a449f47898f12023404788d28f131e244284975870627124b6c975090e25b2490c921090e24624c2c19d23410f7e00683de8e6304f45bf42e380560b8a160c73101e60b02185c4ab0615163600180b687df16341f7473d873e1cf2373c3930dcd227e1c2892290fb14a41c28ade837714fc3d586f70efa2c6c8528ffb0f2215543328607028e03140dd46f184721bc213dc27b1b191f6619d90790f77391c3ccc38315a51dce2c3810c8de30e2c0ca82c50de11cc639889ef05722612398c2ad053e26ca186ce5506d61f6418642c1858221f415a898c8c130ec412086fd241220bc88f424f8482093a014c2410f322f2a001c029071e09840018b310a7a20ac2a68ec70aaa1dec7288e4d10de1a9444f4031806600c22cecb391c5500c6018883121e10c7e399854d0a1a3d5418f84d88ae718243ae44959182429c437407f8e9a2ca413640038052000c823807e85ab08ac1088d9e80ff000c014838f05aa45d43dd805300fe441c3ba915c85ab000c8c4427f8b0615ca0e4c27f039105ae34f85db15cd03d6320863f08e6164454540b582d6135203fc07f1351000e014838f092a090484d80f500061dcc2fc80b50e6209b2127c1f905aa011c1be40f5892a03d43da802881eb00a424a80f50aa6093c2ce479983de18dc136424f871e3a0484d82410762093c2a686af0c3215ec7a68bc709b205fc267459d9d4e16742dd8dc5180103d600f80f50bce2bfa16ac2d503f61e6255dc65912f92a362c89158950f14147954a5f86e2048c22c44958a9a00a43dd8495071e154c3578b79189a2cc478291d900ba017c02d88250c722d4452f84430ac6338c0c28f8c94bf18ec31c8b5104de2f4c77c49e38ae23a1a4efc4ef21b91eee014838f18021534061802f00ea004c02a80590cbe39a43d287bb22f5125659890fc82d7125433d409982d6026207ccca91a0e03e460e49a99e0a09aa382c7051aaa35e41068dc091df458c138475f8ebe30fa416c0351df5201e416880718a208646c648ad84820e3c8258e8e848f15b412348358a36093a417c46d16451f6e5438d350946346a399cea5215a415c0fe90b71fcd14668308ea8885b131473442739e0a016c3ed424f8a3246441be4029805222ac4d48029a3da10b40148b5d16b61ccc4ef41039d8e20d2014c24f11de136c014810321f610b445685f904e614f44178555018a1dec7df8e4d0c0e4294437427395ea0e4c86a90d706d609cc2f748ad820622dc23d88b2849f22b447784db0052040c87d842d0a9a10ec4ef90db0a7a15543bd834910de0e7c864850d049d277e47784db0052040c87d883491df47b469c81031d8d22be24189768207040c3fd44fd89fa2b2230bd07914b5040e2a986b30c2e14a439d86eb0206481230bc02911de297c457877b085a15344ef89e30c32185c7a98fb7151710242ea49e393c623c24efc553108639344ef86b716b61ccc8ea89f3a09a4422477ca5f115e1e0c3a0877b1c9a10b401488ef01d2475482689f293bf277c4984a5f805233ba477c5530052071c4778f3293e7483433288f105520d4419890dd2012242a477c2c1055223ba4f1c77b1ca22b0446849df8b1623c2457c0291d6e24a22b3c2a90acd22a62758ade912f14a42928910907f04bc4e7442d885a00a48ea8897107e3b1c577442d8052475421688af1d8e475a216c42d0e8600a445489a9891229aa454c5530d66181488b88a90682352c32c87c1125122a68ea8901070a277429e83a105523b3244bc48914d625c43e2891c9113394472686a58f221a94852442d805210b487d8ec7111220fc437853f0aa9222621680291e9222cc457873b090e225c44488a9073a45aa457c6eb10be22ec8ab8898911f1194260446390ae455c447442d88c618146a5848d0912289432c8a8c88431084216841313e510b6694842d1829108668c8d1d0842304a424cff104dd211e1af8fc68207040c6854845833a44f241fc86f0f061d04455839f22d622622fdcf11144104ee1d0877b1e1a1e0a014c13b0aa61acc01486cb23b63b1c86b853d0aaa1dec7288e4d10de2c6c8528ffb0cca181c0a388350bf60d2440e832b0a1a3d5a41dc5071fb520d686e88a4827703142a986b3005204ec2fd48339d6e22ea09dc0290d96476c763813b105f14f42aa877b1ca21e4443745fb8c0a3ba46a545f38bf617cc1bc482b8a4a22ea403c807105920861d083ab13bd206e23592088fb3142404147cda1ba28523abc46b09b11b9623c92088dbf02840a8437f8702463a0d8c7830e8245aa0a8c1630fb102c605080b0805300a429f86cb0aa620340a88e6315ea427c35991b70a0a1424050801b08161b7c86484db0ead05464068397005214fc36581510dca148c2928527036206bc51480a1026e)) (q (ReplayFast.packedGroup 6 0x20cc29185291cc623c2327c94112920e844198525128d05a60ae84ab129614fc4f8839f0c9e23c42948385172a21f42aa90cb0dea1dec3be804b0dd639149028115004601dc7618169022d193e1cf853f15ea04fc327909f130e2f7c04d80a50dc6263c0a88071070606241988ade8c9f000c445898f07060ad45ef8662876f14a41db4153871635fc04381a30046054a30ecab90ea5177e2758a0482d3177c0b445a780460112160c383056e149433141c385823cca0aec1c302ba169c4ea8b310bcb43b440745a7a25e27c21dbc52511d5070e1db86c70386057451043b7876e070c44c44ff8c9e0b621dbc1c30912289a0eac2091f8243d20e1c15d03861b1c2d3909315ee051c07b83ab0a7a1a9c3d687291d2a07542f28b05148107565828a4281ef19a407b41c382ba07541db8b3103850ede0ea852907560edc0018be6876f0edc27f80b70cd2154472e867d113621c475587de89ff21d411c83ab21ae436c062889b20f221c484887ae876f07541d583b709fe16321dbc3ab03aa0edc05b84ff8a5220ca1dbc15f03aa154c43883b70d661ccc66c861d1b0207d452043b782be0edc86c834923e213fa30ec3ab0a7a14a43998d810c3a0c545a7461d934213ac86741d5a25e07521efc4eb1221075648b81d5027e2e1c2828e5d0aa61acc1ef851f96ba02da1efd09f1f7202f409f8b870a0a397486b80e51e4200e443881fd188d070e05b84e50a522d6a0aec1c307be147c4eb85270c3a424c0ae461d878e276228fc5ed02b90f7e0e1815d0f8214a428f415b89ca2d6a0aac0df0aa21b4457b835f02aa056c37183df061a18723e0c3bd01be424c6ae8af702aa056c08587730dc63c6c47e8b7d11e5147e1c2839d0216021490286eb0e760a8c1e2410b8da20dac57b810b20d22f520f2c0af0bf2147c5c741c382ba070c2d39093101d070e0ae85a70bda070c06b909303ca15ac46f88d721e619a419d87ad0e522bdc0a382f883cb0e0c3ec8baf1211070e0e1867d004a19ac3348a55161a15ac05141c383ca070a2d3c3b7059a0d242d341c3838643540af8be302820da41af85eb09b60cc43e04be58cd2038a301c383053a44ca0f2c3930386435405381e50c0517b684980df0aa22bdc0ad85ec81af398c84f80a50136035a5f1c1c30282070c0af8073031517b632f8e851e8905762f6815d111517b60ae85ed0b1a13941d08669221a2f7e2928a048bdb263c15a85ec878f2f94903415d82ba22640ae83c717c616321e3c15d17be05744808529078e267a5f2cbe50ef5213e87d8b951d9a0e0c4274bed89ca02da5f4c02f1e1d2f9e05b8833a40e45bc3bd415d82ba2f9c7dc90ed23b6040a0aecbe7073a217c419858d0a76139443e833102b920ce4408caf0e7e1cdc4194be7855217b61de85ec97cb39343f746738ce62c6480885e496fb0a8c5be4be385520e745f18bdf12012f8e29d8b9509ba28ca0aed0fb0b1a0e740ae910d09c622ca0aec6650ce605744524be1963222825efc483002e28b25eec10123aa3b325edc53d05520e741c18caf1d9a1ce424184dd1c9a2c645294b958a522e523f3c07303021f9a5ecc6af146d205640a849a844b055c8bb4219876a3e7a105c20b185635c410c8d4e841b29fc629420b841608341128c38841736741058c7497af2f5c5ec8221044631c25eccc4f044a37c25ebcd5f1ada08b46144a7f884610bc2188c54941346546fe47b98486006a28ec51d06491b3636682bd05462822366c9ed054e29fa2bbc0e10aee0a52312c54d02a21362033caf500ce01c42c34067813a2bd40a8873300ce161a13ac6cd0f71070e86b8af501a1035e13a85070a0a3b240e1836901ae0344312812297ab01cc13a45eb83da062204ac5eb01290f8e30c83e297a7034c8704b2f86c22cba1aec35d0e4e1fc239ad14f0e692f462768a68907f14b441f4799908a1b52140c38705021e625e7cf131f8204225e4caeb0f552f1e6d490071aa52efe126872e89eb453427a82568db70454096804482a704a40a941b79f5e3b140db46c38cd2409c87946678cfa29740124095812a1b0a08bc1971c9a1cbc58d8667022d1b1612086da8cab0d2438c456b977e037c053807302110ba6362856b0caa0b2417440dd848203725e2c0ab072e06ac09b880d0b0a2f06084824301b6006a5dfc6d115ee0dac0aa815b04ea161c8344b9d8742468a3e3c38517390bae1c490150cb20baa3b3d0150ece0fd206ec7c7077203725dec07100351c66166871880cf036c0334bb98272050400d43538bae340a121c24320d10c6618c83530e7907460e781d10e5d1b061fa8767202d001e360800680c72bdc06f806317673d947428e689763161c7e78110975f0a8c5994805a42e19a427387ad0d92201238dc1970a861384249871a975b14ac5674b8b8cd60cdc5c582c520612eae2c48474974b1ce43fd467f8b6219fc2ea4b83868a2e0a5d1c3a10dd21bac3c68f80970714bc1d08b830126022439a89cf0e7239447268b81a1e62e02561c49315850a061408738973b455c19f8f50907b0a7419982c510792e5e82e917e971b2e3483d4b8b87123ffa5c2c2ab1a152e067fd879116360454066866b02a5070633581c085e70bcc8aa48318c66350212fc25f10612dfe122801a8fe70a6c89942c185821fca38dd0630e352dee1b883630605) (ReplayFast.packedGroup 6 0x8565c887390a9a1224444891883c33fec0228790836713ac46e40618aaa1234407404380c2010c84d845080c3010c030909b1155018602180610366078484d91ef0265078609f8395059a0d240f641b3808606cc29f909b122e433c4da41b3838e06cc7dc88ae8367071c46887c3127d010e0218ec703c1010e10a81e10086018427281b3016d0b2e2778a8e83672bd429f839f09b62cdc5c887391ca2390c0de8147018a47fc0d98b71003601643d2421583c2071c43341e183c2010c793821483c3010c09f8395077a01840e391c103c20cc467882cd03d9010e1658ec70596010c3e2904c80870b2c0e38875077a0d1402142cb859643ec1f98215868a08521f9c1c710dd0b2e165853f073e0aec5ee42cb8a7a0ef40e391c110ea09161d088ea845b27bc465893a80c301841a68331038e08b426d8245027e062c0a3886708a214fc39e8383166d0916165822d00c20d34198855307e622ac1228fe287e714fc26d810123d61cf439d81470dd6062c0928e4520990b2e1168061069a0cc40e38875008735bc02189d90596470a116c06106920d3419881c70aa608b429f83f31cc6148c2aa82150d66308444e806d11550fce116853f00c20d241a6833123aa15543c1874123d643748e9422d80c20d3419881c7238225ac0f0c7df03c20d4210ac53f0aaa1e0c3a0839f15be1fe489040618aa61c6410a81930282064469c8c211a2e0fcc4ae822d00c125760b28bec8e33452c35942219e9a27cc1014215a2961c642a986b31842345c1108189042a08b467d806180c23502110c141045a08846a08fd119d91c668a5871909b6071c8ea85530d66342c8e0853f0f26155244ec77b0f0639343a0907912ba268c51e8b911139295608a82e387de3a84171443d9632296a122c2b1057613ac4d640d3a1f2241a041c24501a610f404f808293e716fc26a49e5a1d6043a4efc6d508b91be637c877c92eb106c70d42d5a2220b5488e8dd280c3018475d481f89562d72403cb7f223d0fce4038fd107e518be1c585290345188e311862f0c4e18a4713462f9c5e18bc71447c9a106241a05ac0b509a1085e0a78cdc82b71f7c0ad41c38a4a20ca081ca6b01d7121c541406783861f240e182170ea605743cd80eb02061dd47f98067069a3fcc0528527103e257e59b8a8a903f14fc11c881f16d60e2c37486eb06261df45648a5a903f149c4f941038a4e120c7f981028f733a5c5b540eb9fe61ee2033caf501d601cc03880668f73149c40f479b83860d342a99112842f070c1a687530f72085c3cd80a51fe6257c8ef8b8715a5257e725836b06d20d34052877515ea0ea41c68a5523aa227c0628b5f09b6449436a80eb20d22ee40f6489f821e043403886d48f371d4c3dc889f12be477c3cd495f9cc6148c3cdc8b723fe1e6a44fcfb923aa000c2a6895f113e06ec3758b3721a23b1a4afd1d510be41343cd4217842e070a052caf5027e427c04d80a50dc605440388188913f14fc57d85548f73070c0ae87b8907301cc5de47b98f7220e44418ff312be46d486e4839869a2bd41c682170eea0f3c1b580eb00e601c400d86d520d1207e4b189df12e1085e1a6838d0aa61abc1e98d170e66175c67d82171a811d263a481908f7325dc7dc8875000621bc49f88d121a21bac43391d68387070c05b875302ba1ee45c2897f0a7e207c4968385073a149c8f2874e903f261c4e6839d0a4e0e0c14e881e8f73070c4f28a9e80cf019c3dc41c3960a2e143a981c30aa6227c4ba86b30a4e2d3c275904d10722e0a5a7c3a916be031407a86070eb925d65ad8af5169e149c24191211d8e0aaa44fcb05170a1d4c4f289750ea62e1c8ef889f05552e1e27584ef150925d65ad813f075214fc57a8975236e2c1c45b8359213e136c3718adf00e2058c1988188970b27945388b7d88f629aa5adc9870b192c160ae89e516092d3e731909f0dc6036c2058e68960b25dc503c47b12e1279650389e50ea62c147dc83a90a7e2aa449684eb068a21f2582ca0714f9146611c829b211d127629a849d015a1462503c9e503861d4c5828fb9140e15345be8b5b0d4a1ecc3a08b4e96fb475408082aa96b7394439c8b4f995e2cde27589ca960b27942a6853f23de2bec228855495f722243bd4ab1959229e252ac36b06be40bc2c649e583861d4c0ae8a0710ce2792503c1e50b1927967dc896b0a7a0e745ee829d127d2766275893c91d73b345ca8b3690eb14a429288cc8fbf14944be4373815e09ba155c3a90e9d070e3a987df03860dcc47582ab10ea275e2758aac90eb0ea4498852910e90aae155848722150aae15583a90a7e2e544eac487123923ae541845111d5252606a847091d71d4c48b85290ae5226e275892690eb0e143a7480f8a5224c23efc15d0ea625ac4c185530d722e121b9c98706e51f062a690b086e71f0453e909f1f72021455889cd06e62a7a3e0c5530d722bd484f86e300e230842eb8d0b045635020e1c553016e000c0e1475382d227720a9c04b02a51c9629486db9572481a0b0c2cd072a04fc84f81610bd5177e294839f0a7e1dec3be8e510dd6390c0de8e450db648120b4c15d02d2252c29f8ff313ca41e43d88737159228122d3d0dd13c905a62ef8168829314fc7288afb1c8606f462489cf0292169a327c6e90d1a1c920b4c15d02d2193c4f88a07073e))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc14e82390e721cec45a872f1c9a1c4417086a916ea13d212bd1490a9a4462126c0170ce60912065c0cb002e077c6b782850c9e25ba0efc04301df254c274894e8197005c065801710ea12840ef893d01de455a0efc87509420a14126897a819721d421a4095802e010c26d86d123be0fa404a86ed0a7e15543be86eb0fb102561f486d123be136c00b8043121e23d446c87cf118e0e1c0cb853f0aaa1dec3be87110eca239c11c83a90dea2d7c02580cb0eba1e348cd860d0c160b2416381df04b2025412b476587d21b4426d91df002e231c1d68ec30c0e1d9459e47d98f8626b43e4d15713251f0e5b5862f14da04bc50c43e98da2477c26d87c30a7e0e7c2aa87830e8245ac1f447c38da2136c00b824523be136c30146f3850a14f44b985550f061bcc5b5893c8ecb2c841da8bd28de3231c376c94d050a259a368c4db002e1b4444b853d0aaa1dec3be8e4d0dd6001c1ce90a5075a181c1898575a2ae29e2189c8971f7e15d2003ce4d1ca2225c0798043129a286c47a89930ffa42943c88ffb0c5e35fc1c58607022a04b40228fbf0472287418980068da3136c1f4867323aa12e2351c73922d519ce00b866f90ea180e1c085ed8a7a0e8456c43e989b6005c122853f07be14a41f443df873e14fc02188fb11aa1494431838302761d3c56f83df0ef509160218875048a24d22bac833122513f64a2892489730e7c29f838115b11286461824d119d0fa62aa877d0dd60fa221ac04312ae093449a42c1808623fc47d88d5058223121f4c6a324090f7e3a9833122b623ca1cec8c722ae259a154c145033a3cf214cc853128a215a10cce470fb9042e1ce829d1729005e14c8219038e057400b83b3166202dc2a890ed1d92051c01ccb8914b5005e10c81c702160a6445d80430c0a05742a986b3002e02dc0af8038802f086400b81c7140a057402190ed07be26b44d38f19055212e21efd1b717b629e210cc2990216010c2a98017038e057410c80b71662057c30286b30073039409e857500723c521edc00d027a0f6c2ba421982ba1374876821909060d664ff866f14ad08664528b190f5a1b2410c4017802e042a14cc15502150a168ab86eb0efa13ac27e84a884331964142410b84320a641ac8b3102160f7c2448a6687bf075c24489b88217071c1ac8b310432042c442887b114e0eac14e853d1d8e213a1acc2990432042c1ac80b721da0f7c18589a687bf14f41f44359838e057414c81950432042c44288bd0f8621ea14cc21902162174244891a84330a6429e843504310a66876829906b22cc448183df23e90d662a88299038e1494085853d06b20ecc8e28ec90aaa051c3bd8e4d0ed202dc58c87c886b3149448180b7104213745bc42998aa2397429e81c702ba0e841c083bd02160a6461783c509421cfa14cc3a10a4a14f414c84e910b10a661c083bd1d9a2b7c617833310a9042e6ae8299038e042c3639093032a05742f6835914b2271c500883d14e50d660ca83590c06269c4f08b0d14a5180e58c8e4706fd0a660e3815d0216357448382992126249214ccb190f661d041bf8602821714940e3815d0216455c1c486eb0e7617b414c917302b9042e36381c721263574085891311da237c3ec890886b3071c6ae89e914820d6487f46038d8e244225cc33317390a663638043053212e40e386d1212635741cc8a6f135e27ac3788a42897305747a48a1c8533065429d84dd092608640978d5d15ee051c3398a3f1342405c37486ed0e3a1d9414c410b8432037c3688af70732051c25c870f0216021433988d711ca240c0ee8602897339343b48b530972181c7d047c3a1da22845e48be0850b0cdc142466f8cb20cdc3614359935a2bac5204219838e057206cc083113e03640b4c6d520fe006a0a5c14f0ce5001e1d486f502962d7c06580071ff1010e16d804302ba019c29d82190fbe12ac88c81690aa9086610c8f2723a90d5606486be82d31dec72690f302d1001e337800684330b6c021806702d204ce1d48832822f1dec7268963163225fa021c1170086398c2828509210a045c0218133038e04fc524896d0902260a099c117008604cc2808e628267045c099821917da0d540b0c34902c10d562728354843304cc26d811706b2010a099c117026614fc38c855512be08643bd4133a13604cc793839f070614fc2aa8adf0f86205c3bd41338a7e47bc2aa877b1ca20eb48868ffb0cca051c40e81328f870e0c29f85550cc604ec15b8a648e3314944e546dd8db626ba327c4e9090e25ea2efc39f16d6193c59541cf8f8a0e7c1c585290a7e065c2aa877d09f2177a0a4c5290f8a0e7c0a481cf0625033e3e28529073e14fc15b921f116a1ce439d8e510dd6390c0de8d7f009604540488087026a033c36b86dc84330b341a4821882a714942758152822f071c08b893f022e4754471909b136a35dc59b839f0a7e155456f877b07e704ec198915b1355045e08b911723aa071c84d896b048b0abc122424d856e091629e8244822f445c8ea81172136245c0a9c383055e198a003c53f0aaa1df43bd81970dea2d7c27c872f0096001a08bd1d5222e426c08b815314f1045e29f85550efa1bac6bf838b0ef6394416d839f0cc6432c43e8e43049a012c726904f022d054e84d853f0aaa1df4375877b1c9a394440983ad21ba3fec3c8904f02a5) (q (ReplayFast.packedGroup 6 0x1cec657894a8277010c4ac410b8dd6455c4be40ef92ae162c3a9408781c20012030c005018a010c03080ef0a7e0e7c0de8e510e72021c1c18b910fea0d0442940ef802e230c030884d07421f7439f87371d6e2332030c00501de14fc062839f037a394439c804301c20184043d16b11a90186657917f0ea50016043852900c2005c0218005126e264c09d810b037504ee29486dc800b005c030853d010e14a4002813b0292054e86390cf0dd606ec5f64149802e00140308087027614a40218725016e06ec45386eb08c504ee434848912c9042e37591571359021e48b806180c2021c3e28017000a075c8e083a10f8a010c49a88b5025e24f2043c0050216021c43b8878810f0014085813b00c2010c0438529112205245b5410b82760184002804302a621cc085887a829314fc37486eb1ca239343be81bb1c8648340a4855482a714a41c282af073e198c1e287391ca239344448e43241a15340a4c4b11179021e157839f0a7e0e1429481950cc622d41e280870256049c39c873b1ca207443758e43037a0114902413b80c2001409d4061800a005c0308149017e054c0d1848311b5068e24191df0349054e461822d16690526030800510b611ec42c4061834614fc0a48005008601840d988d507022c1c4698b9302a506ce03081a30a7e0524002838317222c1c39c8e4d036622242a6815283671d4c5c987ef016d069615a853f07060e7c7668b910e7239447218e4d241a08540d240618292018424688e080c3068c29f814917221cfc39b904d00c1069625880b68347005c4618043118a0524002853d07421f7439c8e4d0d52181c7df8153928a02da0a4c017000a213429f804306ae214c14c80b706821f5c7df413b802e010c096c865050a21aa094c6e922ae22ea066c341115102562778a22812314fc29485550ae61dec7288ffb0efa1bac294838b0c5e35fc04881151ca2065c1d681d103c1001e0b186fc800b0014228800514f200140038043019e14fc44b85550efa1bac066877b1c9a394404a83ad1ff6429488681470c0e19943b5904f1225001e00280cf0a7e225c2aa877d0dd604a48ab8005019e14fc44b85550efa1bac3bd8017000d04a629f88970aaa1dec72683ad214a181c18940cf802e010c37840cd8f861f22065c7d11ff5001606580cf0252001406683850a520e7c29f8341166e2b7a085c529025e0cfc4e740cd870a14a41cf8043133203343a984eb0e9d0336021899909d60e14294839f0a7e010c43e855506621dec09d915b13210016094839f02160a140968005010e033407985df073e054a066c49f13f500160968621073e03cc2208087128a45ac27780050e71021e0a483850a520e7c29f8197195e0a745d18739116a06947288e4d03a204ac09380871c8606f435384b1019a0c247a04149832e20f40a441538d4609dc310839f0a7e39447268e430d4e12c4277800482930e141bf81490e7104b61c28529073e14fc0cb8b9510fa15543bd877d0dd6068c0d282df177d042e0948043146613ac0854005870a39440a48004821714fc08581ce825304a4096891f08f6246a096c53f02a604b456441538252010c47c847b11ed04a61cf812902a614943518e4d073e14fc4a286a9227224920a9c15302520e7c29f855503661a8c1cf853f1ca2393472186a70d4a12c42a68924836714fc0a98ac8800b0e7c29f8e43000a06f20a9c129025b0e7c0d841298a7e010c47d81291ca239341ef84dd0d4a153447e41298ef62b22067c0cb019e477c094812d02a606cc4e1847b137506ce0d98481137d06ce1cf812f057a22d20a9c0cb019e477c094812d073e054c0d9849f153506ce09491df050a04b20a9c12d073e096c15b88b5090e04bc542412d808604b44cb8481133904b629f80430366155409684eb146104b612d8487144504a68ef81290972226c24089208253010c47f848111f1033e065809502a6077c0678129050a27241cf812d0e721f92096c39f0a7e39447268e43241a1aa425886071f7e271a094c0cb02a602540ef80cf02520e141cf853f032e03cc096824504b2280a122c837070a14a41cf853f04ee208c39c873b1ca21bac72181bd03462d540d2412d8196054c04a80cf070a14a41cf853f032e03cc2c082b70e721cec45a8e510dd604ac0938e43037a069427c8503008904a6220839f0a7e03cc8ab812f09ba13a437486eb116a394439d829d056e390c0de837f000b012c247875b0dae0ffc00240cf83be010c067899909d22652067c3850a7e010c0948a310a06033a094c53f03be0e14079804309d204b42818128825b13a40218a2482530e14294839f0a7e160415b87390e7622d472886eb025204b472181bd034a1ffc02241b3873e010c3c18741036644ea0efc3850a520e7c29f887d0dea155419881470efa1bac7b081a283670abc15e899c82a7032c04a81df0366025406581df073e14fc0a989270b021ce47288e4d1c864834354814709621994303876b1249054e0a980ca83bf0e7c29f8017058212e4292880f11ba160439c8e511c9a390c90686a9028e1994303876b09f9032e00b80cb01de09140ef8017049a24f44b983a1093d093614281df802e077a122c8750de60912077c0171ade005c021866f1189032e00b8043019609346b78195070a03bc29e83a1050a24f412b894704b3) (ReplayFast.packedGroup 6 0x279c1428a6700962a12044c9e70a5220cc033894f050a25ba025c1c10a5220cc1c2853d032a0d048bf8c49139e1cf48df87390112024c093804b1e8207441844095800a078400281e5012a04ac002921b03be13bc3a9852921ba0eac4198067142904ae002921b0ad6077c27785290a7a43742aa877b0efa394472686eb104e480c4b1812b0b4e20241218a56812b08b400281e50ad6077c3a98529075620cc0338a21012a2562121c089170102563a98529070a0aac23d84e300ce0252116c0050ad6077c07984ef071214a40d081950a7a15543bd877d0f06394472686eb0e82209c901917f0046049c1ce83ad0f223fec27c8077008b2e0402241df800a2f14121800503be07842b5894303ca2464293883300ce23dc29e88e911924104482921b121a41341164243800a077c0f2847b124508b615183451a02457c67e80c515e108561a486e683c3090430c80e121860ed485541df83be2f1400241df93aa24c20ebc15109a5073e27087ca83870d0414041bd86e20bca0ddc3a30a3106ce2a0908282c3261c0b041b181b61f020d2c75313b5019e16d806682df048427f409d813a090a09dc54d0ead01be0c1806e819715ac002401781ba0572002c0171396005c002852501960f9c4af40cb8086267c14288e28123032c77840398712024200bc043000a04ec01c8017146614fc0cb816f07ce0e1c5028b4514b505be1c383b107ce416452d40178276005c4be4039827600e400b897d02de054e8ea853f02a624a20b7c039027622ea0a6c54d016904ee021813b029a1814513903f0562341a0a6c489027700e427580050276010c44c8ee902de0f9c452414b8816189209dc4eb002e04ec0a589710a7e433c48e414b891204ee01c80170086217c1c5886f11320246292812f012104c60988c9704a6324a098cd690b42370a08bc749032500e601c81170595032e1b180ca822f13ac01cc0050072422c08b83e7026204ec23d903e827705bc23d8a508263295c2d58a9c822f001401c908b008628b423d8a26812314fc37c85548073005c0028117075e00e40b2834b04c20d841948665012247542874091808625644b888d1012225f208bc017022e04c48ea80430f9904c629f91d502621554142877b1c9a185a098c9290b56242a08bc043029a2562065c0e1203d0246097813a807300140218091022e032c1f3814b00722aa42d58a60807304c452d814f007104c62938130829728cc51a814b1429032e02180170122045c06581a50a4e24b449481318cb2485c3d587b10ec61c6a08bc0050122149c00b804302620f9c29e81170aa905364be85ab12c504c60d288d112fa1b044bf40cb8a7e149c3dc409181e6001400b80430122422c065862107ce06c44bb8a9f236e04c454e40cb800a02448458a9f000a422c02180cb153a00142a9839121161abc1f883d306b1032e8458a2c8123005c02181a501220a1455491d50a76032c4be4091925224b402180170122069431091d501e606cc098c4930a7619641d692170cd241d43d587ad02621d8c74a84a5210612dc0a685648367005c46841a5a3aa28d429d895901972ae42aa4091808603cc00b80cb03660694142809115590696494892d002e010c06581a5036725f414288d08197256407980ca8363283c4a88a29029628aa0d2c3ad0385032e4808091147500160658b7d01960014538413b8cb20d0c2e6827505d9033e32c919c819b18648814087870e077404340cb819e03340028043019604ec293839f0a7e2cdc0218f1915b104ee021899e81972d644cb89bf0a4a032a067c0cd002e001449d852713b2010c3018934819b033402180cf0276149c1c1847b01962a3a09dc5270275068e19d8a1482770e0c1578663021713ac51940cf819a005c50340cd8086005c0028977070646dc5168a9d01970e7c29f80cc800b005c00280cb0a7a042c55880cf0c4214f4220877b0efa3944726896b032e1e8c3c88ffb1636429406280c70c0e16a40a491ef0e1a12cc09d41498bba183c21c8794819f14f40678869075a1dec7288e4d0f22429482780c50c0e04ee7df80b68217032c2a986b7008617ec8cf40cf9592229a065c10b019e001400b80430276052429f81a30e32032c4d2855483470e0475b8998819714fc38c855500863c64583839f037a031407e83c50e7239340d1898f01962e4c05b41a3891a274a0a4c93d0a4a2764577413b8216033c00b877b1ca224fc56087830e821dec0218f19131e0fcc3fa410b819e001400b886110f614fc1cf810b2372218a085c043036221ca067c005019e042c09d853f073e2e4439c8e51037a0314726913916a504ee05b812d972204a64fa87388217033c1c18005021622ec29f8ec710c5042e3c183dd0e821fd41988ec7114a20ac1cf874f15de1e4c44540cf800a005c021886f056a25f475b87830e820d441a08958810f0cd48c64005800a0186059849c800b021c0308005019e031408540cf80c2033a085c0430f221bdc37585751441021e48b80618216021c030853f000a03141cf81bd1ca21f1402181291131042e0858017010e218424489388217021c0308529002e010c1d08abd0259021e00280870a7e03141cf81bd1ca21ce4070810b22d639443bd853f00862b244cc410b873e32bc8b58752810f005c49f8087002e018409d80170216))) (q (q (ReplayFast.packedGroup 6 0x172c1a18b76825b485c3d687290d922c745328a5b0b960d0c32c84e10d39042e40f894501ce40ac4b58543075a19a453c85fb09c20d0c84c40e78006042c0738a110cda010c0e389550a860e9409683911de228bc8ca833109c24262096c003142225540a785430cda287c390831881cf000c08583e7143e000c0858043038e255444a80e7025a266a073c04301ce000c08588950293000c180410b821612ac099c0030ccd042e1f3810a82570e845c6410b8006251454040438086042c85f89dd025612ac085902b16b904ae095810b217e010c1aa89588257042c85f80431131049e001884a8217000c021810b034a0394443410b8216032e00180ca8217010c001884b000622541aa89548207000c55540e5800614e2069c0031171031e06380030a7221b430988a2818f000c508861312a9010e02180c70006010c065c4ab21da199a063d02b103d02ce2a081ce808b000c52e4043928a000c0218045016640b450540b3808601148168003117e26040648003155606dc1f38a62808b01145068a051296196440289f8808b0eac02180450a6a3e340928e93010a1b2c2a080b310de260c4be80c7127d02ce02180451d2602143658197016603240cb83ab0086011436592170f561eb43d787b10e521c5c37d8b1d0372051c83b8a6513a60ebc1a5829f03e6466a059c54105b622ec4608881092a0e1c15087ab1dd2138405940c7855a2dbc2708659159e0e1c3d586c309f60b741f240b387ca0b7436140458086011480e8125016628144a587a713fd02ce0218045203a04941d580b312ee2eb44be40b38166031c83b8aac818f138432c83430d8502ce0218045203a049445d886f0f4e22da022c003154222fc2428ab28087150402180b30d9600e44da89f1047222ac14f896b01920a24303843b0a921702021c8ab14e211fc535403980062a0200bc003146d0016070854d036210ec3cc810c800700e40e380030072426c02280050a52005c02183c70616256a021c003008600e484d85531086085200bc72500890016065800511a2000c02180390c42011400b80cb04ee43e407284410bf22b9c10a8855018e034a072c1490089001606588d10006010c01c909b0196154c02290f90d6a3d0c4854003802e00140228003024e001408180e5019600e4510810b0e862562093c38f04c22d72081c0e50206049c449848d1461049e26e80448207039408185290a7a15543bd8e4d008a2c6409380391d321874432848d12ad049e446848d1425040e06580e510a6123447f40e5a22e032c8ea80e50a7a15543bd877d1c9a1bac081804522ae10f2081c0cb23aa4424072c0cb23aa040c1c480e50bda032c8ea853d0aaa1df437585750207032c8ea8603000a032c01c87b5122d039601c87b50009032e065810301c903be0cc80ee81cb03941d08039000a015c4418833008903be09f83491f5600045a540e581ca00e40028057008a03bc185896281df0014073803881cb00e4002805701ca25aa065c103008a03bc293852521f2294c0658039000a09041da812723062e92093c3e71cfe03be36d804481cf0e5c0cc80e70c3209041da87ed1d1607ec12785db04d903965ab80048197005c01c800500ae011443783ad105620ca01cc039008b005c0724039808a00e425585e4808b00e4022800521da03bc079858d16622d72022c0cb01de03cc002858d007205744a280f3000a163401c815d122e011453c40ef81960eac00b81270009032e0658039802e03bc01c894a81df0014077858c824f049c2c640ef82b600e607781ad026600e40958153131104ae1d6812b0b1900e60728753007223c20d6c88b026703bc00291d502661632077c10301de02dc0a4d1b70db504ae1db8832818f0eb429f81970a4a1374249910d16be3b0c7d68671018e0522078c19f01e1049e87d8832821722643e289008073137401c40cb81960012081c6cb000903be001800481d739e401240e58b1a001206ec5b50655032e06e81370e62032c00980b081bb20342f88369072e06ac40581ae8197154409e81370e6217bc1864095a1ae03940af83da81270e0419f82bb077d022619a87d280ef3c4c80581ac80cf054485a801a80970d840ec404589261394254402387c6038430c8c34802f00142a9804b004646040258017000a008c06e81df0a5225c40228a510382114486e4045800a03744b8802d076a3ac4727873903f607e43a88ff7144e0eb48b581028047012c2a980230d5e342c2eb883080470014011921b002e012c0ef8529149e275c86e4023802e012c0ef8a9914d614f41c2850313f1005e00b804b090e13bc29e800501ba077c29490dd0aaa1dec4c18eb114c9005e00b804b000a486c0ef80f309de1b1c01184871305008e29e8529075a1bd45af90dd0aaa20cc3bd877d00ce1bac01187530ae6284a00bc04b0a7a077c294800509de15543bd8045002e1d4c04483ab0ae61e345ca8a82808b13bc294853d0aaa1e0c3a0917f01d5008e7268e510a5206541c488272406074403b8023024e0112044c53d0aaa1e0c3a0877b1c9a02248bf87ef0f3603ba044c9690ae62502025c00503c20254002804b243602244a181df0a5220cc0338a270a7a27e48208a5081131b1c025c095019600140ef81e513ce14a441980670112012c50b8753070a042c155404b8112) (ReplayFast.packedGroup 6 0x3ca48e5817d04ea040c0a08d33049e17842128e0082730274057810d01b620e457a840d0af204e4039878f072610ec739845b0a0e472c0bd8ebc8283137c1274139813a050409c883917810b86057845d1fe20dca100c07104010b7e69984af1a51000e00186cc8043000c01042dd8006465216cc0030d350b2e00187208593000c58542c780063a72160c00310810ab6001898a8557000c505429f80062aca14cc00315410a260018aa4850b000c52642818006291213bc00314c509d60018aae84b7000c5344259800626c212bc0030921094e00189ec84a3000c4c0424f80062a5a126c0031529091600189f682a748840c840b5816a185422140eb81d6054a116c6b1203a1aba03cc079020e45ea0dbc5331cc603b2067c003150206dc06784f114f9037e2a38af701be10b42af40638a96018c4db40cf819e08b44b540cf819e000c54086211002091453540cf819e2a0a0dbc003150215240db8a7d0ab609340318a83019e25aa126c00314d62a04298824588fa29c210cc9a90c7e190c30a85d4836f000c5358a810a8e41cc5388a7907da156c284824509da086484289f1036e2bd42fd86051c1d06de0db8db51072027414d89b4848b000c540854714d641cc538847d150506de0db810e848743146f141b781be25ac0018a6b01c227c45408549022206dc12190731fea031c90091610c0a17ec3d04243800629ac54084f10c0a17ec53e85cd019e2a0c2eb82a71b9d06de0018a6b01c227c45408111018a090c2788a7d0b9a06dc0678a471506175c1a482a721ea310c286841b1b79090e00180db00f22ee453580e113e22a042a49073022e062c5388ff506920fb4523909709da1d6210cc003150214c43a68533122e29c41fc8ff51d7e2b8401a826f136a025c651843317fd033e10c80cf14e108660018a8114f2138424986690a8614c45a18061122e2c6c3d587ad0ec63a541fa8faf097612dc5108a47028e10041a4877903a6036c06a863717722b6c7ad40cf94d629e42708669088214ac58d87ab0f5a39343b18e95019e3ebc5108a47069247ec10c422d80062a0453c84e1092640ac523866d0a8208b43d68e950b1e12ea116c003150240ac58c8a46843314ac1f684930432076c255822d00062a0485f89170e1e26d46bb809700461fcc4f8422d80062a0485f8917032a173424983ed0a560e4c1168761094e129410c81250ca6079c58b8a470cda0cf46f28f911bc108b60018a81092614ac72687690a9215ac4b583ad0a8619a438e84b70d5610dc2008f0a8433129c81c84a484271a7c3508378841b016420641fd968e09441298c9083f7119c26041df807204b609681df146904b609683a1209e1ecc3a08ae483f30d6c3f5802483e701cc0e8412d825a06e40018aaf000615040e78aaa83b3000c49741b9800628e2096c1b9146a076448081950742413c3d68e950a8219a40968a3312b21524249852d158612dc21b8ac5080220620ecc56b133d06e60ec89cd0742150456b904f039e1eb439481b911ba0e8482787b30e820d0435d893e837340ac809898911ba06e44d341d983b2077e4968341107e2aa20ecc56b0a82073c4948541039e19a41a0873512f907462c38110837306545c541ad957625620d5cfd31a0106960d2859d167237cc3468e3a834b194c3428b391c5a1a4c6fa41539a6a054c69e41a38006200a0aec0a10161054e3448024827b000c5e88a74819b000c4e840c7841a29fc21984271c1502c600186051411028600183450686287a014c0ed0806010c05b8397016209041d883e7106a22b405081510c1203b405890471d020f9c1cb83b10482100c02180b7033213c40c2802d035e1abc1be850900520b6400a911f105e0332014c5710af200a2058c0ed008602dc05884f10a8e14cc1e4855d02c61ab42eb840b206a031c7688e830dca014c41240c787ce03b2058c00301da010c05b80b1027a18148ca83e71da2278c7c880c68297000c5ec413d800602c4076840307ce18148ca90b713c607bc7c88209030e082a082cc1d020a341a058c0ed0806010c05b8397029604f409b815301621164748883b02ee412c7e441538296010c81980b68297052c0768043016e100c598839700ea054c0c281ab1e0a300407741538006052c076840300ea18148ca815307ce07f41cb88b107ae0dac0ad90f48297000c0768605232a010c05b81530806052a0adc63b11dd052e00983e70a9a102c399814b0a0e145c7c6818503060f5c237863921e9054e00180210bae34f209ec80d072e06bc0d586df1075042e001917c81df000c45f40c7818e34f2076c07701cf14cc069c043206e02da063ccf70426341a05ec65d0bee455203bc0030c0a46543598d4a80af000c6ec40438086071c0018077217e14e403b90bf00ae195405e4057800601dc85f83950086090402b80ef0a7202f616d80c701a501de02180e701da01dc1d8901d1e06061445840778086039c0768391203a04dc09e900507c2042c29981530d0201dc05e860108960ec42eb807517ae0d2c40341538086039c076901d1d02061477f40ed8216039c07681531e36056c44c899f12b20ad481581a31cb1056e44c839f133e086490b415382162882076c04301ce03b407386b1211904b62708a328217042c02180e707c21bbc1f3812d130625f44b185410cb2)) (q (ReplayFast.packedGroup 6 0x10cc218897483bf13048e641cf81662a9a068c0d11ee507362848f92838704b42fd41bf8a123dda0d0c83b206d067e2788915125602ce059819f0166150c1c28669068a04aa059c29f130606840598927070a404c5d78a028343260c1d0904f0f5a3a542c781b281670a7c0d0900f217e28ec059897b139240ac8098a650386280a059d0bf016628ea0d0c1a1033f0a7c2a18931217e28ec0e78aac833b0af40cdc2b304b105b66ea862d1ba5058e01d8f9481bf07b40c94063849e1b1c31086b101be018a0accae11091037e06f856082a313c4839414f804a19a405b413f8a621ef45b1413ba42a3a143bc40f18ada05b2058c19b01e101762989086803b21444bb400f81620d2c1bb83b1001e0a4c5e5805d08a616d40238b01163d003e00786190bae00845a4400f81620d2c1b2813b0bae003c75681ea801f0d94058813b0bae0a3c1a5837707620a4c592800f004a19ac527400f81620d9409d85d7069606740cf805d1e9a006c007803b003904ee356902081630ec41b283ce80030dd400082fe81572cc43638099808602da03fc38f203501be093807680c30b34021813f072a02dc7d5864702ca0cac63e8188809b168c4ef40458b2a166c3214017808a01bc5e281df072601340378045002e018404e810f0222038406d80a70b0e2ee43c7818905fe055c3a68eab00fe43d423b840f0ee24314213875e80ff096c12287b7050901ee35c8098809b01c404e80450b0a01bc0ef861f0726005c039878f060644dc2798583081a1754026824e80df011400b809d0a9a01fc039883915ea125c037856d0812189433b8f910b6e3f1403d407f813a005c03f80450312043c06d8bb900ed01fe04e807e80f71ae416580b0808b0274022807b00ff058c0a8815903e501ee022838f002e0f3c1b4809d00f642cc41c818880f701845e2809d008a005c29b838f079e0dac03f854d06de0db4778921b00f6043c08880db014e161c5dc82a9092e0b74302846708d204ec10281b904ee0cdc6c482431b5a27e413e8df880f7005c022838f079e15341b7836d178a018404e8071107207940c1861f0f4a10240374045871e005c778921b008a19f475582770f520aaa00bc07b0ad602ac00b921b17323aac022827704a209d42a283ad029e0aac19881f505f23344396817b0df606fc08741bd8b063c7a09cc25303ea0a0200bc0ab002e2f1403d81df06923aac2b583bb0d66011433e8da317f6376c1038d7305de0bd413282188157078400bc07b015604e436286af002e052e09680ce8273052c09c416b8c6218ac3198e3682731ae4001805681570d3435c80ab0272175c16a413981560d3435c809d107205ec2eb802123960f646e9849903ce15dc00140ab869a0d2403d809d1e9a02ac41c817b174237148e580e10b7611e2055c0ab0b6a2f0c08740ab8d72011433e8e3f18f608ac6ed407b80f6058c0bd815903a102662eb80211a8101ee09c854d00c20444087807b014e02ac07080db03a21d4457a849702d6061485980990c0a0b7429b8375130a04ec2348205037a18f45a881cc837b099c3d0416b8272043c06d807b03a2125c3a88111015601840c5920903de10240b540bd805a211203dc13900c20274088810f014e02ac07080db00361d4457a849700f62b9c0f790b314be07341b08099037a23bc0ff82dd017a008463a82111b3907be24b81850a6e206a0e6c4972166297c1b0826c80f704e408780e1022201ec1348267014e027406d801b092e2bd4030831f0bae204416e820a8273027441c81810132125c2a6818709a642cc16b9209081219ea05ec02105ba373a037c09d107201cc0a8849700e204e403790b30132297c1b0836905ae0f3c05e82dd03dd01be04e883900e6054403085850a6e04e40f08201092e01c43a8806f0306046c90481cd15ce1484232863f0c7a2b2c16e826b06be0e3c126426b82b60dac1e7824d864a07be1658d12839b078410085f722ba17541044139813a20e42eb807302a204e40c190b30132008430282dd06c20da46f983cf059504e604e807302a220e424b920902723d3490d815d8d66057209cc061013a01cc0a88839092e48240c685850a6e175c0388751041200040f7852103ca15bc23282950402175c09c8209013a20e424b807302a201c43a8858500c200048b0915d00823f7c13181cd2166060c29b92090a421194895824d053e188c318862b08463862126c245054e09320e6c36905a60f3c165800319f904e604e8839092e01cc0a880710ea21614030810d02720734000915d03ca42cc52f919283cb125c0f241cd813a20e424b807302a201c43a8858500c209bc176859b216607340f2c06f030614dc2649208827307bc2fe4061813a02bc09c81e520b601c4039883904d615c42bc82d70ba60b840308151216601bc74f802105ba1abc71e40618876027482d883904d6126434f80af21ce079409c82e10a4201c416b82f30afe15e4030840d0ac6077c1c78ef7079d0b862b880730a0a0c02135c2e120b601cc057856d04d60c067a58ea885db0d84880426ba0b601cc09c856d03de01c405780610876027428382ed03be0e3c135837106d60f3c179c17b0fcd0bb620486250b6e440a170c5f305c104e60578139022105068fe91ca82730274057843b00e620e41708af50272418422d8fb50a0e) (ReplayFast.packedGroup 6 0x27e484d8a2681a7034c12786ad151203a490d89bc81d3092454c81f3015624740a885f5003a27e2069c24f0a621ab4815903701a600745498669004a1dbc4b887e31589034e298903720561ab41a580b70cd200941118531015625c44598a99158a41dc06289f916ce3a04746813a815702ac29a80932116034c12740ab812602ac54c824f0a661ab4751879f075e035a055c24f01d202ac31088b3201e180485f8605159a350a074c0ab0c4203cc85f8605159a350c0148600815707cc8078093203a02ac0168199116625c483b89f90762090474082f10051024e53580e913f204944598093137a0ad473a83a1078a1ce4726810b1636071c4b8410b832a2a6407489f90c32093c09283a11166024c4de82b51cea0f1439c8e4d209e02dc72886650cd629440b889710f223fec062814709e21daa074c125074222cc04989bd056a39d41e287391c9a413c05b8e51176e02544b84093812604ac51380e912e21514085891d1cce2c1c4fc81c1032d042e12783bd029103a60498a270726093c074891d02ce050c06b40e981d22a2409583a105764142074c093144e065454c812b049e14c436585f901d2247473389f90ace1cec3758f5b010a48142968a8e812704ac1de824f024a06dc48e83a1012625c48158a510666042c58a8a88812704ac1c083a10a8a2c1c4fc8241172e29441da91830e72024a09dc13f1eb604ec5b34195832a04ae4598125834e06d4095824f0a8e40dc27890450a0e2cb448e86e90e7204920dac1b5212625c20dac24f01ae40ac4b841a7849e04ac81b8531151104960e08b3b0d762944092833115a1065e528802d042904ae549824f0742413c3d987410cd215041a287fb0256399c73a900f1165065631083bd047d05567f88fee82a302fc30081ef1915052680781b68217152c0a880d681db14c481b80d681bf18cc71c40d78fd219a45254089802e486c04440a58c0a34f2046c38f22ca3ca42c881e6811303bc02186210291021e334873480ff090c51d406b89e2062a021c08701e6049c14f8087011209dc19e80f303720b140218249071e00a40ec806b04820234175810280d706e40798043005207641c48195011209dc33583a7058a0b0415582c9054a1fc41ae87270e5608dc11d823d0dd61c7c385806b03b601fc28a829880d70e24162833d231a0b9c118822f0cae171c03582e8808709dc0dc866b074e0b1404480cd070e077402182ab047202941ae808b032e076405582508087022413b83b1008609d45988251037246640664043837203340ee82b104ee19ac07984ab008619f40ec8d5b01163c4c64c40a58fe21fcc389872a811309dc079803907360aec07281b901da08640ec4087810e03bc14f8089165200e415580a5130e033406b825104ee0ce401c85450cd61eec83d40a5807209dc0ec80df00720e14155909304ea005c066829d16650226043803901de09dc0dc810b011209d405281d9058a0b0c08140df83820942052c039021609dc0da82510a8a065c0dc82c500720e041cd866b20f63ffc3d587ad0f661c7c3948741062e0f0413c82ab0d8a033416e824a811309dc043803901de12ac09681b9011205541284089963a1cb43b680de810f09dc07780a5053e09dc33581b904ee005c06680890e4e1c7c0434089811209da043c2dd010d0226044824c814b005c066909b1c9644bc1558369073209442a2866b0d4e1eac3d687af0dd63a543648717034e09d457a80a5113e03140dd41a7a25e094406fcfaf0205029614c834d071a033405281d90716025c29781a7024a037c2f5830305fe136c26384c50ca61d3412786970b8a0722099c095026502360668085011a09c41638298849b2ca4155406186920182122c2410489079e3a3857a83cb01c417941e183ca07840f38c5e848b00741d880e113c908ae32c8928844715c456e401d84460d2c00e822b1fe61e5c30282430686344a00ecff3044608ac1a58e81003a199480985cb0686093449f8b1b0f5a1b245798244849b0acc0ee8bc6848b172c1a1869884871964556422b8696088c7f98e810f2e267c51d82b30b960d4a111cff303720ec41308363071e0334111828321860a7a111c261071e3fcc00e900720163f0441283230642062200ec34b003907f64188d0a812307a4789803302210076048801d07ad04260fe861a803b0ed47788361064e0ca4146801d010604641128839021100f6298843b09ad00767f983b51de20d84193828d071e2f3c115803d003a1e7410f401d8c0e3bc41b0838f076a00f435690130652051c00e8fa313050076574801c843f087c1118d57045235b2111c2230436372a01ed1131de20e3c7f983b506c20c9c1468bcf0c7200f210fcdab1be2087c6af403d807a3e2a115c6370c0108663e38102840b03cc03741ff9d7e47e20f9ca890bd226f20f7c08f162507260e48419081e385a0e4ce07084a388a0afc5631e39054e35982dd1c69023e046808f11c502d635981c8812b2cc404a84f100ee02d404a84f101c902d6849809509e203ba04ac1ef012a435c815909302be2cc42a781a120ca02d44f18e9f03e619141a7815283e743541af83692056057c598818b0da64544183834e83df424c0f6cb3100dd07ae03a8eef081611c20c7c6bd07f200d40c741e783ca106463441e583c210bc20b8c6083c3)))) (q (q (q (ReplayFast.packedGroup 6 0x32a4777802f1dc9079615d85fa83c3348469681fb1a7905ee2a4817b1d0a3e220bdc5490cbe3e1c77540cb9ebe05ea04ac0f3012a02dc065902b095606b20e7c2bf054a0ac44c640cb81e6032c0f680b6837b0aec15f82b1136506b6079851e834f08f40e38c3c82f7019419541418e0207da097c24d1a69038e68e81c71a6502d60c3817d028102967b28f1c81370b646a3406989e204b2003c007069a061c04d85d7014606840348d33049a28ca034c0b5000e026c2eb80a303420d340c081870c0a407403489290cb2093471540698136175c05181a1030232f405a80070136175c05181a10662061c0bd834b185a06041a680e300d202940d682e50a8a296c820866b140a2c6c3d68709046a0afc1598ee9048a272a052c0070136175c05181a1069a0292071c12f049a3312051c0b5000e0d3404d80a30a8e175c1a581e101c62d944f1866100fe34f2071c187207a02d2051c0071732078400381bd0136175c1a58187034e00942eb80e31a060a9c15987f7048a028a0d3c23b034d06f6003809b0bae061c05b8b99047607840d3c6691c5903161b59169108d026e00380b5030e42e2003c0c503ea0a0c003809b016a05ec0c38181034e01c42b0903d0192079441c81bd206e20ec7ae83e301aa02743c089330c72340a0dec33104b2021c0de81cf119a259c5638978834f02d40c38ecf016a14c40c081870136001c0fa81eb069202d40bd8331034e073c0de91410b06021c0b0820c83d718140e7897c834f23344b381a712c1073e17d87da834f0e6c4378b1512ed04061118e88818b02d40c38f031f85021e0e78d291a6607e468e4007800e175c05a81871e063f0c0628086819308fc0f38d1a818b001c35840879a72349412d8d40800f021c05a817b030e060476785070a12079400380c500e220e412c8270800f02d40c3817b1d9e141c043809b066220ec0038665019e01d401780c90502215a043c09b016a05ec0c3818106620e7c04385491d9e141c0f281a7107619940f58839013a04041e18b2d0e7107ae140885e834f061c0d380590ee21034196858301d5069e05a81870ac23c0c7e1809b02f63c040e781a70c7208cc13241cf839e08dc12d8d18839f349c0fd8d1a834f061c0bd80b7034e088c7c881e10441021e05a817b030e021c2a380f31d9e142441d81eb0cca00bc064d16d0185021e07980b701360c2c1988087121625141a48900818b02dc0e786bf018a03243c0861913e10a0e0c3906501690a0639a81ce84f309e410c81f31c1d09e670e81c71c0909c62a4894884b33a1412c42658386181470a8e2b03f2388212cc0d50f01094e098821908ad08ce0388ecf207a472c41c80d5176507968e58f7d069d026e05a81b7030214cc0d783610f0e061c04d903d03c907d60c0818702f602d41198181030e05ec05a854b1d920ee4019803520562e841af836904a60c1c0de81f484a702d4815834e8467152c76483691d9e46cc308422185be332a0ddc2231f2102d605a834b069201da05ac187016a02241a68fc10376181416e81e1044238ac0e582328443093411d82888377099407781bb1072088479242339ad636641038dc68443099407781bb030e01c40bd8221016a0d340448fc10daa3fd40fa8233015613542d98f1f05ba071c69a4233830e099407780b501120d347e0807102f608840dd86d51fea07d4055818704ca03bc05a8089069a3f04038817b044206ec36a8ff503ea13542d98f1f05ba35946dc82071b2507d638281e7038e04e20ddc497037602ac2a68b6483770994077817b030e01c411080b5069a02247e08ed4827336446db82071ac502d613280ef002e099407780b5165201ea05ac33100d22e840fa828104b2094c09c829b03c208cc383871503760a1c0628607016907d603482ab04ee06d40fa906d0d7209ae310804284cb099413582bf008509ae1a681a284cb03941a740638856018a12dc42900c501b60368062849f11fc031424d89da018a125c48b00c5090e2138062847f1094031423d8862018a11dc4e700c508e620f8062846f107403142318836018a117c41900c5086620b80628427105403141fb8826018a0fcc41100c507ce207806283df10cc03141e7885e018a0f0c5cd00c506862e4806282c313c40d040518b5a0142030c16100c105667fa815883bb041c5f441db81e606da0e7c0cf115500061b38000839305f42f141c58426192a058c0b103890146028840703ed071e2118062836b0abc15182ac8367101425784ad19ad069e0fc87448333334c20284b11b7d065e120838f07620df20cac0d308da19020b8c5b302d707ec2064117822e0442063c0c700c5059e0fd91cc82a311f403140b381ee02cc0714149839e29da0a3cb7b0dfd04ae2238aa3025634143198d3a825718b4095414382d615f4682412b9a3a340c3188445154504960388e328217005c07740ed8cd222f2074c1e100c5035e0228f4a81a71084031409387da018e03180928157278c7c8406380c61dd40318605159a352a031c0d300c61884356804280c7034c52880ab1662018c1278c2d028e2c643d68e9503662a3a031c0b700c62a42055c0d30156093c0768a888157034c52880ab123a093c4b88a9901ae13c43359105004a2c6c06287ab0dd62dac4de80e911660914741878081d302ac48e907716e6) (ReplayFast.packedGroup 6 0x3bc4c38fb901350396044810a818b024479640bda37a05f457b40a1a1da04ca048c0350409022607280fc810714c421d8549036202f436a402982a207ac460400380ae00a400190368053015c2788f0300320594041819115a248848578533036e00a41c891e08107015c2788f0302ca001c0c586bd00320d2c0b080c706424724565807b041e0854613401980ae13c42a68165207a3c0c0b0868f009a020c2868019000e01ec06391c900ef309c11e81c71846081c61840198a9a015c2788165206e020c0018125157e15840c88ad100e6051400c811b00ed020e0df801d210a419203bcf03009a2afc28e835f06d60ebc83280770182056c022407786be3c0c02680c5012201bc31d804480df09540ed4067826220a44e2405780ae01dc037801700ce1acc59180f501060222033c05700ee0284003806f00e2059428e836b01ea41a404f806681eb20e457a815c80cf015c03b806f002e022435980a100e601c408380f50efe03fc03e8067018103fe0b28057000e0cac03b80a100de01c428e836d005a153423884cb00060572050c00700de005c2a68371059a0b4c41c843f01aa41a404f84710112421428680a081131ad40ce80fe80ef015c0038165075e07ec093807680af015c093805700ef03f4077405780c202241a580570a9a05947f9887f04c2062430282dd06ce012c26184bf022200c422781a880c301dc01cc061025200e202bc22502ca06441a4834b00de005c0a98057027a067459181b4844b0594112819082bb001c0ae41fb80e200740fd8260844b0d2c35940dd8baa3e4406e42219e62062210ac23d038e3162107c1e51dd1081601d811083ff09bc44041a3916e217c04b888081fb03f40d140a181421acc1558db104f632ca014d0bf005107ee1b0851c83f30bdc0ca41b3964e18046a24199836606620fbc381007107d6083846d08ba18f4095419d833a0a7a0f6c1ed047e07cc70f41ed9c2608bc70141eb8496093c55141db888e2712061c08f1389018e0618063047234620e7cc13046234620dec243183506b60d681f30462315a0d6ce030486318a0d3c36306be43ac14b8f590449066e0cd8c13047e30620cdc1ef048634720c7c3b500ca42a47844179845624020bbc5471e9a089c3474171984234941098d30820b1514082415583261af4063412f80be03542338bb9003604dc1544031806238141188c588063090c018410586762db2071c0e31c22090c63740e3838e08f462e40c99f8634940f98d30809b3fd47e181108007000c29884f106922bd40b2818f009a064441c856101aa1e043c2804480f7069c6da82431881013600184f102ca141c282834909a206445688059215d011606480e28007049c0828ff30d66000c20480450c822ad431f4045820a000c7f986b300f605941a48061008a143419540458816102457a86750bfe01140268536820b3fcc359816515ea000c03085050a0e136433b86750a6e168c57f81b1008a013203dc501000500860108d1d03e634a2010c23f045e3462001c50b0d5e0f4403d829f0bae00846e98003042a04140cd407b868e01ea094c155074204bc0ec80cd04a204a42a68171055632bc586873911120a620b8c129024e0e141da80e1055e2da41e282990e723efc7288e4d23060a2c5b04129870a09d41578129078905566ae8126825f08140854105853e1ae415e91ae81ff180416c8dd48173006400680b881f3017c0b840df8c62037a073cea913823b7408840c3982a07e46094095806e3c0c6d7400f8b060692000c00f00020414012812f0186025404685d101cd0256000809501e60d34003860502aa307407c80ff04e63232061c10505fa030a097c0fd000242e2082c0fd000242e4007800113c643bc74f81050bb20d341e581551a9504160e7838f1c960f3c0aa80070209039e73d8d130d1a34d2046c025161e1a343458d32801f03f41d8800f1d02039c725800101e6181404681db037a05da046c6050f2e023415c808b00fe04bc493408d9d0202320bbcc830d263222046c08f1e062712007c0e701fa0ec47258001000e05e41c7824107aa02340d68547106a003c0c582271049003e1c78241076220d40bb901909a6447c3268513001e065a0bcc00701ce0ec4725860502f203f400080f3183a03fc0edcc8d037b3c0c05f4179800e03f472582bf00fe1ab48c440e781fa03cc0734155857e01fa07ec1550409000607e800102ab022415880cc81fb13c406182fd000203f43ce879709e203cc04c82230cfa09841c7878b02aa3b745718eb30c0204aa0aac0f3189a300489880d281fb13c400080c317320bf2061c0f3016d01b662d81f318cd00c60f98c64800300c410284f1000201b40618c11069206b2061c229041e086c60c8c0d1fca302a000c00100620794082400181e600040938604800303cc2788031000206f443881ad0c0a0b341a490810b063c7c20685490c32034c7a981fe800318142788031012a03cc1c980010b063c7c0d682cd069205546268c010ad2034a000c4f10b06030c0bf8179000208540d640c389e206b410a881d0d3e19e2018c0f3030605f40c3820509e2076c07e81eb0b0607b401880751dde01640618779017507b60798871035a3d3c40e41eb81e60c145bd8b9b18fa07ac1af8393052107ae83381ac81fb03cc30281e501fa)) (q (ReplayFast.packedGroup 6 0x472c52f856d06c21a0a01fc037021e060c1164037806e0354070803f008e0514237851700e620e40c3817d0bae3df48e591a503a901ce0268088808f036c0a2810b005a119c039846b008e04f40328bab1da901ce01b803f01aa042c011802d0a3603e40b0856d00e600341fd822d018207d40884073821600b428d80db02cd00de01f818301aa036c0888037003604dc060403f81aa036c0858023005a1d44039801b010200fc35e811d08d602262eb80d2807f008c06d8073007e035400d8023010201cc3a8810b005a04f40c483f901121b642eb814301a601942358af90242026c1978be48113175c088826304ba042c011802d0286034c551806508d604841be83cb0292024c04481ef1825022662a8d91042236da040c10704de1d342eb808880e700345d8403f81b61d4406a810b005a006c08f846b02fa175c0ac80d28047053431d8023021200fc0be817f15c2034c03290f4804704240a6863b15c2008c039803f030e00840329151041101ce0a68ae1007e18ec06980651049008e084814d007e179c00f863b02560514085802d0102019405e8023024a103423085830b7a2f1404e80730222043c0e880a704d2099c0978cff0386082a039cbc5030e060c039832b077602d403480ce816b0e4c0a340818212053401f8ae10c6e18ec095802d01a6061c0c18073016a078404085fb060a078c58b83030cfa0b440ba408180e2060c0c3803f0bce007c0a2810b01a219f411181570cf206a42bf870310721dcc04081c482af11842df8bc5165e2c5c09640d180e2060c0c3803f0c6e18ec0a2810b01a205d4034915d178a055c0d7820908c2041c37181a7040105d60398071060a40040f185db1d7a2c5c2e18369043a2f4c8d240d180e200fc3818651178a20e43b9812d01020b3c87b40b580e601c40c181870bce007c09585991e6a19243028edb0b06196c12f8ff707262eec19580b5165203441dd416b9b6e08bc6d94165980a08fc604414d95c205342eb8020829b091c0a6416180be05aa0a6c4010212042c2f3802d0052007c0b0814d021d058606d816a829b002c106410995c2076402240ff8c763a2207ec63b025103d67b68589021d02ae07e81d680eb16bc0db406f827a039202ac13d010d00ce1248601017e0422009c0770c09002e09e801301fe054407a800300ea00cc02a8045039204f40df803f039a054407a800b22f616cc0df81cd0baa2a3403740558382054426780ab010d004e07f813d00aa01640018013010d03fe07f8151027a03d45cf80071a1903fe7b58151027a03d45cf8d290d2a054409e80f5173e3dac70d81b1105a1a4470e406784de019a009c4d50b620532005c00b002601d203bc0ff0b66175407f813d02a201dc0038059228e03d4857407781fe000c09e85951e9a165c03b807a81ff054409e81c1099e03fc4f18151027a07047c884ce81ff04f40b281c12411023630285fb00bb085463682431c1d00fe09e812902d2040c0ec816900ba00fc09e80c7030205d40b08f35027a176202ec169020604f409481d900ba04f40ed80071e6a023202ec1db000e04f40c6816902062c2409481d903d609e407f869300b907ae26681a483b705a40818ae1027a04a40b48103018e076631d8591048e173a01fc03f1d69074e09980f481ff074c10c80fe83af346c0f98d26801f16f400741d39bce07cc6ef405d80ba38041178e0a80bb07cc11f8e1a802f017400b417782ee005a035c06b002d01a60348016812b025400b40b98172005a052c0a5002d05ee0bd8016827704ec00b41cd9f32005a0e4d045002d00f601e801682bf057c00b413f827e005a0b0c161002d03460688016838f073400b41c1a07a005a0dfc1bf002d06e68328016833f067c00b41b783a6005a0dac779002d06c683980168353072400b419d9682005a0c8cb43002d062e80e801682db2d9c00b4169a06e005a0aec797002d056e3c0801682af1e1c00b41539d66005a0a8c547002d05162ab8016827b13c400b41338a92005a095c6ad002d04a62b08016824f157c00b411b8ab6005a085c559002d04162998016820714c400b40ff838e377207ac01701ea41cc07f8d27009a07cc68d40ff802e03d4839804d01fb08640e38d1881eb005c03980f51eda16cc2b08003207a03f431c85d50f02278c06a81d681fb175c07ac01720e6013402240df81be05b2077c23d1c4d03967818016819b039c02c80cc8107005c21d808301c9039e00b80a11d66033408380e6800b005c01685490a62038400287e081cf3a145b340e5802e14c4391845f01224182066c0170a623aa408387788143005c2988e730ef2041c073409b8136090c11f8c768137385c0f78c5a812f2d8c00b408988ba04aa031c0ed03650186767801680af415400b402983d600a445b401780ae005c14f86af03f9015e00b85d68087018c60b8d270426346a00bc26b002e3fcc072804303b206e403080cd0532025c02b82750ece040a030c017075e0224077801d069604941e7836100c203540b481570a39018608681190a39010e044801701de007415580e5072246b40dc8afd019900e6321810f03f2044200bc0a1011203bc0678251074200e40dc81f700c2010c13b8017019a0adc08240398072022407780cf0142094413b809b0382076204dc0430c421ad402186210112) (ReplayFast.packedGroup 6 0xec0c8803f8f0a00e201dc19b026602ec07d88b7088e008c31a81c708e900ae09e8011013200b4015810b0076011c10680591ce600fc754802f08a5011e01d802b021605f409e80110132011c5888ff1036a3d6c0db813f00a6186436c80b0808f00ec010c01b004100fe02c8e851ce60184754816d0bf2077201dcfc300763d7c010813d037500ee008813d029d00ae0c3813d00563d7c1068f6d04fd00ae0c880c8803706443c281b6801b006c11881ef1a510026081804706364184015800d0012077a01cc43b02662eac0db40379e0e06da00ec1b7036a00747d983248063138445d401d803a05f40bf8ff11e2d00ae2268ae0803b05f406984c500ca05fc87a401b983208bc60a4019839e07cc03e4011827a004400c801d0036031407a803102ba00ac0be81cb0cfe009407b83451b4a336c6ee8d8305460c5425a8050805704f4015801a8063175c00dc01d003200c4038801b1fe23b742b682030411006e0188071027a006c010803f1d0a00dc04b401b8062004409e80390036041c22e803b02d607b43188aa3089232841178c9c807704f4018803903ea006e09e803100e202740108e850036029201cc039048e08340104039807e0082018c019002204f40188019003a043c026856d178643d200ec03b0032007409e804b009a017c01c814502160122026c0911e9501260878111005a012406980a9023204bc0c4404b8076007400c813d0ae215b40258111021e00e40858223009a01242d19086809b01342cd811920de18f2025c56d007604f41068081004100ee00c801d02ba004409e80c50076060c0be80dd0b26451c2cb804f00d2015c0dd804a809f17ec6b28de3043636e201dc13d005703d4062804e803b175c00c8011005609841d7801d06c200ec02d807102fa147201dc261027a01340488f4b0446012c0be8119022100ae00c80731fe201340488e5b20c20204088810f00760214056809f023200ac0c4920b238e2ee2039c019002204f402d805f82fa032c010405b827a00c6069806508ed006609e81870222043c0428019009a00c402d807f0bae0d24069805f08da04cc00d840d0106091c039802a80ff016c0188019009a061c087813d0bae034c02f840d048e16f401d80b30135016e0c38019009a04f402480f5009f00440e74049821e034c01c846d006f008c31e4031803201340c3810f027a0d2c018812b011a0652018c04d021e04f42eb80d300be103412385bd00e62f9404d4019830e044408780af015200641a6834b03d200c422a8f2d0faa3d2c039856d178600dc03f820a806f04ac06b40318032061c08880a9015e0d340f4813d17320d2c008803102560642018c5d701a6026c0328be5034204e200cc187022202a405780191fe2427400b4019830e04440578103021e00b400c85e705ee007c01885d701a603c40b040318032061c08882f7027a00c407a8635036d00c60c3813d01a6019459f4019830a292409e80170032052a015c13d025a05240cf8a3b0ece29ea00cc187022202a47a5856d1e5a043c1a48bc3167d00461f58019002e04f400c8011047e07cc694802b03e6006409e801100fa05f46638187030600c42c98cb91a5a29546864031830e05f42ea8f9101ba16d452b803106220c3c6ca403193fa3612015c13d003200440f984451a55004611f83eb01ea019409280171d0a103431e81430af215b45518577006e11140498d9b002238da00cc23f04860fac016813d01e6179c00f80890882040c0508111021e006407a806500be3a14206846b188630dc36a8c730b4a16f413e811f0c56026c0b28257062a013c0a0875a8033028408880890882090c0f983eb009200c400c8c0300560fbc251874b0dc2016c0bf8c07022a04d416d82e503e2309202dcc03021e044422081891896016c17181130da9006605083eb009200c4044824303e6061462583eb01a616440c880ff0d0e0062024c0a107d6034c0448111015e01240c840a181120fac04ec13d0199025e7b68e850c810226011823f04860fac09e808918f2023607a81708113008c09e8089011a08345768246811b08fc0f98e248113008c09e80f51e52057a041c105024d01f61218c14807700ec31686310286310c1188ee71b7901ce03e80730286043c23680d300e6050c03e8621021e01340488f4b1e0e036c002407d810201f45a6807303da050c02c8e8501be042c016888e80fb01f4040cfc30106028203ec073028618c43168ba91b6e037c5d381f3021636f402c888f1d0901ce31085d6807701f401d8073035901f601d807d18c608bc638407d83de08c470f406d976a064a01dc1bd169a01b403e80890102025c00b803b00c23cb4077406180c2005a044cbeb179a165436740819a3e01f403680451d7e03ba03ec06d18ae31c4039c59507ee16541fe809680db07bc62b806d03ce31aa036c04500da12f456a8b4d007901b656a8b4d008e13da030c13d008f025c01e803b1e9615c42b685110935011609e84f6807f0164073401980da090c1188e06802704cc00981b10099004e02285d7008a04a431c812b0156100407a80610026148c0828f6501c2002c03b8019022e0174088808d10420cc40428c4902f100de222823f1b95006e01b8473021e01640a28475021a01f4017801b1f4a008c01f80c1027a060c0be840d0246))) (q (q (ReplayFast.packedGroup 5 0x5e0998008802b00440004005800200140c581850f7d001600a802d000a003c08183b10016000c0c88e4b00320f3400e813b002e09047f8826c803b179c00f803d02de065c05c88148033040c740887f017204ec40a803c802b0984000800b00260d2c00783b106c2063c00e4005801e036400a8004801f00040088007800600a2000c00b005e074c04c8003016e0004007800704c20e3c44088c101ca22dc30080bf164e00c46448dc305421e22003c00f000600bc0e980011182002c00383d7016e026433e80ed01ca00641c783cf076621bc0188dc9004638c40138fc9230a05cc10b88a4804718a43138e2d03b23512007c02f03a600040038e812296002c04c800301ca18045938fc1001e040410f40198cfa00aa000c0e50032002c01781d3000e02dc04c9185017e01e41c7877704c219f4000817303323db46d34019801600bc0e9800707ae02dc0118fc9003208ec6444019801600bc0e98099003100be00980e9005e039400584f6805f004c063400f8c0202fc44081b3001e1a34019400b8016004e00185d68017004c017800b08020152017c06f1f85004e01c802f069a00d4020834b027a0704302817700263ba41054013827a004a01cc02f069a0d2c0009197005e0d2c000813d035500d609e80c6805f04f4072813d02a900ae09580628033068c00c808f0116248a00cc0c30345003e13780388007003c00c802b0c4204a400180a3008603a431d819d189a1d3401740038032003c00186210076028c01a403b825216243c2815a806b000c00c80c701ca13da017c01304a607fa007c019002600d40158003005e02dc11d803b018e003c106403b82a63db42d980e30baa008c2cb8066805f00bc01ac03b007e006400180351f2e01b201ac0e9006a0fec2cf8223034900fe01d8019007e004c01a8eef036900fe00c803b01d201d479c403b8032039400184f6805f0064055402b803200ac017808701ca3fd2017c03b005e3cb401f810301fa2a1c08d403f807600bc0018013013202ec03c817a8077000c015803b01d200fc094403b8086058c074402b8006004c04c80e5002602ec20687710ada47cc0638079005e05ea001c151027a06c4015837b1d7e04f400183f713c603aa01cc131110100ae09e8039018e00ac0434039827a05a40e4801300ee181401c812901561e1420084cd1eca002c035805d00f602548e78ee8807304f4094813d002605a42838151099e1004005860500ba3ba409581e500f500ae200800a803300ac09e8011013200e400c801b1d7e003200dc01b001900e60168133007601140048191156e07bc5a48b03007100ee0cd87710b12) (ReplayFast.packedGroup 2 0x74002817d00350016001800b001e005400e8005003e00dc76e401f8006002c00c8015003a0884006401d9fe23cfc0328e73167d00560078001028a0054002800b000600740be8fbb003e083421d81530b720c7200fc021001d00762eb819a803300640058b988033000c1a5801500160094076824b17c9)) (q (ReplayFast.packedGroup 1 0xc0168005027a00440148b49001a005c0cd4001800600040dc40058002000c35880050322001a002c01103a5000600c83d70002002c001800f002a) (ReplayFast.packedGroup 0 0x2004c001802d000a04f4006819b09ee04cc3aa80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25173 : (runProg 6 (evenMask 217) (s25173,get4 s25173 0) p25173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4431 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R Z5566 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R (R Z6733 u16 16) u80 80),Z1765,Z1765⟩,⟨(R Z2784 u126 126),Z7734,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4811 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R (R Z5745 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u40 Z2044 40),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z5125 u62 62) u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨(R u45 Z2306 45),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3498⟩,⟨⟨(R u76 Z605 76),(R (R Z5305 u62 62) u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1501 29),(R Z6402 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4567 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1003 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1828,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1828,Z1828⟩,⟨Z2840,Z7784,Z2840,Z2840⟩⟩,⟨⟨Z281,(R Z4842 u106 106),Z281,Z281⟩,⟨Z1205,(R (R Z5809 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2152,Z6995,Z2152,Z2152⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z452 65),Z5161,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z6236 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u109 Z2328 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3566⟩,⟨⟨Z671,Z5443,Z671,Z671⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6458 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7629 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4701 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R Z5656 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z6822 u88 88),Z1924,Z1924⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7852 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z298,(R (R Z4899 u62 62) u126 126),Z298,Z298⟩,⟨Z1221,Z5980,Z1221,Z1221⟩,⟨Z2220,(R (R Z7200 u16 16) u80 80),Z2220,Z2220⟩,Z3323⟩,⟨⟨(R u76 Z499 76),Z5224,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1426 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3619⟩,⟨⟨(R Z771 u80 80),Z5475,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z6536,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2617 113),(R Z7667 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R (R Z5696 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u103 Z336 103),Z5098,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1315,Z6034,Z1315,Z1315⟩,⟨(R u60 Z2245 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3417⟩,⟨⟨(R u76 Z546 76),(R Z5251 u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),Z6352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7521 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3707⟩,⟨⟨Z901,(R Z5525 u106 106),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6632,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z7691,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4505 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z991 20),Z5577,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1808 103),Z6773,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u63 Z2796 63),(R Z7740 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z256,Z4822,Z256,Z256⟩,⟨Z1172,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1172,Z1172⟩,⟨(R u40 Z2048 40),(R (R Z6939 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5132,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1359,Z6130,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3510⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5424 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1506 29),Z6412,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z7585,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1007 20),(R Z5618 u106 106),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1832,Z6801,Z1832,Z1832⟩,⟨Z2847,Z7819,Z2847,Z2847⟩⟩,⟨⟨Z286,Z4855,Z286,Z286⟩,⟨Z1209,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1209,Z1209⟩,⟨Z2159,(R (R Z7079 u16 16) u80 80),Z2159,Z2159⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z466,(R (R (R Z5176 u62 62) u106 106) u126 126),Z466,Z466⟩,⟨Z1409,Z6254,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3575⟩,⟨⟨Z714,Z5448,Z714,Z714⟩,⟨(R u29 Z1567 29),(R Z6472 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z7637 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4715 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z5663 u100 100),Z1095,Z1095⟩,⟨(R u40 Z1940 40),Z6829,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z308,(R Z5063 u100 100),Z308,Z308⟩,⟨(R u29 Z1261 29),Z5990,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2229,(R (R Z7300 u16 16) u80 80),Z2229,Z2229⟩,Z3333⟩,⟨⟨Z524,Z5229,Z524,Z524⟩,⟨(R u76 Z1442 76),(R (R Z6326 u16 16) u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7486 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3635⟩,⟨⟨Z776,(R Z5490 u106 106),Z776,Z776⟩,⟨(R (R Z1632 u16 16) u64 64),Z6548,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u60 Z2645 60),(R Z7671 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4123⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨Z1141,(R Z5712 u100 100),Z1141,Z1141⟩,⟨(R u103 Z2019 103),Z6863,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z343,(R Z5105 u100 100),Z343,Z343⟩,⟨Z1329,Z6048,Z1329,Z1329⟩,⟨Z2253,(R (R Z7406 u16 16) u80 80),Z2253,Z2253⟩,Z3451⟩,⟨⟨Z551,Z5264,Z551,Z551⟩,⟨(R u93 Z1489 93),Z6360,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z7547,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3716⟩,⟨⟨(R Z930 u84 84),(R Z5535 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z7703,Z2750,Z2750⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z995 20),Z5593,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,(R (R Z6782 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u103 Z2816 103),(R Z7753 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z264,Z4829,Z264,Z264⟩,⟨(R Z1195 u88 88),(R Z5775 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6948,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5141 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z6178,Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3528⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5431,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1529 93),Z6432,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z7591,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4608,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1011 20),(R Z5634 u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u40 Z1836 40),Z6808,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u40 Z2856 40),Z7828,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z290,(R Z4864 u100 100),Z290,Z290⟩,⟨(R u20 Z1213 20),(R (R Z5858 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2199,(R (R Z7117 u64 64) u88 88),Z2199,Z2199⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z479,(R (R Z5188 u62 62) u126 126),Z479,Z479⟩,⟨Z1413,(R (R Z6298 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩,⟨⟨(R Z721 u80 80),Z5459,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6484 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4754,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R (R (R Z5670 u62 62) u100 100) u126 126),Z1108,Z1108⟩,⟨Z1967,(R Z6838 u64 64),Z1967,Z1967⟩,Z2942⟩,⟨⟨Z328,(R (R Z5071 u62 62) u126 126),Z328,Z328⟩,⟨(R u93 Z1287 93),Z6006,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z7330,Z2237,Z2237⟩,Z3359⟩,⟨⟨(R Z534 u12 12),Z5238,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7500 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5501 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z6560,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7676 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4799,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1145 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6869,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u63 Z3016 63)⟩,⟨⟨Z347,(R (R Z5113 u62 62) u126 126),Z347,Z347⟩,⟨Z1336,(R Z6056 u88 88),Z1336,Z1336⟩,⟨(R u76 Z2275 76),(R (R Z7412 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3456⟩,⟨⟨Z557,(R (R (R Z5275 u62 62) u100 100) u126 126),Z557,Z557⟩,⟨(R u93 Z1493 93),Z6368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z7554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3735⟩,⟨⟨Z934,(R (R Z5540 u62 62) u126 126),Z934,Z934⟩,⟨Z1735,Z6668,Z1735,Z1735⟩,⟨Z2764,Z7718,Z2764,Z2764⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4553 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z5599,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1824 40),(R (R Z6787 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u103 Z2823 103),Z7759,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z270,(R (R Z4836 u62 62) u126 126),Z270,Z270⟩,⟨(R Z1199 u88 88),(R (R (R Z5784 u62 62) u100 100) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6980 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z5148 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z6190,Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3542⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5436 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R Z6448 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7615,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4665 u62 62) u106 106) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),Z6815,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2871,(R Z7836 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z294,(R Z4884 u106 106),Z294,Z294⟩,⟨Z1217,(R (R Z5972 u16 16) u80 80),Z1217,Z1217⟩,⟨Z2211,(R (R Z7193 u16 16) u80 80),Z2211,Z2211⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u76 Z488 76),(R Z5212 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u20 Z1418 20),(R (R Z6306 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2382,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3614⟩,⟨⟨(R Z746 u16 16),(R (R Z5466 u100 100) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z6496,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),(R Z7649 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4011 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4758 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,(R Z5687 u106 106),Z1117,Z1117⟩,⟨(R Z1971 u104 104),Z6845,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u60 Z2962 60)⟩,⟨⟨Z332,Z5091,Z332,Z332⟩,⟨Z1304,Z6020,Z1304,Z1304⟩,⟨Z2241,(R (R Z7342 u64 64) u88 88),Z2241,Z2241⟩,Z3384⟩,⟨⟨(R u76 Z542 76),(R (R Z5245 u62 62) u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1475 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2473,(R Z7509 u88 88),Z2473,Z2473⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6578,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7686 u64 64) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4804,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1149,Z1149⟩,⟨(R u103 Z2029 103),(R Z6873 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z359,Z5118,Z359,Z359⟩,⟨Z1347,Z6066,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨(R u76 Z595 76),(R Z5292 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z7571 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z979,(R (R (R Z5549 u62 62) u100 100) u126 126),Z979,Z979⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6708 u64 64),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2776,Z7727,Z2776,Z2776⟩,(R (R Z4364 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4463 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),(R Z5568 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),Z6755,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2785 u126 126),Z7736,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,Z4815,Z244,Z244⟩,⟨Z1167,(R (R Z5748 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u40 Z2045 40),(R (R Z6935 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u40 Z369 40),Z5127,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1356,(R (R Z6110 u16 16) u80 80),Z1356,Z1356⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3505⟩,⟨⟨(R u76 Z606 76),(R (R Z5308 u62 62) u126 126),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1502 29),(R Z6404 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z7578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4568 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1004 20),(R Z5608 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1829 40),Z6796,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2841,Z7785,Z2841,Z2841⟩⟩,⟨⟨Z282,Z4844,Z282,Z282⟩,⟨(R u20 Z1206 20),(R (R Z5812 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,Z7016,Z2156,Z2156⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z455,(R (R Z5163 u62 62) u126 126),Z455,Z455⟩,⟨Z1406,Z6240,Z1406,Z1406⟩,⟨Z2329,(R (R Z7451 u16 16) u80 80),Z2329,Z2329⟩,Z3570⟩,⟨⟨(R Z694 u16 16),(R Z5444 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6460 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R Z7632 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4702 u62 62) u126 126),Z88,Z88⟩,⟨(R u93 Z1076 93),Z5657,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1925 40),(R Z6823 u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z299,Z5058,Z299,Z299⟩,⟨Z1254,(R Z5984 u88 88),Z1254,Z1254⟩,⟨Z2223,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2223,Z2223⟩,Z3325⟩,⟨⟨Z502,(R Z5225 u100 100),Z502,Z502⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z6316 u16 16) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2395 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3620⟩,⟨⟨(R Z772 u80 80),Z5477,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6542,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2626,(R Z7668 u88 88),Z2626,Z2626⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4770,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,(R (R Z5700 u62 62) u126 126),Z1138,Z1138⟩,⟨(R Z1976 u104 104),Z6851,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z340,(R (R Z5100 u62 62) u126 126),Z340,Z340⟩,⟨Z1323,(R (R Z6042 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2247,(R (R Z7400 u16 16) u80 80),Z2247,Z2247⟩,Z3422⟩,⟨⟨(R u76 Z547 76),(R (R Z5256 u62 62) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),(R Z6354 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7525,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3708⟩,⟨⟨Z908,Z5526,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6636,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),Z7694,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4215 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4507 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R (R Z5579 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1809 103),(R (R Z6779 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u63 Z2802 63),Z7748,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z261,(R (R Z4824 u62 62) u126 126),Z261,Z261⟩,⟨Z1187,(R (R Z5768 u100 100) u106 106),Z1187,Z1187⟩,⟨(R u40 Z2049 40),(R (R Z6941 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5136 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1360,Z6146,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3512⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5426,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1508 29),Z6424,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z7586,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4595 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1008 20),Z5619,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1833,Z6803,Z1833,Z1833⟩,⟨(R u40 Z2850 40),Z7820,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z287,(R (R Z4857 u62 62) u126 126),Z287,Z287⟩,⟨Z1210,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1210,Z1210⟩,⟨Z2189,(R (R Z7080 u16 16) u80 80),Z2189,Z2189⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z476,Z5179,Z476,Z476⟩,⟨Z1410,Z6270,Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3577⟩,⟨⟨(R Z718 u80 80),(R (R Z5452 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6474 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R Z7638 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4716 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1096,(R Z5666 u100 100),Z1096,Z1096⟩,⟨Z1943,Z6830,Z1943,Z1943⟩,(R u113 Z2933 113)⟩,⟨⟨Z314,Z5064,Z314,Z314⟩,⟨Z1278,Z5992,Z1278,Z1278⟩,⟨Z2232,(R (R Z7301 u16 16) u80 80),Z2232,Z2232⟩,Z3337⟩,⟨⟨Z525,(R (R Z5233 u62 62) u126 126),Z525,Z525⟩,⟨(R u76 Z1445 76),(R (R Z6328 u16 16) u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2412 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z6550,Z1639,Z1639⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7673 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z4124⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4777 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1142 u88 88),(R (R (R Z5715 u62 62) u100 100) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),Z6864,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u103 Z344 103),(R Z5108 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,Z6050,Z1330,Z1330⟩,⟨(R u60 Z2254 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3452⟩,⟨⟨Z554,(R (R Z5266 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1490 93),Z6362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z7549,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R Z931 u84 84),Z5536,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z6656,Z1712,Z1712⟩,⟨Z2753,Z7712,Z2753,Z2753⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4545 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z996 20),Z5594,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,(R (R Z6783 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2817,Z7754,Z2817,Z2817⟩⟩,⟨⟨Z265,(R Z4831 u106 106),Z265,Z265⟩,⟨(R Z1196 u88 88),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6952,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3068 60)⟩,⟨⟨Z406,Z5142,Z406,Z406⟩,⟨Z1376,Z6182,Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3531⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5432,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1531 93),Z6436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7594,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4615 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1014 20),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u40 Z1837 40),Z6809,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2859 40),Z7830,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z291,(R (R (R Z4866 u62 62) u100 100) u126 126),Z291,Z291⟩,⟨(R u20 Z1214 20),(R (R Z5864 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2205,(R Z7127 u64 64),Z2205,Z2205⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z480 u12 12),Z5208,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1414,(R (R Z6300 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3595⟩,⟨⟨Z722,Z5460,Z722,Z722⟩,⟨(R u93 Z1582 93),(R Z6488 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R Z7643 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4755,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R Z5673 u106 106),Z1111,Z1111⟩,⟨Z1968,Z6841,Z1968,Z1968⟩,Z2946⟩,⟨⟨Z329,Z5088,Z329,Z329⟩,⟨(R u93 Z1292 93),Z6008,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,(R Z7334 u88 88),Z2238,Z2238⟩,Z3373⟩,⟨⟨(R Z536 u12 12),(R Z5240 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,(R Z7501 u88 88),Z2435,Z2435⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5504 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z6562,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7677 u64 64) u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4800,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1146,(R Z5732 u106 106),Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z6870,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u63 Z3018 63)⟩,⟨⟨Z353,Z5115,Z353,Z353⟩,⟨Z1342,Z6058,Z1342,Z1342⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z7413 u16 16) u80 80),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3458⟩,⟨⟨Z564,(R Z5278 u106 106),Z564,Z564⟩,⟨(R u93 Z1494 93),Z6376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R Z7566 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩,⟨⟨Z936,(R Z5542 u100 100),Z936,Z936⟩,⟨Z1736,(R Z6672 u64 64),Z1736,Z1736⟩,⟨Z2770,Z7720,Z2770,Z2770⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4555 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1000 20),(R Z5601 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u40 Z1825 40),(R (R Z6788 u16 16) u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u103 Z2829 103),Z7776,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z275,Z4838,Z275,Z275⟩,⟨(R u20 Z1202 20),(R Z5798 u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2133 u106 106),Z6987,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5150 u100 100) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z6210,Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3555⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5438,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6450 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z7618,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1056 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2877,Z7840,Z2877,Z2877⟩⟩,⟨⟨Z295,(R (R (R Z4887 u62 62) u106 106) u126 126),Z295,Z295⟩,⟨(R u20 Z1218 20),Z5974,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2212,(R (R Z7195 u16 16) u80 80),Z2212,Z2212⟩,Z3319⟩,⟨⟨Z491,Z5213,Z491,Z491⟩,⟨(R u60 Z1420 60),(R (R Z6308 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2383 45),(R (R Z7474 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3615⟩,⟨⟨(R Z747 u16 16),(R Z5469 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1604 u127 127),Z6510,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2614 113),(R Z7653 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1119,Z1119⟩,⟨(R Z1972 u104 104),Z6846,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u103 Z333 103),Z5093,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨Z2242,Z7343,Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u76 Z543 76),Z5247,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7510 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3689⟩,⟨⟨Z883,Z5516,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4806 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z5739,Z1154,Z1154⟩,⟨(R u40 Z2041 40),(R Z6883 u64 64),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u40 Z360 40),(R Z5120 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1348,Z6078,Z1348,Z1348⟩,⟨(R u45 Z2301 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨(R u76 Z599 76),(R Z5294 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1498 93),Z6388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R Z7572 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨Z980,(R Z5552 u106 106),Z980,Z980⟩,⟨(R Z1761 u100 100),(R Z6710 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2779,Z7730,Z2779,Z2779⟩,(R (R Z4416 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4475 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,(R (R (R Z5570 u62 62) u106 106) u126 126),Z988,Z988⟩,⟨Z1789,Z6769,Z1789,Z1789⟩,⟨(R Z2786 u126 126),Z7738,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z247,(R Z4819 u106 106),Z247,Z247⟩,⟨Z1169,(R (R Z5754 u100 100) u106 106),Z1169,Z1169⟩,⟨(R u40 Z2046 40),(R (R Z6936 u16 16) u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u40 Z372 40),(R Z5128 u100 100),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1357,Z6120,Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3506⟩,⟨⟨(R u76 Z607 76),Z5420,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1503 29),Z6408,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z7579,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4576 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1005 20),(R Z5613 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1830 40),Z6797,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u40 Z2843 40),(R Z7786 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z284,(R (R Z4847 u62 62) u126 126),Z284,Z284⟩,⟨(R u20 Z1207 20),(R Z5838 u106 106),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2157,Z7017,Z2157,Z2157⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z459,(R Z5172 u106 106),Z459,Z459⟩,⟨Z1407,(R Z6246 u88 88),Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨(R Z695 u16 16),Z5445,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R Z6468 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z7633 u88 88),Z2575,Z2575⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4703 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z5658,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1936 40),(R Z6826 u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z300,Z5060,Z300,Z300⟩,⟨(R u29 Z1255 29),Z5986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z7272,Z2224,Z2224⟩,Z3327⟩,⟨⟨(R Z510 u106 106),Z5226,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z6322 u16 16) u80 80),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7481 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3632⟩,⟨⟨(R Z773 u80 80),(R (R Z5479 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6544,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2628,(R Z7669 u88 88),Z2628,Z2628⟩,(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z5703 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u103 Z2015 103),Z6853,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999⟩,⟨⟨(R u103 Z341 103),Z5103,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,(R (R Z6044 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u60 Z2248 60),(R (R Z7402 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3424⟩,⟨⟨(R u76 Z548 76),(R Z5258 u100 100),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),(R Z6356 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z7528,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3710⟩,⟨⟨Z926,(R (R Z5530 u62 62) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6640,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z7695,Z2731,Z2731⟩,(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4515 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z993 20),(R (R Z5582 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1815 u100 100),(R (R Z6780 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2805 63),Z7749,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z262,Z4826,Z262,Z262⟩,⟨Z1193,(R (R Z5770 u100 100) u106 106),Z1193,Z1193⟩,⟨(R u40 Z2050 40),(R (R Z6943 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5138 u100 100),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1363,Z6148,Z1363,Z1363⟩,⟨(R u109 Z2317 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3521⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5427,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1527 93),Z6426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z7587 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1009 20),(R (R Z5623 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1834,(R Z6805 u64 64),Z1834,Z1834⟩,⟨(R u40 Z2852 40),Z7821,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z288,(R Z4859 u100 100),Z288,Z288⟩,⟨Z1211,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1211,Z1211⟩,⟨Z2197,(R Z7106 u64 64),Z2197,Z2197⟩,Z3310⟩,⟨⟨Z477,(R (R Z5181 u62 62) u126 126),Z477,Z477⟩,⟨Z1411,(R (R Z6294 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3578⟩,⟨⟨(R Z719 u80 80),(R Z5457 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6476 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2591 49),(R Z7640 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4751,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,(R Z5667 u100 100),Z1098,Z1098⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,(R u113 Z2934 113)⟩,⟨⟨Z317,(R Z5066 u106 106),Z317,Z317⟩,⟨(R u93 Z1281 93),Z5996,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R (R Z7305 u16 16) u80 80),Z2235,Z2235⟩,Z3339⟩,⟨⟨Z530,Z5236,Z530,Z530⟩,⟨(R u76 Z1451 76),(R (R Z6330 u16 16) u80 80),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7494,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5497 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z6552,Z1645,Z1645⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7674 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z4143⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4779,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1143 u88 88),(R Z5718 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),Z6866,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 Z345 103),Z5109,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1333,Z6052,Z1333,Z1333⟩,⟨(R u60 Z2256 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3454⟩,⟨⟨Z555,(R Z5268 u100 100),Z555,Z555⟩,⟨(R u93 Z1491 93),Z6364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R Z932 u84 84),Z5537,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,Z6660,Z1723,Z1723⟩,⟨Z2757,Z7715,Z2757,Z2757⟩,(R (R Z4247 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4547 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z997 20),(R (R Z5596 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,(R (R Z6784 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u103 Z2819 103),Z7756,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z266,Z4833,Z266,Z266⟩,⟨(R Z1197 u88 88),(R Z5779 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6971 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u1 Z408 1),Z5144,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z6184,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3536⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5433 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6440,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z7603,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4651 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1015 20),(R (R Z5641 u62 62) u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1838,Z6811,Z1838,Z1838⟩,⟨Z2867,(R Z7831 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z292,Z4872,Z292,Z292⟩,⟨Z1215,Z5954,Z1215,Z1215⟩,⟨Z2209,(R Z7169 u64 64),Z2209,Z2209⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R Z483 u12 12),Z5209,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u20 Z1415 20),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2364 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3596⟩,⟨⟨Z724,(R (R Z5462 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1590 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R Z7645 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5674,Z1114,Z1114⟩,⟨Z1969,Z6842,Z1969,Z1969⟩,(R u60 Z2950 60)⟩,⟨⟨(R u103 Z330 103),Z5089,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,(R Z7336 u88 88),Z2239,Z2239⟩,Z3375⟩,⟨⟨(R u76 Z539 76),Z5242,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7505 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5510,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6564,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7681 u64 64) u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z4167⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4802,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1147 u88 88),(R Z5733 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6871,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3041⟩,⟨⟨Z356,Z5116,Z356,Z356⟩,⟨Z1344,Z6062,Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩,⟨⟨(R u76 Z593 76),Z5281,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1495 93),Z6378,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z7567 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3739⟩,⟨⟨(R u20 Z941 20),(R (R Z5544 u100 100) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1737,Z6680,Z1737,Z1737⟩,⟨Z2772,Z7721,Z2772,Z2772⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4556 u100 100),Z35,Z35⟩,⟨(R u20 Z1001 20),Z5602,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1826,(R (R Z6790 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u103 Z2832 103),Z7779,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z276,(R Z4839 u100 100),Z276,Z276⟩,⟨Z1203,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1203,Z1203⟩,⟨Z2150,Z6992,Z2150,Z2150⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z6212,Z1385,Z1385⟩,⟨(R u109 Z2325 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5439,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z6452 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z7620,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),(R Z5653 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z6819 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7841 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z296,(R (R Z4892 u62 62) u126 126),Z296,Z296⟩,⟨(R u20 Z1219 20),Z5976,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2217,(R (R Z7196 u16 16) u80 80),Z2217,Z2217⟩,Z3320⟩,⟨⟨(R u76 Z496 76),(R Z5215 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6310 u16 16) u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7476 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3617⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5471 u62 62) u100 100) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z6512,Z1606,Z1606⟩,⟨(R u113 Z2615 113),(R Z7654 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4761 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5693,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z6847 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z334,(R Z5095 u106 106),Z334,Z334⟩,⟨Z1309,(R Z6028 u64 64),Z1309,Z1309⟩,⟨Z2243,Z7381,Z2243,Z2243⟩,Z3412⟩,⟨⟨(R u76 Z544 76),(R Z5248 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2484 u80 80),(R (R Z7511 u64 64) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3690⟩,⟨⟨(R u20 Z894 20),(R (R Z5519 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6584,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2693 49),Z7688,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4807,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R (R Z5741 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u40 Z2042 40),(R (R Z6886 u16 16) u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u40 Z363 40),Z5121,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1353,Z6080,Z1353,Z1353⟩,⟨(R u45 Z2302 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5296 u62 62) u106 106) u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1499 93),Z6392,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R Z7575 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨(R Z983 u84 84),Z5555,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6716 u16 16) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2781 u126 126),(R Z7731 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),(R (R Z5575 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1791 u39 39),Z6770,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2787,Z7739,Z2787,Z2787⟩⟩,⟨⟨Z255,Z4821,Z255,Z255⟩,⟨Z1170,(R Z5757 u100 100),Z1170,Z1170⟩,⟨(R u40 Z2047 40),(R (R Z6937 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z3056 60)⟩,⟨⟨Z380,(R Z5131 u106 106),Z380,Z380⟩,⟨Z1358,(R Z6124 u88 88),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3508⟩,⟨⟨(R u76 Z611 76),Z5422,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1505 29),Z6410,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z7582,Z2522,Z2522⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1006 20),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u40 Z1831 40),Z6799,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2844,Z7818,Z2844,Z2844⟩⟩,⟨⟨Z285,(R Z4852 u106 106),Z285,Z285⟩,⟨(R u20 Z1208 20),(R Z5839 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2158,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2158,Z2158⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z465,(R Z5174 u106 106),Z465,Z465⟩,⟨Z1408,(R Z6248 u88 88),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3574⟩,⟨⟨Z696,(R Z5447 u106 106),Z696,Z696⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6470 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2578 49),(R Z7636 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4704 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z5661 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u40 Z1937 40),(R (R Z6828 u64 64) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z302,Z5062,Z302,Z302⟩,⟨(R u29 Z1260 29),Z5988,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2225,(R (R Z7298 u16 16) u80 80),Z2225,Z2225⟩,Z3328⟩,⟨⟨Z512,(R Z5228 u106 106),Z512,Z512⟩,⟨Z1440,(R (R Z6324 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩,⟨⟨(R Z774 u80 80),(R Z5488 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6546,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z7670 u88 88),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,Z4772,Z139,Z139⟩,⟨Z1140,(R (R Z5710 u100 100) u106 106),Z1140,Z1140⟩,⟨(R u103 Z2016 103),Z6854,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u103 Z342 103),Z5104,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,Z6046,Z1328,Z1328⟩,⟨(R u60 Z2250 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3427⟩,⟨⟨Z550,(R Z5261 u106 106),Z550,Z550⟩,⟨(R u93 Z1488 93),Z6358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z7546,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3715⟩,⟨⟨Z927,(R Z5532 u100 100),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6644,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,Z7698,Z2734,Z2734⟩,(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4527 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z994 20),Z5589,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u40 Z1819 40),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2810 u39 39),Z7751,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z263,Z4827,Z263,Z263⟩,⟨Z1194,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z1194,Z1194⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z6944 u16 16) u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5139,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R Z6168 u64 64),Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3527⟩,⟨⟨(R u76 Z615 76),(R (R Z5429 u62 62) u126 126),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1528 93),Z6428,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z7590,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4607,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1010 20),(R Z5633 u106 106),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u40 Z1835 40),Z6807,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2853,Z7823,Z2853,Z2853⟩⟩,⟨⟨Z289,(R (R Z4861 u100 100) u106 106),Z289,Z289⟩,⟨(R u20 Z1212 20),(R (R Z5855 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2198,(R Z7107 u88 88),Z2198,Z2198⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z478,(R (R Z5185 u62 62) u126 126),Z478,Z478⟩,⟨Z1412,(R (R Z6296 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3589⟩,⟨⟨(R Z720 u80 80),Z5458,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6480 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R Z7641 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4753,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R Z5668 u100 100),Z1107,Z1107⟩,⟨Z1957,Z6834,Z1957,Z1957⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z323 u39 39),Z5069,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),Z6004,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2236,Z2236⟩,Z3352⟩,⟨⟨Z531,(R Z5237 u100 100),Z531,Z531⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z6332 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2421 109),Z7498,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5499,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6554,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7675 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z4145⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4782 u62 62) u126 126),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1144 u88 88),Z5719,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6868 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u103 Z346 103),Z5111,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,(R Z6054 u88 88),Z1335,Z1335⟩,⟨(R u60 Z2259 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3455⟩,⟨⟨Z556,(R (R Z5270 u100 100) u106 106),Z556,Z556⟩,⟨(R u93 Z1492 93),Z6366,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩,⟨⟨(R Z933 u84 84),Z5538,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,Z6664,Z1734,Z1734⟩,⟨Z2763,Z7716,Z2763,Z2763⟩,(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4548 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z998 20),(R Z5598 u100 100),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1823 40),(R (R Z6786 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2820,Z7757,Z2820,Z2820⟩⟩,⟨⟨Z267,Z4834,Z267,Z267⟩,⟨(R Z1198 u88 88),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6975 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5146 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,(R Z6188 u88 88),Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6444,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z7612,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4657 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5643,Z1042,Z1042⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,⟨Z2868,Z7833,Z2868,Z2868⟩⟩,⟨⟨Z293,(R (R Z4874 u62 62) u126 126),Z293,Z293⟩,⟨Z1216,(R (R Z5970 u16 16) u80 80),Z1216,Z1216⟩,⟨Z2210,(R (R Z7192 u16 16) u80 80),Z2210,Z2210⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u76 Z486 76),Z5211,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u60 Z1417 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7472 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3613⟩,⟨⟨(R Z745 u16 16),(R Z5464 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z6494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z7646 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4757,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,(R (R Z5678 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1970,Z6843,Z1970,Z1970⟩,(R u60 Z2961 60)⟩,⟨⟨Z331,Z5090,Z331,Z331⟩,⟨(R u93 Z1299 93),Z6016,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,(R Z7341 u88 88),Z2240,Z2240⟩,Z3382⟩,⟨⟨(R u76 Z541 76),Z5243,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1474 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2467,(R Z7507 u88 88),Z2467,Z2467⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6576,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7684 u64 64) u88 88),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4803 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R Z5734 u106 106),Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),Z6872,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3045⟩,⟨⟨(R u40 Z357 40),(R Z5117 u100 100),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1345,Z6064,Z1345,Z1345⟩,⟨(R u45 Z2298 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩,⟨⟨(R u76 Z594 76),(R (R Z5283 u62 62) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1496 93),Z6382,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z7568 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3741⟩,⟨⟨Z962,(R Z5546 u100 100),Z962,Z962⟩,⟨(R (R Z1759 u100 100) u106 106),Z6704,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2773,(R Z7722 u64 64),Z2773,Z2773⟩,(R (R Z4363 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4563 u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1002 20),Z5603,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1827,(R (R Z6791 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2835 u127 127),Z7782,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z277,Z4840,Z277,Z277⟩,⟨Z1204,(R (R Z5805 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2151,Z6994,Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),(R Z5158 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6226,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5441 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z6456 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),(R Z7622 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4687 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,Z5654,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6820 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7842 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z297,(R (R Z4896 u62 62) u126 126),Z297,Z297⟩,⟨(R u20 Z1220 20),Z5978,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2218,(R (R Z7199 u16 16) u80 80),Z2218,Z2218⟩,Z3321⟩,⟨⟨(R u76 Z497 76),(R (R Z5220 u62 62) u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u20 Z1424 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2386 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3618⟩,⟨⟨Z750,(R Z5474 u106 106),Z750,Z750⟩,⟨(R Z1627 u16 16),Z6534,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2616 113),(R Z7658 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4766 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5694,Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z6849,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u103 Z335 103),Z5096,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1310,Z6032,Z1310,Z1310⟩,⟨Z2244,(R (R Z7398 u16 16) u80 80),Z2244,Z2244⟩,Z3413⟩,⟨⟨(R u76 Z545 76),Z5249,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),Z6350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7517,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3691⟩,⟨⟨Z900,Z5521,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2694 49),Z7690,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4809,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,Z5743,Z1158,Z1158⟩,⟨(R u40 Z2043 40),(R (R Z6932 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R Z3049 u124 124)⟩,⟨⟨Z365,Z5123,Z365,Z365⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨(R u45 Z2305 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3496⟩,⟨⟨(R u76 Z601 76),(R (R Z5301 u62 62) u126 126),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1500,Z6396,Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R Z7576 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨(R Z984 u84 84),(R (R Z5557 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1763 u106 106),Z6724,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2782 u126 126),(R Z7732 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4429 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25173 ok25173)
