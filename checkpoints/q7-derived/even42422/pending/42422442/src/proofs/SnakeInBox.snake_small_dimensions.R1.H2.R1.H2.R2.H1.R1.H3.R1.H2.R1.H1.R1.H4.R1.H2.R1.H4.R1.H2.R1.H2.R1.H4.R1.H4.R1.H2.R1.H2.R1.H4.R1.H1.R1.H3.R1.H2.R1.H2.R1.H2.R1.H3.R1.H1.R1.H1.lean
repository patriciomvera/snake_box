import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s41335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 9076545763175022510100) (lf 57349)) (node (lf 1417261) (lf 138551552344148) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 7896026214343152943150) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 137999715794980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 4899282953) (lf 92369915805726) (lf 972885282657959972) (lf 4899282953)) (node (lf 16308953267) (lf 98961684070430) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1135006070466052148) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 1130533264412213352) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3691241495) (lf 900814488306475052) (lf 9076861034940148318264) (lf 3691241495)) (node (lf 4362543157) (lf 7527055300772736909352) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8855446067257749012544) (lf 6510321749) (lf 6510321749)) (node (lf 206715971502136) (lf 882780299124572168) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 30239724216359) (lf 1008906378532118582) (lf 1153056760107286632) (lf 30239724216359)) (node (lf 680003) (lf 9297942734051098345516) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 137997836746760) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1153030365653811212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3473761) (lf 9076861015148939018260) (lf 1597587)) (node (lf 129753983254668) (lf 123158389571680) (lf 129753983254668) (lf 129753983254668)) (node (lf 59928820162629) (lf 8855337970971087274030) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1130537658029604902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 909820592747806859) (lf 112161125400606) (lf 140751985213476) (lf 909820592747806859)) (node (lf 101716973625493) (lf 918839882200645662) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 8855301946572114755638) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038683465875464) (lf 1135001675037114412) (lf 1098997069488488516) (lf 1261038683465875464)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1008916276150272072) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1044953869933412360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486285992611741450374) (lf 963875879145439267) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 9297978762848117375020) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 138003205947404) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 9002677718788222386190) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 9076626829067826954262) (lf 13221601413)) (node (lf 131404458746023) (lf 92364614205470) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 9298122879135705120814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855504637150434525356) (lf 138001863278660) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745222791) (lf 10939777054) (lf 1044926379995037734) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1135019264605519902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1080963973643927606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 6789077433839769534472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 86441664369572064459407374)) (node (lf 137451705614506) (lf 7896107275837910876200) (lf 137451705614506) (lf 137451705614506)) (node (lf 15101305049) (lf 1080976069211586636) (lf 15101305049) (lf 15101305049)) (node (lf 141304157569216) (lf 972858892767887372) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7046766629) (lf 109964249694280) (lf 7046766629) (lf 7046766629)) (node (lf 118210990497927) (lf 918828887621337132) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1130537656418992142) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9076536752677232869390) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1153056754604359702) (lf 10134560903)) (node (lf 368681) (lf 1135001672419213342) (lf 368681) (lf 368681)) (node (lf 1071978770662473870) (lf 8855301945472603127860) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 1130537660177088582) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 107213658685480) (lf 1153029269094957112) (lf 12013723795)) (node (lf 135802505322663) (lf 138546921832478) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 8855337980866691924032) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 7305658325498614562824) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 1008905279020490804) (lf 140753863868496) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 8855401018067335692328) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1080981566769725526) (lf 1892515) (lf 1892515)) (node (lf 3457291) (lf 1153011673955860492) (lf 3457291) (lf 3457291))) (node (node (lf 128104447385737) (lf 1008918473160097859) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101424440460528091144) (lf 9298167914032467279916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080992019110461608) (lf 140754333892628) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424585) (lf 1044913185855504398) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1153022669609173012) (lf 1138821)) (node (lf 7315234853) (lf 1080981565829988419) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 819750798149206062) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 1130534359360454692) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 109960357789828) (lf 95668450738206) (lf 8560181053094384680996) (lf 109960357789828)) (node (lf 31339638464533) (lf 1135006070465789982) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9298122882434240004148) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 140754334580840) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 891820483728162884) (lf 47832447049751)) (node (lf 466997) (lf 8855220874082240544808) (lf 466997) (lf 466997)) (node (lf 8389369941) (lf 1135012667670364224) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 1153029265873731592) (lf 1007723) (lf 1007723))) (node (node (lf 88859811120682653817520134) (lf 1080963973643788342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7527082324569524437036) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130533257969762312) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1071933684510752780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 972867689532129302) (lf 4630585349)) (node (lf 4228243495) (lf 131949851967555) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114947140) (lf 7896125293534955274286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 1130512370469748792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472331) (lf 117653516083230) (lf 972878685722312742) (lf 13758472331)) (node (lf 828761849185206420) (lf 1135012667535654942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 8265042165009354391606) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566579) (lf 1152998479547695112) (lf 8389566579) (lf 8389566579))) (node (node (lf 153935386148872) (lf 107213927465004) (lf 9076861041537218084932) (lf 153935386148872)) (node (lf 1007677) (lf 8855256902879259574312) (lf 1007677) (lf 1007677)) (node (lf 1843423) (lf 963882476215369804) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 140751984984072) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2751782949) (lf 1080969474624847936) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 864785692092792876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1130534357749841932) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 972859992413749262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3244399) (lf 1153029266813255702) (lf 1105927)) (node (lf 1071952929991475342) (lf 1134999473395925022) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097415308) (lf 1008901982499110958) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 5435940877) (lf 878296496611885096) (lf 1044953871946678310) (lf 5435940877)) (node (lf 101717107957927) (lf 131948912214046) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8855401025763917086774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 8559964864919107715080) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 319523) (lf 1135002774548742190) (lf 129756868477008) (lf 319523)) (node (lf 4094074925) (lf 900812292907139112) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1135024762163740756) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 675616915288408076) (lf 3162371) (lf 3162371))) (node (node (lf 3825541129) (lf 1080973869248479299) (lf 3825541129) (lf 3825541129)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258185) (lf 1130493676355878932) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 972868789983297572) (lf 11208351879)) (node (lf 532521) (lf 864786790262095902) (lf 532521) (lf 532521)) (node (lf 6510223437) (lf 900818887158333492) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 138004279394384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 1044936275599687736) (lf 1220629)) (node (lf 9076653869361651925142) (lf 7379472340983537303592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 7896125303430559924288) (lf 1827037) (lf 1827037)) (node (lf 135805928259766) (lf 9002758780282980319240) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 125905692598437) (lf 98966986276916) (lf 1099005866923688040) (lf 125905692598437)) (node (lf 12819292335) (lf 9298167911833444024360) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1135030259856408672) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 7305739392490930634764) (lf 3178773) (lf 3178773))) (node (node (lf 1044928033423917192) (lf 1135019267223158860) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125765) (lf 1135001672554086444) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1130511268676403222) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 1044953870336065550) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 9002902902068126203924) (lf 1138823)) (node (lf 95119232770189) (lf 117656200593475) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 1130504672680280102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 109962438189188) (lf 100066497314846) (lf 1062939679261327396) (lf 109962438189188)) (node (lf 93091568025198314593337380) (lf 918834384642424862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 1008905281033994292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771))) (node (node (lf 117657878806662) (lf 963864884029186092) (lf 118760409792580) (lf 117657878806662)) (node (lf 101717107974313) (lf 7379508369780556333096) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843421) (lf 918844283602698312) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 107214598553654) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 9297969755648862617644) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 140754333794312) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 1062968268711362572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 7449468943) (lf 138551552360572) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114897932) (lf 918829989951537198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 1130534360702631992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 123151745310750) (lf 1153022670817132582) (lf 112711552835717)) (node (lf 1098979476296204436) (lf 1008916274136809502) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116164807) (lf 918834385179476022) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566549) (lf 972855593964519432) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220749) (lf 878307492130979886) (lf 1062958370958999622) (lf 1220749)) (node (lf 417835) (lf 864783493069537320) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 8265105227498765598796) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 1153055654153191432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541159) (lf 1135014321366990912) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 9298023798844391161900) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 1130494775464869902) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 7231862345302922264590) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 140747555340310) (lf 1543626759)) (node (lf 3154485289) (lf 819749693805658142) (lf 3154485289) (lf 3154485289)) (node (lf 14966907023) (lf 7084369478396991160372) (lf 14966907023) (lf 14966907023)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5435924489) (lf 864783498371137576) (lf 1153049059096592422) (lf 5435924489)) (node (lf 135802505339063) (lf 1080981565829988382) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564376776) (lf 9298167919530025418806) (lf 14564376776) (lf 14564376776)) (node (lf 8523800679) (lf 6789140484234552836104) (lf 8523800679) (lf 8523800679))) (node (node (lf 1368227) (lf 864790095440904244) (lf 17181638736) (lf 1368227)) (node (lf 4362592311) (lf 8855355982071061905448) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 123153758814292) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 6125057699778824273932) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335525) (lf 109962102554696) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1080958476085788716) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1130511268542185492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 972878684111699982) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 828752496758816804) (lf 13356032135)) (node (lf 11216124835161132335144) (lf 1008901980485435422) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 7583965257) (lf 900818889976905780) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 138005219033168) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182981059645083369476) (lf 783720904101576748) (lf 140749837041720) (lf 10182981059645083369476)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 963875879145603136) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 828737103596027912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 918834384642424867) (lf 1099008065946943596) (lf 99517413499013)) (node (lf 12953575609) (lf 6641611587432091074604) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 1130485978969063432) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 8707691942095406694412) (lf 3424537) (lf 3424537))) (node (node (lf 3154485291) (lf 112163273293900) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 7896017207143898185774) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 1130534358420930582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490125) (lf 1153049057485979662) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 140747421122580) (lf 1204363)) (node (lf 95119165653132) (lf 1135030262339436640) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772246155) (lf 864786794422992942) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630434348) (lf 138003206160422) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476770955) (lf 105564055535646) (lf 140748494864420) (lf 11476770955)) (node (lf 134702591025331) (lf 1080963973643681822) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 7379562420672666271798) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 1008913530458210348) (lf 1098986069003206724) (lf 1543675913)) (node (lf 105565532897460) (lf 8264952085320225423400) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 109959619182664) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 1062924286098538504) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1130504670935449612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 1153049057351761932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 828744800177422358) (lf 11074084997)) (node (lf 96218744414351) (lf 819747494782369822) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1135002771931168814) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 140754334187576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497675) (lf 131954482479134) (lf 972886382303821862) (lf 2080497675)) (node (lf 65424767508503) (lf 112155823800350) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 9298077847537477845046) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 8707529810309797806088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 918841538044854318) (lf 1044953874094161990) (lf 10551816850382935736334)) (node (lf 2056383) (lf 9298023796645367906344) (lf 2056383) (lf 2056383)) (node (lf 193520556802128) (lf 8855446073854818779212) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304224686273) (lf 639588118269378572) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 57728185999399) (lf 918844286085726280) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430052551) (lf 8265042159511796252716) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 137998239399950) (lf 16577847527) (lf 16577847527)) (node (lf 3506491) (lf 8560027918612425900046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 140751985098774) (lf 4764917767)) (node (lf 385065) (lf 94563637493790) (lf 385065) (lf 385065)) (node (lf 122059348295822) (lf 7379562419573154644020) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192090799) (lf 138003206422598) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 918826688060915747) (lf 972885284000137272) (lf 1543675923)) (node (lf 100617327796375) (lf 1135030259721961502) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 1135007170112225334) (lf 761939) (lf 761939)) (node (lf 7986667575) (lf 8560027915313891016712) (lf 7986667575) (lf 7986667575))) (node (node (lf 29140078370853) (lf 98961684193332) (lf 1099008059235991632) (lf 29140078370853)) (node (lf 4228309039) (lf 1080956277062533160) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 8855446079352376918102) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 738667310071709708) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160359) (lf 112163272949836) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 8855401020266358947884) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1130531059751780372) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293511) (lf 1153029266276384782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899020807) (lf 3441023) (lf 9002839860469435924516) (lf 4899020807)) (node (lf 12282405043) (lf 819754091852234782) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9298077846437966217268) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 138004682965102) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 819749701120606252) (lf 140751985377336) (lf 1237015)) (node (lf 4362543159) (lf 6641611585233067819048) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 105561572671552) (lf 2056403) (lf 2056403)) (node (lf 7852597305) (lf 9002839845076273135624) (lf 7852597305) (lf 7852597305))) (node (node (lf 8412490009117514285188) (lf 963870381587218467) (lf 140753998905462) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 7527055302971760164908) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 882780298318929928) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 972885281047347212) (lf 3359007) (lf 3359007))) (node (node (lf 11745452171) (lf 123158389325908) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 810743598894448686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1130494776941264932) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 972859992816402452) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286727) (lf 3490133) (lf 828743700665794580) (lf 286727)) (node (lf 3020251173) (lf 8456405059) (lf 3020251173) (lf 3020251173)) (node (lf 8560262138234951729288) (lf 8264961095818015064110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 138003206144036) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110512261111943) (lf 107213658325022) (lf 1153029267752779812) (lf 110512261111943)) (node (lf 16308920467) (lf 963869282075574302) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 98964502904884) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 1130534363923857512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838725143) (lf 900827139401121836) (lf 1153051259327840312) (lf 5838725143)) (node (lf 4362543157) (lf 783718699776720936) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 972885280778911752) (lf 1024123) (lf 1024123))) (node (node (lf 88858040197222780681601030) (lf 1008913531129298998) (lf 9076870070726705397868) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 783720901618548780) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 118756382826504) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 118756651696140) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1153052356423565332) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1135039055815114819) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1130538757541249062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 112155286855710) (lf 1153049058962374692) (lf 1155085)) (node (lf 134702591025317) (lf 105558753935390) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 864791192469504054) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 630578719991365640) (lf 16309182643) (lf 16309182643))) (node (node (lf 153933104447496) (lf 1135001672419401772) (lf 1108004268743245892) (lf 153933104447496)) (node (lf 499763) (lf 7379517376979811090472) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 9298239987019668127816) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 1062968268442927112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322021408760414342) (lf 963875884313002048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649893058) (lf 819749698637578284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 1044912086343442444) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 6051207674188580175886) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 1153022669743390742) (lf 11074183301)) (node (lf 131403384938639) (lf 963862685005709342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 963865986225324078) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368015970476) (lf 118760409694235) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95667109314694) (lf 8456265758) (lf 1062940778772955174) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 112158642372638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 1135007169977679926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754100) (lf 7305586267904576503816) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1843393) (lf 1008901980485607470) (lf 1153055658313941062) (lf 1843393)) (node (lf 4362575925) (lf 8265042157312772997160) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 1135019264740130892) (lf 17248821469) (lf 17248821469)) (node (lf 141304157438144) (lf 8707529812508821061644) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31338833158153) (lf 963880277192015939) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 7896125292435443646508) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1130538755930636302) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 6789149494732342476814) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 532525) (lf 94566456066078) (lf 532525) (lf 532525)) (node (lf 53331750395977) (lf 9298023803242437673012) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1130538759688732742) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1008898681950724136) (lf 972886383511781432) (lf 14161207443)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 9298059838636526469184) (lf 778267) (lf 778267)) (node (lf 135805995245751) (lf 747672310303211528) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 140753998102608) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9298122875837170237480) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1135024762298269782) (lf 1990891) (lf 1990891)) (node (lf 3490059) (lf 747674509326467084) (lf 3490059) (lf 3490059))) (node (node (lf 128105521160329) (lf 1008918479804039244) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101532526851584983048) (lf 1008900882987483180) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1049465172316979368) (lf 1130494776001740822) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457353) (lf 1071934784022380558) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 882786896194338836) (lf 1204357)) (node (lf 7315234829) (lf 1080981571400237142) (lf 7315234829) (lf 7315234829)) (node (lf 7181279307) (lf 7379562416274619760686) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 1130537657895387172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900812293645844612) (lf 107214061027358) (lf 1153030367264423972) (lf 900812293645844612)) (node (lf 64325255864357) (lf 98964502642718) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 963869284760207412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663541484) (lf 1130534364192292972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782145171) (lf 94568939421740) (lf 972886384317087812) (lf 118209782145171)) (node (lf 532537) (lf 9297942731852075089960) (lf 532537) (lf 532537)) (node (lf 8389369933) (lf 8265060189303468556360) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 891787498379329544) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1130534357481406472) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 1098955282677628940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 3154436111) (lf 131954482593904) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 8265060175009817395246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 138001057972280) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835723) (lf 117660831105054) (lf 8560118003799113007142) (lf 112711552835723)) (node (lf 1098979476296319140) (lf 105561572507678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415303) (lf 8855337975369133785142) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679253) (lf 5534662808028219293704) (lf 7852679253) (lf 7852679253))) (node (node (lf 253979) (lf 810743601377476654) (lf 1153055658179723332) (lf 253979)) (node (lf 516147) (lf 819747499614322728) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 1080976068271833164) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 1153049057083326472) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338833174565) (lf 1080969471201927232) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 7896071249239915102252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 3473717) (lf 1153003977508569102) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 972886381230080022) (lf 1543577607)) (node (lf 1071961176664260750) (lf 92367432777758) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681671) (lf 9298239972726016966702) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 1130533261996294212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122889) (lf 783718705078321192) (lf 1071975469710950438) (lf 122889)) (node (lf 135802102669491) (lf 138546787287070) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 9298122883533751631926) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 8707538817509052563464) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 1135014320159031342) (lf 130856380121168) (lf 352291)) (node (lf 8389107765) (lf 918826688598081576) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 117656200593492) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 972859992279531532) (lf 3187075) (lf 3187075))) (node (node (lf 7046897705) (lf 1080973874818842696) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 918828890439909420) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 1130494775867523092) (lf 7584161865) (lf 7584161865)) (node (lf 3178821) (lf 7231952417295469838350) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 7583834153) (lf 918829986595848222) (lf 7583834153) (lf 7583834153)) (node (lf 7583965261) (lf 8265042163909842763828) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 138004547862608) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3556941829) (lf 1135014319756378152) (lf 1062950674377605176) (lf 3556941829)) (node (lf 9076626847213796245654) (lf 7527046293573482151976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8855355995265201438784) (lf 1810643) (lf 1810643)) (node (lf 135805928128694) (lf 1153012773199069192) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99517145063557) (lf 107214464335924) (lf 1108013066178445416) (lf 99517145063557)) (node (lf 105565935550638) (lf 1008898683964227624) (lf 105565935550638) (lf 105565935550638)) (node (lf 1990819) (lf 1135039055949430896) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 828739302619283468) (lf 3277077) (lf 3277077))) (node (node (lf 1044936279962468488) (lf 1135019264605519939) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 6715425586424339398702) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1130512368188047382) (lf 7449976939) (lf 7449976939)) (node (lf 3375437) (lf 1071975468100337678) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1153030366190682132) (lf 1204359)) (node (lf 130303739125925) (lf 117660831432790) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 1130511269750145062) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1138699) (lf 100060054863902) (lf 1071946878650286116) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 100061195714590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509764628) (lf 9298239976024551850036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959222418) (lf 1008900880973791267) (lf 1044942872669454404) (lf 117659959222418)) (node (lf 106115288719529) (lf 7527082322370501181480) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353229) (lf 1008916274136907848) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1153030365385375752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100616656707719) (lf 900825489529700416) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042054213) (lf 810742499382820908) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 1130484879725854732) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1098997065730392076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 972868789043773462) (lf 4630814725)) (node (lf 25841409253391) (lf 774711497837576222) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 963865983540953134) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1130537659237564472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758734477) (lf 123158389325854) (lf 882796791798988838) (lf 13758734477)) (node (lf 1499191) (lf 1080973869248479262) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7896125297933001785398) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 1152999579059339272) (lf 8389566517) (lf 8389566517))) (node (node (lf 1810581) (lf 900827139535339566) (lf 1098987168514834502) (lf 1810581)) (node (lf 94905178124558540946620442) (lf 7896071247040891846696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818524) (lf 8855401037858544992332) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544365527102) (lf 1153056753664835592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751782921) (lf 105564056043584) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 864785694911365164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1130504671069667342) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 7305649321597894688782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3391859) (lf 1062968269382451222) (lf 2617368583)) (node (lf 4362461229) (lf 864785690750451742) (lf 4362461229) (lf 4362461229)) (node (lf 16040648847) (lf 8264961099116549947444) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541573166) (lf 140754334285892) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 663565) (lf 900812289282998307) (lf 9076861025044543668262) (lf 663565)) (node (lf 101717107859607) (lf 1135024762163740702) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 1008906380545622070) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 7305649318299359805448) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400995) (lf 900818886352986164) (lf 1062977062656868432) (lf 1400995)) (node (lf 4362592303) (lf 9298077839840896450600) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1135039055815114836) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 6789140486433576091660) (lf 3350935) (lf 3350935))) (node (node (lf 92919941079177) (lf 109959619084355) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 1135001672419541036) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 1130512368053829652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 8560117990604973473806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 972878685588095012) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1080959575597105182) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 7896125296833490157620) (lf 7584096337) (lf 7584096337)) (node (lf 7584211025) (lf 17181925456) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925139) (lf 878297596391964716) (lf 1044953873154637880) (lf 12147925139)) (node (lf 35737953558581) (lf 8855211866882985787432) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 1008911876090396736) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 972878683709046792) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229502117) (lf 918834390481076278) (lf 1108015265201700972) (lf 125906229502117)) (node (lf 141300197744825) (lf 6715398563727063498796) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 1130493675550572552) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 9002839847275296391180) (lf 3473689) (lf 3473689))) (node (node (lf 11745468587) (lf 117653516222531) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 9076861011850404134926) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 140751985082388) (lf 1335435)) (node (lf 129753983303844) (lf 1135030264486920288) (lf 129753983303844) (lf 129753983303844)) (node (lf 1679437) (lf 7527172397661583638574) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 1130531060959739942) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476787339) (lf 105557613084702) (lf 1044953871812460580) (lf 11476787339)) (node (lf 99517816152213) (lf 1135007169977434142) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 7527136373262611120182) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662547) (lf 140754334679156) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 1080958479508570156) (lf 140750642348100) (lf 3825393685)) (node (lf 101717040857256) (lf 8855247895680004816936) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510338135) (lf 8855401035659521736776) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 1071931485487497224) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 918839882200670272) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 7896026213243641315372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130511268005314572) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 9076861010750892507148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 972878684648570902) (lf 13221568645)) (node (lf 131403384971431) (lf 864783491727163422) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 95665968021550) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 891820483057057819) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497671) (lf 138549404860446) (lf 8560181054193896308774) (lf 2080497671)) (node (lf 65424633159703) (lf 963882476215304222) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 918834387998048310) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 9002677715489687502856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 963865983540641827) (lf 1108004268877463622) (lf 10551960965571011592206)) (node (lf 1466539) (lf 864783495888109608) (lf 1466539) (lf 1466539)) (node (lf 15101321433) (lf 9298167931624653324364) (lf 15101321433) (lf 15101321433)) (node (lf 141304224555201) (lf 972855594232954892) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112241161) (lf 918844280247222339) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 8855337969871575646252) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 138003205963790) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 8707601871202370748430) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1153049058022850582) (lf 4765048839)) (node (lf 532527) (lf 963864884028997662) (lf 532527) (lf 532527)) (node (lf 130855441318030) (lf 7527136372163099492404) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 918826693899681832) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 135801968418983) (lf 123153758814238) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 7527172407557188288576) (lf 761931) (lf 761931)) (node (lf 69826975260727) (lf 9002749773083725561864) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894341157) (lf 107214463991860) (lf 1108015258624950352) (lf 55528894341157)) (node (lf 4228309023) (lf 1134999473396285480) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9298167937122211463254) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 972867688861040652) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402121) (lf 963882476215304259) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 9298122878036193493036) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1130533258775068692) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342663) (lf 972886380693209102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73733) (lf 3506559) (lf 9076626836764408348708) (lf 73733)) (node (lf 12148170899) (lf 864790088797028382) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 918833288486420532) (lf 5704933395) (lf 5704933395)) (node (lf 7584161873) (lf 138005085618292) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563219) (lf 878301994438541356) (lf 9003056044246666379320) (lf 2080563219)) (node (lf 3825655849) (lf 6715398561528040243240) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 8855401031261475225664) (lf 2056395) (lf 2056395)) (node (lf 206716105818168) (lf 9076626821371245559816) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8412526037914533249156) (lf 963870381587324982) (lf 9076861061328427384936) (lf 8412526037914533249156)) (node (lf 565315) (lf 7895990184446622285868) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1130511267736879112) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1153029266142167052) (lf 3408159) (lf 3408159))) (node (node (lf 15772016811) (lf 131948912214083) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 7379517380278345973806) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1130504672546062372) (lf 16040943787) (lf 16040943787)) (node (lf 3375445) (lf 8707538824106122330132) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 972878684514353172) (lf 77978150488493595035746308)) (node (lf 7315234859) (lf 13087260756) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874296258696) (lf 8855256906177794457646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 1130531060825522212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110512261111941) (lf 94568939094046) (lf 891802891542118436) (lf 110512261111941)) (node (lf 8929043885775664726162) (lf 1008905279020367902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 8265105214304626065460) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419347177) (lf 1130537662458789992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691175943) (lf 918828892922937388) (lf 1153052358839484472) (lf 3691175943)) (node (lf 3825639465) (lf 7895990182247599030312) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 9298239982621621616704) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 8560172030501967134728) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952419553314) (lf 1080963973643681827) (lf 9076897092324469669996) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 138003205914632) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1044912086343876620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3514795) (lf 6125057705276382412822) (lf 1089541)) (node (lf 3154468903) (lf 1135039060579942512) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 900815591442022446) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 140754334040102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167751181) (lf 112163272884254) (lf 9076861023945032040484) (lf 5167751181)) (node (lf 134702591025301) (lf 963875879145439262) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 7527172402059630149686) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 972854494452875272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153935386165268) (lf 1135014320024813612) (lf 140751985475652) (lf 153935386165268)) (node (lf 499755) (lf 7527091329569755938856) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 1080973870188331080) (lf 8523603999) (lf 8523603999)) (node (lf 1153060609606975724) (lf 1098997065461956616) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8486322024707295297670) (lf 963875879145463872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 7379562415175108132908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 1130531059214909452) (lf 7986864231) (lf 7986864231)) (node (lf 3375413) (lf 6124994650483552600078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 882787995705966614) (lf 13221666949)) (node (lf 855780147877691534) (lf 1008898681950502942) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 8855446057362144362542) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 118760410144836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739465) (lf 13087260702) (lf 1071947978161913894) (lf 1006739465)) (node (lf 93696104730989123407757334) (lf 117653516222494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 100064014532662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706416615604) (lf 675614716265152520) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1835200) (lf 1008913530592428078) (lf 1153056757825585222) (lf 1835200)) (node (lf 4362575917) (lf 8855337967672552390696) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 1008923970718318676) (lf 17248821465) (lf 17248821465)) (node (lf 1157563658807279808) (lf 1153002877862707212) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 57728185999397) (lf 963880284506996808) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 8265060173910305767468) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 140754333843470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 747675608838094862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 7305658340891777351716) (lf 13355786375)) (node (lf 7583834157) (lf 810743593928343582) (lf 7583834157) (lf 7583834157)) (node (lf 5436448841) (lf 864790092957876276) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 140754334302278) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161436819) (lf 1008913530189774888) (lf 1153030368606601272) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 6641602578033813061672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 900825487046672448) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 972868788104249352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 1062977069904658536) (lf 99517413531813)) (node (lf 12953575607) (lf 963862687690440744) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1153012773467504652) (lf 3457297) (lf 3457297))) (node (node (lf 828755251310133384) (lf 1080976068271767619) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532530700077023240) (lf 9298239971626505338924) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1080992019110232232) (lf 1130504671606538262) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539273) (lf 1098956382189256718) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 9002893894868871446548) (lf 1335429)) (node (lf 59926403915789) (lf 1135024762163740739) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 7527136368864564609070) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 1130538757407031332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 98960543219742) (lf 118758262308900) (lf 900812293645844612)) (node (lf 64325255864341) (lf 864791188308672542) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 8855446060660679245876) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753663541480) (lf 1130537662727225452) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782145159) (lf 94563637682220) (lf 8560181070686570725444) (lf 118209782145159)) (node (lf 466985) (lf 783718702595293224) (lf 466985) (lf 466985)) (node (lf 15101305037) (lf 8855355999663247949896) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 972886380290555912) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 1135014320695902262) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 8264952087519248678956) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130537656016338952) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 140746884251660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 7449468967) (lf 138549404876924) (lf 7449468967) (lf 7449468967)) (node (lf 100344827885064449117683724) (lf 8855355985369596788782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 138003206307896) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 123151745048606) (lf 9002839861568947552294) (lf 11610988677)) (node (lf 1098979476296319124) (lf 918844280247222302) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 9298059833138968330294) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415253) (lf 6789041405042750504968) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221203) (lf 819750800632234030) (lf 118760544010310) (lf 221203)) (node (lf 516123) (lf 7379562412976084877352) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 1135019264605585484) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 9076861008551869251592) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 140754333827084) (lf 7986798631) (lf 7986798631)) (node (lf 3506485) (lf 6125057700878335901710) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 1153030366324899862) (lf 2617319431)) (node (lf 1071961176664227982) (lf 783720896249823262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624729743) (lf 1080959576537169966) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 1130534361507938372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 663567) (lf 810740302842593320) (lf 1108004266729979942) (lf 663567)) (node (lf 105015777091751) (lf 8456405022) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 963870384271835190) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800691) (lf 1153003977105915912) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 95668451393582) (lf 134154915053648) (lf 417827)) (node (lf 8389107757) (lf 7896125290236420390952) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 1080987063388209236) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 8707538819708075819020) (lf 3195139) (lf 3195139))) (node (node (lf 7046766601) (lf 1135017065582231619) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 963864884029325356) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 1130504671472320532) (lf 7047028777) (lf 7047028777)) (node (lf 3195205) (lf 7305739393590442262542) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 9002758795676143108132) (lf 11208417415)) (node (lf 925737) (lf 95663149137950) (lf 925737) (lf 925737)) (node (lf 62128917192777) (lf 8855337974269622157364) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211053) (lf 138004682096720) (lf 7584211053) (lf 7584211053))) (node (node (lf 5704425477) (lf 92369916510248) (lf 1098979471933440056) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 774711500521963560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 9298077853035035983936) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 7231952413996934955016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229469349) (lf 864791194952532022) (lf 140753059381352) (lf 125906229469349)) (node (lf 1581121) (lf 1080956278002286632) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 972878683977482252) (lf 3375385) (lf 3375385))) (node (node (lf 1044936279962452104) (lf 1135019269370642508) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 7084360467899201519662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 138003206029334) (lf 7449960523) (lf 7449960523)) (node (lf 3391821) (lf 1108004265119367182) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 118757188567060) (lf 1335431)) (node (lf 130303739125901) (lf 1080987063388209187) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 8855301942174068244526) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 80396297311661228071944203) (lf 107214597963806) (lf 1098968476817162276) (lf 80396297311661228071944203)) (node (lf 93091568025198314593222676) (lf 963870381587218462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1080962875072053300) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 1130538762373087342) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 1062957271447371844) (lf 963870385950048390)) (node (lf 106115288703145) (lf 810740297540993064) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810637) (lf 1080973869248577608) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 118756383260680) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005875314855) (lf 900825483422752832) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 7084369473998944649260) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1130493675819008012) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 1108004264985149452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 61026049810471) (lf 783718697226534942) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1008901980485746734) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 1107986671322202139) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 131952334995486) (lf 1153029267886997542) (lf 918828891447050372)) (node (lf 31339772698647) (lf 1135017065582231582) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 8265060179407863906358) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852433461) (lf 666607517010395144) (lf 7852433461) (lf 7852433461))) (node (node (lf 1810573) (lf 918829986595848227) (lf 1107994367903793222) (lf 1810573)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 9298122895628379537484) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 6051171644292049518604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766631) (lf 105561572532288) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130511268139532302) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 738668409583337486) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 1098997066401480726) (lf 4764852231)) (node (lf 385069) (lf 900814488306286622) (lf 385069) (lf 385069)) (node (lf 16040845455) (lf 8855256909476329340980) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541540398) (lf 138001997496390) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 663561) (lf 900812295390167080) (lf 1153056755678101542) (lf 663561)) (node (lf 135802102669479) (lf 117656200593438) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163400) (lf 9298239977124063477814) (lf 15034163400) (lf 15034163400)) (node (lf 8523800631) (lf 738665111048454152) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 918833290969448500) (lf 140753058463824) (lf 1466531)) (node (lf 4362592287) (lf 918826691416653864) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 131949851967572) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 7231862344203410636812) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402149) (lf 109964250038344) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 94566456393772) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 137998642053140) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 9076626824669780443150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8560118002699601379364) (lf 1122313)) (node (lf 3691421747) (lf 1135002771930857502) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 8265060178308352278580) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 138004280311912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 810742501865848876) (lf 1098997068683182136) (lf 12147925125)) (node (lf 3825655861) (lf 9297933724652820332584) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1080969471202066496) (lf 2056415) (lf 2056415)) (node (lf 7986913337) (lf 8560117987306438590472) (lf 7986913337) (lf 7986913337))) (node (node (lf 6641602578041397330052) (lf 918841538581725238) (lf 140753327816812) (lf 6641602578041397330052)) (node (lf 17248559295) (lf 7084333445201925619756) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 9076626823570268815372) (lf 3490073) (lf 3490073))) (node (node (lf 11611234443) (lf 117660831105108) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 8855247898978539700270) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 6124994653782087483412) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 9003056024455457079316) (lf 1597579)) (node (lf 129753983303820) (lf 123156242088032) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928820162635) (lf 900815588623450158) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 1130533259983028262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 109955995164702) (lf 1062968270321975332) (lf 13624270987)) (node (lf 134702322573477) (lf 100064014286878) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 864791189650931766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662515) (lf 140754334695542) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 1080958476085649452) (lf 1044953873959944260) (lf 3825393673)) (node (lf 105565532897448) (lf 9297969753449839362088) (lf 105565532897448) (lf 105565532897448)) (node (lf 8523620447) (lf 8855446071655795523656) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 1098953083654373384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6715398561535624495238) (lf 918841539252813888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 8264961094718503436332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1130512367516958732) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 1153056753933271052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 8707691947592964833302) (lf 10000375941)) (node (lf 131403384971407) (lf 900812289282998302) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 8265105211006091182126) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 891820486613844036) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154370575) (lf 138546787147806) (lf 1153030367398641702) (lf 3154370575)) (node (lf 93694038668630720082395158) (lf 1008918473160097822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 963870381587464246) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1153002877594271752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399830) (lf 963865983540813870) (lf 140751985492038) (lf 10551960982613777399830)) (node (lf 2056371) (lf 7527172394363048755240) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 1008918475173527628) (lf 17248821471) (lf 17248821471)) (node (lf 141303419248833) (lf 1152999579327774732) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3825541157) (lf 918844288233209928) (lf 3825541157) (lf 3825541157)) (node (lf 13490512007) (lf 9298059827641410191404) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8781388847497343172622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79187223900077411688054791) (lf 3449251) (lf 9076861016248450646038) (lf 79187223900077411688054791)) (node (lf 925743) (lf 1008900880973791262) (lf 925743) (lf 925743)) (node (lf 130856783528078) (lf 864790090139303988) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 918841537642201128) (lf 8707746009480191049784) (lf 12013707411)) (node (lf 135801968418967) (lf 1135039055815114782) (lf 135801968418967) (lf 135801968418967)) (node (lf 778323) (lf 900825484228100160) (lf 778323) (lf 778323)) (node (lf 65428660084791) (lf 1153011673687425032) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274414894044227608610) (lf 963869282075697204) (lf 140753326932048) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 92367433138216) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1008923972731666518) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 8560027917512914272268) (lf 3383707) (lf 3383707))) (node (node (lf 101716168319113) (lf 963882483530252364) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 963864886713696300) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1130537656821645332) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375433) (lf 1153030365788028942) (lf 3375433) (lf 3375433)))) (node (node (node (lf 335881) (lf 3539327) (lf 1153022670682914852) (lf 335881)) (node (lf 16308936883) (lf 900818886352863262) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1008905279020630068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 138005219836022) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 1153049060304551992) (lf 3691175955)) (node (lf 3825655849) (lf 7084333443002902364200) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967398977738) (lf 9298122889031309770816) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1693418338862825528) (lf 1153022668803866632) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8412526040113556504708) (lf 963877534855512118) (lf 1153051262549065832) (lf 8412526040113556504708)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 891787497707888648) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 891789697402585100) (lf 3440927) (lf 3440927))) (node (node (lf 15771984011) (lf 138549404860500) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 7527091332868290822190) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1130511269615927332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391829) (lf 1153003977911222292) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 8707691946493453205524) (lf 1106053)) (node (lf 3020201997) (lf 1008923977362178134) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 9297978763947629002798) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478765) (lf 1130533259848810532) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 92368171745412) (lf 107213926793246) (lf 972886382169604132) (lf 92368171745412)) (node (lf 1482805) (lf 1080962874132037662) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 8855401024664405458996) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 1130538761970434152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 918828887084392492) (lf 1153055657374416952) (lf 5838921751)) (node (lf 3825639465) (lf 8264925063722461151272) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 1080969472141819968) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 9002893888271801679880) (lf 1007731) (lf 1007731))) (node (node (lf 88859811084653856798556166) (lf 1080963977066709046) (lf 1153056760375722092) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1062926485121794060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 738672807629848598) (lf 2483101701)) (node (lf 7449468971) (lf 131952335110256) (lf 7449468971) (lf 7449468971)) (node (lf 59928551661581) (lf 918829987132964910) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1130511270958104632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 5637693470) (lf 828753596270444582) (lf 11610988683)) (node (lf 134702322458773) (lf 1080969471201902622) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653084887) (lf 900819986669961270) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 9076428662987640897544) (lf 2007157) (lf 2007157))) (node (node (lf 153935386165256) (lf 94568939765804) (lf 1153049061109858372) (lf 153935386165256)) (node (lf 499739) (lf 8264961092519480180776) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 1135017065716875336) (lf 15101321431) (lf 15101321431)) (node (lf 1153060609606975708) (lf 1108004264716713992) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 6789077437138304417806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 972885281718435862) (lf 13221798021)) (node (lf 1071961176664260774) (lf 1080956277062172702) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 9298167915131978907694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 138003206406212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122893) (lf 774711505823563816) (lf 140748629082150) (lf 122893)) (node (lf 93696104730988573316399126) (lf 123151745450014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 972859992011096072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 1080959579020197934) (lf 127557845188688) (lf 303139)) (node (lf 8389140541) (lf 9298059825442386935848) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 1080981565829988436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303352131776) (lf 6789077436038792790028) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 57727112224777) (lf 1008916280780783688) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 8855355984270085161004) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1130485979774369812) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 972868788506902542) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 747687703466000420) (lf 10134610055)) (node (lf 925741) (lf 819750793317302302) (lf 925741) (lf 925741)) (node (lf 62128917192781) (lf 7527172400960118521908) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 16846094416) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 1080971124227833896) (lf 118759604486200) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 7084324435803647606824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 918839882737614912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805928259798) (lf 8560036922513145774088) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 95119098552453) (lf 1135006073083625524) (lf 1071984269159415912) (lf 95119098552453)) (node (lf 12953575599) (lf 8855446054063609479208) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1080987064327864416) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 7231952416195958210572) (lf 3522833) (lf 3522833))) (node (node (lf 1044936279962468516) (lf 1080976073842098252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532530700077006856) (lf 1080958477025542188) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080992018976014504) (lf 882787994900324374) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3244363) (lf 140747018469390) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1153029266679037972) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1135024766928781398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 864786791604420654) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 140754334023716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109962438189190) (lf 107214463729694) (lf 1044925280483409956) (lf 109962438189190)) (node (lf 64324987297813) (lf 900819985864507422) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 9298167918430513791028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753663525096) (lf 1130538762238869612) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100065692762246) (lf 107213927120940) (lf 1153030369411907652) (lf 100065692762246)) (node (lf 106115288719541) (lf 7084360464600666636328) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 9298077857433082495048) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 8560181037701221892104) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 100066497904694) (lf 96218610196615) (lf 96218610196615)) (node (lf 55530505183301) (lf 8855247897879028072492) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 1130538755527983112) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 1044953870201847820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 7231871356900223533078) (lf 2483200005)) (node (lf 4228243471) (lf 138546921832515) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947084) (lf 9298077843139431333934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 1130531062167699512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472325) (lf 123156241842206) (lf 9076626837863919976486) (lf 13758472325)) (node (lf 1098977826827436180) (lf 109956800512030) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 900819989488533558) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 639585919246123016) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221195) (lf 864786796906020910) (lf 1044943972181082182) (lf 221195)) (node (lf 1007679) (lf 7527136365566029725736) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 112158642438220) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529086) (lf 1153052355618258952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241189) (lf 1135012667535679552) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 8855301941074556616748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1130485979371716622) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 6789140487533087719438) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 118757322784790) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 810742494416699422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 1135002772065714222) (lf 16040681615) (lf 16040681615)) (node (lf 69826438291503) (lf 1130537660042870852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106505) (lf 819747502097350696) (lf 140751985229862) (lf 106505)) (node (lf 105015777091735) (lf 1008923970718318622) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163414) (lf 8855446061760190873654) (lf 15034163414) (lf 15034163414)) (node (lf 7986896951) (lf 6125057697579801018376) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 107214061682734) (lf 135254426697808) (lf 1351843)) (node (lf 1564735) (lf 8265060171711282511912) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1135030259721961556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1153003977374351372) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 1008900880974118956) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 882786895388696596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 828740402130911246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 1153012775078117412) (lf 13355901063)) (node (lf 925761) (lf 963865983540641822) (lf 925761) (lf 925761)) (node (lf 6510223433) (lf 9298059832039456702516) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 138005084799056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 107213659029544) (lf 1107986671322398776) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 7895981175048344272936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 918839885556187200) (lf 2056413) (lf 2056413)) (node (lf 135805122822326) (lf 7305739390291907379208) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 125905424130181) (lf 900827140072210486) (lf 1071986468182671468) (lf 125905424130181)) (node (lf 1441187619047702584) (lf 1134999473530830888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 8560117989505461846028) (lf 3408153) (lf 3408153))) (node (node (lf 1400875) (lf 112161125810252) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960491) (lf 1130531059885998102) (lf 7449960491) (lf 7449960491)) (node (lf 3457357) (lf 140751985033230) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1098959680724140052) (lf 1597575)) (node (lf 130303739076749) (lf 1080987068958376032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 9298023799943902789678) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 137999850012710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 105557411520542) (lf 1107975676206120996) (lf 9597722763)) (node (lf 101716973740197) (lf 1008906378532012062) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1135006070600597556) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395719213236274) (lf 140754334629998) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117659959222406) (lf 1008900880973979692) (lf 1071964470836330564) (lf 117659959222406)) (node (lf 864792845495992488) (lf 7896017203845363302440) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2072797) (lf 1135017065582329928) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 1044909887320621064) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 7379517379178834346028) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1130494775330652172) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 140751985016844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 1153012774138593302) (lf 10000343173)) (node (lf 61026049777679) (lf 810740295393411102) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 1080959575597416494) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130538758749208632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 131948912074782) (lf 891803991053746214) (lf 1171471)) (node (lf 65424767508519) (lf 109959619084318) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 8855355989767643299894) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300533) (lf 972858892499451912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14765162636) (lf 918829992434565166) (lf 140750776565830) (lf 14765162636)) (node (lf 1564843) (lf 8855301938875533361192) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 963882478899740748) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224686305) (lf 6789041407241773760524) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 31338833174537) (lf 107215269642304) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 900814489111822380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 972867688995258382) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 1108004265656238102) (lf 2617434119)) (node (lf 7583686701) (lf 918828887084204062) (lf 7583686701) (lf 7583686701)) (node (lf 130856783528134) (lf 819754096684089396) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 118760543928347) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080049508360) (lf 900827139132686376) (lf 882806687403638840) (lf 1225023080049508360)) (node (lf 135802102669463) (lf 1080987063388209182) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1080963974583681078) (lf 778333) (lf 778333)) (node (lf 7986798679) (lf 972867688592605192) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 98966985932852) (lf 1071986461069115472) (lf 1351717)) (node (lf 8523358271) (lf 1008898681950863400) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 138546921832532) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 7305649320498383061004) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335497) (lf 112155823800387) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 138003206012948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 1153022669206519822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3408255) (lf 8707691955289546227748) (lf 73735)) (node (lf 92487031301390908245950482) (lf 95665967710238) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 8855355988668131672116) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 138004548747372) (lf 7584194665) (lf 7584194665))) (node (node (lf 98966046916740) (lf 878300894926897196) (lf 1108004267937939512) (lf 98966046916740)) (node (lf 3825655861) (lf 774711503340535848) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1135012667535818816) (lf 1728715) (lf 1728715)) (node (lf 7986815033) (lf 8707691939896383438856) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412526040113757855906) (lf 100061195821110) (lf 1108019663248212084) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 7379481350381815316524) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1130504670667014152) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 1153022669072302092) (lf 3522841) (lf 3522841))) (node (node (lf 15772000427) (lf 123151745450051) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 9297969756748374245422) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 140754333909014) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 675621313334919188) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1153049057888632852) (lf 1335443)) (node (lf 1062944631225090188) (lf 123153758814275) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 8265042160611307880494) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 1130534359494672422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 109964249595934) (lf 1108004266595762212) (lf 13624500363)) (node (lf 134702322573461) (lf 900825483422728222) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 7896071254737473241142) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 5239505895649074839560) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825377289) (lf 1080971124496269356) (lf 1062968272469459012) (lf 3825377289)) (node (lf 105565532881064) (lf 810740300359565352) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510338079) (lf 9298167929425630068808) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719069) (lf 140746615816200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8486322024707362447522) (lf 105558753960000) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 8855256905078282829868) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 137998105182220) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 6051198666989325418510) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 9002839852772854530070) (lf 11074117765)) (node (lf 105015105872015) (lf 918826688060915742) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464516) (lf 8855401021365870575662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167084) (lf 1130512371275055172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 138551552344094) (lf 118758396526630) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 1080976068271767582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1008906378532257846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754148) (lf 6124994647185017716744) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10551960982613777399822) (lf 1008901980485435427) (lf 1153049061244076102) (lf 10551960982613777399822)) (node (lf 2056363) (lf 900812290088566824) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 9298239989218691383372) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304157569248) (lf 6789068428839538032652) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2751766537) (lf 109956800512067) (lf 2751766537) (lf 2751766537)) (node (lf 127008023060679) (lf 900814491930394668) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1130534357884059662) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 9002749776382260445198) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 1153052356557783062) (lf 9597689991)) (node (lf 4362444841) (lf 1080958476085461022) (lf 4362444841) (lf 4362444841)) (node (lf 130856783495310) (lf 7896071253637961613364) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 1130534361642156102) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 92364614426664) (lf 9002893914660080746552) (lf 14161191059)) (node (lf 105015642742935) (lf 131949851967518) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 6789149491433807593480) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 140753461166160) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 8265105207707556298792) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 9298239994716249522262) (lf 1892547) (lf 1892547)) (node (lf 3457287) (lf 8781388846397831544844) (lf 3457287) (lf 3457287))) (node (node (lf 128105521160357) (lf 1008918477656555596) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 8855446056262632734764) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1130538756333289492) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408201) (lf 118756785913870) (lf 3408201) (lf 3408201)))) (node (node (node (lf 598025) (lf 107213658325027) (lf 882795692287361060) (lf 598025)) (node (lf 12282388627) (lf 918833285130780702) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1080962874132299828) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 17181925592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563207) (lf 864785690951942188) (lf 9003074058645175894072) (lf 2080563207)) (node (lf 466999) (lf 7379481348182792060968) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 963875881829974080) (lf 1810525) (lf 1810525)) (node (lf 206716105719864) (lf 7305793433487435923464) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1153055660595642472) (lf 1368103)) (node (lf 614467) (lf 8855220876281263800364) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130512367248523272) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 972886380558991372) (lf 3473695) (lf 3473695))) (node (node (lf 8633859947400709554314) (lf 138546787287107) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 819750795330633774) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 738671708118220820) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p41335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cde1c1858907ea01041d453358a76134a999d085211a48861c285b307de4882978d2f120e14cc60c686eaa4a349443cc42e18d3a0d0216dc2db05c20d02997c7bd0fb60ed4996c49509a14cae431882b0a9d4ca60a881a2a64f16d41f593258b12178a991c2a50d894c1e2c49306a6430524026927b8b5a49ea98fc5f30c814c761f585dea63741c40ec931985aa068a98bc37b00520e6a983c383260d4c5696c863ca41712bc90553138d321c7435f531183f60d02983c045260d4c3e0a485af03114c362db9224a61721a440e8530a6130094014907f07061624983c3f507514c163de87db24ed4c0e97584cea603423497fd09925fb151426a52fb895e4be697584d2a5ef1bb484a52f5a12a12247ff52f388021352978c11d204d4bbe15280f6a5db20643cb52eb8a8a4262974c14903124b2c0c382b3212e088c973c5b9109e4b962b18664a5c712a425184fca5c30ecc96fd24310694b761168186a5b718fc96cc5630d7d49463de87db07650ec61be83b0898f0e141f69250898b131427884c6a5af14fc96ac4d50772133a969c59324a546761c1919ca5a30464967c0cf1ffe4b360988f58a5970aec95a52c98b56125c1da52c780c20232176c5bf00ca0f22175c2eb066a0bb2962c035251d4b0e2c385e2a58301942dd84a507914afe35f827d0c8d4ad60a492b4a57b00e4032808ca57712b41e452b98016001c08752b7800e044295ac5a300ae0622959c1e325630fec04752af8a560ee425f51dd80e2477208bc035010e004405a4113822e004c08946c9829e00fc0ba46c3881e1162323c6c90aaa1b0a321c6470aa6190a956c86d0f3721443cd52ab8d661ad467b52a988be115c04e80c2a54f165c0be52a585c60b5c0f352a38b261b02168c2d105960d02950c0a51f0d4a7e1b482e4a52f4a5c8a3529d81b604427c9cf931ed94a6e2a892998aa619927c9cf930df23e3a94bd14d0df2439a94ac0db01ed4a4e2f98644a523025c061528f812e02d2377c70b0e851bae375855d0ddd4a360a881a58b820692945c36723d54a261c1850d07551eee43e83330f921eea943c2c1250b21e43d9c85d0f654a0e1c1855507554a061c18597075549fe37486e705c6130293ec15303ea008a93dc2b7031149e600a856ca4ef16bc1d9c37d076545de8bb86f921ed49d61be805b076949ce13c8340a4e31bd4879526f82a216f42b6526d81c6128c242526b8a521162934c05f24713a9e06980d51d4d1e8642a87a0a4cf173c0c392658f8e20d23cec8610f391fce92187f290e721cc43a87faa4c71bcc738526187be0f4c6bf525f83e6091292ece330512377292dc6b11bb949663588b14a4af122c92ac86b0fff21743ff525387060fdc928c03b0751493e2b6870d0d3e13f23eac37d02921e443ea81890db20ed2926c3f50bbd492e2d885e090cf0bfc1858c9882c7051c8e981628eab219c3aa881d0a65216e43586fb0eaf1d5c42d52498a0a1c4a923c37b073149161be83aea48721843ea415f828e057a38ac7030e29490603080888e271c0c389523f8e060d2c38a523b8e1a48ea91ec37b0aea0f641cc523b8d3613f291cc1f30136030a91bc12b06b6040409e52358e0a1b4c39644db869a185438c4431904620943e2442d885a136c2185233893a202c3be47298a261ca2918c70b0e4e1ca434c858d0ad902460a780390b2a0a8c0ee817a811f0244003808ea45f0184047474f808a0e923a6c0050e9e1d32916c5350e6648ae8c7881aa453207c3b8c85d0ee1489e2c483a2a44b054416981d90345488e2bb815ea44312ac1e4521f85c61bb290ec09b0472030a90dc5870bc148662888144a42f0a041a0521584f20b9a906d20d0185484e02280f6a423439c8a3920f8dee453a906c0190221482e06d8114a4130e0c0a780470045481e2c78439075548160f98218a40712cc27e52019b7e13f28ffc597008e0e9a3e8c8190fa14756087801901851e1e43187868ddb1a64376478f81ba0d023a9c7530f1d1de68ea8778a3fb14348fdc40f088147e60b38022a3db47b43bc51f78c92092a3aec7790eba206c29a51f58b82068a8f9c151034947c6070810ea3df036c08751ed90ea206a8f5c1f3049547a68ec8534a3cf05442e181a48ed7212c3b5484390aa210a8f2c6990d7d478e2868440a3c31c2c39451df90c61f328eec5c30345476e40d880790ea201a8ecd1971039475e40391d590ea2192406c8251019202e3ab880aa3a71f4440c878ca3a31f344318836a39f097460551cd8d660d2c38b51cb8be618fa8e4c7a910ba21aa8e3c1f3048d47162d985dea38707cc31c81690435179e2a886e88bcb17942a885e6909f16e437447598eb2213a8e0d18f10c946fe177833b049d46f60a98155068146ee0f9821ca3731c2c31d872aa36f1d743d782c0a33f0d448cf51b5a3420dba8d9c165043146c61a3834517791e9e43487a6a35f0e1c1c484fca35b11e424751ab88f212728d4c2972345469e13c91a2a34b219c434876ea34707cc1a051a1a32e1f028cfc275058146762c983a890531e143e3c8610f211d6e3ad87c68e971d2c414854ea3370d9c3a0519981b6008a8cbc86910cd46563df919390ea1de28c8c87b0f0320943c0518f90ea21ca8c6c54f106a2184414518b9f0e19b47c44539882210fa29bc53909ae14da8c4c41508ad) (q (ReplayFast.packedGroup 6 0x68a974ced5211a4b5c0eb902700b2421496fc3f1011d4b5e813906700ae424484652c180760fb404652678cbe1a32848ced50346424484c520b836a499a849c3f100ca0e142dd92c10792127c22592d709f942461f892fc8fab075c047479987e20e1425582ec83473b5406290850f32068c1e583cf211a41fc96990950de64bea0d1d08d0f324b7c838920b1ffe4d5c06290850b420df476a92e9212e1bcc84c909525a641fc01881a320ce06d493387d5212621843e5883507324cec2e7841b2122199c9b04e018be618f20d1c79925be41c476a80c50de6425484c80611c0205440eb82d3063a0c6c0ce81a306e60a642de936ea5d34b7c838934d0f311ef606292f721191e6681387991ffe423408d9071213215141bb81448f331e641e593008f33409c97590670f324d5c8464799a10a03140da85a106fa4d8c3de8799261e041c1da87d9103220ec97452eba5be4bac83852df818a42142d0908d26064b7c9c352eb9daa075c9b992eb212d4e1e9ab80c50df21bdc9c09095212e42649899090a6074c0c84253098b1e4c228d3c369234d4e1601d8086a6e7018c0eb9318a5d303142d081b524ce173c849866726e64ba29c1c7bd0f314cee0da933aa4173b5401b80c500c2036c97790950de6425c16b920aa703072c99d5303818a16841be83b5092a4c0a97bc6f7212e170425782e325ed4dfe01b9240a6af3b54062856f0aea4d5a9bec40f08894dee29586c2a6f3017c04453778b721b9a933c149045a19c49334691a4ca173a2f4d099212217a42c6871d0d221afa963c03b07ee4b1a9bac5f323114dce06292518b4249429b8c37706394dbe1a0823908b547d60a882e323e94db696f85cea6d713dc264536982a20b542e0819ea6cf103c22b531982a24c629adc81d0ffb21a43fe4603a47613f407184848bd303141bd85750732153c2e7841b0bd2199c30190910b1a4d6a1cdc37b073506260a48188834b01b40a882e303494bde06286f925ed4c4e2c69312a6c71f6c06293598b420eca8eec15123b94c2e05f8022a5bb052496e52eb818a1bcc84a9099054a0ddc18f4ed5a11a4bac76a51dd85a64772968c5750b3a19c42e74ed59daa4232967d30b0ff93b5676a9085009e03141eb85a106fa4d9c0e692cf20ce4b448389303092a0ed43ec88190f2e4d6498753498b424b82968d2cf20ce3b54842804f018a0f5c2d0837d039a04748139303095e125484b934907694b3e76a92cf20e24b449b19026a633170498c52cf9daa047c9675367818a171c0f692d1204e07a49b18ed4a6cb08541a0536385a601b470080cb1f6a47548f8921d047e0d0297dd2fb212d4bae97592d4a6c316342f9935b8e3a18f299dc6770b9d12de25b933aa57701bc95d532f88a213f298ec38500de12f41e4522d8ca2153c42388631055210628e922c88bf218c420445b88b613cc22f484990aa212297fc20b0af6109c30b40c5818a4232912c03701191ed601d8088818b03141e592fe8ddb21d43da8332818b1bb4062806b1f6a01940658ed4a11f16d498e40c58dda423c84280c5244a4234031906700be3ed411580490b5e05240f183fb265e062c9acc2b3063a0ddc84c5357a4a641fa912c6ed1daa4d5c0339224a6af409c968d2d11da94d562948546a59b1a6437340c5a59a0312978c1a7011d4b3602f8fb500c2409c838811b1ffe031c96640c59daa41c497880671f6a047c7ff80c525994d3e2c285f30cfe19029a0c48916294bb615a930e8ddb423c3768ed525da0fcc9ab9341204e41c41f9935aa5db1bb476a908f26b242149aa907126c2409c0ed906725da4d3c04452ed8b5e016c0a48009001600d47ac80c71f6a030c087927704460acc97687d8a6c342341fd935ba6b602229afc15123b94d7601b8088a6b700dc08d8ffea5eb016c97a927aa6b34d3c9abc1e3011d0ea61c183a8a6ab4d3c0475353806e021a9a7c3fb21194cbe2d7805b06fa4cbc3cc52eda5da062a9a1c5b30bc14cde27b84f3097d1e7601a80868f231e743c85333806a0222982c5b703b60fe499246eda11e4d0c98286eca63713dc25f53098706010498d46eda10a42349a780cf1eb2032c7da807d0dda38049849071266e425c999906702a216dc0d081a3047e08e49a8c2c906814cde2b79336a69f42340678f5900fa1bb42b7930920e207648339333212e4cde99b907f0afe425434c93231ffe0464813934d895e0b5c089534b85ae0c729a4d33f24f54d1e207845ca4f7052493d46178bd6185a9a2c6a10dd11bb603e86ed2687033c7ac46ed8dda4214982d305204e4d0684692bb8b6a0e141f792baa44b032c7da46eda44a1bb483352c986fa0aec964930f267f4bb43ec46ed8dda425c999c1490b56013c0658fb526661f6440c8797261e061c15982bb044647548135225819e3d642db930920e24894813930582324c12999c5ab07651bb63769332a63710f41d346eda636419c376908ca63716cc0a8931b211a047481382e3095e044a99ec43b086a13f298ec58926394cee25884fca67314ac27e46ed819e1bb47ac90712613047c982c1311ffd4bd698287988ddb033c7ac80cb1f6a16bc02681490b664c2499b907f26761bb40c3822326711bb60678f5906fa1e4c3cc88630f7a1f343ed839b076a125409886ed25e94ce68ea9338a6770b5c99cd2d1204d) (ReplayFast.packedGroup 6 0x3efe37b86f91f82482c7df530180ca021a97fc42124794bee207843ea5f3018404351d58a1e1c8a84bc85526a9421e2c783aa9e6b20dc8ef82ed0f3a3cd20d1c1150796069c0d183fb07e641a47db8053212e421a0d1c115034e0f2c0d18fb920d6475484483f121354bde34f9376a1030fc47db41a3822a069c1e5800321023d7c7d68fb30b4619ec0d18fb707ee3ec4970921ca103069c1e583f107da41a47db85a321024b362ba867b0b9e20d43e392228cdf0ecc337936ca4171a649bb5207906a47769218ed49f47143421f4115800604547af806326663d760698f3485db00b48ee41159ebe0bb48428fb31f5a04547d18f5d011e069c0f192069f7b15fc1cd42ed9ebe04547d68f5d1f720bb40014fbb83124cfc1da42ed9f4619ec1768fb3036a168c76a80d324863cd441a921d0b9e3ec42b893091f750bb603282ec90d3041c1da42ed836a168c02b82ed241a3f047de92cb045a21443ca854b10d1481e9408fae9f3f08ac0c34f5d811e04547af8fa300064b3490390851eba4c1c7cf81e302363eba903d20b1f72481c17692d31f821bcc7df52ed83b6023a96fc03b25b716241d352d783ce023a966cf5f1f6d4b2608183b6a54f00ec941c06501114a0615a91fea4ff1a0c2ef527783b649c6031808aa4db16cc966526584fe039a848d09120ea06d483147f78fee1f3a8dfc58f26f94216032885ca107104c0504f5786d246fa7a8c33b05dd04560478f5103b649040d3806100160454159908310ba00d40018f5723fe03347d64f579eae3eca841c0611ea22174920803b000642148f3800321160f348414f5d9f660f347d84f51811e490401a803b004a000c0d3926d1ea23d7c7dc8fb31e6a3ec42d091dd23be20dc7ae4f5f819a000a7aec67b24393d5e0648f569ea3000c0309241007600d40d3800b022a49b401283c910c248342cd8f511f723cd47de8fb10cde47747aad1d124393d460d382b324da03247ae8f511ebe3d5402981890cde499490e526da40e03247ae83d91ea949363df836ea46b48742ba8031106e477c1cd5227882e1172911c0530456168c0c3521d8aea173a906c5bb0791482e7dc83d31f65481e7dc83d91f6147fe76a91f5a67e3ffa8f3c54509a54776211923ca3ab015484b5095a12a3b528e6c58f074d46e627884f708b1467e20b8022a13316241d450979daa16bc11590958fb64e0c0c35091839606c4835508d8b7a0682842d087079a420242ac4e910a921d629486c290d3212432848618b860f2242ec5b50791215627684588c0746bc30148538b8249fa428c5a32415212e2b89380907b002c9414833808e4a02418c06723a920be033920c905b19b497f482580b64b22411c05b25d920663799270902f051c91144db8e06136a40ac5212469204e2c4924c827304ac09c413f825604fa38dc7030e3505760a3815c82c3051c0b0439d86f60e72408c2f3233d05060958140827b04ac09e413b825604ea0c5c1490315060e0a48182876b0df41da41878292061a0c2c14903091cbe382872e8e6b1c1439a47318e0a1cc2396c7050e591f2638191cc8e2f1c0c38b43b786fa0eda38cc7030e311cce38287328f071f243c147778f921dda3b3c7c90ecd025641280949007209441147f9904a200a3f8c8250fe11dd641287748ec320643b0475190321d423ecc8190fb11d26428874880bb214402e47ef90a21fba3f1c8510fc51d9642887648fc321743f047a990ba1ea234bc8690d2d1d8e43487628ebf21a43af47ed90d21fb23d1c8750f451ebe43a87ae88fb212c23e4277909609da206c85508191fde42a87f6800b2184002469790a61a5a2f8c83d0be1153e419854e8fd320c42a747e7905e153a3dcc82d0a9d139e40b84e68f6f205427347a39022139a3b1c81309cd11f63fc847c881b1f9c20647618fd21032199c7b906651d7e3db833284ef1e8c13b40958ec602523a4c761012901763af805c800b1d2400247518ea2001283fc71d0b1a4b6a838c5630c7d419e030879c9fff016c98742ed870a0bb27dac14f254d3d661c4926c9dab016c93b47298e161ca23a7c3830e9d218e1c1920690770e0c913482b80d24872352c70d0d4907fe0a981fe834305440d0419f82a2067a0bec14f02f905ee0a7817a82ef053c0bb4179829e05e20cec15103390e961c183a487570e0c1d545fd8e1e17f2393c70b0e4d1c9638587248e471c2c39143c9870a0f22142c155050912161c4848482eb053c0ba472b8e161caa1d3c383074d0e8e1c183a28f9b16fc98e47bd80da4c322f4c07123cd0ebe1c191fe8733144c8dc41a380aa016c7d640c586760cdc1734003a11a42140d1805b20ce3ffc00181a7018a072c84c907105a64dc2001ced51ffe01843de8087018a4c041e5908d210a0df42d08fb5092a0ebc3ec88191076068c02d90671daa3ffc03087bd23ea425c37990950fae218c3e6882b0002000c01d803520fe3d642ba8399084e17a23ded08d210a068c02d90671ffe3b540eb87bd20e13ed676a8fff00c23ed484880869f6b423484281a300b6419c02a8fb51daa3ffc030920d031a044a848c00b0221423676a8fff211a0fc425692f8a04f075c8ee4fff9daa409c96b806325be41c408d8fff26ba409c8468ed507e2424402c9084a5d713b422e52e98cbe1a2296fced525ae075c84692e925be))) (q (ReplayFast.packedGroup 6 0x51460c781970635513e37d93df0e614a16942873482831cd48c88140a3ef02dc8fb544d8c961cbaa25c18d048d5126280852ea88f16542c8872aa7a714749e9471b8c2a142c38d54458a16136aa21c33104060a42a20c18f004550fe1958292a87b0f1c22d543b8d621bea98fc58d263d50e63ff848ea86f065c94f54358ea21fa2a19c62d0c4215b2a05c521281550c61ab8730a85f0d2c35c8716a85b203424e542b82ca09ec154487388f21b4c24788730e6150a60b282a8a84f192c399542584f20ab2a11c58f07515086365941f81f20baaa0ec52527a94f4628486fb27a21c5aa0dc4f7088950662878726a3930d2c8e48716a82f0d6c29181090db20504a0ac2c128271ecc3be540d8a1e5032a08c5bd033d503e8c78732a81b1cdc9fd540b8da61cc2a04c219280f16440bd54058e3a086aa01c1650555500635a86faa7ff0f0c2b653fd80d2008a9fdc63123c14fe6401852ea7ef1b549ea86b127c14fd61528646a7e70d8c39893f1a32204fa9f7d23b0d8947268e48292a7db465c3e453eb8676086a9f4c649180a02dc94553e7866e086a9f2c5090d621c5a9f1cc37071a30829f0c6fb27bf1d5c43c53dd8ffe122a9edc36704954f663708730a7af041c16053d586ba4f4e36a8730a7a31d5c435480d901a21ea3f8c7f110dd4f3e43587570e014f3643687ef085d4f2e10c81f70c794f262c686c10ac618f29e3c0f90d960ba29e2c18d04894f0e2c58176a0631d943bf4ec386d24d441274ebfa0623b0c02d80591d7d3b0e8188ee100ae3b0a818c04b009a013c818402b8b0600aa9e0c58b007205e29dfc1bd005542161f99084a333019c8cc53bd8b5e061a9ddd2730d893ebe0348faea77319ec2e753b7902e099c2e74fbd89123ef27ddc49505663eea7aec0691eb94ed62b186c4a76700fc0bc5101808644029d8c1d502f54ebe1a093ad8d3a0a129c6c597008e4e329d2c06d05a64ca29d1c0430b2a0a9c0bd539180820e929c7c3e907514cbe1f483a4a60b164c1d552dd8aee00aa938d2d5080d461e0ff8340a30717ec0ff45538ac6154c362517b8aee1674338939b0055456e2cb804707513cb6252849f09f919be2ce866e8a93152479680d522b545ce022919ca283113499745a98b524b72880c1df0b161956150817a8ca70a2c880454d8ca6153432a51298b06491a880c58102c1434e20885fca14b09e4174509387964e4282ec041213140862da8ff387de178a747c5c3034115268b98ff31d1e15240d383fb22f606d486980630f393fce9788549a2e63a3c2a4914100ca0fc499945499d1e00d48b9854922023fcc2d085af22f6434c1fd81e324e13fce8b9854922023fcc959917a9fe74e9482e806300be434c7f992230f8e20d4810505d9d1e00d404493a522e60f2c1fb915b22523e6c8c19187106940868ad8f9b8cf60f4c2e74e8f9f36034c8ad4549a2b615240698f9a8a9345cc84983fb006a490482e854922524c1c9824549a12600d49d181e1214a160c8b983fb24ee434c7478549274e1e4c3c393ab02624082747d0931d1e06f40d890a5271e434a9d1d1732562424a9a0c05310523e7a982c11b2041424e8bd909322b5461692391d10b9d424e8b986f9230a4b4c89481cb0a9219ec1ec921d106a424c1f891412306461e8ee90d2a3070f6433d8f551f3600d490e88352486018c9d183b2a127072c8b986f9230a4b4c894854907b219ec7aa8f9b2126434c0319332a127072c8b986f9230a4b4c894854907b219ec7aa8f9b006a42049bc8ff28a9345cc747854922f616742d091872306424c8a045498b3645cc1fd915b0a92069c0de85e30b1642922a4d1730a924c1486985af0b5245048c192bb08a641747f98057056a08ac0c15305a2e60fec2cd82f11d1e018c98281db271e44a491292c3214a4084158918505124d022a4d17307f6152474787930f0e4eb48698063260a076c9c79129244a42949d59020a75b16bc2d491412306114c0668ff2805700ac103815ea75700c41448160a75312541db53a780ae0ad40c453a5a2e615d42b9912925a646129d1c0551fe6423404381d321494e86031935ca73f16540bd538f83c200e4031938ea73b162c0bc539b8f0e20dc2e7539980b616bc96e5397a3ba1e1293fc5b124fd4e5601c8088a72700e411053918b06057c8e9839aa71f16dc2c5938da65206840bd91a702f14e2e2cb817aa7130cdc10e53878b2e05e29c2c3f3011d4e0629584bea59b00e4043521f80be4e12846c0330aee173c41b91df0f0e491c0af841b04024b12840c5a3259911262d181bb030d110e22184ed08913efe2d7805b045a42527d9c6330d113ebe1218f5f8b7a47ca7aec24321193d567aa82ec8347120c35080e6822b04547af81a321023eca0d1cf5f0346018c0018faf010e00d47ae4faf9ebe068c1d68fae9f73170490f4faf83b6075c7dc8faf1f7e116a9b8c21526df17dc79a536d86ca0de29b1c5330ec620729b0c43d07554d5e1d6845aa69b09e4154533b8b82068298ec13105614c3e0fd856ca40f13c427b845c9f6f08c43284fb18ab618f27d6c5fb1e6b02640ff41a3822a0f2c00181a31ebe3eb479a8fb30b5e3edc1fd83f71f723ec40da867b240e487279ac3cb07e601941f68fb91f62168c0da867b1e6a4872986c52d02894c0e2d885850cfe17827e0c5850bc1) (q (ReplayFast.packedGroup 6 0x558aaedc62d02e6087aaecc06d0341575e35f82acabab03cc07a8022aba70d5418594f12a6d57462449234ab9f17cc10d55cd86760a6c10c55cb85560ab40b98133235e15b2ae4c0bd15ad571e24284fcab8b0cec98755c386760aaaae0ccc702062a5aadfc5090e3156f613e86a4ab770aac156804302f156e620a85fcab6f09ec01155b5a34646f413e856cab672eb412a8c12aa7f018ca9f55b184c22cd2ad7c515026d56b635382aeab571dc409355a989ee115aad3c2472b3a092aad2c411082607faad1c041080d4c3e8de930f0681568612d826316f9567e01f939cab3b01a4994559b84d2098c578559984b22cd2acbd4130585565691c92912365564e13e8340ab2302f409f54e7870e539aac7d4f1246d56360438400ab1701041d5558984d2096c58355878d3e15b2ac2c0630339560e0598d38ab03026c0ff557f843655f614b8340aaf709a41378b66aaf307dc869557786a246d2abac75b06dd55ce2ee8688aae3148c09f556f86aa04faab6c0b3043955ae05e9526aad302cc8dd556783ee17f2a29c60b28a555960b681ecaac704c415455618cae196c2b6555f8a561172aaec1732ab707cc10d465d8772131232cc6590cba15b2aacc3cd2691210638288408cdf0f4c33754f38b4653caa87c501091d510e1a494429f3716847cd4f5587b23d52840c3d9210152762c9949ca84f0d84a1351bf881e46faa61c51b235516062c0950ea96f148ca5b517b8b12530a7cfc1c122f51c2603381108e0f014c7cf447d870211f22f8c7090be11a5e3838696812b04bc04a4749825e1d2213bc14d04ed10361bf840c8ec30dfc3b055438a4a550a9ecc35d27b1555e2949346aaab14a4a9c55538a1a4df2894c033225153f62dc94fca77b016c9de41778b2a05daa17c509285d3ef60188fbcaaa3018494e471b869a1c6a7dcc4af1f714e3e022938ea763162c9d85223836a488a8bbd1770de61bdc87a55178b22545aa8ac29f2a29544e2c99512a70f011c9c3554f8a2e1c9a9e0c1e127814b7e1fc92de90c301c44304fb5808e3ed2aa6c70b0e5618d431184fd08fe15b2aa5c3632326463c2929543027a1b2c07c84c2aa9306448e35547875e4c2410c554584625162aa1c3630e6155060c6929ea7b314849ec549d87461454a4e51bfa37e1102a9fc05f049154f613d93fcaa77064432e91c6aa7314342a35233a46604f2a9bc523020604f2a9ac40f0a2618ec22255338a6654c69158730a78b0da49e2552f89b2135c1ab86d3285a1cc2a96c33b2a57059410d53fd848e092c04b93fca7d74fac1555529868e4f92a93c10102715496034928caa3b547422e5523808a508aa90c63b0e51547e3ae813eaa3b4a440358456aa370aa4079927caa3305940f65517807e085c0be4439886610e427e42c58b1a532a161c2c506560b0aa8ac0dd275911260268448aa2701141d5551189561baa98ac58d2629543e14781608cdf016c337550da3be53faa85c489051e2c52348c691030d474e2c191d2aa13017c22c509580b642528e9c03323a553662db94d8aa0f00cc2c1815eaa0b0ef42ef5279802e49e28e9d24723a6057aa81c453048942562d79094a757160c9d553618b1e01049b05501a3be1e1c1cd80ef02c153fe2ba9246a9fb17cc3408664a3d347a438c54fba3b21c62a7cc03f29f153962c294e4a9f3164410b817881fb03f43a654f79052057aa7ac525027d53ce2b881bb0b9d53c68ca836e9d1f01c474754ef8b720bbaa76c525283a464491b54eb8b5e0edaa74c0330b0600ac8e99246a7374b742bb939aa9cf0e1422b54e58d0a1782a71c65f048d53862298246a9bf0a2c57254dd8b6e1782a6dc2190c854fce29293f2a9b307642f054d78b0a19042ad85dea9ab20a40c354af808652baa69c1d50bc153462b18644a99f016c42852dd83824b72a66c04f0769532e2f9926ea99305c410c54c78ab619122a7c7530a9d53163cb87d9076d530e1fa85e2908b21143e89246a983147ca4c54bf8b6e0682a5ec22d240152ee1aa836e87d70fb41f581e8a97307049cd8816a96f040c09d538d8b8601c49c64177854605daa5ac61f0c5615b2a59c7b30f8517e638785f909f952c626a84c4a95f0a9ca4054ad83f2092aa55c6290c3a15b2a54c6bb0d7a15b2a53c51d27a648ac29954a58aba154436253d386ba4f4aa51c40f293a10faa50d1ed0a6d1d9e3b38826a93f17441df83fca93b164c8b983a9293702bc09b44f389ee13cc2615499827e525e8f68532a92b463c8c9836328b204fc32480b708c14dae295936b08c1524e8898f1707a244baa48c3db07b23caaa47d11b1e120f7c893548d831a0922a45cf2d08b14f3628593cd0e35522628b91e0a90f4afc1545485831a0792a41c06b099152062ca817c849b14ac1e284608493093419b824889b7140c8f484daa8ff18bc21f547da8020792a3dc4850d3e0baaa3cc18d05d551de91d8484a8eb0634a39c0c5048d50062c5817ca7bf1cc49ef8303280151c63ad84e6a8df1b4c8d5546d8daa3262a35c0a3085d51a635986b51a2d519e324817f28cb0d9c123419f8b82067aa31c5050f91518624080e6a8bf01a40ce545da6be116aa1cd43910d5516e325945986c614943995457882e02829dac58d276a1902a2ac0dd01ed4b962ae92e4a8a7142c38c47bb8e0a1b5413a87bb0e61) (ReplayFast.packedGroup 6 0x5ae61e78f0aa35307cc12280c103e653248d49697ad2e2daab5bc3772d6b12ec1bc91c70cbe1cfab59c26d1acd59b61b1966ca35301f4acc8d9123515ac677581b51e555abe13c82e4ad53051418a830f2d525ab6b4a8c02ad535aa412c8b6aad530964b4bca4529da2c9ab21c07f024d12ee25d8144aa3711ac21744bb89760c3cb21951b0976590c12c969594e253b46245689a4720d02b21c315061e5a52accceeb03523b72a8dc25918054c4e3b88124a33f084c1a04d03a31e4f6225dc4bb0289186eacc8c128977340c1bc84bb0c3605948cf82790326500c15486a72cc204c409980f32366088419f927d0bfe4c4c4a288b3235e27e417480bd0a32142407c813b0ef21c4a8cfc16506f2467c0f6951b055204c411086850e7d546e0b2919f03da0ceca9691b30d0a02cc09893150561467e0b2815100c6590c8f9855f2caa46cc19d951a8c3712ec1bc8e8f2d1a5a5c13c861b0b6e5a240d080692d51186e25d968d2d2e09e48cf8b0700fa572c30d834110560c3475680c71d41572e6bb81cb1b0d467eb46969704f2467c03695cb05d1467eb46969704f259840d085c105d2096407c81a10b7a157c74781512c1a29141af81390f0221ecb568b6b2cf22d7c295810b233e1182b56c1a10b7a3a3c417852b25515a5e0ce806d2d2e2c1c6018a712d5701f417d81011d815aa62f096a78d06116ab52c26d18895a8e2078460ad43097412c8b66ad1b018cb4644bb86f212ec0b281e503ce590c0b296a328060aa42c3813101e646cc11086bf02a607d4342855d0ad25a82b51d64302aa0cec13d952d2366161434280b3014e18f42b2855b2d43008c04185dead330184087562b8ba615b225dd69904f20b9c172962d2c562c1c03e830d1aee186c25d8ea100ce031c756569f861a049ab15d69904f20b9cae5c2592d3d12ee13c95f72cc246f41a0962b0dc61b9408584bb24fa155cae5562b82224a74b1582ad02e64792b4fc6cb2c1a29149f98b6aad335a64b4b8b07180629c462482fd0daa4fcc066969d81963bc2b4dd23925220872b4cd68d00c2017cb4c8b07180629c417d81011f4e033481c569984b22c9cb068a4502020bfc7d3569784b25a56593960d148a2dacb49c6d527e55a461dc968f8a56115ab46d3530f3a021c0b882a92d170cec10c564382ca00dc01a9642ab5314acad4568982e6161c15556878b8201a40d0568580be5a0404356838b661ba2b40c009018559eeb3d8c02acff14941b19043027a0adc3c0887b2a8559f6291836327b20424b02567b999e2a5c669965186be5942b3cc361281559de3fe91acace70bec858562d80c258b4043566ba1623bac0e1906eac5b05c4b16566182e203d4154565da1f2416408e8f28acab02b4b304d03ac9a340cb2a83712cba59346819655061e33441788ad902020d6c6b4966d2c7a1b540bf9596acbf00d410c54c9a992021ab2ed64d1a06595418a965eacab59545b48a1b14325934681966b06ca0de4b39965d0332469c386870f0ada557439f567590560d02b39d64d1a0659ac1b2827915b20b9cb3a9673188d59d636581f3048a02dc9f98d68ace7595412c8b68ace3019c91c566fa8b221ec3c0963cacdb07cc12291c7016e1924b27d64f29e959aeb268d032caa2b64b2f836706f207cc6688d690e7e1b549f980b70cbe092ab34c17327d5599eb288d64accb1ff43b754c98f3a5322b2fcb692cbb09646235655ac9a340cb2e836506f21cfc6b481652cba09e4154964d1a060d9456c8a1b143258c462380bd27e61b2c17482e72c5601b40ca80f524fa5952b2ecad92c9a340c668965f2cb9598e38695b4acc304c405395b70551597e6b4873f0daa4fcc05b80bd188e0d9c32f91eaacbb0594b268d0306f2596e19a83372cb30aa4b2bc1312365595610d83410e1a50ca946c1ed03ce018c946565383ce3d7e0318f5eaca3192cac8964fa3225162b26c36d028902060408d90ac974ae497c555d8c5a5572b24c0ad0431591e9e38126ac8b04041605643a366590619d82a8ac7f01fc0945633a82258cab1ec525246d58ee036936aac7302ccb1bc51526f958d68dc84c0ac6717a4a2f845aac630da40f981650622063410d91c70cfe079ab17c35105f20dbab16c037055158ae13d80db055158a61a38716ac1f2974ac88b7c8c3757741a046198c92583a2a5c61b0a961862a26c6d5289908d611a872eac4f1b2c3248734ac4b059411056238c660882b10c3bb07fd50f63318023261650f2b0fc46b1a61587639594a92c3707ecadc55a9ab521302b0cc3b907fd585e8d79230ac2b05ac154561382d60ac2b08c71d05611ca63178728ac1f02dc9a354d580ae5352b06cb07017a291243ed57510f9582e1dc845aabe357c45ce560988ca0e34216553d866a0ceca9e5607aa8658168c8813cac07550c9e3813cac0313ac27b8446abff0554adb55fd96ce514c5a751f7a8b247dca7a55fb884e435aafcc335055157de38781f7068157d632480b72be714ac9a355f1a83a2972ac8c5252b2157be02f808aab93572462255af816656baaf6c05f03c90cc613986ec846b0cc411a82beabd70d7c09f55e9a32e1c62985c0c12615579e13d91a2a7a31ac49e8549b81ea526aaf2c1e700c607b2ab8c0bd06be55c2af1c4ed026d57869488007251d577e35f82aaab971afcae555dd8422)))) (q (q (ReplayFast.packedGroup 6 0x4c2c1229457288159be6678d672cde2b5ab85c5910c7d584eb85833b04f6092c98580f52c255c2ead09311055a0aac079816d261615b40c88248a6231c3c988570984760b9a94fc239253d5bfe33086630ad95bf6b6b8248ade75a940368244adbf0cec12556d5849252b40cb8022ad970634b31560fac1e3342ac9c70d2b255ab601e803f05615aa6b548af104ce2d9ab54c26104da2f7ab52c24b048a5a8e2de9328979f1ac45e751838136460ab49c07d15e1526e28a949aaccf17743465615a6a61e7409b4093ad52024ab01c6990bce1afa9ebc6d927ad20364068498ab7f120427e55a181ea5852049d5a12b7e0a5c04996df0e725a4aaf8c52b2d4556fe04996df0e72311414b826716f94c4e989877cab430a5cad053ff88ba116c20a93fe93bf277c4f18022a6df148437093d908f2041ca164745ae0e4ecc1544093852e024cb6a82550e89245eb6996668e8b0a5c04996d52dbe1d146238a71189231141a6860d122e09e41b28397186a2194adf49178126311414b96d5188e18341a696fd122d024e0498144922f29c4624963d18050e5e2928363072d244e43293e481270a5caf896ad01265bfc5f0409384f20a5cb6596df01261454207891304aa25044a28a7118925a941b18525122e4df409b91fb186a1a0407480f52846142435888732d2230f248bc1312e0e0aa40ea89172ac23eb43868340922f103ca8e868909ea4dba489c40f0a2a0a5c5be8a5d17c65b4c05e95912cc64fcc3c081930da621ec5eb94590a5619249a396912a3a030c9be91fb0012508a049c279052e5b2c049825514e2312461583630a4a51144328397a326463cb01409384f20a5c48c8917122624545be8a5d17c62f14b6980bd2b22598c9f9850b0ef61df43c081930d961b3436886d30ffa465c3b8887b05d22f5ca2c80f9021619243268bcf0d621c4c2ff86110fd25bcc07480f50926048c2478023072e01dc23d80930ea15bce15481d50d115ab6b7996acabe30d3c1b295f104aa5ab2b83c2a90b2a0ab2b6fc2972dbe5682b82c6cb09915c0e20a8644ad9f515c01155b3881e117432b96ceab435684ad95701a32652dab7fc255188d5bf63bd91970e32142461a56d5adaa2df2199c78106655bee15585912b755be61a693e4adef0e3424584e508515bd60f381ed00c647caad2d5a506815b7eb6f837906ca0a5cb79d6d304aa57c2b78cd3d196a53b455e536fa6de0d02b6fd6df06f15bbe155834102da17dc32056ed8a2618bc39556eba81621ec3c09536add317740f556e78a9e0572b72c067021d5b8e186807d025108d61ac918f0f5e08d437656e180be021ab6fc3652d595b763b88122adb701d409156d986b20d8466956d78b821ba2b33cd692cce2b62b6acbe314ba59445ef569384ba09545ef560f9ad25a4c56c55f197c6583c8c895f0ada70d7c1b08adaada33b7c76781c51dcd5b3e22e865b0ada52d4b66c593087d5b2eb65825504b22bc2b65cb0704c22df2af2c0a72bca008aabdc4dd0ffa123a919c4791a03148c9194b35aaf62cd41368d00acb7019422d565780be018c1224297852e0512aeec33b053a086aac4c6d50df5186eac4861aab4f0a9c10b8136852f0a5cad383152cb60de40b295dd0e3a570cb2b82b0abbb569c18a81652a5a086caee8220acb7059418a965aad931ce431896c7a7ce0de2ad3d5a706ee0a5cad396c386e24d9638585172a9e5224152829926ca04dab5fc7392d5718c4a44559980fa5662b3fc3ab1066010410c55a7852e1c2cb3f91a72d2e59fc1b3829706f21ce4b55870b234609f40aa95e703e6145cb5995a70b7a4ca400b96bf043618dca6556bf84fa05cc14e94cb0e555ace0b89648ab4f07cc1b3928b2b4e157c98556abad7e59b4b59565f82e2597ab3fc2972cfe5aac39c96a1160d5aaeb3f8297160e522431896a0ad4b3124b318a70ad1b16f4332567f852e59fc1bc87392cb159fe14b8375291218c4b2c56738d7a18dc39256638a4a0d8c13c82e72d5e581e36580f92c0d596612c96a4a35314243894297852e46a41b38144acab07240e681b3215558b63249458ab5756ac3be560d8da64fcaac2c3bb08b546a68d48144a99317fc38951a9852e0dc414b8337066a46a414b83652992517c0ce958500da0d94b1683752caa583452281011f55595612c8a712d562c1aa64c297066e0cd48d4829706ca5324b16cc0304b22c9ab02d4332b7215b2a64c29706ea0d94a64829706ea59cc14b8375066a060453882fb00fa0404821962d1df95326b068a4516d64fcc08094c910623f2415b8fd6a99359fc81b51a982ca596214bc297028912ee1b185252c0a516214bc4bb2352595418a830f2d1a598c0cd85b72d2e07cc18a94c900fa0a5ab31c315061e4ca400b81f32b4e018c33096972cc605cc10d93032d8301f479581c11db95a361bb9654852f364479591a303820a5c76e5655a352054425d81f32d1a05940c691b3031e5954b5bc983116653b4510568d89760de48d481512d1a5b0c0cc91a70e7e5574b5b96c0ad8b1b4c66356c3897646a4b46837902a207cc39f96970cbe4a2cad3855f0b6e01f418695cb1dea579c0e0930b02e23b42b60d1a70e1a1c3c2b656bf84da2b5ab5ec07d05f63bc2b5dd63d1489598eb31926ead6f2394b5ac07d061a35da8d4d6b5062a0c3cb5b91a90975) (q (ReplayFast.packedGroup 6 0x79abb0c16701620882bafcc8d2ebb09745f9575b8aa21992bacc107250d5d5e624825d1acd08d638286d504695d561ab975386060dbaba8c7bf231e502aba7c10302495b3e05b96ceae9b1774347573583ce5cd40f5574b8c92091aba4c6990dd15d1e1b2831306f15d1635a8292ae8716d42b65741807e0792b9fc5130c5e4df2b9ec699294a1ba2a26d3e128995b66b6c8c0306ba31227abc18d1ead51ce1b4818d06265cf43c0887b2a865164365864928e55cf618983630a4a53d409e80b701f25ce6b9c93c4ae770d6c3d79193057a04e40bf80b704895ce619d9540ae6f197ca465183847a460ab9ac03929014a1e1ae86e1250e4f62b99c7750f595cc616c8244ae5f07cc8dd821b2e5b00fcb95c58b02f55ca68c9918f072e0cec8fb571b8b160882b77c7790f915b162db959cad430d441b751f786c647dab37c8650f91598e0e390fca717011c9c555bb8b0e1b02a82c36706f151060058013010d50de10e821b273f00fc9cf53fdad42596458352ad838206fc77a403d807e00f41544a17942e5b146694a178daa1b646ae49838d960b0237ed63d1acd104e324955e8127024c0a2429782d607a2049c2970dfa024c18a96a88127024c1b384130e1646f437e898304f20d040fc8517255a0634ad08a1727fa510409b80f3004650dca09544184f204c415686a704ce56ea9fecad72cc6359a50bc8b32cc628824c1c09306ce104c38591bd0dfa0a5c95685172e1a59bc19d827b130604dc07a8267142e51024c1c9832cde09ec13e84130a2e5ca4956809306ce1c2c8de86fd02625ab4158816d067609ccb8d82450496063c0e996ff23e20074a828a20930759bc13d833b0826145c956809306ce1c2c8de898327fa04dc07a9440a7fb104c4c1966f04f609f419d9729255a024c1b3870b237a04c4b5693fd056205b4b7f566f8826145cb94872b052e5c34956809306ce1c2c8de86fd06820ab4ad096ef03f203cc1338a17199e2b5c6b3966f004659f43248d59081e4c2c12657298d4e0a5cb8686fd2e52099c6678ad71ace1b54b1e86fb0eae1df2b94c2972e51260e17f8982ae535ca413382ff17395ca617f8ccea55b1bf4956474582621d12b8dc0b7261622cc4c194172e355c9e008800701695416a8288b3130659f4b8d550580464c2c0c78073049207ac2dd9504ae4b1cac35e86bb2dfe091c0c8961cae47144c9be56bb8a4a0d8c09e54f586c653d237ec09306ce104c39c8379062a0c3c209870b237a0bc43948093052e145ca44954f0c521a9c35d82a5053204dc1a081f9016a003c32c86fcad2717441dd84008dfb5a4c1308b2716d65aec36a877d0eae1bf4b90c5c70d195a4e52e8be3173a5a4cb1e81012b555c7eb89803905515c761b791952c795c6e503852b235d5c6632f9346ae2f03e409d571589b21272b88c1f90152420ab4bc58b0b0e0ac2b1ac3b92b6314acb1a4413852e104cb4b830f062256c2b4bd697028956c6acd8badab622eb2b87c10702022b3ab4bd69708255c2632480b704915b566678d6729da2b5ab67c65f04915176a2e8248ad2f0c54b8a56138ee21df2af6c58d0c7d4fc643e87329227269c131891888270514489809306ce104c56c829717c235a4b31818d04c22da25e7c1f928ad244e049836708260de4af6873f04f20aac0a782ad01e603d4049836706f20a5c9f88bcf2c261a0c489818d2a8205b417381eb0cb21b8caa84913869a244ab09c2790556053c8c84bcf852e2f3cadd55ed81260d9c1bc873f01260d9c20995ed2c260de434186bf0d4e56ec04985952d2e5b2e0c681e6ad2f0d3413c891384c2244ab09c2790d325c24ac9491396ae584c48955ed81260d9cb5b96972bd95ade0a98151048d5a5e2b485570d7d57b6049841306ce1a9cadd834d04f2024c14b95ed01ea5684154803f026e13fc38b886504c2584e5b58397148957b613c919101e65c1cb8986bf031a1a6417355bb84f2024c14b8a5d17c6598c1cb818d0eda215c5789693061a591c37d543784ce024c14b8a5d17c6598c985819704765b3aa09c197286e019c12453f184f2155c4598a212d9656ea8c8d30b2da9104e2098cd115b20d6c6b485250daa58f48c887308827024c1b3837908261cfa956c2972d513d36a0982bc8827024c209865f2d6e0a5cb86809306ce3d340aa827d2c265a5a7a6d6b701260d9c98882ad055603d4079814f2e2a05b4b8781f90046063c98582488827024c32f84129e8751641b1852527e1104eb5b82972e1a024c1b392ad02aa0cec13e827b053e0a7412582472e2201a48f89697082657b495f858d1ee23d0c08d8f4cabdb4ff401a81ed0bb21afa209c33b0496091c034827b02aa5adc2ff86152de21454a4d90d32a7a104a956d6b7052e5c3404983672e2a568495680f3026604c4a5795ed2e2e5c642b585590d7d5c66988802303f20d04b87858d1b4e081c70357178bfe18549be96f08827008c0fc84132e1e164c22355ed831e57b41245715852e5c34b4bc2612d2d5c4e154970702f155cea768982a55b0a5cb8697110552055c0a7970701260d9c98886a7069a5c3cab981ef0e2a4ab410757118146029409b85152de155ce049836726225c1c154814f2e1e07e4ad082972e1a17fc30a96f10a2a04dc09a80b52ae6528ab87d593048e06442b6570d94ba2e74a768be2a883) (ReplayFast.packedGroup 6 0x56e4bf6580984c6096c47854c78aa2531aa4bc51f292e04eac03c009000e030ac01d80304d2096460558058b1e1a22c01caff04b62cb2afdd5fb21d560060a881e4afff5a4c8f957fda25a451c1eb8f14aff7544c155531ba636115abfcc58f0745562e2c7958aafef0cd415757f585e20dba8f6d1ed02795fce28f949702795b4601c95eea0d7146c29941b9a0d606e4bf981af038e5b420dcd06b039e06e4b6857f39da206ec831506ba0d65fcc0d581c32da15fce85581ad1de941ae83a906b036e3b6284dd09b2fe606bc0e38ee4afe73b5c0dd9068a137426c79081ad21915f762c986beaf9f5f3cbee57f183ae133c20357ef8792157424257ed8ada5adcb9d57eb8d624922bf4c56d0d7e053c15844b189624502bf3c06700d25ababf2c26314655f8e282850315815ede12a8c1096eb5edc5ba4d0f88de343abf0d193246d56de8de95b706815f7e06580cd1e295f76529825514d12dd65ba825904aa2b9a5bacb7504c22bf2865c2310456432ab56c03d2d5a4afc2c685870d115f6e2ae85510d7d577e0a781552bbd5f66319963889db13b422b57d7ab265812beac5cd0e015f4ebe9825b04d228d2be9ca6904b228eaaefc56b0ab2577a8dad529068e46d2be8c46914ad5f3e131825b14995f3651d826114a55f2e2b195812b255f262348a3eaf8f0d7ca6057c5914a221ca2288beaf8711bc2348c1aaf8311a459e4d2d8a0a140c2808d2caf7f04dc01184eb01cd5ef627b8460af770ab434c95d6af73200c29b57b784c6096c1348ae2af6b01fc23783e0af670d1c9e855d7ae0e575abd8cb75069a305a9e6c615069a4f3209cc35f025604e2b8ad7150f914c7eaa7931f29115ebe0cc866304914a6692585b1253108ce08193132a6d04e68c987af0dda04e411982bcaf5b470438c570f820656aaae0d70f2b81585e28b9616ad2b0d6cb4a51cb8b0a472abc6c2ff024d353ebc68d4f191d5e36359978caf5743c47bb80d11df95ea641582daae775dbcb9d856caf4f04d421f928ead03017cb408088af4b165436356598b2205f27dacfb502fa164421f564982ce592216ec2dd2cb15dde00c80130185561e8d7958709f95cee93c801d01855aa622983fcacb30384afec6a10509560e11c82eea50f16343634d6582124a1a59ac1012e751c56b098138844f1c546b3822704da2daa38ac22701261c54646826d16311c561138b352d521c543858d65044e024cbbb81f306ce0d041bc831b059259b41368a448e2b3594b5482272eee07cc1b3826d16d22914359834b2eea2194afe87150bfe55b29fec06d23e135966b2870b044e2d9cb5480932cb207cc1b38ad706820de4b3682c9063535966b2834b2d52089c35993fd03e60d9c56b977510ca1f2438a850b0bfe560c8dd57a3826e4e8c10c5779835e3c5abbbc22727f956461b09590ad53089cb54572986d25ca2199c33326a55dcea528726aebf4d4c01b8332aebb010c10c5757878a01cab99c3470e315c36020928e846b463c11a84e327a95bc623f84fcadd703bc14956d9ae4e4cca927c5bf249d5b5607791acad2b1df4b3dc7b30df95916b1e877d0f661b5437e560f83e20d243af55c98a161f22a26c34b0d661c5248bc6332ad91bf613a82f52c890cce00980f6844f089c0a294892a9e1c2c04983330c4a5d1c37e858d06ce07cc8de977906821a742b681912dfe471a37ec0932ebe5d5c184967b01261bf412e96948667553c35380932e8e0ccc1b3837905e2245c5f18c9115b6334c1a48275020235440778125282b5ccc149491781261bf4133970c8dfb323456b8ccf0dfa09d41b186d502025052199d7472a9e1a9cae4967b2db20ccc48b969506121b54a26560786c65baaae4cbe304ce359a199c093191a333c13a8332922f024cbae43338e0a024c5ef8c452b92323456b834903e25b4ca7a812b06650b1e0568136844f089c0a2429186d206341b185252a82581c173422781265e94ba382271ad2245c6478ad919a2311c292827506ce59b4b07817f016e1b54080928b0c920b1a113d7470126089c1b383792daa5ddc17881f32de22b6c66986b304ea0404b9d8290ade30d2c17881f32ee659b4bba81d110ca0864a2980b32de15dce54b86b30daa0d7413a829127c25dca113d7472f4659ec113827505ea5dc412e8c34844f5e8cba3967b04ea0d2cb6c87031ace3114ae48ad729ea04ac3bd87810ebe21ec1139458af4b5d1cbd25777950a5ddc64857a5ae1a099cb6a57a381265d7abd0d1cb0be65d6abcfd6a129660b0abc5c1672f155de6bbc8340af3b038c27e579b82d2079ab15c5d92c555e660349290af2f08642f997958b2218f2bb7c01b002a030a91fc6d90df50a461a587a510ca0a44bb7923eaf270bd416057918d6a46b2bc7c5ff04415e363588c7caf1702c410c57898d46120414242f385e65a82b8ec3632e395e1e14082e6af0b06341b4966ca5d713a49755783831a0da48e353f186ae4fc2942c4830d490b1e1ae9285058d5e06bbe80d301aa3aa2bbfcfe701963c7abbecf8d019e3c7abbdc70d05060d02bbcc56900420a12bbbd4ed18a55dd68c9918f23ed5dce3d7872f057e19240bf91c6aee31ae428480ef23915dbe2ff81572ab55db6324872c9a9f1ad46a7576b86865d5211ac27504695da61dc8404aecf1b4c37d57658696514abb1c14f02a2))) (q (ReplayFast.packedGroup 6 0x7fab5ed5c703d65c04c08851f0a66206c8c79459307a5af2c21c0bd2f8d61061aa9536b07f01b494e55eb817a57aac1ec0bd16196096296982b01366092c1dd8010bc560e606580c7019a3a8ac1bc4f509f61172c1ac131304d60ce29584c09d3f03540698e9eaf7b13c4bde583180de0f228f6d1ed0a6960be2e1856cb04f609c75880cf1e7560b6aaf83c8a183071c0d690c08bfb140c2808b4a83fb07f42fe582b81365f7ebef981701aa3ac2b02c56d03ee5812c0bd7df1fbd5f96bf28f03302e3c82843d0871e4206d477258298aa20f22c13c0c701963a92c12d2d508b54fe69fc887aaa6354c429a540fa81e206ac11c2551765608612d826317055f2619a82aaa50302949e647438032002c05a409b81361a04341865f2f921d0c39c845508a6113cb1c8d2d06ee54647ae95c72a3258e405b98072d36019c94083a530420eaa940c401250160660a79818af97145c39557c9a152026c32b865b0cbe1a0c34087430e720dd4aef8453089e5f2cb9d95652f92559c28a980d237e4e1ca4e931caf9334b4af0845508a6113c05b852d1eba571cbe4982188020e2c41985932d7a0ac4155851d01d204cc19e853309fa206c40e8477292a1ff42468a40b01b10041c1839f0ad91d0e04d84550cae196c227865f0d0214b43a1976f301a145c1c4961cb03f20cc200581d86ae2102c08ca39294e292abf4c4f509f6115ab80c5050a062d4aaedc5e903d5572e1b18b0c9f3f0f7c7cf55b987761712acac3dd22211146ae581c9039a38ba04dc4512fb2026a940c52d09aa4a0204dd30d06ee0dd439c8d2d08a2026c05b95b92472564caca96b3017e557435f947729ce13d429591a72e025fa2acac52d261a0dd4228809b0e7234b41bb95b92472564c26a969b2b2a4a44aed86850d7e4afcbe09296ab7314b426a95b9016e019c03580692503604478a911121ce413c85f912d07a2072494057e5afca44741e89138b0373c548278119202960660a9821ab02f0f3c78657e587ae0f748854c278a06140461357cdaf9a09a4bf24a018a0a140450058158b221912bdfd5d52bfe5efac09d21d23a253fac08c46f08d22ab4bf88d10b01f170ca5a57f186c65302be0c46f2f815f5e0678f6cab730ebc1d1874f0b260ac295fd2bf0392072c79052bf9de607348795211aff21a22228d0a9257e14b404d84d52b72526c207851508a21a240f5862f0c56508c034874323f60dd4948882b031a0644ac986e90d7e484406a91771e415f2626a90c8a57f42a404d95b92936103c28a84510d1218bc3159423257e04c48fd55b98a5a42a404d84d52b725ab639c8144ab7356e486452d98b1a4b6432255b9ad5a4a3a864d0c91e2a54ce0678f82a4e3161c2c582aaa19303540698ea4a1530ddc98650878366073486448638aea533a228c685213210fa04dc52d0136177422881650d1207b431883150e851fe68ec87168f8b40ec87b82bb21511c8636c905689db1fe43e2445181361774296845108021014276831503da20cc2079691099d13b604d85dd08a21004344852d0e8613b4adc445181361774344852d070a0eec2288315300207ac390861f296a218cac982392b01218e1b283670bd11c8618a81ed106649c2228c52d01361774344844d08a20ee439087432b7249c2390c16b03da07a418a97f10e860114390871d04f60aba04dc8632f925f5c04d84010d123ecc84354999d42034c778409b8bae1744342930d2fae5f24431852d2c720eac1ff84cf2d2213dc27d852b2312539c39c86852c7234b405b837706ea026cbf395b510621324365953329325af658697c7149554ce28e953327e60d841ae8a66a9335af428f949906b60d7c60456bd95862a7423496bcafdb140c28089d8afd32254a5388c4afaf5f24431852d2fae10042028689099e163cb48840f07555f5e2eb85d10d0a5f2443184e90a5a4c3439c837706ea4afcaef80f302624df41d583ff099e14aca73918926165f2c2b657d1918e098c46857c98a5a218c27657a79d463c642138f00ac3b52a439544ed801a003c27480f5026e0104b4984010d0a601cb0e874306ee5ab2274c4e909d9595628e9532a57f05e495f55c7acaa571c0da81cb1dbd571eb2a8ee703623bd2ac5c513087d09ee13d958aa9a31554a6855b98c5218bc1d5558b867a09f4ae348638a5a4b544315477abfe0ab4155814f2ba9218eac583bb070a14b4a3b8689080e218c2c783ab0c5e3ecc30f843d026e03cc0a2837706ea5fb4aef930b2f9551deac583b9077601ac228844d070a14b434285d7264e026ca3b5069a0d23b940d48ed6a0d306fc0d99068aacf145421f409b8e721a141bb83752bbe026c91c97d68137577c9ce92bf01e65754985809b2f9656e295fd713257e0ac2a3bc74328ee145c395801f01e604dca5495672f4d562e29692d5293603d4be48689080e20ccac5858f026e145cbe88377290e0ac2be8c0f529365f2434484072b1604dc28b852d0e855f26296844d08a20ee4005868528ee1ce41bb97c92d5a46ecc0354778e86603428b94770e555f261dc800b0e12175c342949b01ea0eec1c280b70e720ddc1ba8d2d300e586cbf4827d2f760ba4b8097c91e2a405408f90e6ae03147ca60853306c60d6c40d970119995f26be482612fa160363a186ef0a2e13f2c05c1a5097d60060a79800ab73) (q (ReplayFast.packedGroup 6 0x5b6032805707964e5202bc1dd03a607840d38339067a4bd43e3816d1c5e386c02b8def05da396c0c2879907e23a1c1738bfb30910bb60b681e125ea074c8ee8e1a830b07840b68e7480af015c41182b50b52396c0c198931d0505b697a92430f8e07740d3816d05da168c0c28ded274e38b20c2d2230b461bc46f28daf1b6e37d415b8fff030a37ac11684531be136de3cc8ed51bd51bc62d193a7259638dc3cc8ed51c510bb60e9816d25ea490c6f182ed312a385402c83b285db074c01c8e1900ca372a0b6c1a703a60774c44883723be0bb42cd85a302da6252176c1a725ea1f1c38682ed29c2488c0c3818904460acc6e18db70b7e12f43784db7a486069c3e385a903120acc0c38223244613ec38684f509de13e46db86f10b7220c49004db7892a0ed44188db69b870acc0ee8dc3106236ca6e1c1a725ea1f1c93d88311b85538617681d325ea490ca7083b31c2953860e981dd1c225384c464dcb87e202220b6c1d3070a00e4387870d029e62642b68e130b2a05b47108fbd252a372aa70c7991c310bb60d381d325ea1f1c38694e105da16fc3cc84bd0de20acc70c9223030a088c4178dba85db538400081a703a6077497a9889106e477c3e396a900b66274c4d98a1045a397c2dc98991c7e53fcc47841b25fe0bb472e8d9d042e4b12c50c1a7030a0acc418589b867e1c3419c8223048e06142dc82b30de212bc72c56a983a653840f092f524860cfc19c989b048e018401c80890b72626470a80551b621c34b54989f895e1b9ac4dce1500aa36c4c4f882ea9c3074c0ee92f524861f1ca70989b313a385402a8db0b13b488c02d8db6b13762740d3989b0446628402d8185056e398ac50c33d06720b9c70a8113313f1254922589b867a0ce4c4d589d9c52016c708588f9c2e016c72a54e183a6077497a87c729c2623c9118dc30dee36caa70c33d0672074c0ee82e7067e5384418589b85ce20c2c4bc6f71c594bd641a81dd03a607840d398891c5e386cc4b8e5b25ea07840e981a703ba20d4c448e1b312e396c84a81e11d0e625c72d81d31c36069c386822d1d0647fc159884eb1331c3c386814f0706165c2b6589783c2625c74387991ce9625e0f081d303ba0e14717870f0e1a0ce419e814f0d960b9c5fd856d0b2a1bd474258938456114c6de4bfb9c360adc19f83390b76091c741822d17f6622e1f88e74b1131c3c27d84f509de053cc4483853126165c927988ab127624c7088e270b46487433d8e2ab1270e1438784fb0e1a13d4277814f3126493c2b685bb312e1bdc7285897a5a21bdc74a58938b221654c4885a30df23882c48c84b0df23a32c44d88931226254c498223312e385470985751f36385ac4bd0951c7e487433d8e54b1276254c498e291c4e15d47cd8e2ab12b16842d18e14b1271c3c42598930b721994333921d1c9653f472958938dee394473185751f3639c2c48c70f0e1a053c1c185970ada16e4c45588f9c22623637b8e22b117622c7168e3725a61bcc719588b8df2622c37b8e7cb1174b4c37b8e98b11362247148e5f25a21be471f8e6125a63962c44d8891c621be4749988b1c9a4b4c73c588b8aea3e6c73658898b4219c496885cf0ae662247df8e12b1133efc71092d31c31621e2ba85731c9d62162d781a90e0e20a4a83588380c6075c04558818412057ac3fc053036a08ac3484f5b84123d6ac3ec0630072074c045587b88ce182c8f458798b6216f40f4587780b2125c1db5875879a10842bd83b30002491a348c5a30d215cc619d9730b0e7192c420586d88e602f4c3658718c661a2ac37c34d0c1a47a2c36c51f0a0a547ac35c101246e0bd498941638b06058ab35c1d30f394e7e151939e836f3ca408f901a835759ac0db81ab1db944f6c35913c8f23016c11685a90f2209c2c35d125079a454293ac5af24e92116213802d108a20b2a18c063244921f643e9430b0d3147c29a922b2a8513c62788546af9311bc2348d0caa635f241bc439d8a3a54c20b1c1630739619e0019161051643c2c32c33706f14b3e280851b259e46b2c31c10106b65fcac30c73b0e4d617e2888136b0bb09d4bac5629ac521bd41b7441f8d62142c38184790a36512440d881d0ffa465c24587170e260c9c20f87a2aa7b09f4b7f953cb0b71ce43945859a45614da869c62321a5615e1b1940aaea70d0cba95439a85e1ae4a1c54bf80d252fac2ad32725f560b6c16845ab0a70d84b2a58518a0214145ad5081836a42022c0c02f0b0153662c394d8979f02fc5e7528585064a12b0dc6612c35613e0138002aa9b145caa654a38a2a528aa45c52b29155256292949490e7148443947bb86ba1eea8f4c50523d14f7e1ab93deb09b5754aff82aea5e74b5497956698b0e59a2be3d84d129e5f1c462584da81e0d8cc25c3611115503e28e940f0a6561262569830b08f14ac26757e1afc2206ac22c52b263560f659d96071475603e1c28151301d60ae78183d91e41432e155917305513fae8658fc7045a3faac12c34d0e2d604628e851f149557a61a395e8aff759e451a56bda2820ffaab2d3d315294dee28e851f0a362b5204dc52d028a609432b865b0cbe1a0cc15809b0a5a1ce4ab292d526f6133aab2c3770a5a559413c96bcae0313d422c56bda5aa135420088332ff60aa2ab2c64906ea5af4a0891f32aca004493c95932a32) (ReplayFast.packedGroup 6 0x208c7138e330aea1aac0b581651ae248747cd86671bc638e26b8c029106e477ca7f841b019e032c6cc928f1b65208e2b98095104639ec08e8df30dee3a64428c4af0571208e04a86ab054e047c08e8dd71b8e3ee437b8dde8d571654386870b0d8d15ce04a81d10ae61be47134573834e02540e883d70b42013c970857285731c3415c45738b42487437c86671bc90ae62e086e681fb1c342554095812a015c6ba80d51c2d025607e88350f8e015c15c80951cbe069c8fa8d8d0de6363c6c2857305660b5c95a8d708ae71c34a88884f1afe4e646c540fd80ae0ae404a8e5f0b46069c38784fb09ea13bc0a780fd1af60e0c2cb86ab23ea36342b986f30b9e363c92792611b011aae33d8d8081fb015c15c80951cbe168c07e8d8d1b0a1c343798d8f1b221aac1e78d7f095716fc25586e68d57069c386870b243a4b443338d8b0e820c4c42740fda3ea0ae204ace5f012a03f41eb804d24a103f604a87c7106a1e4c8ef8e5f0b460ae40d3870d0e161aac07e85972402165c1c1814f104615cc73d40fda3ea03f2355c0950f8e20d472f85a30572069c0a791f50d560e0c2cb88230ae215cc7308e8d019e0fa49848daa9047208c1ef93b890471c3c27d84f509de3954737924f24c51aae15c91f5012a1f1c41a879323be397c0d380fdb10e03f41ef83dd1c8103f62d185cf01fa19ec72040fd8b46173c026802929fe11ac72a8851019603f47364095809a397c0d3809507be0f5c205d2230b5208967368e5501fb114c6dc4095857247d40d3804d1cbe42542d492230b460624159844904464bd404a8e931b82114c7308831104637ca04ac2b91cbe425402692f5019e20dc8ef8835310e112411281a70b52488c2d1818905660d640a482f10e161bcc964837b005253fc98b8fbd0d6a1ac4355825b0e96102c04a887b0e5e49ea04ac775012a03f409252f5b10e069c2d185cf04ba1122964c70d1ca2213c726527b9a120c5464b51f58e1a1c2c8fa520185461b1a84ac04d034e16a484a80d51cd9425672f989905721c3438585b9019e49ec90090950de64b2497a95172f4a36aa97ac70d0e165e9474652c98b2e1c3c38582a302ca3a346d5843d0c89480672f82b9009a4d24900527b81aa39c2900d8990b7216ec386870b1cc61bcc73091f585465e9284ac67729e51bbe1bb86ee9f7716ec72d4e5f8572077c02b89c5938a361a5fdc3db1cd1271606a8e688573015c15c81ea90d31c3437386e9092a0acc71842b9938a0ae402b84f506720cf427c814f0b16384443485d30b6617541738bfb022612fc6e1837910cd38563698e9c97f7053c2c58e1122b62fea6f1cdc31ccd2fee5fd8dc31b5e3992434c14f0b16384443489c50572015c387870d313215b46f18e149c330f6c72a4e1581aa39526f1c339067a38541e88e5f05ce378c19e833905ce069c75f8e190bba27544b7c6d512dd38667128dc31c313afe15b89910da638c26f1c1a71c463afc2ee8de31f7e3a5275fc2ff12dd397e70a83d1034e1c3437386e9092a12bc1598e191c6347d493a4e15834e1c3470985af1c2a394437386e9092a12bc1598bfb1ffe4cfca664e159c2616bc0d38339067a1b2c99082b705ce1e5c3ec8991009e1b4c1da83d51c8121a643489c50572015c0a78d870b1638446bf8e31313238546bd4e319aea16bc02d81a7067e0ce419e85b30b620b9c6c782471b1649ec15b822d0f2e36dc3ec93a89c2b0e2c7088d7f1aea1c3470a8d8f1c62627c5fd4e318b5e016c0d3870d0dce3eec3744e159afe35d40d382b723fe35fc1e68d809c231c3c38683852e8537d62cb8df18e1a1c2c35f4dd3823e374a6f7c5b503d537ae38586f32fb638ca4e2c9c51c4e62644348e2f0ba637967168dc31c71271602b81eb00ae35dc4e28e2907a238440d38de50b6237aa6f2ce11034e37946f5cfbf1c6137960d38de30d0638e26f1c70f0cca088c84a49c58e1e1c340a7838510d238bc2c5974290d3015c2e381ea9047168c02688350f8e490c4348ffe8c97109c92342b9867a0ce41728057034e13d427c81eb030a27142cd85d30b6216d426482b91cfa370c74e42b99d7e0ce419e82e510460ae419f8339048e385472f82b71bc90ae619f8339048e37ac6f18e1f0572125c6db8ccd0c9633226f5d27b056e1e5c3ec98771be237961168db798021b4c6044823867e0ce4123833d05ca38446f28e291c620aec24b88229b5f394c1e88d90938b053c19e833905ca015c0f5858b030a1c3c38698990ada07ac6d784f509f20e14264833d06720b946db89c51bd637bc6c78e6307a239426f7cdcb056e0aec6f24deb9aea38541e88e129b6f0e1419e833905ca069c1e585dd1b6e370c71284f509f20e142648e9d056e372e4c886d312f9370e38585450e7d36de7088de51c52209471b4daf867a0ce41728e2d1c320e1427a84f9099237b415a899112fa1b4c73e49c589ea13e41c284c9067a0ce4172896f138a27543708e371c460ad46fa4bfb9b0a39641e88e46830b1c34b41416d9c8e0f647334057830a015c1e5816d22b60bb2411c22d18011bc671c86f71d390bb617683d307b238fa176ce55079e39020c2c057030a0f2c01c9240830b07840e98e1b03ba38bc6f782b506720cfc0d3803900ae0f2c0b68e5b067a0b944119379048a36f41158a670f2e1f642d7805b2591))))) (q (q (q (ReplayFast.packedGroup 6 0xeb41fe84010d5215442ca887f1ca221444348e1290a303a49b988511b66046c6f4487f86661ab472485710b4212ac72086750b9e20d46ec83ad00ae13ec27a870b0dba364c7098f5d08b11aa635683331c921aa43e7cbfb1ca11b7692187c706fa05247ff92750dba1b843a58b6f0c0a2d52354c3330d5a39242b88e410e1e1c340a786a90ada17042dc8e130cde3932354c6ad066639242b885a10956390433a85cf106a37641be80570e1a1c2c475887f11ba18143a586a90d7e393a356c3331bb2015c387870d0e16053c2c5864b0d5a39442d9856d11d6237430588e68db716c4bf446ad80ae12ac199858b0c96390433c8b6d29ba1b543698e311c25192e1d68e530c031a0cbf443339bb20df425580570e1e1c34385814f066600c4325857b0d5a162c36d8421167a2d4c46e88d916aa491c2b687cb0b3616c42d985d116a219ac3008e950d9a1d2a36dc6ad0b16192c1998dd90956015c0a78df10e1e1c343858e6f11a612246f18b5b11c2182c2b685d116b11ab632583330062376425580570e161b6c2ca87cf0b421ab4737848916b62d2c30592348d5b4bfc8e886ac8f9f39a4742842109122d2a36dc64b0af60ccc0188dd906fa12ac02b870f0e1a1c2c0a787cf1ade39a42108b5311ba23645aa924716a218042b687cb0cd6166c3e38e830e9649bc2dc8e1b1d0e1b6c7ff4d6f8f9e192c6ec80571ade108433a8b509adf1684325833309561c3438586771bb91f3e325857b066600c4255870d0e16199c3e785a10b9e48d441b848923be4bfc6b747cf8cce192c2bd8333006237641d684ab00ae1c340a78e6908422cf446e924708021f3c01c884302f2080430b95611d05192e1998dd909561c3c386870b0c9639ac2c8863d0cce366473485a11bbb48d42448d6f8d7e39ba325c3331bb212ac02b8e2f1ade39843258489167e23847458e811bea3772745c0570e1e1c34385814f29f216446d2856d0ba218f2730c0e909de028c09b4d6f8b4235bc33d8f549adf0ccc6ec8e2f0b4212ac02b864b09122d2c2359234964b49bcbf446ad8b4219d490e464b80ae3a34a7c8daa8667015c6b793a31bb20eb4255870b164a39bc199864b1b3e398420086ac9cc3015c9d18e6f0e16398473584271bc539862c5870f0e16366431e4de396a61ac45a5464b80ae4e8c737857f1bb212ac387833f0e1a0ce4385814f29f239ac325858b11a6378c475856d0b6e16c470b82471cda08b45854de38e1e1c347398de30ba215b435888e091a71c2c356cb3f0d622d1a325c3ad06fa1c2c73484010b4219dc59f88d3168e2cf42e786ad0c0a4632199cb251ade010c02b83331bb2399c7308057274612ac32592b11cd1192e7158e6b1cde15fc2d09891106e477c32581311b3d192e016864a9cc3015c9d18e6f0afe1c3c38585910c7a36647348e611cda1a047394e618956015ca678e1700c64b326ccc6851ce52c966b78dd9075a1c3c3858b250842108c6cc858b1bba37d431e867f2fd137d62c584ab00ae1c3c386814f1bea15b42db85b11c3a3efc7454df591ae0fec73b4ddd80ae376ca7c80d51b11376e06a8d6c9b3310846ed842300ae4e8c0988d991b561be46d24ddb80ae4e8c1d684ab0e16195415085911d1a376c70c4b259ade37641d684ab00ae2cf45a58b252202376e6fa8400964b376402b870b16a61ac45924dd589f613d4a848086964b35bc02b8dd90e1612ac9d1870f164a3a142d08dd51d1a53e42c8863d1b56199c7aa4dd58aea168433a85cf106e20d48ef924330e9364e1d697e8964b38cc02b88dd0e1e1c3419c833d029e162c2b685b70b660b9c7108e99056e2c926b7cdd900ae37546c98d6f1696015c3858b5323ea496a6c9c0570842108c6ed94f91b2535be6ec8dd51bba1c3438586bf1baa015c19e82ad02f600e401f8d6f01a2364a6eec0570e160cf42c885952e0e376c6ee842116962d4c35c8b129cbf1be47164e5981b61c2271bd2430e1e1c3446b856d0b823b547094e2f8b2a37c2714c70d0b820b543744e19968e2cfc35c8b109beb00e4199c2a1066537ce3798d8c8cab010c32a4deb9d1237963798e9a9bbf06cc7124d9d845a2bfa255c3cb1b3a377c1d784ab1bca0f541e88e409bcb36041e68d7a895736741e58ddf075e12ac6bf8e191c7d377e1e5915b1bb3015c27d84ef088253e421f4dd3a4c236041eb8e549b3b0f2c02b808e9047391c72c83cd1ccd05d602b833f02ea05ec2c8821c8957208c2b983cb0956456c72444ab90460f2c8ad870d1c8e2fec2558e5097f71bdc3798e2723ea393a04acd8b1aea0cfc19c8247036a0252411c82307b20f741e58057257a3602411c0570ae62fec6c383cb257915ce0a7858b1c2102561168afa80af208c2b98057012a033c6ce81d11c5204c46e94823829e02546b88595104607440ea8e691c56371e37c8e6e9b6738bc7138e331b9a19d4ae84d718e1e1c341c2982e9047035402bc573012a07440ea80570e1e1c340a78d871aee35fc1c285c3104615b22b9c57300ae02540ea8d8703a235dc386870b1ae21be435f8d8c9ae302540ea80570ae6361c0e88d771047165437c8d8c8ae715cc04a81d503a21aae71780cf023e36940988dd88ae702542b998990b821aac37c86f71bea3a62355c0950ae662642e081d11bd638da2b9c3d70b4202540e881a70ae6) (q (ReplayFast.packedGroup 6 0x3a7436a8deb131a1ef41fd83111c4a36440d688ea8ea71c2c74a86b1139d15fe1c18e530afe015c19e8e9312b60aac4fa875307963a523a9c4950706394c02b8e0f00660e14732855f071215cc3e587d324861d4c0b081a724ea389471493a5099127d6502855f0ad227d474cc6e71c293a561c28e650706005c00780891b5d3a4e02b8e0f0042003c143828f01ee3782745c38707123a6c27e4e878a2a39f605984469b1f11a429a4997932e363c73e4e85870e0e0ca3f4e8383c205ea73ec5291cfa14442a34e7d8a52150c726870b235d398645f8a3128e653b44c64e4d82861d0271fc9f1288a24a24cbcdd51c7e050c4cb4e3f9baa0e141c385291046116432480b7113e27541aa964e9c6f4704a944e31918a02f44a74e2f9c5e279c30a891e9c5f182c30689089c33149c2604df586ce497a6f9c57d310137c628785270a8d37a610495069bc70824c424dd5801e0f2c00b80891ba9377e1038f909bbb4d6c24648ab8202041c4554dd98f2616a20b1c03302c50a9e15382209bab0e141c18dd51e063c341e68f149bab0e141c18dd507aa0f6c8854dd5870a0e0c88883d122592c9628f835b23d9276635889d8904714a4a73453d8a7a0e141c383891046364c2a2853b0a820f3473284fc90472c941c2838310452c961c28383164a44f229ec385070e0e0c1c48dd5227a150c29e882309f937561c185450a76150472991ae894f129c60d4dd18796371e2af85570bbd36f61ee96b89b6709e4a144da5802e003c0444d9986be61b26c9c5450a76150473991ae9b1f0e1400b800f07060ffc47083fc9adf09d4bc94d6daf7221ba60dc55f0ad21b9a5fdc5452235239e473853292c7024c4b14b258a7a150c8d748e78a3a146c50948e18bba021a46cc4691149235e01a95a2859b0b349a845f78be617dc125455b8aa2156c32048d38aee173a43fd80111a121469b09513026d1f3e1a6860d0a0a1c62377c03b23391b7621194e88db706f487446758aee07047cd464b8be65d6c31e457380660e6a255c50f30c102469c680578122015c73342a38df239ea048c09100ae0a8c734409181220fd48ad42a38546015c7158e2f1b8d0a8e33580571ce50256c4b8e7c80af192c06a805701224e2c04a82a3095635fc6c685730d52361a04ac4ab012262642cb838300ae1c3c27d84f5067213bc19e814f01aa35fc6bb85731ae2493c2dd8d871aea0b9c6c782b7012912ae1d6870f01220e0c3868597164a12aa335c5450ddd12ae0489899095603541d686db1b0d12ae255866b01aa35d46c581b51f7d19ae06a8091313216e402b938b1b1e1bdc6bb82a31be5192e3e7809100ae011c6ea40918122035432540918c963764048814f0cd6162c2b98e3f0dba19d472e84212fd21c3c38685b10ada279c3418e648ceb02442b98dd90cea1a1473246dd812219ac2b9864b1bb2199c33c86751cb919ae04880570cd635fc01c8dd48d5b13ec27a95088cd7192c6ec8057029e19ac36e86ad1b1235eca7c85910cea21fc6b68d710cce16744288d7490ff0e143258dd900ae1c3c386814f29f2164433a8d710ada199c2cd85bb1b52387c428c1b51ea91ab63568e2f070a1c3c27d84f509de053c73b8e7b0b221bcc9278e7c8d5b019401c80570d591b7633583850c96376425580570e1e0cfc3868339029e3a047248d8729f216446d28d710ada108c70d85bb1d06091c116988b183519ae02b86dd0cd51ab61f8808c8cd719ac1c2870f0e1a053c6c38d8b0b7615b42ca8d8d0d531bcc6c780fd1b0919ae32587cf1af610846c3866b0c9217fc6ec8057067e0ce43568689185a2d44354824708a201ac98c91f51be6363a3e7c0570dbb00e498046a996a2192419f833904963a3c61682310d511ab6111822d1d1e35d2325c0911caa15cc734864b012239542b98e69070a1c3c27d870d09ea13bc385814f0b2a493c9008e710dee38aa325ce6f06671bcc73880fd1ccd05d6031808681230ccc0ba864b1cd2024473781cd039606d46c08e2b1c2e4dcc9314091839a072c6c080911c55192e1d697e90666162c0ba83ad00ae1c3c386814f0b6215b4007870f0e1a16c493c84fb09ea11647ae8e170366021c6c043338c9605d46ec83ad00ae1c3c27d870d09ea053c6c983330b1616c493c856d001e4e7435686dd0cca11647ae87cf1c3a06cc0438d888f9f0ce421089f12cda229236ec33f0d0608740668dc51eba377c3ce8d908d5b1c3c385867f0c790cce6c9817500ae1ab40668dbd1eba386c0d983331b0d1ab66c983ad09f613d422c817500ae3d7435681cd066635d2356c1b502e91aa66de81b51b6119d6387870b2f29192e6c9867500ae192c724858b0e1a1c3c2d88f5d1c2649e40ba81b3259a35ea33ac3ad09f65c02325c17500ae072c0e681b51c4e35ec709806326321f3a199c05f259905d619986751ba205d40988d9a80ab01549ac41758146192c02b83330cea37449d1804302ea0a84354464b86663764387870b0b161ab4725864b0c791aa67138e4f0df2392233ac3331bb21c3c38586751c96164431e8d930d02394a33ac3331c82376425580570e1e1c34385814f0bfe1ab472485a10ae219d42e788350d52235c5a38b3d168a1854574868910a238dc9378e510dba384a428c4ab00ae1c2c2ca81731c32393a354c3330d5a39242d084ab1c82) (ReplayFast.packedGroup 6 0x253e01083030a76265a4a5c50908f203bca1c453d80420c0c4cb853d129626c451889cf06ae132c507940b10f61e0450d88be9297008418189970a763a4a29ec0210a7a0c0a1c4c3891d1523760df81a903823b9a445d06303663b42010c0211116237428189f91339237601088dc8317252c12a89248043253c0c5851d111614b40108649144a23944ef89b691bb253c0c5851d11ba14d24fcc94f0316222c32497ed303926de9fc945930961cca4a7c4691116062c010865f1272192428e83610e6621ec3c0959111b1118e234846f1379062e010888b13e2140c1c283831c5e26dc2318a050e721a0c3408a31080211a432f894f04aa24a40c589f912d5062e00b800f010e155c2b4818a940b222c4f88469004238bc4db888b13e2140c29688e5118a147c6e88535103a465c502446393aa222c4f884631b4a00841c283831d0a1a0c753d11b226e0f4478f4e319b4a3a12717c0210cbe096c4a748dd8042192440d918f11b9374628f8f9b13225f8429a4dcba14606d48374d938a3a1cb2502ca3112d650bc5024c1b86ba2102512c65f004124c62ba803303824612445c3870706222cab34913816e3d0a445c0210c6617fc4898649111628c4282865f1c625f1a445c021111621ec3c08931117e564432f894a9263222c43d878110ee465c01085050e320d3444395910cbe23ca445c51d00421924a2c873306c2197c44548ebaf5a516246ec73306ae0d8432f8930919315942ab901d0c81227e7178a25124a183c4f6446d9192237426d88ea88ab47743c28de8847b157c2ab8385002e003c1c1900c83170c540b286bf27d500861c38385031600848978458804300842b28557070e0e0c22a95671d2618fa0c5d18d0043157c2b28665113e0e141c39195031614a422c823d004211b42658a0b0aae15a435f8c1b146222fcb038a0e9837364c23585450a8227647454a0b945622e4b038a0a88db306c6d2846c9837272c4de846b1b2511b6742846508e2279a010c5570abe00840078569003a177c2f084cb07f61afc373846d016a144409b91af01ee0cf402b82ab0622306c7538e709837372c36a86d9142511b62b285570c7a14448d780570435062e8ca855f0aca1994324818b0e7e0c0c2b285570c7a3ef47398537183605140f98557001e0d9c1bc821b2afe077c0bd418b86063ef423691950aca157c332889f070a1cfc89b91550b42062c6e8916283170e1489b82230abe0e1c2b486e70dd2125429584af0566491422c90510fb6090c02c93830316431a6e8c5570ad21bcc35f916088db4654181846d1ba21cfc1c28383223644dc1e7915488db11b423189e6a3935244a4751959d2644be294852b099e227a806c5e12b192776b0389dc9d7f403438589de9bab147428f88c49837206c40e918f232e5f14a2c8e3f1461270602b833f043522ae0598218913f265c2b2855f0aae0e140108017070644bc44f83ff07fa17840d381db03c619941b383790e7e3a4c295845518360444b9c88ab1baa0e1482b903320963afc81d489f8c92265c1818dd5113e147c4e0881b231e51644ea49c19baa265c18185330a0227028c6c387070614540598440a25f265c0a2501d8a2618fa7dec4731f79404608f8ff892fb61048ca94ba915722ac4be81031129403627f91ae9f7b11a44f34fb984f25c4a7d0c47308de272a75dc4732f913a161c283831d0a524c1e78e8787ae3c02742c385070644246de912e9cfb14c43f788209443040cbf94a1bb082283a218c43106dd1b6e0e086da940f4fb440e49f99ada1f224f1c5dd0111277e282850313d9271e077986a934f14548d74963903614da4a2c66508b524ce1b88340923357e41bc48e58e72553ca4486310a2e3ef409b94af0abe005c4a2950506f20d94472893312324d4c2ee96f49267611c74948e591ca240c12a8932928b1ce4aa785171f7a04dc010800f25dd24661c2838307fd0c0e50383028e4b18c439249138a263a12181c30312c5239626a8dd4916704a43b887c306dd1b1e08784c886070c0c3634839b082040c98947a181ee04da1cac387070618cc7434303872a269c50d918d1f720e1c1c1830309fe142c4f186331cf90c0e18186b3068e1f248e48871065655d2363c913072b22cc1ca89190d8e288448c8255128a51ccab946c784c223921cac9631d7646344b1836d034e080414388b31436199c7dc8557070a008400b800f0ad20e0c00e89f90d8e03dc35c95af202240344ef838d072a271c2ee901d0b42173c41c87a104e2088c05e80c31f413aee00b800f11ca021c03e828714363ee42ab8021001e15a44fc86c701ee1ae475d518da27a281e5108e930a56281c459513d8e7e089a880c73927f542561e584d4a0db215409b4edb86ae3b6a503d607140d3ef6007801d30b61ce4b5580b49f7327e407789629f370c3c9b64f55868e574a76dc3432ea25d5276ac6d505fa06048574e95a0da06cc76d4e938e16145c8d749f5aa5a500a4c6c279061e0ab24adc3472c5d1d4e13c830f06ca0b922bfc0b70275121e1b0940e871346bc385855f0ad215fc1c486e71d3a1ac451886d3141d0e262bf8e7f0ea6132c02b833d0042003c1c18e530912378407b82ab090e1c2c2af85690d62286c51883890d961ba418789b10fa70d5cb2a43898e1628c402b833d0556383c1c283890992))) (q (ReplayFast.packedGroup 6 0x1afa3e8c1851d3a38e437a8e9a8f1b38e43c6879980ae383c38582870516191c74d478d9d1239fc45287991cca168402b8e0f0aee38e40de870b11564b4c7298033079e05843c687870fa220dc92385cf1096106c33393151d2122ae7448e390df23a6a452c6f11d11227e2a886e6912b069c02b8e0f037e06a46c894311c49223e180897c910f003c10e821b012e47e2441c1f306d20d02431c3c326d5155e184830b161d09ae12f826b178d0e26007859129950e1e00592b6870b1a64bc3430386060e147c184211ef10e16212842722210c0e8a48f910846447a010c6b10a1221ca007c00f07120c0a007c52d001e051200ec6cb2985005e1b194a12a6d003e00e83890606003c28180170a56463445289dd13e1005e27f801d07120c0c0108385002e0e1c23091af1d7e48e402b88aa801f003c00e8389060600842ab8dd5110e206c8c9886311722314a5388952f0609b44414887871214cc181486387120c0c28f8021003a4a2c05b800f027e53d41ad8a2b13225e0c13688ee8a5f0d942974669861e48522b4c51d284d1596239855f86c261ca1cac367238d003e334839507120c0c6ea8533103a465c2ab8565146223143e4896b001e618c4c8400f803a0e241818017001e3e6cb18855e8acb00741c483030cd20e546ea85331036463c8c9855703e60d9c40e91970042005c00791f7117e4f543e48895111e5e0c7cd855f810e026a2abc0210aca157c2ab83850ad25cec22d4395803a0e24181839513bd211628e8d8e8e3f4fe49e94669871223922b8cd6d0f9d14be18790a4894f14ac264446386c654da1c1c30d0e0108f61bb81ec839f073c0e28edc831742440de81c1035242aa0bcd3d32456512200ec179003a26741c4830303160e0c48f89a708e6146411e85371036463c494838911e60c0a1c1c01d03160e2418183870706616c49289290a0a1474ab385ff0a6620748cb92490d62243a0c5c021070a13a41c1801d25f617fc22d80b7070e05e4b48826707120c0c0c5985b08c622fc282834d29f6239a231c463141e284c236c5052fe1118e0818a01292d062e010838702f25a44505417982f2062c48182671395062e0c5817907120c0c2af85571f42177c742418b803a05e40c580172665062e1c38383088223242214179803a0e1c1c1956702f20e24181846f1b4a0e141c18e850d0a3a9a0bcc38906060074c2d83870706240c4ea89cf0a3a14141a695670bfe253a045c5050a6500761c4830302f2118c0bc8385002e003c1c1818b094e44c488a846d01160072236c3830316129c88a8385226211b40bc855f0ad214bc0f183131e321ba41e889d512de1522297c3830316129c88a8385226211b40bc852f03b60072297c18b094e43ac1c191150a5e000c2c181a70042455c1c291312186016c2b885a90f261e1c9df871f1f0d15c61c1818b094e44541c2913102f20072297c18b094e0e148988383222a11b40bc93c1003b3c641e8801c894f0e242b285570c822394322446d8aca155c23689b10c8111b60c58179070a0e0c898911522a60f3c00ec9bd1206003c00e80b52541062e0bc80210bfe062c253852f1c6211b2297c7390d0d129e0c589b1113d062e2ff817907120c0c010855f0aae129c345873913be178c0c5892512521474297881b103a463c8cb93d50f9223ec47b8365062609e41cb888683170e2418184a70bfe0084345873913be062c4f889ed0a3a14bc40e919713b260920c5c179094e17fc010868b0e72155c2af85e30c2a39840c544a782f2371a236c903137a183c4e541798aca155c1c2800f070600741e588d908da19044708401094e000c0bc81d3016a218c3348571222621147c2466980423e2410589b68ae315c4007801d016a0e1433489e7123e02947be94cf1ec5218e0108385070644c48ab911522a6218c86144a78aca155c236864112ea52241c188e111b2003c00e84a71272444c5028909084e27e2502c00f003a08344fcc0b51f0924e6253846d127126de0108383222e003c00e8909084e02d47c44939841219dc48f471fa58a116a253c3830aca155c236864111b244542c188e122a600848ab8385226225d420083fd0796267449c91590e3e46bc1bb90eb0dee129c2a4497587060e1447084010aca155c236864111b20f2c0108569113e44c48ab911522a6160c49c86bf22b124e637c86f321d615249b994cf2185238623688d9127215942ab86410796003c00e80b511c124e61fd855708da157c2f0800f003a02d446c8389060614dc40d9193231e15942ab846d0c8223641c48303136e27e405289f113ce14749e9942712ea2294a39893893f300848c58ea31456032ca7a88b8936f11b41c48303123e24a428e88f3a7a6509c47d88f328e6221a470c021070644448a4914b108a3e0a236c389060623641e580210aca155c1c2800f070600744728645016a238420085dd02f2000c23681bf1e363a8c7808f19108b15ec42248e1801e005c47089b088db11b428e88ee91b30e14010845b016e0e1c22b851907120c0c7de88d911ca277ca60853306c6207451891971c7d26c601085650aae1a3434487390c89267601083852fd1265e02b8e02929f1d5438c482380ae0824001453d87a60f7c77f43899046008601083030286253c29e871100420c0c28889970aae15a42a286bf0711) (q (ReplayFast.packedGroup 6 0x7a46bd8e29004e394440b859f0d9a153a040c1d7010103f6724866b02d902069628e1330fe36d2018c4ef09f610fc02c8057010200c42cc80fd044a15ec0018e6f05c60ccc176457b801e089433b80570e1e1c3421083d91a1a0b8c4dc86891c1615b42dc86f31c1908960078057067e086c387870d1c0a39a410484210cf22ed45e38905079a1a247dd856c81fb003c27784fb087e015c19f821b0e1e1c342cd856d01fa381473482090842241207ec1510b3e168c07e8e17084226e2018c059010213bc27d843f00ae0cfc10d82250062167c2d180fd0a9210845da82091c1a38a46fc45499ce238a470b40fd87b20bb40b680fd1ce108960158059011b19ac73a40318af613bc27d843f00ae0cfc10d867700620f3c1ec82ed07ba000c4118d810066070440b80650f0a1e243e38843044a109c6cf92c5006a36e4046870703ae385a112c82315d6185c0eb82250e0e385a018c6770af6015c171800308422ed413080570e16461401893f51b910b8e33b857b00660824a5c408180ae1c2c7358e071d0219ec019858303820f6404082e3243a20dc3c38161050e191a171c59f0b4615247148e1c8103003c74080570e1e1c342cc8e8d0102166c2d1856d02a23872040c0571c0e160c019921d106e477c3c385730d6a058202cc00f0056015c387833f09f61c34277805902a216dc0ec856d0bca539496185890d06086c21f808105c61154329866b1ced194e02b86530cdf19ac701465384122ba45da81bf0842109c6c092c51b3d11563358e4685c701a427784fb087e194c22a82e28ca7003c27784fb087e1c3438781510ada15bc71486531cd639bc73886931cda015c001814706f617ac2d2874b107e1e144168de91b3e06fc9628d808ca70f6c03484550c0319ac6c2445589de48949628136876b082c6ca4081805601640ec85e50d0660da02cc02b0e1e0cfc19c8059010216d42298683048a1992040c5b50cd60204a72833f0b6a015c10d84ef09f64c9c21f83b500ca60b49628e6701a636821dac33f0672091c02b821b05c639e41da8e6707b636121dac3b5132e082416b8d9d1c390ed657482d7132d02063358057067e0ce438581e30102091c10d8e79076a03546c243b580ae000c70b8e6b041208b43368b7f11e2176470842e39c8203546bd42d7835206fc6ba405980561c2cbf4868300b10ae630085e481031a1402cc3770e8100ae73f802b1d120b8c02c808100ae383c0d48e25076a134202cc05900563a240408e6505c613d427c84550b66061415c82d7098219bc8bd86f888ab01640158e890102399417184f509f2115425f84c90cde194c37cd2b31b5d194e96386528cdf0204732805900563a2417181e30ca736441ea8e7288ab134473f42b98e1a16cc373405980563a241718059092a115471281d9057238545a44455801e0204732802b1d120164387870d0ca63a5c2d884550ada274424a870d1d31115602b8e0f0b12161472984551d21194e0408fbf1cc901660158e8901023994171866f0ca63a5c2d380590fb64e0c1da93991c490ed627a84f90f19016693a83b51c4a01643de8df68ca7003c337802b1d12020473282e300ae383c387870d09ea1c2c27c85b10ca623545a392c30ada3a6c2b785891ca61be43eb92751c4a1e363de8e2909911be601991df0f0e15cc35c81608cdf00ac74482e31682194e0f1878c805739fc0408e65112a0b8c0158e291c4a194c02b8e0f0aee020473288690b723a5c3378e72805700ac3c646f18b1a1afa015ce9d0ca60b8c37c87d50102399471280610ca6015c70786f1104a394c9998dad272e00aa412c5c710951bc60408e65079e1bc472946f99d3a020473284f509f237dc26484970df23894412889587a639ca37cc0811cca0b8c0eb8063168202341e7803b1ca5194e02b81c11c1d020602b8e0f0ca602040e08e888103194c44a8de1034e0b8c02b8e0f067a16d49618e9b055e0a3c37c8e53091231a473f92b301011be68bd8e7e8ca70b8c73f86f90ca63a242da92bb260e45ec6fb8de103c604646c8484ba5a637aa3e8c0652665194e02b8e0f0aee1be473f86531d3a13ec27787d11bee22944258de1271e163c3a78131088922963c287c725961bcc7128e9b02a2164c6b8484b80ae383c017870d0e1605842c0828725463a6a3e8ce7f0f3312b426846f98df21e366c880d51ce51be637c8e5300ca39cc02b8e0f0dba4ccc6d646f99ca61be474483d91ce51be672986f91b220f6c73946f98b6a394c17180571c1e0cf403281e3244a4b0c6f082af2a163a6a378c03b2481194e07e8e7e85c70b8c71c8653030a3a7437a884b1d35194e71c870b1d121be437896031d350b8e32982e31cca170c3c68d911c7204746fb98491cfd0b8e007865302a21e3471c80571c1e1c3c19f870d067a0b8c74485b70ada161c2c4858524e23a6c6d78e9104360a2c1048b8685c738e43c68d910fa2194c17186f08ca70acc71c80571c1e1e346c881c3004e0ce419e8e2505ce0b943e68e651ffe1e4c3c386531d3639fc3cc84af02c249b42bb8e888fa304746fb478d9c7239fc3c688a50fa2015c70781bd0e160cf44258e9b055622ac0ed9259163922ae3868339067a0b9c17285b3313d212e386870b1095229602b8e0f0e1a1c2c143828b2b763a6a3e8c78d0e1a1c2c3e8884b8b0e) (ReplayFast.packedGroup 6 0x5712337c00f299519ae00794328cb3003caa64653801e196230ac00f2955181600794b48b33003ca54457d801e49f22b6c00f24dd13d60079230887f003c2b64023801e008a1dac0391d050bb64a3826f125d0a8e282851d2caa14cc19087f8838b141428e894e80634ccc09b402b80564bf401841858a1250e20b6c03b0749025699d82e9033900c61da8185006202540c2803102da0ed40a88d710b260a8a0b6c16d076a05440c2803100ae380c7168e47038a02546b882ed106e4b4473c84531cce03346dd42ed80ae380c0198e2d038a15dc3c3950702c20bb42c682091ced025638684f509f2214c04a416d806206141da8e5f1cf605b400781510e1e1c342c9856d0b8202521dac3b5087d11268e0954285470a8c716443f9b0a035473343b58062015c0c285c725ad0bb6716828b1cf50ae615c82ed1712182c5c742ed8c2a183463b42b998f22e443078c92830b1124018802b00ae1c3c19f84fb0e1a13bc38581850afa56ec15c8dc30d0a086c2cc96b5076a0bb41469307087e18140018e2b051639ba302c6050ca60f6c713828b1c9d194e3858b4715d21acc1048e8c8c0b015c6fe8e0707b6108459e42ed80ae0cfc10d8b1115ca0bb41ed83d50c0a08246fe93271bfd181672593271cb9166600798012c550ed6b5a80571aee35cc1da94df1b190ae6385802b00620ae42cc85d90c031d042cfc1430e7d1666385870d0afa56ec15c85890b0a265c02b833f04361664716859f1b1a393c1ed8e6e8b3f06f41458ae500fe0ed22ccc057067e086c73b870b04122e1c5749469037a38ca15cc00f00ae1c3c38682b88afb003c02b870f0e1a0cf493882b98afa38442b685b7057207942f242b98ba60ae22bec561307515ee387870b0b0a18f22b9c2f92e390a3602b85731bf6382c1468dc88ae74974145828f1b99153e2c28548830b1124976818488c32b041a68a56830b00ac385854f030a1a0c7264185830a00c4230833d06720b9c3e697e88a9f00ac0c2803108c20cf419c82e70f9a13ec27a870b0e7e1a0c22b4461a57249020c2c02b25fa061222ac06303b648920c2c03106720cf422a818525da0b9222ac02b00621154230805f011200dc2a7446189ea13e42618031005611542778137006e118404445498d0a18fa230c013006e421407b8031005613ec27a833d24e249fc230445586720cf401a92770112019403082e508aa04c47168ded0236375a22ad1e70a8a0614a5844498062015c224845503ce018c2a493330a9f13bc09b45498892015c22a93a103cd115604784498d56361a205c089006e04da199c057038206d46fc42c580ae07040e68d7284a31c3438597dc844b36141ef8e6680b308c40408db0806300c402c87b5044a016207ec1c10352386a046c88111120944442408189f613d427784f9045652f202cc031010201640158057011a03f41628333000603546b9433380ae27146e981c1177e2ba40f48333106e20d43c39243102e000401393591afd0cce0e083331cd6395433b85a111a50cce0e0867b0cea234c3688e291cc50b16040870f0e16163c31f86812fd103f602b80fd26120b141038ddb1b3d03f617680d50769023601880590056023407e8333076b015c6b982091b110cce01580590062023407e80d505db208c73540fd875a015c4e282ed000636040e0802701fa205a176c9c5011a0204300867b00ae13d427c83df039a2ba45dd81e90d1201c443085c30cbe47cc33582d505a6130a171c05705c60ed470342e38412081c6d340fd8f0a1f1c07e8e1702a235c42c982e281fb0134205408d8102015c387870d0e16163c984863f0c8a1a04c0781e9138a02346c080cf1b3d023619f8339048e03f40da808c81fb015c6ba8df91c3e3e7c6cb408d80ae023407e82c59ae6033c6ca40fd840e376a046cae915c60f7c1168d8a8103015c19f821926122702018c059006202340154031806200ac02b870f0e1602040018e410066160c0e080fd1cda167433882c505da4b44498883708361e1c32281610b1a51a473742ed85da1c3438583330de239ba162c057000607047208033067e080410c88170f0e20dc96882ed07ba1f446c040fd9c82015c001870f0e161a0407e8d8107ba115410086432f4257b420d82231cde44a43e587c708920b1222ac3dd0d02015c00180330e1e1c2c8e9881708361e14325863d0f8e088c2c6844905c739bc162c6f30a9103f61628057067e13ec277870b05c50206018802b00ae0cfc27d84ef0e16115404080fd0d020b14171c44129b50b16999822580ca1ab207ec3d900ae089470481c101fa00d4c4180891c3e017c8408dbe844b089402b866e844b16741ec867b0e1e1c2c0e086dd1262234c20d88370f0e541c10086450b1a08948469836844b15d4019878702c2477c2b986b51b5503f602b8e090dba36a2040c00f00560164018845507b219ec38784fb0e1a13d404080d501fa362c34082c52d1a363412186a908b103f602b8d73038200cc2ba870f0e1616749688931106e106c8ef87870ae6541c0b082010c8a163435a8d8c8103015c0f4808101aa35d2040c3d90cf60cfc19c81b5168a1a041238aff045a03546c5403180b200ac02b833f09f613bc385821b087e00c47208dfd1c92392c33d81470afa08240e080fd177a2efc5da890115d218142128d9b0102)))) (q (q (ReplayFast.packedGroup 6 0x24b2101c51d029e1b5419982f71c6a080a199c92b04ae2592101c6d506920bdc3dd820320f507c650e88af12fe25044af8349025614940f887ba81fb46f407e870b12ae0ccc07e85590ad646f438586c10ace05440a78e0b1c423a6c10381a904120ddc6d58e8d0262153c146976311990cce07e85590ad646f438586c10ace262474d83330e7a18fc48d8e8d0cf239ba199c14f01fa15642b591bd0e161b044c48e0b02a238840d488c71242249c74d802b11ea245439f85050a3a17743e4976310ca0c4c8c793d511f103f68de870b01fa0c54aef40fda37a1c2caef80fd237a0c3c19991bd0a92098449345498ad6158437485590bc205440a785491c4a06a470745498e16159c2ac815102a6053c3418549048e273c7048df91c1a08b436a892c939f05440d48e231c3a1b5410488f881fb46f438580fd12ce577c199c30f0665259e18a976286671c2caef88cf0ad6158437488ed0daa0ddc74e40fd82a2053c19980fd1c09255e4ab89670d6a27f24abc6b30d62255a4e5c1b51db126de4db8e94938b41dc1038f70937b278cbb149b992be1acc50c49b7837e06a477449b184c609bc48d49a784ea5dc24cbc997285d2676006801b281a1ca405a499790e21d6cba949918e1646f24c4c8f50d6624824c2c36523790e261b481f304960d0413f82810712029c056802292eb063490a496fb0723a7c75780cf1e7113be2778ec52072047c7fb44ef89de3ad408e900289df046c08c8ef0888f092c337824482e305c4277836706f225bc22382172c21111e1b3896f088e468caee97ca92df05c41b38447234646f40f9896f043605cc01f889492df13bc0b88217056216341b381f32b261afa378d60719b105c622391a706ce468c0f991b3043205c4378882d017e5a92378c1f304320d9c22391bb0b22564c8de87d5251601a41ca44ef83e6111c1b381312b9a0d02228c45109de072c0e48ed889df114483a81cd1da111460de92ac888f0cf4385870d00ae0aac22386f11381111e0a1833d00ae0aa4098833d00ae0aa407a833d00ae0aa4079833d00ae0aac386870b0d7e0d9c19e805705560cfc27d84ef0ab2164c938858d05c6111c2289657004602fc050445180ae0cfc22881ed15ee2bac5768af11466147423494492eea206a4b5d4f10279253e31d956c928f1c0c2848762920307ec8694827882600c601881448d2b11bc29b44138826315434a8cd500623284413826304d2096c5cf8b29180a05940f996b30436086431b8131130e240438e8895055d104e54c8827050e104a498c5072ded24a6ad8845b10a303e432484ba904f1a5466a8cc10a2200c4650853b0a8a2a64a44954f0b1a209c1a28b9f2a4232dc4288cd72c0e33242658cab071a2496232911a904f0c2c1aa89872ba60dbc66487bf0f86132c8c9918f0ee232ac03f812901de315435d8cd729ea516405b86490f691a560188ca1068e3304a9488710eb62a6418594ba871f1ad4439403180622a644c3814306ea333c28f8827173e09546028cd706c6249429b881b2326463cbba94f52a6e04f4aa19459067e02dc66480f90d9619241c7852b26d632dc0fc83c50a2a103c66084fd0d2a120462a949b004524962348931196d209e66b8143199e2a644138363281e530432480b7017a4a2c6024031924a2a6428f89470a6e207c3b8881b231e464c49482f119ae0d8ca7a94592a8654dc09e80b70c921b2c66480f926d60e3c1e283b9196e32ac0158515081e01fc79681291e5203a40184947953211a465b893119ad24a64948b9f04aa5414602493186c6147c2378cab126204fca9b80b7199224e629583b90d8524c628f91931036209c29949299532050c667851f2a0a3014af582590ef6464c5949197103614dc1bc8469066e32dcab69521016617fc66a91b32492315435c8cc0924b050c667491f8a36234a487c019002621a2484c51f2bd5241628b863b01664df2481c63b2ad1209e2808cc08d2b147428085331036207441391930ffa1d6c54c88f319aa03bc1b195372ea6332465086b50d2923ce28e85010eaa50ba34ac5170e16140424784770a5613f4207838f196d18261dc9832871307cc12291bb071208621c8c1f3014e02fca2b438f8a3a140c2348535103a1fb440d918f23261c144c48985153204ac1b1813d29ea5164aa180b90176240c07c80fb016e192436585a5173e4dacaaf80a50772102465587a3085610bc1c8838f0d2a1824a1a441399ae31541b188f31992149c0a18ca12ea61efc8c9918f2a9653d4a2c84f7016e104a481d4f52b224fa4a2c49018a1e4d5247dc35511ef4c4c09e48f3820612540898cd7092a1bac369905691df040c91948e7804e06b402694f7031123962d986a1087d23868dc92ae8b5306cc2d447f387a611d43f9935891b300bca8048d58be616ec21f48d38a0214ca464c525117d23161d080af088122fe1b19193231e53d439980b70c92555a45cc34727ca46844ad48ab8a3e47b2452c04126c20eac2c9872a801f003c8cc4895801e54f2434c00f28ed214e007984c9097003cb02483f801e5872416c00f2bfd209600797be9047003cadb4817801e57523fcc00f23211f6e00797248fab003cb7f47cb801e56ca3dac00f27fd1e3600795608f13003caf246f9801e4c2a36ec00f28791ab600795b48d57003c98746a9801e) (q (ReplayFast.packedGroup 6 0x2d64482826715d9054e14086a4829f11bc2398b4480b34e8c110401f816e14acb8c401b83e6245a00ac4310a65003620981a9001a08dcc0c85ff02a6053c10c80b3003600544a4892b129a24dc1a5850b0e3221bc4018143108a250200ac015130a15640a8856b028604c4bb786c100b2007c45789b9017a370202cc229045e36c200fc5590ad61b0412c805911b6007c4aa405982a2096412f896911da007e189828c802b054400a801f0286043cbb7815f00b2263c4b9897f06c2097a02cc15106b20bb402c88a11182097c45742ed82a228b44f48a1904bf140c31f40598bfe04041ac82ed0a0a147c09e877b232e016412f895485db054450e80bd097608b47d2425f86961c620afc949126e24b44ba89411112142c02cc4691649006e0a9814f0432006c02c8153029e08640a881312ede246c1b88377237a38941158dc480b324b44a694ed1111006e0aa814f061e558a006c413303206a4209801b00b20d3c0af814f0bfe054400680150c6218cc12d8949126e0d1c285871904d221c4465875b06de0bc44de81e480b301640afc25b05d90206385834080b317fc318863300b2096c49b405982a605541a0802b12be096c4a483470a1609a438c88cb10e217743ad97f52ec5006e0d484130ace15640a8800d002a053c497825f046e26b405989990c7a199c12c88d110fe02241e585dd0d8e46f44d9813100361924116864f00b237e470d908d1c260facbf4401b82a2006c71286811c3d006e4978259029e08ac00d8e0f1b8a3a246f08e9708a615dc0178e65272e057a00dc92f002a006c34080c301011b1e497825911a2003400a887f01121774bb1892f04b2234428589b311320dacac883110ef64fb44a8463f88d221041b9c22d04623f1212fc41302a6053c10c41a9846e104c0a88153029e06a41ca825f138208642b385590cbe02cc31e41a986e6104c2b3855902a200340a98015029e606410c80b3133218f44d9863f0352234443f81e30112499c34082492f0602dc4b688992cfa4fcc4d186cb0a561b1a43fc151029e07a42ee8685132601fc2328f1e835315840a8800d002a069c03e808710fe06a446e94e51dd521fe0a8814f1dba3b3c34289ca8c7f2244006801510fe069c043863e912305440068015029e0bc443f81a7036206f40e480871d9d21fe006801510fe26f4468437388260c2c2b3855902a6053c11b9819043202cc31e8373046e60640a9814f043202cc2ff83691122244c1a38a2d29da262a448c8bb114222444ad850b2bd21f02489c1512976242c3e089ef145a465c28597329217242ca5d48fd82a2054c12382450c92244a45ad54529e91b1e00a801f07725a4427b86c6911709d46b2488583520704868463f82a2053c199c88b035206fc76f425f86ce46f211bc70b237a104c2b3856102a2005400f814f04be0dc41ba836706ca5b244ab976f0cca04c448d810f0666080c11b905f0236408a199c367066622222a4c09b0125097e12f8144882703f404697d104d2098447e425f802a143c4c88413281a249c09b825f06d25dbc07e935312dd097e20987370e52503449385490ac215ac374825f0c7e53b444288a10daa02947ce44138a9226444b3836904de104c51394ed11691976265865c91c30ee4470423782a242c48828fd7208608dc4bac889020224b24b3c54904b60db41764965854a0c622a4c1430a92249c4c889a9113209744978369136653b44b6454982a6053c10c854892bf0d5c1a9894c92af054c0a782190119249e39b899c924311ccc3941af9dc206bc787491b82aa053c1544915862225d212fc92704be03f4476490b8f7e464c8c788cc91f70d1cabb871691f3476483548f5932e0cacbb848f18a3e48da466d4f52e1251623ddcf2920b2046480d475f91921efa17ec51f011507c62a2954e81fb07c417882fd0a9203f4074826311f2221408088fb0a4a249a31fc26311f103f631f808d001a006c28b8137016a03f43948737028918fe2a482fd04c623e449088b91215153e1ff81e307f9152617e808d12da2264a7689b285fb152404688fd05fa0da42a742fd811a23f417e83730a9f09544974549811a602407e836906e512ae07b985e86e705440a994e285fb023407e41f1b0025d8c046800d002a02242ee80fc8283145c09b40fd936226a413388fc811b03f41b383730ad603f41b285610dd212ac0f88367069e054400a801f05fa0c54087808d0a4a152446586d5020240d4115822d028115260a8814f0daa040481681a920690bf607e856b06ca158437484ab06ce05442a482fd04aa3b5446342fd82a2053c46586d505fa42bc0d4907a8a9360040f8896701fa15841b38567001a005400d80c3011217741f98944895703f41b3836511f2095449641f181fa07c41b3888904aa22120f8c1f101fa0d9c1b9c92704aa25320f8c1f101fa0d9c1b980fd06ca0d3c255825511f112ae12a964511e90dce478836506ce24b44958705025604041b9877b2d750dce1b28367125a0bd413a8349069e1e9ca21875e866724ac1b28367125a005400f810f02020bd41b89042840708c41168fc883e31a9c07e8365069e255c25581f1124e23d444288f9122a1b549e9967b10f107c64ab856b01fa0d942b086e90d4e553c1b283670d4e12ac0f8873906e6080c51382571299080e101898704ae) (ReplayFast.packedGroup 6 0xdf41bf89d3140601fc2328507127a0f8451787df0e6e10a4a444925939a24f44df48ed846224a23f5c3a50746001cc14465d80fe22ca118c65d0a1e08c420d81f106f615143f5911b07465fe42c987228cbb08c445e82310cb9237e4fd893d14451fae0f88465113908c60f8852502560d5c382826f06f60e041be837f04621fac3d188ed128e1efc3ee87fb10ee5d4caa1895912a6122c24683e38de604641f147eb883607c41bd85070a1627ec4df89ff0e6e5224bfc8924846314440f8852502561c14137841b06f60e041bf82310f7e1f0c8c987a30eae58f4283850b12ee27ec4df89ff06161cdca4487272ff21a9c87087010622173446f423186ae09bc11885070a1627ec4ff830b281a0dbc1a2890c8463149409583570e0a09bc1c0837f0f4623b44a3886510ee550c3f589fb061608c41b789ff068a503448647eb86fe0e0409587a30ff61fac28881f106f6122c24686a701d2046cc2f89870a8a028c393842b08ca27324c3c12b07020dfc2859471130925ce07788b2885317fc2144499a28e44b4847911083e307c44b98989117a143c9aa849903e21cdc4c3480d86ae20324c5c263121926260f888c309320d5c26581f1115220361c0837d0a421b4c406940a930f09bc45b4973893207c432ec93d114d12660a1889b03e3197424c89730a1e07c44da873b26a925ce24c865d03e2143c9aa8737125309bc51444298fda10a224cc7050cba143c0f893550e761cdc494849912e626924bdc51126a9251e095838106fe139c3c1813c8cbb19745178705128e126450649478cba28bc0f889298a4a0d8c45fc929016e04fc9f987810d9621ecb1683b910134cdcb48465d8cba14940a189b506aa0c2c8da8a028cbb050c32e449986fa1264404465d8cba04ac381897b11da142c1bf8381128e0c2c45f497b8f820c2c4c2465d936a04ac1c0837f12f60d8c43b877b2a8604f4a9b86cb01f219744d248bf868e52ec3df8a03117e275a4c2c34729752026095838106fe148c3b1880912d925fe18591b492f7251c4cf4975861649324b9c26f141124f61bd83810d62142492b952892530ee449441098db20d6c0848d00893324f424c4231868e0d54b1441f1899608c43fe81f10a4625b44078783308225740a189b492bb148c4b6893d901e1e0c23141f186f60e044f981f1141a24463588509091507c60f8850713b6050c4d285452a42098c4884231899621dc3bd87c1101225cc26b896d13e61424506870b028626941aa9237061604fc4bd8a112ed65164a5d895d04620d1449e91a7122125ce26589730a4a148c5084973901204ac1c0837f12da27cc4b98a0d03e21fec3d18705142107c61bd838109161a9c0f8497386f60e041bf87030d624f743db496d87020df4081849a92d301f418281288923124426c849292cf04c4bae80f692bf05a42ec81ec845f0844117495b8b6a116a4abc279284a0abc18893b292ab07cc13f821b237600fc011490b86d20634123890b06760bc414849519a1e34ea2abc30d0aad22d68c9918f116923f60b2928c908b142c42248ed86fe0e043b1449989b2135c369849891d3188c0de48d5a85e061443784dd1006234a42ec06b10b9234601d83f92131233e1b4831328e9232e1b2954128f2063419d86cb2eda091a463c503108922560498c6a910f010cb9541838a524d9a029c22b00a6060a440c1e12da105860e08160801b003446a4389801a0e22429c00d110d003e006800e907f003444a4825801a214a1f5c00d07d5205e006883e8fb70034c0647d5801a20923e5c00d2b0d1e3600688168ab300342ac46f9801a1f6a335c00d0fa9196600687ca882700342094653801a1e322b0c00d0ac1185600686f88c0b00343354599801a196227ac00d0ca510fe006861485c300343024253801a166211bc00d09e906f6006843e8047003401140fd85c21c9a046c1b1037a3b3a006c08d04c20032046c08d12a203f2046c23711d2220404688d1068e25444638253119623b447e8573119d02360468951840200324a6c6412f952526a4791c922aa0f7478f48cf86d2233a4a0c0f7028106ae0d590b120fa06b477e49378a3e24ba490c3610a0a2482495d18f23261494495813c925f11ccc37492d81f25c12495d4212a85249e0b4955a9237063c06082489227144c395490f8d1a17cc34748e5aada17fc8f442df83d600e40f3405185be0b641a0400581b2014400248db8e3a4c52462c27f28c123062c585b507e6178a013c0270aee1e1441a93b6917722ec1eb83d522a922ee89f83df226d22be2c385850e450b6e10882da85930b4c16480e6914307049cd489984424e2c22146db8db6000a448d00502323bca447c36906760a04223443186d210c2444c057233d21fe28a88c490e30d0c447484b87b236f23fcc3352e611ed617a985c8f13018cb3545a9809a16a20aac15511c91d6e33f91ca8dfb00dc97c46dd8016243a334c3650cd111561fd845480ab0f4c02a41a9866e06a21dac58b076905460a88d708d8f189cabc46c180ae37e2354c0571ae518fe02b8e048ad7015c707456785ee4f822b0c0ad0f111566385961688635adc3fc44138a561ed21f5c78d10950d661ad964485db0bfc9eb428d8ac21b7212fc5852cd108be02b957c84530d6c37e41a9867e1aa20afc52d028a17f4c28985b0a02))) (q (q (ReplayFast.packedGroup 6 0x2632194c7050652616c26689050a02243413389fa86531c141f184cc84cb022c0f888bd0e0a0cbc2664015811607c428e8015135e09944f585031135099628e89ff0f6e03a4ad78922802b022c0f8851d002a03a413283290f6e24144c5437d808a45cca1197ca865303a428e83290f6e275a194c5030a3a226a132c01501d2022c0f8851d0f6e267a00ac08b03e214740a080a3100a00544d5842b133656bc13388fe802b20140f8808b002a56bc0a085170e161474382837b07020dfc400853326c620743fe83292f961a9c245826513f50ca61bd837d087a10dc7218f2d1c75005604581f10a3a1c141bd838106fa0dfc194889d26c600547218e3b1b9e12b408d8de6900b022c0f888050a3a200444dc30b002920062808800900b0504051851d0856266cb7686a7100a14044cf480586f60e04299881d0ffa122c4cf480187c656bc4c547b786f60e042808ddd11a507c604581f10f6e0c2440047b783e205140f888b113ee1edc0f8837b100a024c24c8960900b14940f887fb100a464c3bb923702522604ac8807d128651cc471480fa6c25f2a3d1d1410991022e0f8808b143d13b61a186b509da0dba045c08b0a02280a197c50113fd022e0458a2f0f46230c1bd837d0a3e1334299832f104253043f180b72f6a274c1dc8939113a38f23d1c23114210c9e28089f281170c9c04588c2864f07c40498961064e27da266c38106fe04ac28f93628117147c04543e383e20ca44fb850713c10ca6280850313ad022e095837f07021c0c2828763103a022a193c50907c500561c0837f0a66005440d8329064e1e8a118c231101e1332196c50511f21f2200ac38106fe0054196832f26c5203e08188a688570dec1bf850308d210aa266c231099a203c1be83810a36126c405881f0a66141445d88bd06fa0e0428d849b1016207c29b85330a06226a3afc6d30ebd226e451889b30b611cc45b48bb899a146c1be83810936202c40f8533046254bc501426584ca2432407c37d0702146c24d880f0f065aec50144cd846207c44fb423183e208c426688b0913b145c4528141008a544c1d5858f2f951236094966509191f761a180ef060222ca3dbc0ef100113363db8521092a07c41bd837d0a021f7444e8e431c7613341f888df1af122763db87dd0a02148424a81f106fa22ec2668e57113a237c6c148bb8f6e1f74280852106fa22ec46fc53306f60e041be881b103a201c3fe849b0232123245dc8bb1cae0fdc6be48bb87d20fb46c1489d80ca60a426347dd8a021484382838106fe4d8a215ce7d08551ede11887b7145e07c43ee88b0900325840f880928fbb146c469881d0ffa1c8a0c0c18105851ede3db851b092a140428b81f106f60e041bf88d3099e206c40e87fd091a122c07486a7026e5f2c9b08e451c861e8a3dbc1f1143d12660778498846307c41c0837f0256148c081896d101e202c3c1895d027a0cbc3db8501143d07c60a181f10462269444d895d13691d7e18486fa8e470dec1c0891083e3050c11881f106f60e044ca899f0ebe1c8c4d785090d62122c3ff886b0fba26ac232899b2fb2609447f47dd846207c423889948e471d7c11881f1132a1194238899b0e4626aa3afc75f0a8a20040038231133e07c44ca837b0fba26bcaa7949d00fe3c04406d33326ba0502400c231133e07c44ca837b06fa1f744d79489284601fc8848f010fbf0f1404447dd846207c44ca837b07021424358848b10021f8c3ef475f828608c44da823103e2050c4ca875f133611940a182310ebe266c38281f1132a0e041bf889b025614943ef87dd0f46141c4cf475f8a4e050c118875f135654e439b89af06f60e044cf86b10a12122c3fd88c911351d7e11881f102862654238823103e222744ca44ed89da124224cc6b5092108c613781f1046212644dd89c90ebe151439489248ebf07c424c89c9093207c411889bb13a60d5c185880d1386149ca9c8737139a46d44df44998ebe12642a281f111be22ec26848df91be1d7e3af8231114512663af823111461d7c0f8837b06fa229c49e88bd0e4622dc2e5847109311d7e118875f13ae24a4118875f13ca24f44f5940d04c6241a3afc91d11be1cdcbec830b124624f44c2875f1405248e1318922923b237c48e88bb8a5254e4207850d03e20dec1be802b1e5a13f4a458183221e11fc32f86532d02162445d8f12923b07c429484d12a71237e49488df120a098c48e49298cce172c494854508e2254a494c1f11251254e1bd837d226e446c84791548e47103c286862f0e6e5cfcac58723128f01048ce492980fe11c41bd837d12511f963bb87e492533c5489692a7222123b63a7939130bd0f8e1bd8381285e1ae492b423192520d5c382826f046227ec45b852506f6141c1c0837f02561e8c3fd848d0fba07c44e4837d128e046423283e0846308c41f181f1137e11940f889bf113b0dec1be9111225a4a9c03f8f1487c7141c11881f1127a0f8c4e688ed11390f8e49e823103e20dec1f188bd0e6e553ca4e912487c724a428383570e0a0dec1c0837d06fe04ac29287a30ec61f743fd887709161234aa183e3128d24a64618a030a0e09bc514823111da24f451748ed8a2204ac0f8837b07020dfc39b954f0d4e52742458e450ff61e8c28c85468fbf0dec1be807f07c110a6020985e846323b411881f106f6) (ReplayFast.packedGroup 6 0x24f618591b5158923e61aa835314dd1d8eaa9942323f91d262c2950503e64a2c1ca862103b216dcace81bd0e1a0b32349c8f9199a310c1ad956a8c23182ca8d447babd648dc60040ff8e1a19aa02ec20502860172076d4f52062035a02ec205127a017407f8cff154a14a4b8c80b729ea1dec8cb801b17560d3407640ff927a03fc02e441d81a63cf207fcc112fb209545d540eda7ca33c202ec93d00ba2a9467f8ce90cbe03b45d5944510ca464c8c796bb2c7a53d4aa180f9193e02dc3658f5704c22cca076caa519fe33a428581f30d2621943e494ed18be202464f405d99d200546088aa5017a142c09589a10e0633fc292959129da4fcc3bd877f0f02327c36686d10ffa465c43d87c928b219344a9846512b21c5c38983250c22107421084250fd21d8c3a487d9248a01746788015092211ec076875080bb02f403b80ff045a01724acc6b119e1254e00a8c5f04f209545d5850b13420964599831102ca500c00186a70e261844b73493d840a24f44a98cfb154a25744ac8865119233fa4aec5ff0c1a58e45d549598a5233c4284942f0e32317c1a6949b175602ccad79639072247f43c6942301820ef4361495399f633a4305846b040a254c67886b10a8a25568ae931522c1254e10285110a5233ec674846b0a8e33ec674860b19e21ac44a1d14911b6453246bc8d7016a4a3c913493d99f60974608493b84c62f62494c26f17b1249612e8cfa924702ccb11491d88e611a46994919869661ea102c2050289244617c958e8d27464cbba963d06d2327a2bcc015069a206c40e918f232e15e4a2c4607802a0d341b185050a6a210440d881d231e465c2bcd543304a1c6434985a50af2181c916490d84c65eda13bd18f2a861b2c8c996bb01f20bac0cb839704fe08c2102c20504ee3572483c26d16bd23d63e48b1691cb30fc1368b0491bf09645b048c394de09745684613ab86590435381312f1e1c4a13bc20504ee358c56a851f0c262d9403e88c3199a040491b82fb2b55230e3098b6500fa141418682fd103a207c8cb87710f925b8c0938c8b01d203e41878279055a5c1c8f2852e8c27147c282986305fa333440e8313232e1f24645817117ba0d344078d4a84ef081413b8ad518861414c2142779ac6081610282771ab6024c5678c850c26089c6ac83752ca230f40f988c28c27024c6428acf0c2630f40f9836711875dd4432942f1a8922ee32f83948c27024c6428acf2b221dec8cb87c90a165f646984277840a09dc30981f306ce22ec46f97751036230a46fc1f30a3a2b444618473103620748c7919711be0c841a58731150605c418788b691bf514c4728aba917707cc5698d5f2eea22c623989628c27184c28288451186206c8c988f91186206c8c99591103a465c282836511620c3c45d48c38a0a147429a88d308e6351a458c51d103620748c98397232e564419d8279187e2fc4239834b11ca514c614484594de15945684277840a230c0f983670036237c13b9775116109de28e8abb108a206c8c7827727aa2a5213bc42b04ed237e00d836703e62b4c69a97751036231a461c2051186237c47a88f9232622c247cd5912c7a300247ac50505fa206c40e9193231e465cac896bb2a861f2407c86cb0a5e2fc246fc2050a3a29bc1b097d91576231c40d918f0e621b2c45b836504ee3e6c18782790a9214bcb3092152aa24be40e982a891872b4c62095912326206c46397d91a69211e0b291b302622462102c205159e211c46194ed198d230e5eb947304c22d7a423cbd704aa30f2102c51d040a23d4461850511be211c49785050e7e53b417e8cc9103a3e6c8cb87c9190d211e28e8bd908e614d440d91932c7a211c5cd48f597b6099c6af48df8a3a184c28288c306c6237c4978c3f017a530246fcb7b2ca22f62461ca5b125e2b42309cad3188259446af42058c260812423cbdb11ea0bf418797291035184e33388c311be23e447f94ed002a0d34282836312f25304a079655038a169436686070c264cac4238fb691ff53b466548f9a9da2e6a46fc51d28e6237c18797291036234c29985051a91237e47a826116c62c5cc2888de91eb2f6c5c588e38a0a237e50382fc918714745698a5b069a203c56248bd94b6098452148bb8f922fc245bc6d5152909de5698a830a0a1d52102c0150e0a229c0958363116e24ec6208b7b05fa14141a6881b103a5fcca079655038a465c07d85a50d9a181c10286130f921f9c37694ed04ed22de12a88b517b622c640d82fc915322a45bd8261160922a612a825915dd229e52d825514dd228e5cd82551801226e17f93f6912718144aa488dad2a48da3aac7550f91203e9f291d911a51c9639286312ce61aec32983eb0ba21a1a148c27906220a42404c1f306d2469cb369593100b27040cc860490030f2400984848f6f0d9c0f98723aeea59ba266c337072d10ae187817087c70ee4207968e87030c0447a437f8a424fc21bec4f32abd0dee1dc87330e6219243658808865f16cc194c1f10bc10c9e1be949d101e0502118c0a9015e008a0f8c5870b0a5f2a045c3c53065005604581f1002a141428e8705099a1414299881d0ffa1c8c4534015811607c43828231002a22a419384cc84cb616c0a24015811607c400a82650652229c280851d06f60e0446994a70f6e207444980e901de1ff4446848b0d4e)) (q (ReplayFast.packedGroup 6 0x89c14d814108f60d9c0bc8595842a26a223dc143129d09de00a8143123a09dc2398ad11ac20d8ca768cc928e630fc05e899d298109de00a805d028624741bb837505360504385892b2f961a9c13b847b007e16540be80b3042214dc1a0881b103e464c8c787570df2242442289c9278a230e13f8614908b25b461f8c4328b219c438046f9a6f6230c56a89b50df2232c13f870888f7050c48e884508f623944c0947330b225da23dc845028624741bb83750166086caad847b0a6e0cec4d9825d10360e5c6b048459186556c4ca46f9908a4f144da447b828624741bb83750166086caad8537067626cc6218397103509de02e80150536050c48e892b06ee0dd40a085170a6e206c8c9918f08f60cec04c96412b42084405a88e51302265413b897688f74dec3859273136a1be423d491d9aba024c567891d28e626f2495c71d028624ac29b881b231e26ec4df88e513020634a398993137126ee4c689cc92571c741bb83750282050c05986370c4a085c10a85370562206c8c989bb118626cc4848959188606f41b18195125526ee04089cb04fe27224a7c9b301662392349c11920110a7e08d90588537017428b81310d260a6caa7894f002a1a4c1b3805d0536050caa784cf02621c2cba39515068207cca5786eb21423e5c8bc8207130d0a6e14d801506ee1a4c02e897906ce05c44d7429b8536017400a814302621a4c1b383770e3a46eca57829f0a2e273c4e189be853f1c2c14f8341262207e44dd49cfa6fa23e24e6c977136926ee28b88170f1a06440f281e700be16c41244977930226ec4bb954293970e640f988f913925e0c9e289590e124ddca3c49c9937a26a69bd85371036464c8c789b52eea26a214dc05d2f9600541bb869306ce04c40a185170e160a6c4d789c30dd626fc47c91fb0c6a0c9c90980dd250a1aac33581910baa56e24e1c18d138607ac0f281f1008605f24e1d551006e515417249bf82f226f66ae8c85159e0d6466341798a6e05e440d918f136a26ee4c082671312550a4dad56515a926be0f9896701ba020214dc0150286133c02e83770d260d9c098870b012603cc07a8171136a0a6c1a081f910d2063c4de89bb135e18540419826937714dc40d89bb137126f6aa097e700c2609a4ddc26702f126e68c7919315a223346b049b5802a0d9cae18bcf0c2a21a4b2b9826929f25e40f997a28d2700540a1805d0d260cdc1b28375044e26cc4a788e493674dec47c884508f6464c40d89b1935614d2349c69311c926be239846f1a35262e00c80dd230d1a4e00a813102861a4c01b9807099e609a4b6c30917e124a69148968908b2aec2818844924b3e0c0638fde923b35746ac8c3d2ca22b3a349c05d002a241409881430d2603dc009891c8d2723e404995cd26f626ac42285311036464c4848c430d260c3c1cb491d80ba00544828143099e23e4098892501ee0374bbb982726a625b449448f991f224746ac4929ae8e24a24b6c377118624a44c5896d1ab9262e29b881b23260e5c4848c4292531bac4c58f95018e3fb2492c78d2b9a07d4040490da902545cbe5401580ba051400a87370e5224a402e8015028a1cdca44861d0c52553ca06850f0a52151c4d7890d04c609a432f8bdd14b62e2c492834306b2242c5cd49af913a2584268492980ba051400a8737281a143c2948547121a24a432f8b330d1a177426849618d76094c32996932b0a0eec962805f08ae050420b878c90871ad43804015935e00546b08ad112c2210cbc294ed199126be13789ae8e971d2c41a49af954a00544218cff12c25e14a768c9e89db0c0407784ec8cb3103c91d8658935b234c69449ab8a02140c69449a9a46e33324d2c1f3286d268e13f82ee93432f3c011499f815a008a422c84515a926762808d4693371ad4077950e933301f41828126932f18dc31281bc932b2b444c9c26714b5264667f86d5193d263e1b4944a925309a41308baa924b2bbc1318b3290872494421490d921a24a24c5c93b04ba26266b086d5199125864b08b3304da33ea4c3c97717b926066b0826717b925e64bc8aef04ce2d824bcc26d04c22f62472c8e5187e099c5bd48e584ba09545ec48df91ca097446f492996f6096c5d5492584c6099c67d484392522eaa00ac843002a3042421c25b1249193e2aa90708c2f193c32688430c2d05e65e68bdd173614740bc49778daa2e6a4b6cc3d2ca2356249ec34d101d24ee62186d51b6d22de45b8ad491ff34dc36a8cb28ebb147c3ae890891f311ccb0f480985fe41023a4c65f0d1608163a4868c80bb01741028cfd15a6098c12d826917b631045b18d632f0a23fa102c1430409017602e880911f224f44b6834704de098c134893b14b62bbc32f890a92db0d1c1318b9b0ae6296a49ec26317b9202602e88f9127a20224b0c26f04d22d824aec39f25f525663869216927b006c4ae48f5808605ea404c05d11f2257413489591012142c69b8abb169a5e144b6480992b207cc49e896112da0da440497852eea219447a496d868e15cc18591b5197925864ac830b236a352a4aec34704de09a46b08ad116c215ccbc28cc892b30d5c1aa8ad49087210c3dc401584de30fa002c01500091ee600a87b88fd300543f44953802a4caa3f3c0150fcd1d2e00a874a8ea300543a8474d802a1d3247cc05d11f2096c18591b51865) (ReplayFast.packedGroup 6 0x64c50282e505d626a419d86210439237e01b88de975725bc030937f0112237e46f8136973f4c340d287391a5a2d1c4924b9b8cda452a5c5c3ff080a01045bdc5db07552d9645e8131118b042c4624b4d9bde27a20d2cb4d077211040d24b4d8a56116c22c9337082a2d320a9c6e302a506961e281a526663aec49241a5a1522d9447096352c32069441981e493d307ac4f481e496cb3aecc0b4b6383d607942c5927e96c307a4c3c91f296bf31ec46a8d42969b16e433249e394321d74c2989e2968f11a42378977294e32924eac07d2d61067e0cf8841161906c64ea81c903612cfe4d38fe6967b0f0c2d8968e836f06dc87c46938d26410a599ce8f2b8d2ca6034805f03d52c869668218962f15447d84b0f94de1d74ae589ce96130d9c0f991bb144e17dc31e4b05a7960882101c1652b8646ca0cfc75d14960d84101419d8bd2517ca08819d033e58ea50cc5371036464c50c851f246e2fac5ff88d5180d286650c8a6c8407080c42042c5858a361a57ed82727222bf403f8eb11dca3c0c1158b03071a2c0257ecb1116922d1c4798b3e95c72b8c75980cf1e792bbe79480cb1fdd2b96be082592f852b8e06580c71d512b5679481b3219d06c60d88ee2954b07dc011841901412a564b7813109dd17e62fc8664950706c47754a6f949628d42af8a4694b760443968a4b0eba2c32521d29100ce0f142624a31a1e220c408e9050945f2c243ae8a46945b0864513865494575ddcc0380f69453595c3ce4a27843a164410c4a25af02269cb408fe69447431c0d98f1e8c4f25643134a09943e14ac9578a0900560d0250dcd2d1436278a50fc4f92f120d0250ec4fb2d2200aa50dc51d1082306c1908827152261ec54d40a1804622f405047df8c121f7cc194a1994ea23545324a1388fe5e24508d5f70379283e239846918592836085857d00a1282e056980712dd2826bc484bf09860f148f84a0788e611a45a84a058bb25e6a494c0ef125214c2501d49f0c0928061fe803b080927feadf861493fb194c1e1936693f70ee4ad449f984de096c1348b0893ef0d5c1a88a9c93e72afc5358565158527c6329951c93df144c40b49ed86125baa4f5d15b044127a62c585de93cf176434449e588fe0faa4f1cacd15162354570489981625d8444c4619a326463ca7a861928b1278601d91cc93bf112c79649dda1e2406408f8f1e93b71b1434d84be929f253c055802293b310141ff89d78b120eaa220c4412b5d275677881b3214d274e03391ee93a33aec8a849cf8a3e547a4e6cb0314822d6c6cc8b5888831454059840f0881272e4cb91ba939318942a997ca93770c2c4dd49c384de096c53949bf821a042c01149bd85fe2a32013d243004d26ee17f830918a126e69558c630d6231724dac2ff164126ce2ae8284936315442d983ab080518e613c82ee8c4f18e431381bc929f253c01149a98dca1b8c93c49a7819a031c7c644418882548c22249a5abae5eec23f84c8933f1b942e2499d8d62123a4cac3bf0baa0ff24c9d01920a2046c8784981a926212c743910892f31814110497788de11a468847a189d612043d0496da42600dc20148df815a4bac34088df011e25ba46ac0ef11a9253e2be9082927707ccb24492b8b06239a48ec0ad120f00dc0a048ff81ee008c053814091f3265cbe548e584ba2bf21bed2d506f9237e056816704410bce1a182f2917b029c4cf48b78c6e1b12455d651181d20162808804915309fc04048a79872308c1c697b4914733b4673942f18b5223e2808503157120162818d2e8df32014166459585ea269a152c569053711ccc2c4179ac825014158417782ca46cc110871d2b85026602e8517002a050c0bc985b0e72440404c80d5053605dc08b84cf1e510a6e04c805d002a05e439c985b02865d1c14d9505062a26f42348d37157631cc1ac8cb2813301740bc80150a2e1ce4880985b0286026445e86f902ee04c408b84cf054a01f479442a596ca057c1b188ab203604647944177802a050c02e851702f2440437c87392a9e22a4a82817706ce4784314870b0282133c15285950636211445e9827016e20ac8348b6502be5fc2422c2cd12b213d41234595854a5d7a04cc05d02f2005428b87392a9e4404c2d81430e165d1c089829b2a0a0c5442287430b2a026405a8035137a133c44788a3199a32cc1b185031e52032ca6048a38dd60d6c08090571156140c47f488f8dd622dc8bc4845802a05e402e87390536541418a82f12e8e616c0a18141099e26f49bd953301d204a43b8881f13610a6e02e801502f21ce4ba381130a2e478430e954f2202616c38588a711460bfc080829b0e864dc4af085951f4e02f4375893b20810a6e0a1870b0282133ca8a903b06e20c5414d46f996be09845eb459586e20c549d7447b8026001c07b429b93160d0413bc1ff001203da0bcc05d002a145c13b91e12a9e16340bc829b02821c2c4bc88df015a0854a82836701fa0d049b2844711860c6a13bc17900ba0a6c0a08015028609dc47c80b312f109de00a8179028609dc4838d5884ef00541bb817900ba09dcbe5897911be05c44d24277802a0dd402e817905360504385897911be18dc05682150b2a0d0413f8615111d05e600a814304ee089cba3817908e62b44664851f246e1e0443d93d31ac105e602e80150a2e09dc8f097470286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17441f583e32d2213dc50e83b90a56257c2648d2d11be1b2c3718a028bfb0ddc200938b08a106c61dc81b10bfa3d741f147db85b6053c986837701620ee4028852d0e7e24142fe8259141d17f60d894bf080220cc36d42dba61a02c41dc852b00a214b416d87390a9217f423488530c660f8c4e086570d06196c20087db271611fc99e82208bfb14b42a4873903490b6e0a7930d06ea0ddc05880510a5a1cfc4828a070a561c2c3b380b70772257c44e85fd080225e40f882eb0dca17820a7d30d01620ee429580510a5a116422d896f09f623cc16d8683029d23ce058930d12de24e4028852d029e1ce42a488a5834a11a4429cb5316aa2c4c4798b4a829f0ee48dc89390a56229439f40b1a61a214c39c814f1d7618eca9a83990a264bec058919c829f01440a7930d10a61ce41bb895092f329bc3ae89cf161a0d7457d4951811e14ac3b381b112a1257ec0388312ce2019c939969b252250224a8c52d0a6e206c8c7895100fe135478a4951968a2bfc2b48b4890a7214c296814f0e7e11b62378469016e14b4bec895112ee11b455648538a5a4c34028814f011e1cfc2a4852b06ee06940d887679d1e3d7403492a88bcf3a3cb4394b0839715542f3414f80a2023c0a741a5b0a2604429a881d232e0694a318b0b0eba29220d2caf90eba28da0a7c52d029e15249868739005601444b781a508d211bc0e582db0d065a9c2da972d2be63a3c2f1895118ce161c35989b685b70ddc29595c708a23a3c0ce91b9141a0b6c26441cb88825f020d2c14f261a0ddc02884a90ece06c40e58e8f2d4e06923b3c52d029e1524986873900a21d9c34196a72be63a3c29684d515f91d9e986814f0e720144c28837709520694c0885350dee206cc0b918f14b6192422d84ad1529053e02885e5261a0ddc295814f0a5a1354c0b414f9d76053c59986c289535a747e741a59e2e032c7f04051834a014402f930d06ea14b4c0396812eee49a4b4d92910a560ee451391b30432074c1da88890952256447f873f0c0a194c4cf44a99062287c254463d8a6e1d9c06b44a78dca0baa0fac47308d232dca538d4082cf4a141f540518a5a0144bec8a04811711fc37440518116069498683752152059c4af85dd165208f40f5805703ea01440ca897912b20d04302827f10a507d6986808b02ce177411e8833215207ac0d28b292ffd059e296808b034a4c341ba90a902ce601cbbb81f5094e370c39f863d136217544bc895924e62724b9d49b19652546447f463d83e218f2253c3b90c12131439f84f9113a5ea420196af05ca176c4e4815483eb5ddcc0380672ce24a448d988ff0e7d059e296808b034a4c341ba90a91062278c0b3816503ca01a4253416782ce370c1dc852b2eee28ac0fa929100d22ca40f285d50bb608445098341095357f426441f582821cfa0b3c3b90c121314a9289b103d607d40f2408b80560694854930d0a5a1354254895f011601440b3852b0a922a9427b847f13e21e820b3c167047a2a942e989e480a3019c91c969b00a21a140f5408ba61a12a429684d5005606941ba90a91062257cbbb85490116284c50f85d3165248e2045c52b0986022cafe9688895314b40d290a9300e135425497770e7e27a40bb894093d34a4452180690dca27a2254c4a910621314a9281eb0b6627a2552c52b3066130c1e186e307d528360868b64940b241439f49e3800e059c2534979867607dc17486e30379054e23f8152894f08f40f285d523e507d62ed81651425069629681a5094e07d231ec169047918860b28178895317a45a644a7927213520fac1a5261a0dd4854852d09aa12a42ee81f5094e18844bc808316ca18f437186e50c0a08840b483ea8c7b0bac17481d32d1518861e083f116ca25ba253c4ad021a042c4bc8b65010a15f48d989672bc602820fac1a50a5a135425485dd261a1ce4854862111fa07d409884a712f2020c31e44a787e2576a0fac52d09aa25bc1f88083010a129c3ea81f52365129e3d084a691fb34b436588fd13c611a446f8a03a94e614c5fe48df96be34ba310c1a50a5a135425485dd261a1ce485484ad095e25e40418621026218f645e942b0c8e4a1422d8f5f140a194a254c1a50a5a135431e84a916ca064c0868083078201ca254c1a50a5a12a496a88de895318f40d290a909524c324bcd81f0479229642a845b114a17e42d88400895312b425184a91b8614b426a8375026a25e41fd808323e20d04108965308b525e64bc88a5080217542fc845a92f314b439f463d834a42a49868dc30a5a13544b783f1010602144bc863d0a56215422d91b909921b942fc463d895e042c5068669018a23fc552821d144e18f24bcc1a50a5a13544b783f10c42237e295845b23724b9c2644621834a14b426a88df12dd06960d28621016618cc11084431272456a310c621261a06941ba90a914062d940c9810d05d61b944bc4a038c424c340d287392152280c01a8b8b2c6a022403295b09717280c01a80610112177447083b9251a20cc1fe4a0394061774aed8b8a940734b45a3981692f32814172828107d51886986896f034a0dd48548621010602145cf8a03067615f408582e905ca1b8c37281d312f1280e10c821d12b220cc5014b9f8c4258d44b7862111bf020c8f7813710ab0ee442a4621a61a25bc0d2837521522e7c5d588df0112) (q (ReplayFast.packedGroup 6 0x282cb5f888926065b1c10e972b026226920fbc45303ee22241b28f5d2606175c4e0865312be1b8c140c28105dd07de1b28f5d25324a6c337833b067e07dc4af94ef0cc9025602886310ade0c6c3d087250c6215bc028802f089e1e84229852b0c9220c469688892606175c4e0865308fe13f426486cb026a5df4234809491131004347862d0c951e86017845325324a6c200864bb00e0eaa2b7c02f00a24c34296856f06f20d944d7456f805e114c3188f5d00a24c34296864b0cb61e8415988890c0a15ba444c3650e1a1b8c4af94b08adf080434785e30ade162c57280031e3e431c89b85af11cd1e86017852d135d192e01784530c624c3429692e511821e84385864b13811e861b8895f29621b9416881f70cc918c601784530a56014498697471112017c4db80850f42196c2ee868f0c62181423f9777021e277426481dd11f9277691c929104311e8602f974708a614ac972884f13ba0de44188337108e132494887a093bb077418a89dd033e192c33294a52a9d277602f969a936f00bcb408889805e4c3402897471f5e14b4444837903d60cdc42385b1145626bc2ee8665139234b40fa89dc935f20c422988c109aa11fcc194889805e4c3402897471f5e114c44489a90b62077c0cf85dd0cc926a620088df906607a2444c02f261a0144ba3844f0a5622240ef88df0cfe176432989c1044211fc09884fd106213fc5a3893291bf22242d8930d005e0144ba38ebb0bbe237c09888311267406482881191e3d2226017930d00a25d1c7d784530a5a07a40b489330d1e194c1b8883111121a84a5849338a5a4b94460c453109e20c4a5842dd9d7628c478f42db938255fc1bc419f83ee573a017c051005e196c16e819f0cfe0b6c20e808f0f3a0fec030963485b7237c4b782210bc60b6c46083fb2b6123ce1b289588cdf59fc200419f85ba00bc32d930d2d7e19240cf4459811e1354577419f80a205ec295868f083a181410a808f0f3a1c3423f83b900c2018c26486cb0dc61a846968341069e595436d846922aa431c0da819e85bb00bc028930d05ba19fc20e81e303c25b1a20ec4592efd0b7620e802f00a20b7410b868e85bb107498680512e8e00bc32d96bf0cce14b4b7a83150d1e181410a870d05ba116433786a1126519be6968647168e4a1404188bc88b303540668eb285bb1c348aa80031fce5dfc2bb8f5f06e2431c1a0987f212a0b7220ec05102f7269c20e8b3e805f14ac94d802f0b6219942ef841507721162017d2e525364c340288649005e26bc0bd870b2a9e522410b866f042a23cc1b293ba91e7278c47996c3063523ce1bc818b069e057c0cf417b805e26bc056930d00a2192c479929b1f360d940bd821b16ca283419d81f72d1a26a417748f3805e23ca4d7d2e52536014498689af2a9e145cbd1833706f24d9436249afa5364c34028864b160a087419b81f706f2199432a83c320d900be972929b261a01444d7802f2a9e522410b866f03ce0c54362402fa61a0144ba389e3135e192c0178165136d278e2398469104e27366a094ed157d26de3248d2d14361d7450c402f80a2069c10d81f72d1a04c4017847308d2283c55f80bd016126be57192e52e8e4a6c7af89af2a9e26dc0b286c4936f0504aa7932303cd26be94d864b160a08740ee986491e723cc5078259140d23ce69688f304b209b45399863104d00be0018fe7218e455480c915d244600bc4148df292f3131425f92b90f412546295844f13fd224e0cb889306810e266fa81970711129e0cc84a6929f37d4a28894e80a34c34028852d06ee05c41c88979077226bc4a8873e935f0ee4295836703e6197c274969125160e5450e84f701820d0444991f1133e1a843d1495186ce07cc38580810a2e26bc0a080ad12a226c6295836703e6287c27e89b70182113c30a89b1072926de295928b1bea198c9fe9345099125e61c8837702e20d9c0f9802b068225e439f865f25160e54060889309aa0b724d8d77b133d224e1408199112525e60b88978933f47c4b6b84c892f30d9c0f9802b068226bc26a8141015a0b744a8c27f0c2a22f40cb8df485bb14ac5048a1f0d420b7437483c30981247635a8aca85970b2c50848f39ada057c51789cd123a1d7458088f31615247651f8a4911e7182cbf548df8b0a5c6a42ac3bf0b6613123edd5c71d1e10122fec0cb024d17e67e780c71ed5016631d8059073106c60658fe4829f162492540b188d211cc5078d2b1a822afc2808361298102563ed86da80a302c4028930d029e17e40d8805f0f3a4b3404a833f043106c698681b10e7217e40a7837701620ee429580511272116c8dc96a70c921a0416d84c91a5a1b2c2fe84690fb630c4429d84315851f6ea07985306c629aa36dcac330c632ea2fec6db259a018c18690e9036a429a0d8c5f9029e4c3405880510a5a06c439f870b012b017c1ba83770f3a17f4966895f07f608640c5833b012917f602f83750772257c3ce92cd13f61314a7e82208bf3053c2fc80512d0917e60a7930d01620ee429580511272116c8dc864903621ce4340985105b61324c0886cb0a66206c8c78a5b0e5a11a45aa42dba0ce4e4c97c41b181620ee48dc845b10aa053c29580510a5a17e439f85b90992247497c414fa61a0dd41bb80b107720144296814f05b61f6c39c8549036211a42fe86830bae) (ReplayFast.packedGroup 6 0x2b843e48a8a8eb3618c66c437386ee0baa115c3730455157e305860f14c10816234930d040a1ce42af852d09aa454233ec52b125a552c1e1847f087d08164db855f1d7614dc4108759103614b4013930d09aa08141bb90e70cfa228445a89d091433aec9f1889d222119f68a8852b1142452433e914b0ce2451c2c291c50bbe0f0c98d467da292454432494fd241e19f24f2d80b3065228633b866d228e452c94d927e8abf11a42af930d0e720ee489b86670796140c24a852d0a6e454440e87ed12be145ca44954f114a17fc30e8629294a08dc2bd817d22c60b6c20480030b5619fc21788a122a9157e2348503077226dc28e8535103624b4013855f13ca29ca496d18f232614aca4a96bb125a550a4f2c50313ba278e1338a4c93bb147429a881b232614aca4a98692d7624b627b892c8abf140c4db80270abe1d744e8c25514bd26de23480271362009c281875d135126c662689af84ce2e0a4d4ca6304af095c56f49a584aa09745f348d99812618c53b422ba18a08ac7f140a18afa0282308c50b0c21160e2c188d8933f0ddc228456ba5ca15aa486c62d13cd1d2639e8748807f00fc48641618aee05824b5c36524e50b6616c93fc92c30d544fb495f804e02621f6c3ed254d253e02f879c922b07cc9e2490786d2245247ec35512d5158610b856091830bfc91f48bb816e481caa5435386a60d5c1aa8a76914b522430e86290a2e4fecaa7852b113a258216ed4c1281e02dc16e489384a61c9a444c5030a0234aa423c6bd0d76194c20947a182021404592479184c62dc23b3c26116591c96b538a008e3f147438f46f997ce182c5f444199a821f3c6a141fd883207f2337d823183118f61318b928bcf167494145a78f1a05020bec17d008600fc0a0459d806a241a2bdc52b27dd15ae94d800c8993079c9ca81ea88db07cc44943b18b6a12fa16ec6492c150a0601c828085b7135429592d525522874b48960b09d2019c27b87a284070594a8c828103ce018c43480a704050b2e8bb9168850300dcb20965e843b087485881b31df908760e48a82833b06742958e8f26d20b4c26442058a5a13544e841f780760eaa0d5c8bd02625182058c6e32f0d01461d79547043500be0f885de804f4c34017805106ce5414058802703e606ac0fb831b0df24c3401788bb004d07de1b381f32aba0b6c27a820483eb2704abf41ab92b2564c18d40b1a61a0144017950506ce009c45d953b03e607440c792052ab622f4bbd8604804f4c34028802f2a0a07cc01380b1033f56bc0598a2c8163009c9868051005e54141b381f32f1602c4ad780b3240a015c3c7861481630c540f9978b23860d9c9458df5129e16f40e8977b033e06f2027d33f2779009e986802f06ce02c406081ab004e07cc5148b20804f06ac058930d005e014424a81f707960ee40fa89c10af636447448e650ad6073402785a1004e0ec20fac0c1017e54141b381f3068207d4bc041f7835600bc05880c1017e4c34028950506ce07cc0fb802b068207d605688bd104609fc18d41ab805e02c405b8051261a5414ba38315127606ac10e807503ba48140518d2d03ea18f20d5c1f306ce287c38585170356020210ed30d005e0d9c0f980b100a224ec30a977b2e8e541418a8a1f018214ac10e83b905020e540c881d103b25b5c4cf955b06823a2474e815f27923792140c3b91f5e19ac2ed89a8843b00bc98683670162014449d974703e6541418a8a1f03ee00ac09a8341035745044d840b1a61a00bc6fa8051251616f4058836703e6057c5848a290839057e38594890a2e0872058d30d005e37d4028950503ae1072017c15f005e5a14058402f80a200bc0599780834b19dc8ae415f81624c34028802f2b5e02cc515831530ca46ca058c02f12721102017c59d005e02c404796852c1502c6986805102be3e6c3378831016e02c4b5f86670b3a0674295802f06da28740d2846908da0ee4b4884e91a5a13dc3d186db0d964fccc298a6a834b3c7c86381b30b4d02c62ce8051005e19bc05b80b10f21057e0d2859d261a0144017852b07720b2cc0396e105ba5afc34688a50ece4aa4b95815f00ce06ac1b2828085bb014401780b082bf517c18d8724816302dc0af83b90a561d9c954805f0162288a165c1a5005e582a0d2c02b0b3a023c296930d00a20b2c05b82dd06ca257c2f387912d7e11b40d284d515a91e4675d85e502be3c7c0e6915485bb601c047945f06360b74b5f846d034a1c960d5972b2b8d0b7604782dc8cdf014420e4631862a6194423459d80a200bc2ce96670b3a0f2c98680512e8e069c01789e30c6214ac1dc915f226e4aa47df8069218d18c6017960b0b3b4c3402881a7005e0db42ce86672d7e0b2cb40846d0a56169ebbb82012efa457ca8e88bd089a01a489b8791218d0b2e028802f083a05ec01a82ca8b3b014401784951d76457c51280ad0b3a5a0494883c51e3e01240349137218e169c1db933f0b51167620e82cbacb60222140c68d0d1652fc2c285d105960a04302456f8d1a1a2c22d858507720f0c2f142cb8dc61b94165408b81161312227d15f20a23e348aa90c700064b742ce822d29a9057e503815f161d0cfe0e78f2a843b03f44cb41f79d765df204ac5f30b6219fc332402f805e18c4b428631005e114c2958051261a15bc0fb87a1012a0de44188335066e))) (q (ReplayFast.packedGroup 6 0xd9cbba96bb29ea23340fc89a7000924c6013814712622f2c37bc6f715860d3428f8935901e34ba498c51d028e1ce410285371036464c49885052fc648dc5168cb89263051c39c851d0a6e206c8c980270cce081411184610c0f1c7c91b860688c3206c0a380270e72081451684608c0f32e44b886071731118656084610eb9232e560946314fd1c7e38f8a90914f0be4bcf459185fe0d2413a80ef2e89132618988ca88cf010c0f4442f862a54120b5d61b0379051e0a3816b140e119a0b5c147004e10bc986816b02df298c1338ade82d705bc133816f040a009c0a3842f06ce1474234881b231e140c29689f7096a0c4c0c688cb2a0a02c4085816b0e7d05be1028027028e207421783670a3a465c40d918f0a0627a452f94a704c22a640b78a46896b09b4519416f8626063446580b1021605ae25a86150b3a07940b7816b02f912d60c697af278a24c425a80c4885f14b40a2881b2326147c91b8147004e1fe42178a090963099c5d1442f840a009c3fc851f1036464c453842f0962099c1368af6896314ac28b870b06ce0c4c0c6854901621b9449884b509624dd432081f10b22079a25ac6e5031a4f14124973903524d3c08684af097a163c1fe84c8885f14ac28b870b06ce11a428f881d0ffa1fb440d91930a062f9c052826116da0c4c0c6854901621b9449885ff085e102427284fd1aaa12d44cd8753192924c6be5961b04a606f40f89734914f11a4013852d0e7e190c8ae86f98df2136c3078d6a86fb463caa186cb28b219248c994f5016e5aec07c837c8ff3206c2bfd18f2a861b2ca2c8649232653d405b96bb01f214b41be4549831a51e417380f90afe1fe20a3ca050a5a05142348205028e207c3ab8771103a465c3fe87ed1036463c0138503145e145c39c91e12a9e54142ff8629114e24c453180a504c210bc2a48a4a92631ce4aa786a70a2e478430e86290bfe5414013850313ee0294217842d08120e2c13089350af603045078893062a585449896931479229e281881d103e1d5c0a382051036463c8cb8771145e1ce428b91e12a9e18a42ff87ed004e5d1c7cd88a714c6147451848a7814a229c2174a31804e293c519892914b128be013850313e2147451794a7143d28be28e836714520c3c13c87691196063448395a10216043436580231b2607e4ba5476984f21da4130807d14b229841869647287528a628e85031452136c1308a8914920c24189818d119603e4093964300ea5ba455a4a2994c21f2452747699492136c51941478a5a051c0a246c986d249ca0a3c469028d0bbe32f97210e01051e40d91930a3e48dc40e87ed004e140c10281470a2e1ce48f087272a0a17fc3148a2905de2e8c0528261085e2cac2a4c409062a15ea177c7390a2e478430e86292a0a1c9c38583670a3e206c8c997471f36211419d94a5046e152417780f9021a04ecb0a80b708391526ba381970472585420e41479036464c28f9237103a465c01385030a92051c51b97471f36283452d8be8828f0814a8283671036464c8c780270a5a5aeca7a88cd2eea02dc0fc89a7000a24b49af92d503ae2bba002c0b9016e03eca398f9b032e191cb0a8ae302621b2405a80250082032c7848f311dba3af40a38489051e00143b480f0934f04d44d34549840a206c8c9851f246e009c2968a2f146e0ddc51882790cbe1524a098a832b425504085843095074d4cb8f4a5b84c22dba51bccd909b62e8a518c81d232e0d9c28f881b2326140c5068be904c22dbc0c6865f048e523419d80b72e2e0b92517c20506ce206c8c9918f0a5a5aeca7a88cd2a865dd407c80b704761b2c1be4a2d86ee5ca2514c7390a2e4784512c81b144714b433ec67d25aa24b2502c4690a6d119e50285370a3a119c56f4a1f94a2136c54d4a1b831a3d449e24a1980ae11b2509c34517d128465068c9686fb0df44964a0fa7a62a4a506d4450f922e4a505c51f138d282640d9193246e209a503c51f140b140c2994a03a91a15ba4f9d3cf0f91277635993cc926b1c2c295857b247613f4449865307865ef22bcc52b077215e4b0548a7881215ea429c10105fe23da3a5ca4704c2297a0c0c2fb030115e68c191892b0108163a58c27040a1d2c61882050e9615e4507852d0a3a14d440d9193231e27cca7a96bb2a86516405b80f90d961924aaf89dd10434b542794579840a1d2c618851d0cce0814013874b16f224d4986852d0a66206c5358579125a30bc96a85170e7219f48f0474b840a009c3a582550a022f022b8c4730ae11d2e1028853040a09543a5475d8a3a203c55c474b8a3a009c299881b232657ac52b46f78e72350a102c46904090f9e46a8a8685b71d2c2e7420585b6009c10283e71ada279a1f3c205004e0b6c28e930d0a0614d440d881d232e0f9c41087e309b629d449683ad0772229a1f3d18f27a62e045b9946306ca2dc41878279072e293216dc2db261a009c10285030a6e206c40e8821103e463c8cb87e30ee21d744f8851d06c2614c1bd825513ee1b2c5308a5528c6293c29780f914b201fcb21838d0dee0f9a16dc537103a465c01382050a061d744f88361108219242818205004e14dc40e91970eba27c4c2986cb0a5a0b6a4fbc71f14a127c6570944514c527a656e944514bd279e6279445170526de1dc892c9233147c281986319b2315c48c88269143) (q (ReplayFast.packedGroup 6 0xfc4a685fd0c85184e5c98267192900fe28184690a3614c4309855f103e1dc41848621007e190e1338a62807f0c4c281851b08d214c440f87711036464cab881032e9e049c074826700ea05045c1803f290918861898adf0e3e040cba7818d024e03a403a8141007e07922afcb6d04ce2bda25ac0050132051c196852d0cce1ce4aa794890d4e17fc25a97470226133c82c810702062a7225ac4690a06146c298881f0ee211843ab881d0fda2bdc58f8a4b014a0c24081974f085a1bec380964301de1b5c91a446184c201f4531830d0857040c093432d8a06146c2348531103e1dc440e91970a5a157c50886ff061210ac189832d0e7e190c37c9102865b140c28d84690a6220748cb881f0ee2157c19686fe8857146c2818769146d0cb6281851b08d214c440e9197141a206c8c989f10c8a1d64a5b818d2d9d051e00280990a060cb425a8147085611844d383150c4218c2230c42b0a5a1cfc31889a68857001404c852d0856118439f8971061e1886310897688c310ac3188970828f12d40028099065a140c28d8533103e1dc40a38461000a0264215826d0e3d12d600280990a061d2c25a86eb022617f45458a9d0612041c46545fd8a3614cc40f87711036464c0819863296e17f462b44b58e16026419685030a3614cc309881f0ee2206c8c984b511422b7c12e8a77071224ec4618882914355c408194b7016e24545fc85fd861217f225ac51b0a66206c8c98a4b096a25c23a5c005065a140c28d8533103a465c3a589191141184e40f877100fa09b4186812702062b7a196c4690a065afc19688c70c26140c08989a7062a05c446c49a79496618c59546138a3614cc40e9197061e10ac13c897102ca500c15486a701d204c496791b30c26355a4b8cb0d05f6292a463c32d0a3614cc40f877100fa051c186812702062a74215825914ed051e0838146865b5afc3a5876919b20cb462b47698a3614cc40e919730c622823a5c51b0a6620748cb881f0ee2157c37f881b23262284ab894b7016e2454627832d17f11bfe58f832d16dd12d625a94b68abf01f418681270206228225ac0b7071111861368cd6859b0bb466c40818abe0b3404080050132231c40d918f27b211a428185d708c227dc1338a9888c3001404c85030bae231c40d918f2cf2118428e8365102a192425a84c9031a0e1c123824903f24a3c0078140896b1d2c13384b488c311841338a728103157c00282cd0132231c40d918f27b2207c3ab84690e16140c2eb86ff15321bdc136836703e6205451c80810c920e4449d91eb072a246c30a819110460a0c4cb97cb124e1b1237fc70b01320d9437f81f307120204479827f102a19241ca806903321cb645e89ca8dff175cb3c8a730e5a1b4c40a83132e8e1bfc53281770c4304c4310472d94e609b4537455f800a0264463881b103e1d5c16685030bae5afc39c954f0d4e02648c7855f2a0a0bc4bb3455f88c21bdc13097472ff5107e2128ea485ab1b84a1642cd859a001404c85030a3a14cc40e91970bae14b416a864313d2157c20f446d84ce298220fc73f099e45d216ac503000a02642eb851d0a66206c8c793d908d20b3450f8365103e1d5c3b8881d232e0b54514830f04f21da426489070d961cb43249413253a5eea16ac5030bae1474299881b231e11a423084db04aa29d2166c0050132107c281851d0a66206c8c793d9103a465c2eb852d0e7e59e423682cd104e25c454d42cdaa0a07cc36988150c920e5416682d51d3911b640e91971036463c539897114e9107e00284690132140c28e85331036463c9ec85d7134e11b454d841f152511b60f983671036463c47988150c920e540cc860523762704053846c934f11a4281851d013214cc40d918f0bae59e453a841f14d925c64b8945292ef05dc31849718642502a4a6ccd730c62b7a322c5030c8a27c2488cd0310351bfe18486710dfd1d663ac8ae091b3236417d8a9d020e1bac17f88cb8db22296830837720811c7e56f82fb18991bde9ec967914cd191617d89e68c0f041c08186d31539175e1b18a2088c359e4526437d8da6614a17dc35f14410bbe1378d4085bb15544a6420586aa2442002c52d000a05120a3c07d05f6049a002c205000a051c6a08027028e099c5e54205804e00140a38205157e099c52b4205800a08140acc47302b108160ac8ebb11120b720acc52d0a6e0df440d4005804e0014303820512ee197cb0583b909d203042959189028e2f2c37b95050d1a1a2c2eb81592cce1914452831a82b32f2c7cd974718f62d54b0a93c302b201f476e4005800a181c0a382ef0a02232a177c14712620b745a34005804e08140a380050e72553ca4495052e8e1a9c178871f1446215c17740059a5a1474299846100090b761b182dc92c753b465c4931a94e2a42303c0271262051c3038bcb1586147c29b867d9036464c91b8cbb2e8e09845aa4607828e181c280867d1197223ca768cb08cfb24c40a380270c0e34b4ba3867d0e3f269c52b467d9262522451189628c0f147449881470a5a14d440d86072912232c33e871e9197181c49894890a3a14d440d81472e8e232c4b889a784c228fa4b8c9312912147451285349197009c0a3852d0cfa295a303c51d0a6a206c8c980271262199c0a382050446181c002c81d232e206c0138205028e3e6c465918f2326) (ReplayFast.packedGroup 6 0x1b543248a990a5e043425992a8872f14142808d5285fb14142808aca83fb0ee4b0c89d708090566c2d814680b301645328159072e2fc20acc05914ca07f40a3815930b62fdc17e881b232614145fc8363281e57d4a7a415980b205645f8805914ca0e5eb038bf882b301645328bf902b22fd20fec05914ca2fb45fc960717e20164013879080b34c340a3805903fa5f6426682fd1036147c2fd836504f20c3c1cb8b83069a26b22fdc4cd0a0a618c28f8b73069a203c5ff44cdb0b6147c2668c0706ca09e41878c4f072e206c4a644cda9da313a0fec059028e616c53a81fd2fb229320fec34d14ee14744078a6c80b3051c02c81fd12be56bc28d856d01d214cc40d881d103e463c40387fd232e1dc426698570ada040c510974f064217ec37a94c3187517ee8d687171871133653a880914d907f60fe851f0bf653b4266836504f20c3c1cb881b05fa14dc2398c4a8bf72e0c626892f189d0bbe08182ee8adb14144d544cd980e2dcc49b8c0483fb29d45398571149901660fe95af016625dc02c41fd93c6147c0fe88d30a6e11cc61b41fd93c61c2c40d919311e207f42808c3b17fe0c3c266896a83fb206c4f189b12c0e0d8c0fe809888fb1b940ca866883fb464c47885130e165fcca6080f903fa02dc1b2827912d614bc3a9847d0dc612dcaf8929b0bf615b20fed4c1016e5fcc07c949b0a261c2c604940f2caa1924365840f0a56218c12695bf0b32094c011862303f9278e539826d146a278c4bbc315016625da4f1c9e314e5110e109821108851a8e07496e2850b1a8c14246938d26047c08e8ffc85bf079c16f965893cf3b3477e811b1d79127608386d90939264612a8bd08fcf1b4c4c847b98a3a203a14dc29b2cf113ee17f958888fb13ecad2440d8fce1ee423e840d26c5272e4c386d9174526b64078c3a9357140461c49a78da659524cec347142525c60b28922929b234c61c40f381e650aa198c331072d24d635986fb10ae216440391972e2924c674781a100d2116a48cd82b1e292446037811091e716e40de45fd8a4217f2477c3630da623ba46cc3632326463ca7a96bb016e03e4a469627111d232e2ad8fc0918f135426148c383e2492a2b3c5670e612086410936a91630c8c8db48a98fda51ac0a048a189fa12cc3614839861620e2447c369143505f628b944702f9111e36993e12cf109f619d827d088d222632f935691071c74b7d44cd867613320a6c2732b59003e022800e8297052c0a686ec9023148436991ab23ae4f92404c479133920161ab8e3728151f4e18882aa8ed316c4017475d90ba11723acd6ef2b211d2e316868e8e5b5fe441d868e8e3f07cc33e88f30332065c39646f988ba116c20b83bd0f191b862659618898b1304262847f109e5bf236dc6370b0e1caa36bc637124d19f60f98369115115a68708f77084643c220cc91512761852179c2f329662042177c75909b2618a16ec7432e4e04420a3c147003a0b74677867d05dd0b7600e814705ba201436d42dd800a00740a3867d08322b0c69b851b1a82040c16e88051a5e41ac17d8479103630c4403849d0d96241c1368b5485bb31ec4028d3702061c2c1b2851b20d60beca4b881b103e30c405b91930ee20e244cc8b55062606349e28549049207ec9bb920b05b91066002801d028e34dc33e8d430a0a41ac40e919708322f2c561850520d620748cb881b2326040ca9b82fb292e0c8461880b70e3217fc4e0838885ab14741ae86e105aa1364b2a41478df200742b486d70e3e051a37cc569000a00522b4c01d000a15a437c801d0a3a1d2c26c85010eba0b54548475dacfa32c23a5c5d720d6244454846f98a3a2aec65992372326206c4d645698cfa1be400e875d0ad21d2c44745698a3a00742eb906b1036463c2b48a6b1572206c403918f0da609b48d58a3f01f213223aecabf1112175a3a5c463232622c233ec74b100a19f23acc35b0db234023a5c67d000a26ac38fd607111d1b5eb038aa085ab4f6408382d48cfb001400e871f1a6e41ac40d91930cfa33bcc208ac28cfb1b5c39c871f003a5afc5e580051a6e41ac28d867d15851c7e36b871f028e1be238fc01d000a1c7c04c906b1036463c2eb8aa112621ce418796792a0a29aa38fc01d000a145c04c85d720d62a8453f881f0e721d5c39386a70ebd1bfe12d826316f11be600280988daf007436b8d43000a007469b851b1586288419089348daf0074002809920d6175c40d918f1582502c190875c8c8b07e401146218f1a04da309c10702062a322fec1070dc246aa218c65f0861157e242801900261d0c2d345318d725b52281c1071535136e18896ae896b0c44a1244b180fa5a7a234c6b52da911860fc86c8865b0db4986416f82ca48120a3c6d30fa502061338bb2807f1e3c07b401da61a0204196803f0a06001404c851b08d214c440f8771028e11842af8315003a1bac4a6811302de2a7408386d9101105be28198630961007618a816f06ca140c28d84690a62206c40391932ae2040c25a826717aa00745c144b582060d9428d871f1aaa007600e8548865b00fc28180050132146c2348531103e1dc40a38461065a1ce47cd8113134e10bc46c432d88d2140c28d8531103e1dc4230881d232e206c8c989f10c8a618ca5b8a37016e5cdc5b784db15ed00fe0028099028e0cb425a85030c26)))) (q (q (ReplayFast.packedGroup 6 0x11f4353809905561b7440a81f900461924a0942a3850e001452c86b105461b2c297890701f212c4519447d903e1dc440e919705de0c3c0cd8287000a09e4a4d809b069a0b8c9f2862314810bbe04d819b050e0014177845994c60d34566845910de203c401937b0d2a197c1f18ab688b32b34b7c8a6285df026c282851d0a66206c40e918f232e4f4c54996f914a1026e0cd8287000a026cc2d82ef0132116428096071aad1166081851f0a66175ca4b881b1aae02dc40384791112126a177c19b01360bbc28f985b050e001422c88d30a6e11bc68b865f07c5116618782792936616c40d881f2e521dc45f482e30c462dba177d85b050e001422c850105dd116666194ed1aad0bbe28f985b06ce14ccc31881b19b2464c8c7977505de08eea7a88cd013202dc11d95f28137066cc2d8ae109b20c3c7cd847d15a609e428e819b050e001417e8acb08b2206c8c78807102a51bc32480f92826550404d447d8336616c143800509b20c3c13c8ae10a3a526c53082fd0a66207c3b882e30c462922171c30f04f2526cc2d836708fa0634483954101625eec08589bf02620b84b8882e30b4d13665708a9b05fa529a22cc8d320d62b120cdc19b028d0e6656f94a7153109f678984971e65094e22c8938833714b40a2819b1f3614b439f827d013213640cd830f04f24dec2678287000a0d9ca4d896b03f2094c0c6890709b61b2c07c8399016e5f9c8c188690e3a49b42fd84ff05221914a4b44ff959246ac8ed88d287330a1c002818d06ce136c483852d12d607e418784cf0492482c434898d00c260d2129c88312ed066e13e852d099e044c375819b20b21ee43038098833714b4a4d83770e7e1364143800506ce066c1cc852d04fa044c375819b29360ddc39f84d9050e00141b384ff017e0304336878d10d220b40fd918305521c74129866101124f04adc4661899a528a27fd49b0a260a1c00297110492198c330881704a618d4434866b2b7a13fc03291b889ff01cc1de8b62833714b439f851304fa044c2678287000a0d9c1bb949b09fe1bc4355935f0ce2066c19492bf080a248419397e489ff02fc06084fe8d57092412286630cc20cec37b46698da62caa1ccc18f03220e64b88866d10d207ec129427d850e001413e85152936103c05f80c108b21e34416870b0e1a1c3c02b82af2bda5b3435f439986ce20ac12181912b2624041cc46458a0235522d3c367061e5f9c32286c888b314ac20789fe84fb0a1c002827d085e14b449c8458893b22146e5427d8a5a1cfc28984d9050e001413e85a70cd214ac24e45a7850e0014296827d2e22526c18a85a710d21b740c782490d565a64032808309aa1af629584c48d5724e45b145a78a5a1cfc14380050d7a1aec2d393db049206440d445a78a5a1cfc35e8287000a1aec335427d8a5a1cfc143800506ce169c489863504fa0ddcb7d45a78a5a1cfc26c8287000a0d9c35e86bb135209e418797110e8a1aac2d3810d094d26a61bb852d0e7e1aec35e8287000a0d9ca4d89a90de219ac9ed8249033606a24d4c52d0e7e0a1c00283670e3a5bcc19d89778e8a5c8a155c2790d92015c155492192422d024a6c3d52271248659182d51691247e275941a914307cc0cf4823a30244fc24b905a8fab098c57947cf8d26279a3dcc52d099e45e204dca8301351e46827849722591bde44188168de35a9419d81f90e8a1f52338c063259a5a949a996408cdb526c411466986225ce231dc5d50bb606f2318c6d3139517ee2fd866d0ce245922fdd16f0cee459a27fc5a7105a1d1226cc70b0e7d13360c885d503d5130650096e0893b103c450439993de18d40de408b81161302152d0111d8d0016002930d054a01621becac90f9e2962152c1470a361254152835f020654dc17d877d09b2202c680849b0d960eb41be836504f20c3c3c8852f0cd20aa41c3806d00ae044400c8823061e09e424a8399028256bc4178fad08b50e6627f95af0f710df61be82a485df0bbc378437d85f61404177960719890a960a382a530b60bf4835881b103a463c3fe82a70a3659e4566880f10120d3407495af14c50a9e1be8ae0854b125429684cf0a36127418782a50e22141439f906b21f2206c40e830d231e465cb3c84cd149618c453142a5828e0a9428085fb0dee18ec1cc95af01660a9a37bc91f1036463cb3c89a8893b127456682d51525127628d891f08f2206c8c788070dee127454e44cd8f9e0d3426647b9826e575c2b18f348f2303a41af851b092a0bec08184d911ee340417886cb214a60fc90a44878c32206a00ec41b00390016002809884af18ac347400584ae4c3402c8005090d1d4e207852b26ce54741e186e385c24df2002c059000a009cc2d851f2bd6464c40d984311a614142b8c25517a5121e002835f30861404243851f2bd6464c40d853708de11cc68a44878a3e24e41f180b70c9204fc8c98781103621ec29b945908e6355212bd30d00b2095c02c800530b6009c17e86e314c6529cc2984870ae22942371c25500b1188e35197128ae31b2c324836504f219a4af98a1d2ce9095e12b80270ae2297c530892114c515c617e82a50bf60d342b887b915bd17ee56e856515c113364078ac884af0a94280802704ae297c2b28a62854b2b241528acc84af1c2c00285150a56103c27e825706c21594b2a940f0d96) (q (ReplayFast.packedGroup 6 0x1df4660877128e626645ac4157ab062562058c0b111aa238c56640b181624c340a3815902ae103c2378d27000a197cb4880990a36355a0abc159073a00140a3801b02b22fa41a48ae10a3e355c29b881f0eae20743d38309000a03bc33686b50b9a0a542e38b6f02ae0c4cb6540b1828e145400282fd016211cc2378d6b081e3494385887f04a6026428d8d54816302c4187839d99b22b845058d56861f00140a38903061e02641ce8a9d14c614dc40e87a70b222b321cec537028e1c2c28a881b103a464c3fe88f1081e14ac4218cc4861f14dc40d9193061e23c41ce430f8a363312058c0b11ad6051c002824b04ce2fa2058c30f0132007c0028147120605f41f38adf0a3e14dc40d919301622db42e68d5487cf0c3c04c8005028e240c321851f003e00140a3890302fa14dc40d9193016214dc40f87570ee220743fe81470e161454184826d16ba03bc35a899b2c7e049437d8477169203e436585bd12710c3e29b881f0ee2206c8c9830f0612201c56f430f800a051c481830f0c850e7629b881d0ffa2b3400f850101de1362187c30f000a051c481826717a90c3e29b881f0ee2040c40d9193296e03bc065812285fb34246838147000a240c040424b86d207cc4ac95af01660864513805700861e3c12542a783e6057a058d85b06ce1454189818d03ca079c2a480b103e21b948e281a90c760fe412385f30a7109360f9836912b213d4126429b8722197c126c1f306d225648e381991432181410d40598a5657cc060805883370c24b1f4059a6ce14542078a1d2b7e0f0c27e823108fe1b8a002c29b000a01640cd8a7511aa29b2002c00506c20a9c0a3851505fa093404c42fb8a0a14743aa424d8a0a0bec12642fd800a0d841538505134d0a9e126829b000a051c28a8361054e0264986985b05fa0beea078649072d0a9e126829b028e4c34c2d82fd054d001614d80051516066c57088d515990a6e0cd824d028e0c3c14d805905f6238c61c42fb8836199c1ce80990a3e234c2958486853709340cd830f06c6051c28a851f12121e0443d87330c920a6c17d8099072f103c2958a1d2de21d4a17dc2fb2fb215c214dc9092326206c14d430f861e016462788d518750c3e48491931036001414d8c8311c6355a14dc51f11a5066e0a3819b049b093414d8ac9061e2b7400283e6861f0c3c126829b14e624144e8430f849a1bdc14dc473049a0a6c4af830f0a3a0e5c02c8a6d149a140446982630b9a207440f8a6914de1e9c3b8875701de0d2435a859106120a4c53381250df609cc1b28313278d0e5e2b2850104aa2962187c29b12be09344d28a768537007c126830f0536016428d8a6c861f2b3428d8a8a849b007c1cb824d028e191424d8c3f06c6016461b850111aa5954a60940f2fe6312c36580b70c9203e4187449b883630dc1cec3630e0a147c095850108f25954a60940f26c61b7c05c849a849b19141cb814710060e7402e851f06c615b428a84730a6a206c4208649139e02dc207852b136e24b4126802b1e5a56fc118813726ba609a1cec147100611cc3228397073a14046198537081e1c2c289881b2326463c49694f528b212dc2cc439d88e60d8c28f8535073a273c420881b0d96166632491932d7603e405b8099061f144c385840f0a560f8c431824d09fa56fc193859904620c3cb00480388e6005c322c397189a30ec322895f135d191628d8058872f051c3229651308614041cb89051321191640186453085210e27e8477133520b64cb955a902f098c1378a5e901f037c07b48098c260052403d4b7019610aa313c1f30c4e46ea401c4732942242217dc50505f51f6e2db82ea8f73197cb0547a380c2044212bc5d904ad1d8636986d919451bde00e8abe8de329ecb038c648dbb0c2422346b99596146e28d88d30a021ad49ad96d48d573b6c351d607155119c62ee972c8cdf0da4a2e44598a121162336c3091085198628488088ca3608433746238a4251ba298c5090a6110be1aa842e893b01645f94005850e0012142c0e50509113e24e844e8bf70da442245ed834e1f6a2e6c501125116f629587a28b4f25b407b40fd8e1a03f2183c5cd060e4f3a2bdd1932d760eb424b892d00b915ae18397d48a5f14bc1058f5a8a5f377c84e452da1b243d4244900489ff1a14bb444d995165e44566449b8bda19443b0884c892708c44d0447da7ca2a2222cc6b9285e4954249442f86c60d7c60c433fa40e15ac8dc430f8b1a15ea177c85b3049092e335861504950b8e54d8ae127b22b4a155c5172912187444942a384f25eec48342658cbe5a4211dd3370b7a5a3a0e7c7392a09070e0e1833f1df9070e0e1966320f9070e0e181cf214505c666193d91aad007e2968145003e0a1c002814702e20ddc0b8842f1141007e00f8146833714b4132409b833218e200fd30d0136066c1438005054608ec282851f0a6620748cb8515003e026451083210e321c5c2ff86a7131a04c49be401f861e141428f853310365ca440f8771103a465c1558bd5101e0c8400f94c085570c3c13c949b069a0b8c9f297130d462d7211dc09b05460a1c002823b0a0a618c28f8cc5127a2e8a11dc5050a3e14cc40d918f23260d9c2eb823b2ee90a8e0cd8287000a026c22c809b0a0a1474299881f0ee220748cb881b231e0bbc187827929360a1c00282a3304a) (ReplayFast.packedGroup 6 0x22c442b42f989960be24c8c52506c656ac09e498d812612724c5cf2d090925de28692fa92db25b47fd903d023e3b2a4b6c96d200e046477b496d823a046c75c4969a03e416c08d90fc854b0a9481d495f80ea3a9c1ea83db221d250685e9037092e435249fc103020e2a6213bc5170e72478430e827702823cd449f42778a2e1ce48f0861d0e160dc44c58277127f0dc428b87390e4e47842c680fd0d89045e2ce80932882045c4a0493d84da098429c96bf0a3d24de36a881a925f271c1ac881a92534f3c389492184aa147a35cc25d04aa1ae248ec2590d551b7635986dc8fe318443f89764827f464c26e813e9237040c34a49198b12244e2c7868e81370da4372809a86ff0dfc5434005800a44f2484c0051a9d225600288948fe700143f94901800a570230dc0050c3523c600296d291c7001466348d5800a2df2469c00514e122fe0028c46915b001449f4889800a2852442c0051805220e0028c5290df001465a4863800a32a242dc00519a121360028cd2908b00146894843800a2b1a420c005197d207e0028cf2903b001461a481b800a354240cc005159d20560028d5c901b00144564807800a2ac2401c00515791fe60028a968f6b001454247a7800a2b5a3d0c00519bd1de60028b8c8eab001463a4733800a31f2394c005191d1bee0028c908def00145ce46f1800a2f82371c00514b91b7e0028bc48d7300145ef46b7800a2c62357c005160d1aae0028af08d2b00145224645800a2c9a321c00516d118f60028b6a8c7700145ab45fd800a2d3a2f9c00516cd17ae0028b4288eb001423a45d7800a30aa2e6c0051879167e0028c448b330014609457f800a34e22b8c0051a9915b60028ad88acb001468f4549800a2b6a29cc0051acd14de0028d3c8a6b00146b44533800a312228fc00517c514760028d1c8a3700146904513800a342a282c00518d513660028c1e896f00145dc437f800a323426c8c9504b62fd425b837e8a03116c02f880c89b3050c63044b784d2098c58d9785171d0dfea768c548603022c32d95a885f3149445f424d8a4a0d5417c81010ae648dc1918f4c838301bc0308400837f07040df8d8682fb05f4bc184d9096d05f648a809702fa1324493824c82fb0da40f98959122a5e0c0c681a705661404282874102fa019c088827f08a619ac1a089270b1e39cc7328e531c4a0f348ff417d831a0da426d85050a020174bc186490a26146c1a1830110e20dfc0be451b922a02dc28d8d091a0e2aac67797650ef252da28dd7830c925e143558aa715425d948e088148a271bc42898c971eaa2a2a289d78504de2a1a282c59f2e8d140648a80c116c9136632f9782899318b412644b783e65e5c8dd44a98e9e01143b1449b8b0a3802243c05d2cfa4f6443c880b0bfa2a8a23ec70d0e1e06f2105c58b29a508264e2820904163d4a239c44d1e5911be2378a810d622a22237c6b312390b2e16586a7103245dc8b5446d8c1e2a82206c0052b350fe648c83f9228e0f6c88e43f987be56521f3c00517590e7625480cd01aa3ab21ccc39916b61acc58a43998d621ad458e437d8afa22f410c4227800a089a196c29b0cbe030448d945c861f098c5db42fd8a5213f217dc35728150b8e1dd816a844f4fec11342d598f232041c68c6e852b54a492a866081270014049423585ee08d20a5c005142d051e39b872880b30014113401f810607a200ec75f10ae21648c787a7287e1cc200bd18f099100160028147002e006c00e801f029601641318a4e80b3007c00e8005028e005c00d814b00b218f20acd6070131052e0028147002e006c00e801f029629ec5458a81149e056428e88d3151220741a6919708f9052e00b814b0a3e00140a3801b003a007c6328c831726056449e8c96802f005c00e801f000a0a541718005003e007400b82950a3a051c543892f149e257c16a824b14f10b8e28e8505003a007c2eb809905c631fc3fc88d285c7147428284730ff214d214ac147151632546418473126e1e845c9824b18ad07162079338802f071400e801f052a324c5448473002e0bf46444295828e0714002890305c6007400f82fd05290b8e00281471206147404c82e3003a007c469853708e631fa171c01f003a206c8c98463052b293c1338a86838b007400f8147000a325464b890304ce2e4a0bec26f15bd02c61378b6c803b0cb405882fb000a00740a38027261a007404c817d02b21ae20bec0b1003a052e002814700b3581c04c80278cbe016200ec0270696235428280b10a3a051c0028533038a20742ff91972ad21c5c35b86af02fa0df428e85331036463c8c98705003a04ac1b194f52d765164aa1814b017203ec2d285eb081905f60588027000a051c1a581c50bfe55a4282851d0a6620748cb881b2326118c46a837c804f0a54002930d0162147400f82e3004e0c3c56e8ac902fa140407788d3103e1dc44b48a470732207c3b8881b231e0c4c264818d01f25b6c0f2430f85c6009c14a846d0e16051c28a840f0a5613f423b84730a6e20743fe802704ce266c52c42e3852a0b8c04c851b15910b8e14a809908e600140a385371036463c17182670a362962171c90304960b8a14ad30d01620a5404c82fd8a3a051c28a8005081e15fc40d88d30d2a14dc2398d531a2a1c2c43f8252852b00143da85d7002e118c081850108e6))) (q (ReplayFast.packedGroup 6 0xc2caa794890aa60dbc47e843f046e1efc07c869b125a16f42f3841c86630d5c1e1892d12e90c3e1ab834706160dbc3df91b5061e04f4a768aae861f2abc8c9802b06da53d405e8c1d234e0c3a18dc2ff0daa13eca27885909ae55ea18ac5252bd61364a0e88cd027a0634183c2610bd50bde282837f17de2c445c3940d02f90bd61338ba482ff50340bf42d389d613c2037ce8f05d60b9c03780e102210b0e1348b44857f098c5bb42938a46040c1848934849b456c865423ba9da04f211ac521134904f609e8c990286218a112c5451df904f609e8cad046a0db443391b5194d04f64318263172e50341378caa821f3264a768a9e81f704f407d87bd2ed2043a0cdc67b22f9043e169813d01f61ef4087894d07f212cc95c819b074a14540e2419b844a39d20bfc26f1a49043e07c817f05a603ec036823b2652043c8f9819b0966074409e91f123de09346578293062a339468c88b91a4e144438591412fbd09360cd82bf05260bc418a824d153e1b544538347068a0abc55a8a550d7620b2126d6bb0efa1ecc161824d116d0afe1788a8f2d76464c3df8293062a32644c28cad04de07e4655429382860c620cdc2f1138a0a4a087c2d300da08ec99481d101f605fc07c82f12572043c0cd80190d960a4c0a183192e922092149c8070a36218c2929597246d08ee07d85c30b8208ea11ac35106ae32ba0cdc0f905e2043c07184bf0a32149c4038863246e1df43d989c5058504f6169806d03ae5a8c81380fb26e6611207dc2d3022503ae043808f00ca0ff205dc0bb0a661c44469800529da221407580b92e8d03ae46985332c0e173435986af046a21944358757136e15ac26c40bb8b320e0440e40b9931a234c39c88bf069614941b18705025622b4a769607110a17341b2852b046a21944359193231e26dc49686190ee21f84a7a813d28b2550c26c83ad0bae02ec05c80fb0b4a1b3403f846503360f94285830701d61724357875106261fa42f78330846b50bc40e420f820a199c02c41ef8daa0d7438282f704ea463c3d782350dda1cbc15f88d303de519a0a6c8c1029a0bb20fcc7371be1073e4f4837e830324dc420412d825a1b8a082c1050289027e04f834082b710341f34105830200c408287390ad904160c081050ad904be1308642820b024c01896bf03021b8c3fc81810f6a00c4c2d8105014a200a082c1810062616caa7815b0e864eb4082812d84aa234a082d85b0e160d9c1a081ef03f202d40128549101a0d2413086d5020a1e942c88842820b0d7438282f504ea463c3d786ed1ade0afc271812d025e041439a874d1bb1056eaa786a7291217fc1a482f504ea00c4385814101d2545414987a50f561eb43d7879b0eea098434a825511a60d9c1a0854903de1c141ae819b0daa083c37688071ade0afc0ad85dd020a1a446d14181806214e40a2851d09c2073c049831b0b3e149491b877d0f6604041ac86d5030212722cfc8850c8a220c420959101de1df43b896e28637024c0e784e130b65afca4485ff0b3e221412a86f6839f024cb5f94890c5217fcaa781cf05e21384c2d831b0d8a5cf434d83630a4a167c441884101de23bc47b88e301f2197c2959667118d167e1b18525246e0d6436a877b0f021d543bc87330fda21ec05296090e6a2254324966689c3167cb5f8367039e0bc4426851f01261bec49782750692138416d87a50b22206a2cfc5332d7e248229cc539028915c6a7686fa8a7300c439c851d8a6a53b442d42db86b604ac37681ef166900c60a2809306fe14e42b882db01de00c224cc30906fd0b6e049837f01de14e4049837f0d6a5b8c3b6877710be1d7c2b580990a3a26dc3d340318f4e0b6ca76803085b717cc3d3852501260dfc44494730b3e02f4af593f31e861dec3be86d10d9a19343fe87710eae12640cd866d0aea0b6a4c3c33b253d2536bfe894d13523c32318c631130d227e2aa889e93d31acc35a8d5293cf1de4a2287548d831a0c39f46a986120c3435b41b38d8206cc35443078d660c1c38b49e393aa4f0cacc49d78d6e03bc31d49d1ab921b7a17ec50d081e0bf24e7c83b24210c3e1878cdc92bf257c7538f09079a3c4a4e6d02920e6047476b48b7a8da339214fd0f9053e406a07ec72723c203f445b49cb8a0a1acc2b249c58a361b5443149b58c5627f417049b187720c0248ec91d11aa0984357491d84aa24724d7c7050e0614d24d6c131179e1e32474c63511d126ae1888db28303060435b41c78bc258842f241bba0b63cac08c901e835b06ec85d81ad211106ee0e381bb20c926a61e98f20934f000c86097791dc525361ef894c93030c2c4da484b855e09e418e453da172433424b903289db13b44c0884b0a7921ce1e283bd09a1202e07181108cd31b64334465da1ba43ac2118f708aff3cb4bf744ed930213b41ed83cd1e1d13b678283d5221909ae184823280f715fc03d814319d501ee695830b139a32dc6a08357236a34fc55f852500f609ac1bf407b86ae0c2c07783432ed61ad49ef84ed0cba22cc3e186d100fa01ec3ab98130e0109ae55f825b185a1c2c14891a704d62d42311c357281621e440586230a421b4c439811b289d269618586d310fb0d5c43e4999861226624d0c48101ed1f9e3f3876119fd266ebfc89ea91630bfc45849998a421b4c49a48b18daa0d7435884fb27a2) (q (ReplayFast.packedGroup 6 0x2e9a280c5452912159428085528acb19fc3b44553818a22742a2895e8a73016ca62451d84da096460a451b861e469c2ab45198616049a289c8910549071e0e383f88a0b079410b896c89e7170c2db82a689e307949a182ea87f30fe420380c489db03142f283f8867f0cfc335920689d71514bb944e18236047475b4233885e08ca212c4252bf513664a480c4896f044c3e744a7a4fe256c2ef44878a1e024a21fc58f24a51086133826d0d55000623a87f30fea0004a86440d817622fa202c2610ef110061aa88b287cf1ac43598c82871b24641d5437594a62ecc4778ba886b343bc7ba80d11df50d46315835105c10c5637583150fce098c318435188fa5bc21a4cf0701aa446218dc0d5019e3daa18ad0ef01aa3bea187c30d13010c1e2fc82f7819a034c79b42f5880a253406242c386ae08da15fc65d1ece10847b542a7880213b40624297afca03120abc69d02ad08ee1c680c4846f1484369944e840b0dd41a0417f86ba159a00ec3090da6148400e415f86ba0c6a09ec8472831043e12e8030818b043c0a18807027a043c0628031100e146cb2884d928e6057a062c0c502fe136412a97d9096d05fe403817f027b04f4a76851a82ff043c0bf880728e6146a0bfc0c50bd605fc2f5825909b105fe00d8261096d057e13685ea821f05fc0628441174a043c1338ce0821f05fc3d080c508822e9454f814719c6339446488652df23372062c23b02fe339406280992c0e2a7a062c23b018a05fc102815f19c23394605810f19c6503412a8ba4821f05fc11d8cdb0a16057c67082050a5203146058255174a2a7c0879591017a1dec9f98f4319ba23b48cb86cb0c921ac438985ff0d16151418180ad014e54744df84f2818b081411d815f02fe3384153865f19ca336c2888a9f0a4a0d8c15f873723c250649aa862919ba1344062813d10ce04044e3885313223164074807500fa0aac35d8141165a0644209928f0ba60a5a062c17f19ba4784314861d0e160d8c292865f018a3164a5286c5061203bc11b847f11ee03e42de8a02818b1c2c0bf82ab0d92026c0cc86e501f2031448382f1165a01f44c842bf82fe339454f8525054e2e946719445021e219446c8766854f05fc672829b021d08ee0a1820582fe1e8410284d906ce201c28988950476142c15384b703e61c8c28d42a781261c444e5871b10ca464c8c783150a3508ee0bf87a102be00c42b281050e725afcba38307096d08160af80310a26081412a84b6840b05fc3d08807112a5afc2b2850b0eb2146a0afc15f0126057c2828513040a05fc3d088070c16183c2b284b70a360d64b28813d09b20d9438f966c840b057c289866700b211ac42286b509aa250a0afc14302fe473c102823b02fe2a7c153802b02be0afc1618c59234e04f408082f50c9212ec67242f582fe116c1e2805d2cfa3392161c17f19b6338c285834b0586116c1e28cdd12960172161c17f0c9223ac67242bf82be08ec0bf8cdb19c60a9c15f8c590586617c9ae896e858714a40158511014622f43f884092b7e49ac906845c857f08ec0bf8cdb19c62a7c1538529005614444d691a730be04f405188bd19ca58f4243877b2b7e1fb4204861082bf057c11d817f19b6338c3338a9f054e0e44294802b0a2202dc06082bf30be028c45e82c318b2466caf342c3aeca1fc44328409232656fca5b805c857f08ec0bf8ce3054e1e3462c8cdd0b2a04f40be826d16590a9e0bf82f48477057c0bf873b19b6339410286670a8a2a7c087846b2c0e594444e8cdd002a302c4a191110d6a122462c9015052226b404780c1021a065cbab420582be05fc102873b19ca336c3078ba508d6151454f810f2ca2302cbc28b2d011e01f478a4205828605fc66d860b19c5057e0bf814319b6057c2ff860b2912338a0afc17f02862a7c672823b02fe050c54f820519ca0d8c15f866706d20b0ca7a96bb2a6e02dc07c801502be4c7c33182a682bf0da4a44954f0b1a1c2c17b81f31d86129c0af42f78bee1902161c14302fe0afc161864904da2cb4bc182f485871e0443d817f02862a7ca2c8ce4857f05fc8e74205828605fc66d846b0cce05fc6718cdd0d6225520bfc17f040a096c612417f84c608145df8205057e31c4102817f1a4e0e0468c42bf840a07cc01586c9027a05fc69388b91a3105fe102817f2c99081613182bf040a295215fc2c304b6081415f42c3858608148d882630ae604f4102826f1776197c16191b104d2242c574420585ee0b0c55a820518de00ac12d8c23234e08ea17bd64d05ee02cc187949b0ec50c3e17b820504de31b400d825b17dd0bde10282f706920bdc1a3830f027a15cc1348a3c861f0db417b802b234e600a17bc1a7061e0d1c10282f706a204f217bc205040209bc12d82f686a315cc53e434984d22c42198c6330d1d08161a182c304de0cc46918ab50a4a096c1028c23053604f2198c381155e0d0c137852504b6081460e813d05363452161c2c3068a09bc1988ab32c9a503452a4331858659341a183450e1609bca76825b027a0cc4a068b8716ee0a441348ae886632eec1bf91a718410b0e137835706622acc29294ed04b604f4610830b06de23f443e93f10f7e03e43658649232655bc05b8f5705850cc6b26940d0662098c52a433186da0cc411a801486635934292850f0e6e1c2c1ab83310556) (ReplayFast.packedGroup 6 0xac459c983d002a07e403f808f0e6e051c59784650c990ac62ea815b04c201f45d88375002a07e40478147064e154c23285f4844b08940668791229d08967f68fa9092e3f6a012c2b1063a0c3c18a861b0aca0094b2596850662005437582251faa03348774025862a159430d830f063a0ac4313802510620cc400a86eb044a43ba198c529099626c218ac145062a4864187831d056218c40609615063604c427781130996439a18ac31d00490bde0698f94844b19a41348760836b04c404841758c2a0bf421d818282c3034c7b64025861e033406982b1044a00947e8894f1ed9009606983fb07ee0fc40ba82f71ece3da47b796e100be4b342ba8025006e3d4c79f8675106e477c3c3839b01de05820bac3f107ee0fec066894f006a1e747e58fcd1fa605d402485a10cf615d47e181b52ab20f2a112c0d51de6035411281448563023c18782b100fe189c0a2831d1aee0c6c77893911dda0f641e68ef31dea3bbc2a0847310b90ac60a282b10baa15940f9830f011e067c059831a8563023c31382b106621434187831d0d220c5418d8527086e0f0c1a842b18662023c286830f0cda18ac317831d062a0c6c2939309086e53e41a8855d0d7e04c41a482b10bdd19b618e808f0a1a0c3c18d80af0cda19cc347469996621ac459c466da1324bea198c30f011e0cc418b86331132189c286869100fe3bc43368eee8d23114cc2a86888cdb0f4c1e68ef521323bb2198c08f0c4e0cc43368fb308a619ce2a282f48cdb0cc418e868304be178c2da818286630cc4c3885b10bc60c7412f464d8e5a17d459845cf8b9e09bc1348a468c6305143138fcf018e3dac098906721ce15144c944e189c23b12307c43d0c1d189e18e830f07391876b5390968c2303340638f828c1f1a141fc45f99fbe3f6c1e98fe88b9f173c55345f78df61acc29a45f584763c021a4c3490bea03541e891328beb3c441e68f1c836303540d845f38e3a50da2f7c39904d226e22f5c6a10dcd158e2b1825b04d22c0a2b2c9f90ac91036206849c8bc300c435c826711a9073e0e7826f1371175e36c86d319ad17562ea826904da09845d745d58baa099c1378ae68bab1f5459b45cf84da28ea2e5c0650f3914e62d7853885a70b4c70c45c98d32024c36243e5a47a1fdc1f242fb97962f041ab830b236a2f2444e82fb0b922e2413486ff15d6295ca76829117310bee03a807f05f621ec3c080cb29ea295a17dc6df05f61b845e145c9868625ca2e0d03b21c6125c87b45bb87f2011404840eb81d60fe22d5d3871f4653e48f145a5a85e18ea2cfc4cb0772425a2ccc8430b2a050c55145958b2a166455c826304b6296400d8a6c8b330c2c2cb88430836098c12d8a5914da50340be893b15962a4c28588fb0d4e11bc196839102ca20920fcc4cb03f1165e520859704d22a8a2cbca410b2e098452c45979482165c4218a4104b21d24536459784da2b222cac26f159116462dd98308b0720542a495710a650ece11181870f2e1f641d945738d3223ca2b3cd0719f60dfc553888b194115962b2851d11c9159628e8b368ac7303c12c8b3087970f2c2e7439b87960e6a23ac3cb248d0ece1e583b287cb0f2c23a40c587ca03121f0c3e101890f761ee80c487270e4c062446588ca0312238c47101890f6e1ed80c487b30f64062407980f203121ebc3d701890f561ea80c487a70f4c06243d187a203121e7c3cf01890f361e680c487bf0f7c062455f8b9203122acc5cb018900061e980008a770d9c31345138a5626d2282d3911335126e33f849a841716dc1054487890e1caa271c47d0f95131e23e86ac89730bd415384cb074507be033948282ff05fc26b84e30e2e07bc43244b383e60d9c1a0407f80fe0312010c0210cc21ac428483210ffe21ac38b443b890619aa152c4b3097210e2048c2a50a25011e023843b0146456c1f4809103a2439c06a8504808f456c1f48597098e011cbef44e1819a3aaa023c04708750c6e18d94988877456c2cb84c707d24322023c0470b2e10ec1d542a589c20a9221dc071008e025c011805722b60fa404881d10b2e131c21d813109c21404152450580ae011c8ad83e9012207442cb84c700e20e74750809700460eac21d85010262144a280c0e322810f262a0847286b30a9c229868c816311cc1e440778a1e1514385807707de179c2688473083901de2a2954f2912050c28788af0a761c2c28083cb09960fec2b280b10baa01dc32093b50ac617d42af84fc80ef050c00a94890bfe553c2878625132e224c2ac869b0d3a01dc0f9893b01fa0da418c89bb02260d64098850501ce063c47f435986b20c6c0c4c6071d8101de28794890c4a224c0d385670b22143ca4486250ab2224c100889d028615cc098821501fa251400a882f252201a41b582b300ee06248ff9001023240d20c4c0d5226901de03b85830b2a16b40c487930f0e035400195072211165606a90b68b0747fc2d58497205e3fd41d990250b061f5a2b3d54f0ace52222c8c2170ae7617c2b5ca2b12dd159e2b594d91e3e034c2b98499012a159a2b9c39d2f323a822b5c1a7012a3cbc7758fbf1e25159e3398f2e8163005435385e111965374a5295a72b3202c228ec2690a3902c6c1e80b106ae27e428d82368acb17442ee82ab0aae0c7c77e80d521e1154e2a98aeb04c62cba2a9c26104d2))))) (q (q (q (ReplayFast.packedGroup 6 0x22120a9c3630a4a1cec049870b071212743579607062602640a9881d11f203bc0ca86e5283e23da210c73b0e7200c413385e108421b8c28f947309dd0e5e35483090df61ed4273965128e6127204ec09d012e478a1bdc81f0a5233e41bd8c0f0cbe0e5c432860d19ce5c6405b960d004e33c2306d44517520a6ca768c9c872f207c8c7815b30ae33c21bdc81f0a520d8411180bd2b221dec3c0860d232e21ec67a862719ee615c1bd8f4319e2339c324850d072d189e28787370a8d0dee2929857283a142c6788c9d0f920dec62e846504f201fc2b18fdf1e2a0c44ad093788c1b1e0443d945a89db207ca068cf50b32241444e8cf906c61834b288c0f0a8a581ca768cf1193a0be4bc2808f09d9183640f850f281a33d42cc8cf9115607cc38594ed193a0da48d380fc8bb7120470c45a984b609bc62545718a5e0c0c17d455389321f6c2ef44998bca01348e241d98b9a0762243c48700fe3c4a243d0e5090e404c08d904d00c24ccc7c080d3226d121e01b9379084f3f7409880c71f010d261ad9526823304647a540bb86921b7a05cc6670a66127405c974701760412205c1031d8d0ede080978c87670404322415d8aee057216bc64702a50b5695788e10902185452181410e810ae6265935485174ccc20541ff83fe56049134289a5be60140fb420d8aa6013493f41f183b6091a02dc0970b5e016c1d980c282c711c4318404d82c6013431390f10b16013431381630b0e619c2c4911b0b0a45742ec81f112ee0a248ea80030516083415c931d1f190a2e2ec85870b0a162c313804d02c607c42c48977051247544fa89bb093209740be826f17d90a268ea95312d8e4574c3382b883e3058c2ec805882c70edc0b186270b0a15148a441638bb64bf42c5862700060b5c2c385db0b120a241db858512ee07c42ec804d229a0a2c88887410056058c37a914f03960b54ae1896a82c7183430586b102c50ede2ec81f10e7d0b5e026862721cd0836213820d05f50a2602686270bb20a2416b90e68513176401885850b0e0a241bf84871c990a262ec85870b0a16242c586270062000c4bb828b051201ec88c9017084e04c47c542d78a8a00c20ecc2d7223503c685e83d11dd503661c3924080f33bcc86c83d121c5014e02d94ea809b07640f186270b1616242c285db034e000c2b8805300f219746f987850f8e490c02680f11e163b8c06c864d277a378c159822310623aba026cf0121664424026932d076d01e602980790c4e078c2c492bb0b523c048058119208916a602992bb01b203c62ed807e81b3014c03c858b0c4e078c2c48571000616142c381a71e323c7475a8ec51be60a3c24480d90f161dac07840538b16189c0f185890ae2000c0ec85850bb615540d38f150cca42fc8a48df30f0a1f1c2d4914b08a63f7c0298707056616b4427914e8ccb444478a83d1225901e6332858b0c4e000c0d381e30b1215c42ed85850cba37cc3c2924309aa01e4268465d8cba445203cc49503b2078c31385890bb601e47858ee300b60eda03cc4950bb6189c0f1858903b201e41db8545226d129625293348ccb189c17885db075a03a42e3807f018a1f94094465da2620f4478c464d87a23ffc771462f8d6627ca313c6270bb2176c317863188ca01ea317c5850b121764313897700610bee17d8ba68c4f176c23843b7876e16bc77183d12165186e425831e8beb17bc77e90f107aa0f7c872932721f917ce2fa85f307b60f6477a45f5a1ae3bc41ee90e88be73bb41ef90da8bdf3bf487083db21e1175e2a283f88b9b17341e683d51e11173678983db221d15ee1ff8b7b05e911b6529846d154d027e04f84fc8ab7156c8f045718006613c0198f00884b175c4c442bf8cba109415f441f9e2a107c79145538d061792239c07f024d111e359844688775224b56814506e700c423983730876099c01886e30a3e51cc210443b806210ec13384ef8dee53b428f44e7910615c43da418181de0602239c37329125ab42f043738a2e0dcc880814486e7051404994892f961a9c239849d11a614ccb0383090a4a0d8ca7685cd110a20744e494a501de199447b944f01f21b2c273969b00d20dca273c8212abd11cea4497cb2c3607cc049870b06ce12cc2f9869d124e19acaa481bc82ff1b54359834b02fd10ee13386e2886f09b412e82670d2a234c48a86e285af3c7c1e8913683670b5c0d9419b8cf2066a202c1f306d2469c01f439b8b1e07da1a4d1972b910cc60c9801e862b1a5413086e2860b234c12c86948563101435b416182c2439a0fcc36903e6595a0adc527232622eca7a409b83f2026c38197cd025617540ad8b75004a0ac4130807d17660d8c2928ba90a120c540138015020654dc23c877d0f062644273877105e20c142048123170a16ac074934c862b0ac413081f917525f340ad8bb306c601f42ea8b750aa6197c18a837505f2005218ac08f08ca08ec4e78f00856307e4598815b2f9a07e459d809b0e22581c00a85270a4a0d8c573834d004a2dd41b485d527ca21944359193231e5dd43f094f5119a1cc441580cb019a5c6449683b90af62cbc11d83e083f3026cbe6826304d20d5418591b515d9026ebe685d502b62dd401282b104c609a457b8af50e6e0c2cb03801503f2023c03f8efd13220c7c07c809b05550ac61588b3104c22ea2158c5d502b6) (q (ReplayFast.packedGroup 6 0x33c37b8667020a5be442040af80b2199c08281450126139c1a580af000a09d408b80e0823b0e14add9734821f15b4076c0310289033e0a2803100b2024cbec80cf0f6a200c2b695c910d61dc404981450f6a0c24002812901de1662067c0cf00b2051408e803101260a6c20680bd026603b47a193f30c920484369809881db04cc02c811d021e17740768145019e0c4c14d97d90062024c29a85370bee0c241a5850b00d20c1c38b808310ca2d948c985828267016408e810f0bba03b40a280cf0062024c14d840d017a5d1c18988f106ca5ddc594969b247217fc3408959023e181404c8709032a54dc175877b0d96465c9f9944d0a69043e0768059028a033c08e831305365f640028133300e4de4087853706121194778410f819e01640a2829b2eee601c9bc81350062024c20680bd27e61b2c26a810f219104d60a2800501321c24269840a826701640a280cf0062024c14d840d017a04740998f430c9208b422d812110c2134c7e3413381da01640a280cf0062024c14d840d017a047418997d90a6e0c242328fce82430514067803100b2024c48682d7082503b602c8145019e00c4049829b081a02f408e83132fb2001437d87290eaa3d0c9f988b52c1a19244328099121a047c23280ed01460484757822b25d6018c145412188ca142cc039379074e0c6cbd386f52991047e295960b0772177459492a8823b01640a280cf012600c414d840d2fb2047412c85fd0c7a22d443286b72b92190a08ec059019e0a6c182410f94865f7a07fd269129e0862067c0590cce04140a2809309ce5f6407f810f019e051402c8667020a024c27397d9021e09d41a58005015e045e08081170eda0604090411782021c443818093028a04e4206836705b5043e0a280590cce041404984e70ff221bc426850b0f9221948c995910f6e221207fc0590cce041407087f910de213428584490f91038602c8667020a05140678229111a1ec426b93ec81bb024c0578145092a2404089814b0dd62292067c17f0a91016602c874700621cfa002c005006201740a1807d019e1a54291864301261adc08780cb02761dec3fe85310c75033e06e800501c2044c067813101c9033e00280e10226043c06a80cf1e91038606e80e1023e03fc09880d5202903fe08f810f01ba03fc0998117019e3d2a07fc0cf1e810386189807506360c4c0a180ff012603740028075006204d40658fd1105e0384125817c822f037400281171cb204da07fc0dd00ea03fa087c0dd0286001403e803100ba01d407c811d1202246c18980ff836a5f5a070c387105e4a3c0c6840f1f6a079206ec143000a133a057c30905fe220a034c1ed073a0c6c594821725d24a42002c005028600c404989090c8e06c2002c005028600c405b80930d5201f434a86b70c8618ec0779771285e0614195813f10c900160a1809301ba01d426a80e1000a14540348131081e0f8c8df887f01fe2542034c515026e02bc034400581c2050c06e84d5000a1774933814300ea08f441992f2800b050c018800481c3050c049803101ba135403a9807145610341dc8069021e17741538833075608f448c40698a2a01a4ad7840f07c63ed47d781e503d20ddc2ee805881bb00c40a1807d01ba190c04986b701c21a5405b863d29ea1dec8cb85a481bb050c049807f01c2037403a831300d2054c0ab81c5031a601c29583b9134227920e2c1e503d6010ca004157862601d4072810d21924a44947818d2e81054e03a80dd01c201fc0a1809300d200c40be9807077215ea034c31300d202ccad78a2b099a14ea034c5150626054c4628137046202bc034947d1651054e0a9804300ae26840e24153862607940c68a2a822f01d4c1340dd81c2037403f8075022e039495c81fc822f01fc0a183b90a56024c09889d312f21824240847f0b4e215437440e580ea0354c0d40e180ea5f7a06ec0dd01c201fc29583b907c6197c418830081c3050c03a803100b201fc1f186c12ed1037649c807e8063145c01887270286016404994890b1a1b14a5285c901c2054c06e8711041e5d1cc2d836506f209dc08b870b0bf61aa432f868d0ade4b0c11c815701f2278c34a89b70eda03920a9c03102861c441079747127a18f2072c0930962275c09240e181ba050c049803100b21c4410797472912145c393858d0e16616c08b889d099e529436283f92fbe1a6cb5e92c281bb00c428b8143044d00c628b870b0e76024c0a9803104460d9c21d871d084218dc25981f301820374a8b88bd0cfa0a0c07280e111f219ac12381912dae16dc4a785bd133e026431e96070d290376049814101ba259a018c73b0e7200c4109871d06e5084e28b872b0e76024c39c80310712054cbbb8397086e13c403484ef00ce0ddc31b873b01261ce438582130976081410a831a8427024c10b821312ce0502277c377300e2ca427744f1aeee601c47f44efa80e267c34a863d2ca21aba25dc1e5065213c44d944378e76024c0a99777300e017c47f43898e721cec2f041538e761ce4018815306e709741b941538e3a108431b873b0e7200c4049870b04da09741c48437072e054a21bc7b5086e0ece3fc85990d6a03bc0af43898a6618f41c8928b096637d424e82830cd5054e39d815307120d9c1c8928b1bea07cc324866b09765dec1d9849d9276063c0114389a9da) (ReplayFast.packedGroup 6 0x35e00283191376617c10b85450d1e191c0e7903f21da43fc33c893e811724ec019802f006e02bc9bc80892482092403280d72b5e022c18c80da81bf208c4a085a3030e1e4c3c3950702ba403c147912a81b700142a28969090e0f4c4c940d7802624ec07b4033806e02bc4dd803281170ed424d955a806700140178037015e1444082893b0066022cb4c806101b60224c2f95af26aa0ee405d83fd0bba1d0205dd3611066556a045c033020a24ec3ef89a1000a617c0198037020a24ec14284810356185403286bc806700140f98037020a24ec1c8802f015e1444089808b00ca42141f680bb0112008c19c83bb022e092405b91410906037cc2f80d70c0a0d3c00a81a700ea0804070803281af249c0b540338146545c943811f01ae40ac019911c823f411c82a84891ff1035e00a85992a6e1dfc8c987810eca1efc43d80d702e219ec4c28566822f001429485110a8e07cc05d865f2335022e01b80af063202bc01b808a820b001401780af0a2258549aa832d0e81022e4dd80fc805f001401780371206041404580af0632045c0879699023e5f2c06d859d00c2022408e940d2e7a0b5208fc0052d32036c18c808b022e16740308089023a03e44dd940d0e3a0e6c16a86cb000a503408f852d09d9047e137882705e60dfa08ec97b0009045e002859d09960224009847b30be01dc2a285612911043e0028903020a022c293859d021e179c9bc84c4821f1674041800511fe0ee42ed408b800a149c2ce808f2c96021c26580650116215444e80ea820b001405783191376503407fc015015b1bac08980ad20820386309826f127d02b63f3826f084900be481802f015a001444e8077054d02b6002802f006e02bc18c89bb1206144407e80ad01c21b6c49d81e501fe0014293929530be085cbe5973d13b503fe00285db01ee024207ec01502261bac2e040e1800a503428880ad0db603f2056c89d01fd00be481889d000a00bc01b80af063226ec1008511015a166c2a885b50b7e0efc0f58015022613ac04888f521e606e44e686690aee410477d90af020e239a056c005005e00dc0578319281a144405680e1065224ec1c89355077a1b8401181130dd606d48dd89970e3a4a12070c0ad080e00ba056c02f006e02bc18c83ef03d600960578037004900be0028037015e0c644dd8903281a2274056802f0be502b644e8319137616d42f940a78cc6171201bc037014e19f420c40a7800a00dc33e836903e6240ca068511014e0384c2f82c7117a4be4033824f118602b2070c005006e029c481940d0a221bf407086db00ee03f644e81c681c3029c37e8037120607cc1b480ad800a144407e889d0bad029e00280af063e00dca06836903e61444175832f014e167407e85450b75029e01b870b080a001401b80af063e19f40f9836930be22f40fc800530be14440da854501f900de01b95af02fa07cc1b480a72e5e126c12340a7800a144401b95af02fa0b1c05381f9010d029e01b95af01c205f49c5800503e6617cad780a7015a086a07fc403052d03860f98369054e02eea818246815b05f41b481f329f21324123824501fe3804229858f054d00ce0199092806f07cc1b48959006e05f4bc191c30cd500de00281f306d2256415980af040203840568043006e011405d821f23fa191c18f8b170aae3f040dc8399215a41e486f8ef921f6168c49540eda3fa0012070c0af063e0da42029295067a0b9206ec6730009033e0f99409237502ee8e384f50c5a46ea057c1430009024e2f2804d0bbd023619981c9011901662ec874a80634e2c44383f8802f103c2958350800b005c067814500620c54002812f0de100160a280af00b200140678017123a197c04986a9017602dc066824925d6065cb0a8ef106ee107205dc1450062005c04986a9019e0ac448e80590176098431e86b306c608dca7a805d0ef6009c8cb94450bf902ee0a2803100b2033c28f86b306c608dca7a805d0ef6009c05d40b99d1e52fc22d4017828a0164067809301ba0d940768313002e038400281050172197ca398027031a52342fb851f0df614dc08e8309014a3dcc9628ef8820b051406e80e1002e0c4c1b280cf044602f40828921067614ac9f98f430d961924173857903fe20ac0ca8193082a60b2082c017017a0d7c1118059028a0374ba380e1025603b44d78365019e024c4ac810500560814139810f2b223d0c3bd8649022e047c378960f0e51047e8cb80cf0126279cb0789d0822f14543a9410f812614d437d83092ee2206a082c017017a088c02c814501ba038418980cf023e19247a1892081c303b402e809301c2041418486fa820b005c0a280dd01da024ca39840d017a5832070c01701da024c070840d2ae21df43b88145000a10aa070c017028a037407680590126197ca3988cf0a6a1bec3658292802f03740a28093021e1ed42a486b30612038440c84470a4226643af88d301f2005c42b40e181261ed408786b3019e016418480dd01c2200c013812c81c301640a280cf0dc6001418980ed06ca024c12a88d30cbe0634a46898f023a02fc4c390ed1df226fc042846481bb024c27380af07661522057c0590cce041438880dd00ba14ac04984e7019e02bc37b884d01c221948c9918f136e186449694f528b221bc1e283c3016e1924052846513ba1024c1640e180b2))) (q (ReplayFast.packedGroup 6 0x2b42124c47b0f9d091e0458f1e848b41441ec905a8453022c1144241812a58da0ddc1bb209908f607f8456847310ccbfc4237846e4b1c11c808b03fd08e625698310b221fac2a8812b0752002c384422d811608b41e683d9227d08a609f822922a908de9178799054d08c604581d883ff08dc0ff823107aa3caa11bd155226e0f5c78f423187a607fa116c13f221e0f4c893422b857e0bea114c3cf226d089e22a987d2699087e03289df241908560c8840f00da3cb4020421390521602107c49f02ad0106b1b815700820ea42aa85511001083601d932e841716d4090840f29ca4c9cab34205a276081479392df22460f348a74205a2760f4441d912283ff44fc1ef8f1283fb574c53141f9863e18e418e41ed802e06420f2d16d224a0f648a841d58b62024a0ddd049079a414206ec07512660f7c0dd40b180d602c205dc1d5011602ecbfc81c68177075406e85850d0a02ec253805f0515075604581d503ca0194999935d02590796bfc83f883ab16d4342809281bb022c04e89e101b9074604581d1060607540b680dc83a307940f681f9041a022c8a48925173601ec06f888103a107e60f681e50116027401d9379124907b60f2808b03da027401d81f901924de42fc41f99efe0f4c7c741ed82c6037c0f2808b25be06dc30880d300720784af78f3a83cb022c0e383af03ca058c06f81d083cb022c03f8f1483ab4b7c045807f083d0746297822105f5073e11d9110839713a40994035838e00d40e381c9a6f204d20e3c665038e3c0c1e68f0c838f19941ea83db221507163e282b5056e415a0dbc2210ae106c60d8809309ee2cf20d8c10f012612641d841a591b64c5403c80ce82b7463ca2c864902b5068e0f5804703d9066e87390d907b63bca0cbd14d1e4a0f6c890409d813a444488583d32239027604e912d079e451a04ec3cd07b244e2002c09d000906563138004832325dc002418f857200120c5c2d30009061e2d58004830b167c002415b82b600120bac1750009060e30e8004827b04f400241818792001203bc077000905fe8f1800482e354e4002416b897200120b4d26b0009055e17e800482a70be4002414b895200120a3c14700090516370800482871d24002413f97f6001209dc763000904e64768004826f060c002413590ea0012099d355000904be4648004825b617c002412baaae0012090d5550009045ea068004822b4a24002410f8a4e0012082c4cb000903fe294800481c31cdc00240df8e7a0012067c547000902ee2a18004815b150400240a18a7e0012048c511000901e6287800480db14340024069833606948aa4051800a4de401a83ed23f90126002850d0c6a2572021c005028e0974553403f84ba29a201bc80f09f900be002930708524262012c0050a2207cc0578025003600bcb0a803730be56bc16388bd007e0da413f834109f20b242ab80051c5a151471c403fa65215441d584f2806f006c0f981310432010c067402f88f60014012806300da02bc00d8197062e617c02481b4803700940f9818d007e5b5c38686a10682090411f801b2a22116a00dc025031e063401b803f2dae014449d80f7004a063c0c6802f006e00fcb6b805123de11fc00d893b107a1f7c09883f927624812028c00503e6617c45e81a32ef612f4120823f08b500fe002802f281a00940c7893b007e191c94288bd095500de0178025031a02bc01b920503aa07440e989bb00d100de012802f2662063c45e8005281a00dc01fc1910c0a556c0ea892709ea1a2201bc4830506191c352403387720ff2017c025031e063449d80af03e626ec18c8033005e13dc27c8341047e028424080fe805f00140578025031a06440c7893b005e1bac0e580372a22132c1d48089007d00de01281f300660634057893b031e064401796d70e1a0d0411f824108b60014012818d0dd6149c05780330632063c28884bd00f2151c3a081ab021e481410583f8805f001418c89bb006e044c8f7852730be56bc02884bf005e01e602383ed211e07b2017c3b9005d014600284cb248212b49c8803f81260a9a01bc0050a2203fc29384c309960224015809309fa07b420788330be500ce012818d015e0c644dd8191031e07cc19a833d050a0b64019878f07221272019c0051276617cad788bd05061ba407f85270986132c05d802f8112024c2f94025804a00dc057831900a200cc01781eb00f2177401f8601036d00fe0028037015e0c6401981eb00f217740f2805712760144288803f2cba151c2938112807f00bc0f9919b007d01e601b80af063200cc0f589bb00a200bc0f9807921f22d8c123919b0d0a02b203cc005006e014401980af063202440f295af075e144402b89bb036e2d8c12496e50a0201e206dcaa10c162a9a06bcecb0cee3b22028c005006600dc05781f313760c6406b95af0a8a014400285450632132c25b40d7806e02bc18c89bb006604c418d405180a217ba056c1312375022e2a28004809315143e74033800a00cc288808b011e5d7c2a2802f0c8e02bc26580152c2a017c02483fb07ee0fc401b964b062e080411180d7022a062c37580de81170014019802f006e02bc49d808b09960fc41fd89bb06320054089864703ce05a406b80db01ee1bac94285c507d602b206dc02f0c8e00dc08980af002a0c644dd80d701ee1bac94284f50159) (q (ReplayFast.packedGroup 6 0x5c65f382631a0d043e087810502e1062607495d6830f089c0f0934d26fe0baa0b6c08f016a078c0ed816d03aa06240c3839528ca535cb6c81d130c9061e05a8499031208140ea8187011e076c0f180d92d02026429e8feb038a36da0c4c0b503aa04da0c3c08f016a01340ed81e301b24714175416d81b2023c05a804d03c6154c089816d2096411c1e6904e82db04cc00a4151ac261462099c103020e2a34137824a816b08a404e40a18266028404783ad02a2134404e81e10306017c99980b509d21a0c33f81f1036d0546099816d014104ce05083ad01fe1b0c02f93790076093a050c3ad014204cc03680ff26ce103c33f844520ba0642099c133075a08c40e341339076028205ac3ad026602ec0e840a1875a134417a408d8a723ffa038c6d31022008408d93d0808f114404685b7034e054405c8187031201c49af8369008e02841f79221257600ac17480b12dbd011e0a8808d034e114405c818926be0da40cf8187264e01c406f8685008e0a6c05a419f817e52b205ac091016a155c13c87450c4102d60cd81a3077202d41c381b4831302340d3845102a202e4023845b2d8a06240e3829b2e1a43220c4c1510116061a0a8c08d008e11442db81a70d0619fc32f96332bb2068400380af0492114413c815105520eac098830d0345061e046804708a216dc0d3868b0b0a061c7f9811c830f02e40e5845b047a5b142c2829b00ee5c0a0a8c27924e1053e873808b21e104ae00a985b00b902ae045868c80d7062477d404186d207e2006c14f036602ac035812b000e0ef40c3800d078e05441e28040801b163c00641878aaa0ea2055c1ad029e069c0d99327037e0e7c1dd815102ae02ac24181bd07d2011c0dc95c706ee0734207851d0cd61b1c0c3909a8157053c0d981a7264e06fc0d680470372571c1bb83a10046067c055809a833f06cc0d6814f034e4c9c0df83a10046011c0dc95c706ee2f3c104857d033d08260d38b74839b06cc0d6814f034e03fc99381bf077605441d0839f0372011c207806d01be571c0ab831d039a48ec34f9285086208243198b74841306b406f81a701fe053c0d99327037e011c0dc95c7063a0e84207806d07760e7c0e6923b02a2055c34f92850862008c9be80ab16e9073617086530d1106fe01581b3029e103c07f806d037e3cb413f41bf808e069c0a781b3210e06e603292c08367053c03681a723f6172c0d981ad01160fe20d9c1a7029e16d4105414f834e04dc0a78191260606fa0a7c1ad011604d40d3921f026e06b40d382f50d06053a0d6c1a70242011c0d98137039a06e498181bf087e456c4d381ad04ea0f4c46e8ed8837304840d381cd09a206cc09a804700da4df40c8894f015e41748ad8947046e06e44d3831f0506055c25081f902625fda0e6c1b3026a0484023806d034e07349be8191129e0fd44ea41cd824206cc09b8047034e4c0c0df83f713a906fe09a806d23f6253c15341b38242069c4398047081e01b40df81cd25820fa40d98272839b04840d38873008e01b48fd82b30f3a56620dfc121008e069ca2081b302ae08241f789d482a311f41cf802a808f069c16c8e8f05b622840d3809b034e0b6403881512582170c105804701fe01b40df899f019d06fe0d382d900e2054496085c304163a3c207806d07d206fc796824282a3069c16c806d00e2170c10591fb058a103c0e681511e5a21841f8804701165b02162c79d07f107360c8858d0aaa069c16c82db00e2011c0e68019001602bc412831e839b069c03691fb05b2170c1058071081e1e740df898b02ad06fe0df82c5039a18fa105c20b204245ec2c2819085b7069c16c82db264e069c16d82d90b8601b40c891fb0b0a3fcc2c282e501fe01b4067860f29b90b969c282d885b7069c02382d900e201b422892c10f3a47ea023c2d9008e0aca16cc1351eba04da16bc1e3063d0b568c9846302b60262169c8ef0131071e1ff81c68593601c4ec418b820a062a132c26510610466c0d80d3023108969c0805d0f4608920f8c1e330ca5a041b3865f03e10afe1fc87eb05e90ace0c894f901d9090e4308135048604da158c5b501250a962b291a70ba90496092832b282908ae23f84d08413120426841d3894604420d1c221041208aa07dc0ff09f901561fc82f5034603ec15288de805b0fec1fb83f10562022c0168055018f034c7cc405581a63e0417f89bb034e199c2d08f7b0aea0f2c41b88350f0e1f1c9218fff00aa3d9479e818d03a628ac7b093ab1e8900b615882ff01160fc41fb83fb22aa3e3489b911b0b42069c3338575005a0f2c41b883523be1e1c3e384751ffe0294a83800303a65d3416f80c700360acc7e242b1820a155ca2087a32ebe00541fd808b02820ac493396848563191c1589107020611ba15cc08508cd0ade04182f4856b531ca6886e6856728ac09642b19e8e40e40648fa6852f486406741199e82046475241af9586201456041ad835a06ba149c06d26fa04dc3408120851f037c346422d845a1bd48b14285a28a458c1ea8f3285070a0c1ea83df1cb50a0e6c383d31afd06be0d78ed284ff01b402082778872508c11c800b000e15fa13ac3d5035909ce2bf815684c307fc929822884b3103c07f875d026d08b68959143079a4582028c065241a01440954229845a08a2127d33301d9092e49f8cc90202) (ReplayFast.packedGroup 6 0x3f2020c0df0aa2157407f81950062197c2e183bb07860f1c047802b07f2015c22680532fba0b2c020831c80af03fc9a382be808f521c3234039848e3c52018c0eb2fb202bc01880eb0302021c0359219011601bc04a89c1007202e400a810513be04e40ec403980de01ac0c28181010e00e4aec94bf00e6011c2c585e3020a015a039ce8f297e46e40ce805780ba01f408d84e0807301ac04580872b3203ac018806f012a2704035808b030a0604043858b07d63fcc2f1810500ba015c055972d0422564c10e82f105a20b3c01c8073016e01f40cf97d28157162c0968655043901be035808b0302021c03789d501720054082813909b101be035808b030a06040438e8f03420a9c003838b10664c1409c810500ba02e40e182f10c3603a41198597022a11e4283807d091901ae018808701fe0a5c34180eb07f21414018808701fe0a5c34182f508963a3c0758681138206140c09769077a017405c85ed063e486427e92f70072202c0fc4039a7ce4e249cf817302ce22f2018c181010e00e405780ab0296017405c803100af0c7418786eb022601f40354031810e00e40578185126202ac0c0814b00ba02e40188057032d00c618f804700de00c4096406f8ce2571a02bc0ff02960ef402b845d082e481c07592190302017405c80870df209e431082c7117a039c0d6806f059e08bc834406f90d201bc353834f2b8e171cbe995370efa1d5c1c141ada6965eea02bc0eb2432021cbbb9239105e4a4410c812d00ae00c4150947b2281065e164845a829703fc1dc89fb2c164aa40868830817360f4be9856304b623bc7aa8c4e815702e4055405b8206016a05cc03907de116c057808b01fe4aa40338181020a052c02e4039830a03ac01c80b901be1a2c31685e2817306b401c80b9030a03ac0c0808701fe0a5c2f193250176162c2c3822120d2065c09883990c365a5a0d6c039010e06b400bd2bb0116005a0d6c18500724c940438230807306b411b8038835b03ac04383f9074a0114c0392eb058d061604385510cb606b40c281af0786134415f41af85ea05ac26841ad8cb6154404395850c965a4a0c2c0ff0b6616d422b845b255213dcc0381ef25b613440e341838cb6157406f828f0d161744a63851304b1060608b80eb815e2dd2043c0eb2d0a021c04780af0222022c00a814b8002046e08197d2822b06bc55040eb81d6037c08e40eb822a0fb404783bd26a60fcc0759219058e026a08ad685011e021ca20818307fa46e407f86c302220654112889f03ed021ea20808f00c21e8c04383b9030a04143924111820a58d206ecd5504de33e206ac1310295031e0428083004502c61b1815281130da44d140638e1a120c0ab4053870e044408a979c809f013c029405f845e567a02dc08b0001014625680028073022c001402990660e6c11040038052005c047803903c2076c028935d00ca017c02d935d00be019489b911b0006431c7f39885040e04c47c6405b80b603347ec405b879a109a028c017011e00e40f180290002264c14f805100b6046c80983cd201d016e87283cd21c101460158065210a4ccc0c0817a8073005c0478029005602d4032808926ba4ccc01c81e5015a01444c9821f03ae113a028c029002e02d4032933300a20f640698f7a80a300a400b80b500ca4ccc06340298052005c978803b011e0fb4044937900c6016c0f18051016200ec9bc813102f5014600b803b07da164c02883a6816302c48459013217a3f748a180d5227d02c605883d31fce40648639161000603561099222816345fc7f890d12146407c2c085af2681016e00b803b0112018c047802911a2079a028c1c9002d00a600b83af00760fb40e44017805200ac00b85c703fe014478f83d91e12016c05684d12ff2277c343816280b7171c05881fe80a3171c01583dd07be446c02d8050816300ac02dc20f09a1005e000807f1e3e3cac00b85b50162016a00bc02909a201fc79580171e3e00a406a8f130056060420e40d5875a016e41d85cc802f01fc79580291e3e00ac00b85cd0b12035200bc02900fe3cac049802b00b6129400b40b18b6e16d42d9800d1dd63c4c14282bb092e023202dc06d0b6a016c25280b1268d005e2da806d0322103c33f80170eb9035609b815703aa08ac329405b856201b433f905d26f901463a780dc805301fc7944001a0a200a4000904903464162014c02900024124028905b07be0f4c766904d041a4162028c029000206b482440298002412401480510b12016c82683d520b2494c766405b80a200a400090491bee16d482c881300b619fc10a405b80a216d40009049005237dc82c84a5102601b413b868a80a300a4000904920b60f7c1e98ecd254e4132014c0012092068c09040018052016c036800107160f6c0dd8ecd0b6a01440f680928053035402d800107f60482000c0010cf6416a000c24520b6016c20d80011d9a00a41f2400180b6048402d841b20b609141f880012099016e02d9058835b016c07f80cf25be16240d6811480b7016c0d98ecd07be0f6c82d883b209106ce02d81b300ca4ccc0698f4e836741340dd83d325be416a02dcdf70346412406a83fb07e2416c826867b0002108c7a780cd1f56017c04b894f258a22f40d380c300b60094af3823f206d06b602287ba83470fdc82880d581aa3b320cfd70f296d)))) (q (q (ReplayFast.packedGroup 6 0x9e3f991628037001c1dc818a800f02bc03f801b0b8e001c2cc802706aa00ec185804719065d4c3e187570e021a9c1f3806b1aad011e003830b0b320d5405085c7001e04e46ab8347130a22cc3e180e90ee21d5c1db8701198a1a9c25a403b800e166400d803b00a2038404582d50f7e0c2ca76898504b630e40238cc28077001c2cc8685000603e41858990804f03fc00d802b000e1664048800f19f2581ca768015193a00ec3428297000603e425692e3094612bc4c8802704720254178822d03b2061c323403b800e166401d805180062144345403b81c2022c02a401b81fe001c2cc801b032a00ec344805100ab0dec67b405181fe192400d8195000e0c2c028852504b64fc41a3865f18710146003865f04b630ea01dc01b0056014498494232a46015401d805680a303fc048801b019e02ec04e80510fa203b202ac00f2612508ca91803b00aa046200dc08b09a2006c4898003095a02d200dc08b003501461fc808b09b1001e07f800701c2051c0ca806b291201dc2c6801a804f03fc0708195028e01dc03594890b1a134408b809102d6167414593792db2050409e847a8037134400184ad04c1001e07380b9015e001c028820100365be443291932a6e017409780270ca1006e02880070036039c0578d0911de01740138255182d0146003801b015e0144bec8bb080a3142435880070056006c073807f015e003c2208157176611dca7688ef017e04bc5ca805d170a1fec23f8279062206242474007800e006c05780fd19dd001e00d80e7015e23bc02e805110ca03f400388a282eb01e42ad413582ea04d2060c3690181061603682528307038c0e9402f87ea00ba0c0c00f0b9d04f6070813c82e701849334167820a265204ec3fd013900ce082803282b3003c90d4155ae9a003a0a9c1050c11050eb12800e82730384155412581220b1a08dc00f0bc902862e9800e8037098c12d80e7017201fc00787dd003603f40928971023625fc015807f170253b40508ba0824b003c4bf8d43185e0a444b1401b801e049400d897f17ed04964bf8b90823725fc5f440e781721664073811b04c6049208dc59901fa046c491891722b6110a092c97f14c1046e4bf8ac081fb106c075c23b08ca04e407e40e7815e166405c807f001e199c5558897155202fc53d80e714d203ac546831104f2093412a8a5312e22a8411d846501fb04fc0e740eb8a121ac417f84fb0daa226c42b885927a20bbc26e918f0ffa465c191848b0d2e1cbc8d4823b0726185a073c0af0b3202fc53d85090d6200ac00780a1151a0bfc45886d502be03e440482ef01d2294c096832d2aba24ec41f81aa8143003c0c68369120e136c06087cd09a2028406c8f0c817f142418480ef0f92469409440b9815e003c1a78321065602e42cc802b017e2aac554835d06c201c435893e5151a29a400a886b0f5203044f68a7a8183063426d831104f21184ad089be817f003c1ab896106a62b8418597b307021b2c4838a8a8173003c057836306aa0d6c651842f031a33e4684832b06420d3c35893e510d61dc43d480b901f2136c4f68c64817302bc03f800f024e048c178830901d20a8c632405182b624b404580508157076496d81fe814f0e04438859481375464007409588ca055c6734087861209ac081832102490076190801c80fb041411d40738da6453a035c0e12a9d01960e0929c80c31774007403981f20414001400799ce0d8c003815305a5001e0ac802b000e003ca768c9b04f20a4418895a1181a02f4ac88f4327e61dec32486cb232e00e400180bb05d2038419b8ced2a565be45d3403981fe024408689bf2552105c901400786c605640a9816300fe04e400380388023022c78a400780f65944606809105160044009800700ca0a3404980b480bf0184145405384fa068a023c3552ea609a4640829116b501060818000807b003c0fb838d1066001c5b04031a8821e8a011c091113e138a00bc0912fba10d491d400f806203fc32f800f002e5c649b3840f017e030401384d110fe0fa41dd80230322018c17040178062197c00b803d0cde47aa01ec031002e02fc060803d006207cc0a18117001e197c048829b004a0c7412f878d2d66022c434868b2b4e011a01ec00f0116499c01840178062197c01e80170d1900f6045800e802f003c018865f256200f422d83ef002d00f60078031015e030405f803d015e00c4007808b00ee030405f865f063a0c7c1b482790f1a01bc02f82af25b21a2a01ec0410aae0c3c13c878d00de00f47dc4041a562022cbd58efd0bea04c49478693020a0e1a007c0310cbe01ac007953f259a1e74902400f80d601cc08e8053001e13fc05d400f80a600c4035811d01be03fc0ca865f2c364ba402096a708ae071cad480bf266e1624007815526965eec0124041823a037c018865f143a146c02093270772178c0cd955d063d01ce018865f01fe3ecc3198191264e4d9a029c11d00d6014c34280df00620a6c18e8113036a46ea029c0310cbe014c7d9868907f202ec1de8391004a4d84037c0910c41014e018865f00a501ae08e80df0135015e1c38118808303fc0ca803100820a5c0a18182808300c432f80ff008217442da808f26ce20ec0e340418062197c02085bf00a70bd422d84c1011d010606f80310cbe03fc02080a708ae066499b831d061e) (q (ReplayFast.packedGroup 6 0x464c0ad84630029007e08988090001006e1c58033047500668d3802480270c2c161400f81fe0014082816502de059c0d281312fee131a005c23b027e4442004c5c700661562003c10f00050016009801b000a001c131801e800b006400d801300160d1c00280090132022c00782f1062225f43758113153a041c390401f8032004c0058347001207f404c4007800e018400781650136021404180f306f90066009800b068e006200dc01300160d1c0048099046a004c00583470012026400d897d014e2a2a00dc30b0025002e00280e10036002404c800b192e004c4388ae08037002c0098005001202640708edb2c0e2a22005c01300360d5c00480990a42003c18582350da6581ca2783230d4e5d6400f8311096a04c4005401f800a038454d401b80260014004809901c2003c1858ae110720d54a9b897d01d21df4191899d13561ecc1664019801208d404c4013800a002404c80e101be004c3518d0880270064bec801304460014004809901be006c5558cef085e55c4285877b0efa1ff48cb87b30eae1f24632801f01d2198467c401f8032003c0b280050012026406f89ab029a328a00dc01900260014004809901be003cb3c83612c0e1b7443b8879154229ec8cb87b30eae142c0b2801b0bfe050c09889ab029a2a3200dc019000a002404c80df000e018400787190e260c8c35382ed04060c445464019800a002404c80df06ea001400480990026038406f80191a122aac1a695710ef6465c9f28cf880330014004809901be0384b038aa9069a01c42cc40138026006400280090132037c1ba8009000a022c06f800700c2003c0d3866705361bac3f3916b04e21e7c3c3801b050e05940ae909e8037002437580050116037c4dd831921ed006600380610032197c974801f01fe001c03080050116080446b80090132038406f801b1a1233bca2280a510ca3e0c5559193019a52da00fc0ff000e0184974865f2e32103c9b3862b0c3e0eec0de806310fe185200dc0ff000a002404c86d301160384003806111ae0ad417b80728033080400280090132038406f8c192f62305c0388c0e80270014004809901be3064b038a688017001c030800501163e4c0699296801303fc004800b000a022c00383b9060220c4132865f081e0062004c00b0012004c04b80050116001c03083b92ed200cc1498029000a037c00397cf0162194200cc0050116001c03083fd05120bd2009c0130185002600380090902042c0a94009801e063400580130c2a0014045800700c2003c004808507f248240f44013800a022c0038061001e0f0415b400b80161ee4003400b800a022c0038061001e0ee4bb481110066052c47081691272280420b80c7137e20f4427400580a2002c0038091031e00140308117028e227416e80650259002e0058005000e02440c78113105e0184007801302620b744d58155083a191ca8b87a3254a4a14346800f00b2194a009c091000e063c002882f02f5002e07f8005000e02440c7882f019e03fc0488007081e4d1c36186590776195c011891107d24a141708190800b03fc0028007003e002c1c6801300320184346811d015a006c0578099005a1c2c08b806b0e861a9c096806f01d200dc2258173054e01d401382f1046604a42cc876f08f21ff4247850705f6098c550402781d202bc0238026805b007c0098019023a001c01e81730076030c03780af000e25bc0168306807b00f401dc00f000a007c3a18059015e04c400380610d1a194c01d848324c900f60028007003e002c1c68061007a0d64571403d815e007c009801900de0c64178801b013200140038155001e01d40eb8041056a00f40449776808302bc007817d025a03a411981290b3211bc08a876f0a0e59da01ec01b013202bc002800702aa003c15a888f025a03a4013c2332f9d007e00d801f00a2026405780412f9d007e013800702aa0184007801f117a085c198401f801e0164013800700c2243c3468155003604b4025801f007a15cc2dc85eb02ca1f4a025c12d001e009c028819300960c440eb8a2b15c5012e096800f004e5d1c028811d009628ac02383068097001c030800f2a320a040b2837c808f001c016856a803f001c030800f05d60c4401e812d2a2e007c45e403d800e018400782b901ed009e0138117015e00ee00d805d0076000408381030c262a6c2cc830b2f6500ee00d805d0c0e0002013c051000a001c0aa8061121e1a3408e801b001e009c02e94c7302a4a4cb7a858f05e200ec0f4807507e2031c20b8169016e067c05797ce8077001c030803a804f0144002800700c21a340aa8629007a009c01dc5e91ebe0a9a013c051004e0dac003815500c21a34007837105be196c09c4027800e055402880610d1a0474056801b015e03fc385800700c2003c035802705be079c0f586bb053a031c242809e804f01ac3858319053225941a08fad0281001607f8055008e0eb400d812b001e095c20d800700c2243c346811d015a199c361803b000a0fdc02980011046012c24b8026800b001c030800f054e00140634055801e095c00380610d1a018c3294047808e001c030868d08a604741f8841c80a305cc0034047800e01840078257121e1a3408e80ad0076451407f800700c244fc00782570d1a0474056840f0ca648ec3799142807703fc2dc840f09c5) (ReplayFast.packedGroup 6 0x141c075826f00060144311818f0131008e0018aa100962aac283846b151a0bfc36a835d02be13eca2780e910b2137c454401daa9e1aeca44858d0e161b2400c80a70351004e0018097000600fc02540118022004c13780468027000c008800b113a1664009835704de0142009c0030d6a0d0c18587dd06de01d403f87c1028a1ff400a84690026141c56140118006166453d86b501de0c240058aa1009611ac283889d155603ac0068015003a0e3a006c1050066051416b90e68017002c00189050139002e03880030e16103c0218a690016012443f80fb030a04d403180a105c500160c08003800a000c011840f00221254006802b253a0ef40338168805704c40748103000200ac04594b7209e3d2c3be80d12db9003609680232b5e02bc008826f2c0e040c24a8091001a048400080252a9e00b404d8f5901ba055c044833d055e00e2016c12103220fd40344025881e01dc385870f04a202140c8400d804656bc057840f0022040c24a8091011603cc006807300ee00b4827400d8022008c05780f302ae11dc084808b2b5e103c1378103092a0094006839f087a00d44dc91710cf2453201ac43d2b5e02444ab8095055e0ab4073811303be077407280d6801b003424a8191013612140719055023e1a644dc84b519390096ad796070092328c4ab8038804700440118025015e09bcb038035007333e463280ef0d6a021a01ac495070e044c057812d05ba26ac01c810725f200d201cc9ab04f20abc15694f904220b3c0fa4035afb601ec982815907f2022c034402584de581c0818025000100b633c90528057022c098904f01923d2a012c0af011633bc235904e804703a40088103092a00ac0118131077a4a74012402b892a016c94e955100ce022c0988ae2804703a408184950262008c012cf4b209e034406481232c2652da011c3872aa22762008c09901620044057826f010202440c780af005204141dc8023113a276412e826d0066306459d8391004a153c04181e10f1a05e2011c59d024a01140a2401181220264057818f016200a44828080801700d40144003800a11c403f800b018e02fc09b8023092a000c00892df0116033a001c003070e03640554023800a002c06380bf026e046c0d3804d08e202641d1802b004601fc046804f02020d6c1db80bd0e2900ae063802b226d008e01580930b6e008c85a402b8116030a011c0930b6e031c048800300be03c2005c4710ab2451c0459154800b02bc002871100160c2c4c287c30ee2008c23980f90052000a011c35512fe1c4402e8064801702bc002802310ca002c00a805500de02c409780eb006d008e00280af00aa1ac438896f9235201042ff9639006e03ac02e806e80173d54b03806e800b001405780cb002a02440c780f3020a0ee4011802d00ca00ac098800b00ea5da40e38589008a0eac0c2824107c5002e048818f01e6041418583550fba002c023805901b60c440b0402b815e008c01683550196005401c803b0fba002c023802b00b100e60578023005a56bc1318038807704141dc8075038e2274035402b8122063c07980db135600ea005c10506160d5408081270eda1dc48c987af0f860d24b5080b70646260c4704005815e008c016830b06aa032c03f802b00b204041db876d0ee61dc43ba91930f5e1f8c3e18349246e5a841318269017a033426f832506460af41608149009e16b438386cf07c203143c987950716157c22f8953109215342f8854b00160012015c07f005600b418580cb002a023c2008343068a011c02b813101ea096c06d80d5027603041888037007a027c0bb8568811f008c0748057008e03bc0324057819600540968057016626ac0928b65011e046c1d283c5054d015e011802d0077098c083803a804700b418580cb002a008ca7680b104b61db43df8059005601fc09482632ed603a402380db018226ac01e402d81960054016806f29da02c402b807f01c2022c0618035011602b405d8f152f96179c37780b481c302440388003015a04341458f1e8197581c03796070616574c41c887101c20c8c07480470196505c02c806b020f1c2c06d89ab01010386081815130810206070826f01010176058960700b903fe137805881fb09bc01b403581160c9c07680350bce031c1fc40fb881e21fc09a83bd09250286024870b02ae028407d88e880e31c2c0ab840f00da553ca4481210b1a01c436280a111d23d64a4d8003000e03ee1dd8485026a5dda07bc43f2f0103ce385802881cf024409880b3086a4e1c04a82ae81bb0244387841101f5005e07f8016800b001406e40e1800a05c206fc0ff052d036e00282a481a7001409940cf800a05b2063c0050561030e00281b0817f00140ea4093800a024a05cc00501b502b60028162814f00140ba40a5800a11b2050c005067d027e00285a8813b001440b409b800a193a04bc0051385025607f827a81130014b854085800a57b203dc005262901de07f860280e7001483f407181fe48ea037c0051a0d01ae0028d6a80cb00146aa4061800a190202cc005104d015e0028ca080ab001467a4053800a2b72028c00515bd012e0028aa6808f00141bf4041800a2eba01ec00516fd00ee0028be4807300145f34037800a01ea016c0051a0900a6002874080470db48c9802330825aec04580390029009e1338a528047))) (q (q (ReplayFast.packedGroup 4 0x44c14a8503000100160078011003200140458e3902ad006604580b309ee247c07b817e8023000c007859900160c34185801314762aa44d5949b01d200440458007002a008455540118016004200bc003013a009a009c003061626f2007c00b001e00460148120801f022c005949b000e003c000801300225e0409880050f9d0046007949b000e13441fb8011026203b2008c0110259004e069801480230044002c3110009004613c82a92f761e24175400fa936001c0368113001e554401880250969003ea4d800702261344007839f002204b472c8ae2802304c400b8956801f003ca4d800709a201b407681c10152060c06e8191004a0224412400fa936001c268802f07de06443ad8136800f041400384ad2482076401781fe8017000c008800b0e161664009801d1542012c555846b004629a400780150da64dbc54686c9003207ec052808b229e452444f8060801f000c00e804b004e000c00e800b0022008c534802b000a07cc44e81650dae003c10d402b80060074005859901d62a82011c00304ba012a00ec003012e000c385801d0032027200ec0030b32002c44e801101fe09bc01b805101d64dbc04c809d000a059436b955b001f1894007401380061664008800b2912553c2ff86a70026007401180fd0006553c353859900f2) (ReplayFast.packedGroup 3 0xa403e91748013000c0038013009609b451d800501d226ac00b40078006012c0058aa900022a842cc86b1017246a4436826d14761fbc435875708d6001428489292876171c00480e9025a053c0518311085a2a3436c80068013000c55486b1017246a443587ff154214248d68491000f006c04c4005800600042cc800b000e2aa453d8aa100960c240778459129611ac1c5823b001a0262000c003001600042cc8005000f000c13780530702011a002c003001600042cc8aa914f6012c284894b061203bc22c862f01320e2c00440018016000401480de8003000c00795af01d2526c2cc800b0116001c00a8005003e)) (q (ReplayFast.packedGroup 1 0x60018005000216640058aa91542012c05c86b10a1211ac8d4886b0ffe09b451d800705e2004c13c8009235a123c248809909ca4a04529940300f6) (ReplayFast.packedGroup 0 0xaf0006002c2cc800104de014c4bf835700a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41335 : (runProg 6 (evenMask 217) (s41335,get4 s41335 0) p41335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h79 h80 h94 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7225,(R u1 Z3 1)⟩,⟨Z1095,(R Z4668 u106 106),Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z5526,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2736,(R Z6372 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z160 8),(R Z4190 u79 79),(R Z7524 u44 44),(R u8 Z160 8)⟩,⟨(R u93 Z1293 93),(R (R Z5240 u79 79) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5636 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z6656,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z518 12),Z4331,Z7725,(R u12 Z518 12)⟩,⟨(R u12 Z1425 12),Z5331,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z5743,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6840 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z941,Z4495,(R Z7842 u64 64),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5429,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6000 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z7008 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7285,(R u65 Z32 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4708 u127 127),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1936,Z5547,Z1936,Z1936⟩,⟨Z2764,Z6440,Z2764,Z2764⟩⟩,⟨⟨(R Z244 u77 77),(R Z4218 u79 79),(R (R Z7551 u44 44) u64 64),(R Z244 u77 77)⟩,⟨Z1347,(R Z5259 u79 79),Z1347,Z1347⟩,⟨Z2218,Z5659,Z2218,Z2218⟩,⟨(R u113 Z2934 113),Z6720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4362,(R Z7751 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R Z5782 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R Z6863 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z985,Z4529,Z985,Z985⟩,⟨Z1751,Z5452,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z6076 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z7050,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,Z7351,(R u65 Z68 65)⟩,⟨Z1192,(R (R Z5201 u79 79) u106 106),Z1192,Z1192⟩,⟨(R Z1972 u104 104),Z5575,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2783,(R Z6540 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4250 u79 79) u127 127),(R Z7606 u104 104),(R u103 Z345 103)⟩,⟨Z1383,(R Z5283 u79 79),Z1383,Z1383⟩,⟨Z2237,(R Z5689 u106 106),Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z6768,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z750,Z4402,Z7789,Z750⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5376,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u80 Z2474 80),(R Z5813 u127 127),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6910 u44 44),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4564 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1800,(R Z5474 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6160,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7093,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7397 u64 64),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5220 u79 79),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u103 Z2029 103),Z5604,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),Z6592,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4288 u106 106),(R Z7696 u64 64),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5312 u79 79) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2304 45),Z5713,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨Z907,Z4451,(R (R Z7816 u64 64) u104 104),Z907⟩,⟨(R u29 Z1568 29),Z5404,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z5859 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3366,(R Z6958 u64 64),Z3366,Z3366⟩⟩,⟨⟨Z1031,Z4603,Z1031,Z1031⟩,⟨(R Z1840 u44 44),Z5501,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2676 u124 124),(R Z6232 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3654,(R Z7146 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7247 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1108 24),Z4679,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,(R Z5531 u127 127),Z1871,Z1871⟩,⟨Z2744,Z6388,Z2744,Z2744⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4198 u79 79),Z7533,(R (R Z189 u72 72) u76 76)⟩,⟨Z1321,(R Z5245 u79 79),Z1321,Z1321⟩,⟨Z2156,Z5641,Z2156,Z2156⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6672 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z531,Z4336,(R Z7733 u104 104),Z531⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5336,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2335 45),(R Z5752 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6847 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z960,Z4499,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,(R Z7012 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R Z7313 u44 44),(R u1 Z39 1)⟩,⟨(R u24 Z1153 24),(R Z4719 u127 127),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1945,Z5553,Z1945,Z1945⟩,⟨Z2771,Z6500,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z282 78),(R Z4231 u79 79),(R Z7581 u44 44),(R u78 Z282 78)⟩,⟨(R Z1354 u94 94),(R Z5266 u79 79),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2222,Z5667,Z2222,Z2222⟩,⟨(R u60 Z2947 60),(R Z6730 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4368 u127 127),Z7761,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1472 29),Z5359,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5796 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3208 u94 94),(R (R Z6868 u44 44) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u24 Z990 24),Z4538,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1762 u106 106),(R Z5457 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),Z6088,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,(R Z7061 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3821,(R Z7361 u64 64),Z88⟩,⟨(R Z1197 u88 88),(R Z5206 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5580 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z357 8),Z4256,(R Z7612 u44 44),(R u8 Z357 8)⟩,⟨Z1388,(R (R Z5294 u79 79) u106 106),Z1388,Z1388⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u124 124),Z6773,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4414,(R (R Z7798 u44 44) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5381 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R Z5841 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z6924 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z1006 24),Z4575,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u60 Z2642 60),Z6180,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3620,(R Z7106 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7494 u44 44),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5224 u79 79),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2045 8),(R Z5610 u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,(R Z6608 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z459,Z4306,(R Z7706 u104 104),Z459⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z5719,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6815,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z922,(R Z4466 u127 127),(R Z7820 u44 44),Z922⟩,⟨(R u93 Z1590 93),Z5410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z5868 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,Z6983,Z3412,Z3412⟩⟩,⟨⟨(R Z1038 u88 88),Z4614,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1846,(R Z5508 u127 127),Z1846,Z1846⟩,⟨Z2681,Z6256,Z2681,Z2681⟩,⟨Z3668,(R Z7152 u44 44),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7262,(R u65 Z24 65)⟩,⟨Z1127,(R Z4691 u127 127),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6408,Z2751,Z2751⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4206 u79 79),(R Z7541 u104 104),(R (R Z193 u72 72) u76 76)⟩,⟨Z1329,(R Z5249 u79 79),Z1329,Z1329⟩,⟨(R Z2160 u44 44),(R Z5646 u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4347,(R (R Z7741 u44 44) u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨Z1441,Z5342,Z1441,Z1441⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5760 u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨Z969,(R Z4512 u127 127),Z969,Z969⟩,⟨Z1725,Z5441,Z1725,Z1725⟩,⟨(R u113 Z2555 113),(R Z6028 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,(R Z7017 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7323,(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),(R Z4732 u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1950,(R Z5558 u127 127),Z1950,Z1950⟩,⟨Z2775,Z6520,Z2775,Z2775⟩⟩,⟨⟨Z292,(R Z4235 u79 79),(R Z7587 u64 64),Z292⟩,⟨(R Z1359 u94 94),(R Z5272 u79 79),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2229,(R Z5673 u106 106),Z2229,Z2229⟩,⟨(R u60 Z2958 60),(R Z6741 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4380,(R Z7771 u104 104),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1477 29),(R Z5366 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5802,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3234 u64 64),(R Z6882 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z994 24),Z4548,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1787 u39 39),Z5462,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z6120,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,Z7085,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R (R Z7376 u64 64) u104 104),(R u1 Z99 1)⟩,⟨(R u24 Z1202 24),(R Z5210 u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2021 103),Z5587,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z366 8),Z4270,(R Z7622 u64 64),(R u8 Z366 8)⟩,⟨Z1393,(R Z5299 u79 79),Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5700,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3004 60),Z6795,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5386,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z5846 u106 106) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z6946,Z3325,Z3325⟩⟩,⟨⟨Z1017,(R Z4586 u127 127),Z1017,Z1017⟩,⟨Z1822,(R Z5490 u106 106),Z1822,Z1822⟩,⟨Z2660,Z6196,Z2660,Z2660⟩,⟨Z3639,(R Z7121 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7514 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z1223 24),(R Z5230 u79 79),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u8 Z2049 8),(R Z5616 u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u24 Z2847 24),(R Z6624 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z484 u14 14),Z4314,(R (R Z7711 u64 64) u104 104),(R Z484 u14 14)⟩,⟨Z1413,Z5322,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z5732 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),(R Z6831 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z926,Z4477,(R Z7824 u44 44),Z926⟩,⟨(R u80 Z1638 80),Z5418,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2523 49),Z5968,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,Z6987,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4620 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,⟨Z2705,Z6280,Z2705,Z2705⟩,⟨Z3677,(R Z7162 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7271 u64 64) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4702,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1917 109),(R Z5541 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2758,(R Z6424 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z226 65),(R Z4210 u79 79),(R (R Z7545 u64 64) u104 104),(R u65 Z226 65)⟩,⟨Z1337,(R Z5254 u79 79),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z5653,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4352,(R Z7745 u104 104),(R u12 Z567 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5347,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2382,(R (R Z5773 u106 106) u127 127),Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z6858 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,Z4518,Z980,Z980⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨Z2574,Z6060,Z2574,Z2574⟩,⟨Z3506,(R Z7026 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7345 u104 104),(R u65 Z64 65)⟩,⟨Z1186,(R Z5196 u79 79),Z1186,Z1186⟩,⟨Z1967,(R Z5570 u106 106),Z1967,Z1967⟩,⟨Z2779,(R Z6532 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z302 8),(R Z4240 u79 79),(R Z7598 u44 44),(R u8 Z302 8)⟩,⟨Z1370,(R (R Z5278 u79 79) u106 106),Z1370,Z1370⟩,⟨Z2233,Z5678,Z2233,Z2233⟩,⟨Z2965,Z6759,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),Z4388,(R Z7776 u44 44),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),Z5371,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5807,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3305,(R Z6893 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z998,Z4554,Z998,Z998⟩,⟨(R u103 Z1796 103),Z5468,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z6140 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3595,Z7089,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R (R Z7382 u44 44) u64 64),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5215 u79 79) u106 106),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5598,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2817,(R Z6576 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z408 1),Z4277,(R Z7690 u44 44),(R u1 Z408 1)⟩,⟨Z1400,(R Z5305 u79 79),Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R Z5707 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3009 60),Z6800,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z894,(R Z4443 u106 106),(R Z7809 u104 104),Z894⟩,⟨(R u29 Z1564 29),(R Z5399 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z5853,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R Z6951 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1024,(R Z4596 u106 106),Z1024,Z1024⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨Z2667,Z6212,Z2667,Z2667⟩,⟨Z3649,(R Z7136 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3883,Z7519,(R u12 Z150 12)⟩,⟨(R u93 Z1281 93),(R Z5235 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5623,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2856 24),(R Z6640 u44 44),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z512,Z4322,(R (R Z7717 u44 44) u64 64),Z512⟩,⟨(R u12 Z1419 12),Z5327,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),(R (R Z5737 u106 106) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3067 60),Z6836,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z932,Z4489,(R (R Z7832 u44 44) u64 64),Z932⟩,⟨(R (R Z1654 u88 88) u94 94),Z5422,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2527 49),Z5989,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R Z6994 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4656 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z5520 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6352,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3703,(R Z7181 u44 44),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R Z7240 u104 104),(R u1 Z10 1)⟩,⟨(R u24 Z1096 24),(R (R Z4671 u106 106) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1868,Z5527,Z1868,Z1868⟩,⟨Z2737,(R Z6376 u44 44),Z2737,Z2737⟩⟩,⟨⟨Z177,(R Z4192 u79 79),(R Z7530 u64 64),Z177⟩,⟨(R u93 Z1299 93),(R Z5241 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5637 u106 106) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z6660,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z519 12),Z4332,(R Z7726 u64 64),(R u12 Z519 12)⟩,⟨(R u60 Z1426 60),(R Z5333 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),Z5745,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6841 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z957,Z4496,Z7844,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5430 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6001 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R (R Z7009 u44 44) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7289 u64 64),(R u65 Z34 65)⟩,⟨Z1148,Z4715,Z1148,Z1148⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨Z2768,Z6444,Z2768,Z2768⟩⟩,⟨⟨Z247,(R Z4219 u79 79),(R Z7556 u64 64),Z247⟩,⟨Z1348,(R (R Z5261 u79 79) u106 106),Z1348,Z1348⟩,⟨Z2219,(R Z5662 u127 127),Z2219,Z2219⟩,⟨(R u113 Z2939 113),(R Z6723 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4363,(R Z7752 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1469 29),Z5353,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z5784,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,(R Z6864 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z986,Z4530,Z986,Z986⟩,⟨(R Z1759 u106 106),(R Z5453 u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),Z6077,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3559,Z7054,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R Z7352 u64 64),(R u65 Z69 65)⟩,⟨Z1193,(R Z5202 u79 79),Z1193,Z1193⟩,⟨(R Z1973 u104 104),(R Z5576 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2784,(R Z6541 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4251 u79 79) u127 127),(R Z7607 u104 104),(R (R Z347 u72 72) u79 79)⟩,⟨Z1384,(R (R Z5284 u79 79) u127 127),Z1384,Z1384⟩,⟨Z2238,(R Z5691 u106 106),Z2238,Z2238⟩,⟨(R (R Z2995 u106 106) u124 124),Z6770,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4403,(R Z7795 u64 64),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1501 29),Z5377,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),(R Z5816 u127 127),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6912,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z1003,Z4567,Z1003,Z1003⟩,⟨(R u103 Z1808 103),Z5475,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6164,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,Z7096,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7490,(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5221 u79 79) u127 127),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨(R u103 Z2832 103),Z6596,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4295,(R Z7698 u44 44),(R u65 Z447 65)⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z5715,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3041,(R Z6810 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z908,Z4452,(R (R Z7817 u64 64) u104 104),Z908⟩,⟨(R u29 Z1569 29),Z5406,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z5862 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3368,(R Z6963 u104 104),Z3368,Z3368⟩⟩,⟨⟨Z1035,Z4604,Z1035,Z1035⟩,⟨(R Z1842 u44 44),(R Z5502 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2678 u124 124),Z6244,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3656,(R Z7148 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7249 u104 104),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z4680,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1879 45),Z5532,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,Z6392,Z2748,Z2748⟩⟩,⟨⟨(R Z190 u72 72),(R Z4200 u79 79),(R Z7538 u64 64),(R Z190 u72 72)⟩,⟨Z1322,(R (R Z5246 u79 79) u127 127),Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R Z5642 u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6676,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z554,(R Z4342 u106 106),(R Z7734 u44 44),Z554⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5338,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2337 45),Z5756,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6848 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4506,Z962,Z962⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6016,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3493,(R Z7013 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,Z7314,(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),(R Z4720 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1946,Z5554,Z1946,Z1946⟩,⟨Z2772,(R Z6504 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z283,(R Z4232 u79 79),Z7582,Z283⟩,⟨(R Z1355 u94 94),(R (R Z5267 u79 79) u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2223,Z5668,Z2223,Z2223⟩,⟨(R u60 Z2949 60),Z6732,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4370,(R Z7767 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5362 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5798 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3209 u94 94),(R Z6873 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z991,Z4539,Z991,Z991⟩,⟨(R Z1763 u106 106),Z5458,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3568,(R Z7067 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7363 u44 44),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R Z5207 u79 79) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2015 103),Z5582,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z6552,Z2796,Z2796⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4258,(R Z7614 u44 44),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1390,(R (R Z5296 u79 79) u106 106),Z1390,Z1390⟩,⟨Z2273,Z5696,Z2273,Z2273⟩,⟨Z2999,Z6774,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4416,(R (R Z7799 u44 44) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5383 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),(R (R Z5842 u106 106) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,(R Z6925 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1007 24),Z4576,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1818,(R Z5480 u127 127),Z1818,Z1818⟩,⟨(R u60 Z2645 60),Z6184,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3632,Z7118,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,Z7495,(R u65 Z127 65)⟩,⟨(R u24 Z1219 24),(R Z5226 u79 79),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u8 Z2046 8),Z5612,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2843,(R Z6612 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z473 12),Z4308,(R Z7707 u104 104),(R u12 Z473 12)⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z5721,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z923,(R Z4468 u127 127),(R Z7821 u44 44),Z923⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5411 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2519 113),(R Z5871 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,(R Z6984 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z1040 u88 88),Z4615,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,Z5509,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6260,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3671,(R Z7154 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7264 u64 64),(R u65 Z25 65)⟩,⟨Z1128,(R Z4692 u127 127),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,Z6412,Z2752,Z2752⟩⟩,⟨⟨Z194,(R Z4207 u79 79),(R Z7542 u104 104),Z194⟩,⟨Z1330,(R (R Z5251 u79 79) u106 106),Z1330,Z1330⟩,⟨(R Z2162 u44 44),Z5648,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4349,(R Z7742 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨Z1444,Z5343,Z1444,Z1444⟩,⟨(R u109 Z2363 109),(R Z5769 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z6855 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z970,Z4514,Z970,Z970⟩,⟨Z1726,(R Z5442 u127 127),Z1726,Z1726⟩,⟨(R u113 Z2556 113),Z6036,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,(R Z7019 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7325 u44 44),(R u1 Z45 1)⟩,⟨Z1160,(R Z5193 u79 79),Z1160,Z1160⟩,⟨Z1956,(R Z5566 u106 106),Z1956,Z1956⟩,⟨Z2776,Z6524,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z293 78),(R Z4236 u79 79),(R Z7589 u104 104),(R u78 Z293 78)⟩,⟨Z1360,(R Z5273 u79 79),Z1360,Z1360⟩,⟨Z2230,Z5674,Z2230,Z2230⟩,⟨(R u60 Z2959 60),(R Z6747 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4384,(R Z7773 u104 104),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1483 29),Z5367,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5803,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),(R Z6883 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),(R Z4550 u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1788 u39 39),(R Z5463 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6128,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,Z7086,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R Z7378 u44 44),(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),(R Z5211 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2022 103),Z5593,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2811 u39 39),(R Z6568 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4273,Z7625,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1394,(R Z5301 u79 79),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5701 u127 127),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3005 60),Z6797,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4431,(R Z7803 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5388,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z5848 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z6948,Z3328,Z3328⟩⟩,⟨⟨Z1018,(R Z4587 u127 127),Z1018,Z1018⟩,⟨Z1824,(R Z5492 u106 106),Z1824,Z1824⟩,⟨Z2661,Z6200,Z2661,Z2661⟩,⟨Z3641,Z7122,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7515 u44 44),Z139⟩,⟨Z1254,(R Z5231 u79 79),Z1254,Z1254⟩,⟨(R u8 Z2050 8),Z5619,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2850 24),(R (R Z6628 u64 64) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z491 78),Z4316,(R Z7712 u44 44),(R u78 Z491 78)⟩,⟨Z1414,Z5323,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z5733 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),(R Z6832 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z927,Z4478,(R Z7825 u44 44),Z927⟩,⟨Z1639,Z5419,Z1639,Z1639⟩,⟨(R u49 Z2524 49),Z5976,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z6989,Z3436,Z3436⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4651 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3689,Z7165,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7277 u44 44) u64 64),(R u65 Z29 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4704,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨Z2760,Z6428,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z232 65),(R Z4211 u79 79),(R Z7546 u44 44),(R u65 Z232 65)⟩,⟨Z1341,(R Z5256 u79 79),Z1341,Z1341⟩,⟨(R Z2211 u44 44),Z5654,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2927 113),(R Z6708 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4354,(R (R Z7747 u64 64) u104 104),(R u12 Z568 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5348,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2383 45),Z5775,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,(R Z6859 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z981,Z4519,Z981,Z981⟩,⟨Z1736,Z5448,Z1736,Z1736⟩,⟨Z2575,Z6064,Z2575,Z2575⟩,⟨Z3531,Z7029,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R Z7346 u44 44),(R u65 Z65 65)⟩,⟨Z1187,(R Z5197 u79 79),Z1187,Z1187⟩,⟨Z1968,(R (R Z5571 u106 106) u127 127),Z1968,Z1968⟩,⟨Z2780,Z6533,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z305 8),(R Z4246 u79 79),Z7599,(R u8 Z305 8)⟩,⟨Z1380,(R Z5279 u79 79),Z1380,Z1380⟩,⟨Z2234,(R Z5679 u127 127),Z2234,Z2234⟩,⟨Z2979,Z6761,Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),Z4397,(R Z7780 u44 44),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5372 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2468 80),Z5809,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3306,(R Z6894 u44 44),Z3306,Z3306⟩⟩,⟨⟨Z999,Z4555,Z999,Z999⟩,⟨(R u103 Z1797 103),Z5469,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z6144 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3596,Z7090,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7387 u64 64),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5216 u79 79),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5599,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4278,Z7691,(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5306 u79 79) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z5708,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3012,Z6803,Z3012,Z3012⟩⟩,⟨⟨Z901,(R Z4444 u106 106),(R Z7810 u104 104),Z901⟩,⟨(R u29 Z1565 29),(R Z5401 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z5855,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R Z6952 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z1025,Z4599,Z1025,Z1025⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨Z2670,Z6216,Z2670,Z2670⟩,⟨Z3651,(R Z7138 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3885,Z7520,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1286 93),(R Z5236 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),(R Z5624 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u24 Z2859 24),(R Z6644 u44 44),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z513 12),Z4324,Z7720,(R u12 Z513 12)⟩,⟨(R u12 Z1421 12),Z5328,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2325 109),Z5739,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6837,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z933,Z4491,Z7835,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5425,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5992,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z7000 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4659 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5522,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6360,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3707,Z7183,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7241 u44 44),(R u1 Z18 1)⟩,⟨(R u24 Z1099 24),(R (R Z4672 u106 106) u127 127),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1869 u104 104),Z5528,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,Z6380,Z2742,Z2742⟩⟩,⟨⟨Z183,(R Z4194 u79 79),(R Z7531 u104 104),Z183⟩,⟨Z1304,(R Z5242 u79 79),Z1304,Z1304⟩,⟨(R Z2133 u106 106),Z5638,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2877,Z6664,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z520 12),Z4334,(R Z7729 u64 64),(R u12 Z520 12)⟩,⟨(R u12 Z1427 12),Z5334,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2332 45),Z5748,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6842,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z958,Z4497,Z7846,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6004 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z7010 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7307,Z35⟩,⟨(R u24 Z1149 24),Z4716,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,(R Z5550 u127 127),Z1940,Z1940⟩,⟨Z2769,(R Z6448 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z263 8),(R Z4220 u79 79),Z7559,(R u8 Z263 8)⟩,⟨Z1349,(R Z5262 u79 79),Z1349,Z1349⟩,⟨Z2220,Z5663,Z2220,Z2220⟩,⟨Z2942,(R Z6724 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4364,(R (R Z7753 u44 44) u64 64),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1470 29),Z5354,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R Z5785 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3206 u94 94),(R Z6866 u44 44),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z988,Z4531,Z988,Z988⟩,⟨(R Z1760 u106 106),Z5454,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),Z6080,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R Z7354 u104 104),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),(R Z5203 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),Z5577,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,(R Z6543 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4252 u79 79) u127 127),(R Z7608 u104 104),(R u8 Z354 8)⟩,⟨Z1385,(R (R Z5292 u79 79) u106 106),Z1385,Z1385⟩,⟨Z2239,(R (R Z5692 u106 106) u127 127),Z2239,Z2239⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6771 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4404,(R Z7796 u64 64),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1502 29),Z5378,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),(R Z5838 u106 106),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3314 u127 127),(R Z6916 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z1004,Z4568,Z1004,Z1004⟩,⟨(R u103 Z1809 103),Z5476,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2626,(R Z6168 u64 64),Z2626,Z2626⟩,⟨Z3618,(R Z7099 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7492,(R u65 Z118 65)⟩,⟨(R u24 Z1216 24),(R Z5222 u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2043 8),(R Z5607 u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2835 u127 127),(R Z6600 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4296,(R Z7704 u64 64),(R u65 Z452 65)⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z5716 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R Z6811 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z920,Z4454,(R Z7818 u44 44),Z920⟩,⟨(R u93 Z1580 93),(R Z5407 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z5864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z6970 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z1036 u88 88),Z4607,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1843 u44 44),Z5504,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2679 u124 124),Z6252,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3660,(R Z7149 u104 104),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7254,(R u65 Z22 65)⟩,⟨Z1114,Z4687,Z1114,Z1114⟩,⟨(R Z1894 u39 39),Z5533,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,Z6396,Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),(R Z4203 u79 79),(R (R Z7539 u44 44) u104 104),(R Z191 u76 76)⟩,⟨Z1323,(R Z5247 u79 79),Z1323,Z1323⟩,⟨(R Z2158 u44 44),Z5643,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6680,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z558,(R Z4343 u106 106),Z7735,Z558⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5339 u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2357 109),Z5757,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6849 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,Z4508,Z967,Z967⟩,⟨Z1723,Z5438,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6020,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R (R Z7015 u64 64) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7318,(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),(R Z4730 u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1947,Z5555,Z1947,Z1947⟩,⟨Z2773,(R Z6508 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z290 78),(R Z4233 u79 79),Z7585,(R u78 Z290 78)⟩,⟨(R Z1356 u94 94),(R Z5268 u79 79),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2224,Z5670,Z2224,Z2224⟩,⟨Z2952,Z6737,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4374,(R (R Z7769 u44 44) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1475 29),Z5363,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R Z5800 u106 106),Z2435,Z2435⟩,⟨(R Z3232 u64 64),Z6876,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,Z4546,Z992,Z992⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z6100 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R Z7369 u64 64),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R Z5208 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5583 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,Z6556,Z2802,Z2802⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4262,(R Z7616 u44 44),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1391,(R (R (R Z5297 u79 79) u106 106) u127 127),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5697 u127 127),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3000 60),(R Z6778 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4418 u127 127),(R (R Z7800 u44 44) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5384,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),(R Z5843 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1008 24),Z4583,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1819,(R Z5488 u106 106),Z1819,Z1819⟩,⟨(R u60 Z2648 60),Z6192,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3633,Z7119,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,Z7498,(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5228 u79 79) u106 106),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2047,Z5613,Z2047,Z2047⟩,⟨(R u24 Z2844 24),(R Z6616 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4310 u127 127),(R Z7709 u104 104),(R u12 Z474 12)⟩,⟨Z1411,(R Z5320 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z5723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6829,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z924,Z4470,(R (R Z7822 u44 44) u64 64),Z924⟩,⟨Z1606,(R Z5414 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,(R Z6985 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R Z1041 u88 88),Z4616,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,⟨(R u49 Z2693 49),(R Z6268 u44 44),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3672,(R Z7156 u44 44),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7265 u44 44) u104 104),(R u65 Z26 65)⟩,⟨Z1131,Z4693,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨Z218,(R Z4208 u79 79),(R Z7543 u104 104),Z218⟩,⟨Z1333,(R Z5252 u79 79),Z1333,Z1333⟩,⟨Z2189,(R Z5649 u127 127),Z2189,Z2189⟩,⟨(R u49 Z2907 49),Z6696,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z7743 u104 104),(R Z562 u76 76)⟩,⟨Z1450,(R Z5345 u106 106),Z1450,Z1450⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5770 u106 106),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3180 u64 64),(R (R Z6856 u44 44) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z971,Z4515,Z971,Z971⟩,⟨Z1729,Z5443,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z6048,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R Z7020 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,Z7330,(R u65 Z62 65)⟩,⟨Z1161,(R Z5194 u79 79),Z1161,Z1161⟩,⟨Z1957,(R Z5567 u106 106),Z1957,Z1957⟩,⟨Z2777,Z6525,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),(R Z4238 u79 79),(R Z7596 u64 64),(R Z296 u72 72)⟩,⟨Z1368,(R Z5275 u79 79),Z1368,Z1368⟩,⟨Z2231,Z5675,Z2231,Z2231⟩,⟨(R u60 Z2962 60),(R Z6756 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4385,(R Z7774 u104 104),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5805,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,Z6887,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z996 24),(R Z4551 u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,Z5464,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6132,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7087 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7380 u44 44),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5212 u79 79),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2023 103),Z5594,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2812 u39 39),(R Z6572 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4274,(R Z7632 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1395,(R (R Z5302 u79 79) u127 127),Z1395,Z1395⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5703,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3006 60),(R Z6798 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4434,(R (R Z7807 u64 64) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5389 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z5849 u106 106) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,Z6949,Z3331,Z3331⟩⟩,⟨⟨Z1019,(R Z4588 u127 127),Z1019,Z1019⟩,⟨Z1825,(R (R Z5493 u106 106) u127 127),Z1825,Z1825⟩,⟨Z2664,(R Z6204 u104 104),Z2664,Z2664⟩,⟨Z3642,Z7126,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7516,Z141⟩,⟨(R u29 Z1255 29),(R Z5233 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z5620,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,(R Z6632 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z502 78),Z4318,(R Z7715 u44 44),(R u78 Z502 78)⟩,⟨(R u12 Z1416 12),Z5325,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2320 109),(R Z5734 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3056 60),Z6833,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z930,Z4480,(R (R Z7826 u44 44) u64 64),Z930⟩,⟨(R u80 Z1642 80),Z5420,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3437,Z6990,Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4652 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5517,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3690,Z7175,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,Z7280,(R u65 Z30 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4706 u127 127),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1927,(R Z5544 u106 106),Z1927,Z1927⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),(R Z4215 u79 79),(R Z7547 u44 44),(R u65 Z233 65)⟩,⟨Z1342,(R (R Z5257 u79 79) u127 127),Z1342,Z1342⟩,⟨(R Z2212 u44 44),(R Z5656 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2928 113),(R Z6712 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4355,(R Z7748 u44 44),(R u12 Z573 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5350,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2385 45),Z5779,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,(R Z6860 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z983,Z4520,Z983,Z983⟩,⟨Z1737,Z5449,Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6068,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R Z7036 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,Z7348,(R u65 Z66 65)⟩,⟨Z1190,(R Z5198 u79 79),Z1190,Z1190⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨Z2781,Z6535,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z308 8),(R Z4247 u79 79),(R Z7604 u64 64),(R u8 Z308 8)⟩,⟨Z1381,(R Z5280 u79 79),Z1381,Z1381⟩,⟨Z2235,(R Z5687 u106 106),Z2235,Z2235⟩,⟨Z2990,(R Z6763 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z747 u16 16),Z4399,(R (R Z7781 u44 44) u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),Z5373,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2471 80),(R Z5810 u127 127),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3310,(R Z6900 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u24 Z1000 24),Z4556,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1798 103),Z5471,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7091,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z113,Z3861,Z7390,Z113⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5217 u79 79),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5601 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2820,Z6584,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4280,Z7692,(R u65 Z440 65)⟩,⟨Z1402,(R Z5308 u79 79),Z1402,Z1402⟩,⟨(R u45 Z2302 45),(R Z5710 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3015,(R Z6805 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z905,Z4447,(R (R Z7811 u64 64) u104 104),Z905⟩,⟨(R u29 Z1566 29),(R (R Z5402 u106 106) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z5856 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨Z1029,Z4600,Z1029,Z1029⟩,⟨Z1834,(R Z5498 u127 127),Z1834,Z1834⟩,⟨Z2673,Z6224,Z2673,Z2673⟩,⟨Z3652,(R Z7144 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3886,(R Z7521 u64 64),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1287 93),(R Z5237 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R Z5633 u106 106),Z2107,Z2107⟩,⟨(R Z2861 u64 64),(R Z6648 u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4326,(R Z7722 u64 64),(R u12 Z515 12)⟩,⟨(R u60 Z1422 60),Z5329,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5741,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z6838 u64 64),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z934,Z4492,(R Z7836 u64 64),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5426,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5993,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z7001 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4666 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),Z5523,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,Z6364,Z2731,Z2731⟩,⟨Z3708,(R Z7187 u64 64),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7243,(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),Z4676,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u104 104),Z5530,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2743,Z6384,Z2743,Z2743⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4196 u79 79),(R Z7532 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨Z1307,(R Z5243 u79 79),Z1307,Z1307⟩,⟨Z2153,Z5639,Z2153,Z2153⟩,⟨(R Z2887 u104 104),Z6668,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z522 12),Z4335,(R Z7731 u64 64),(R u12 Z522 12)⟩,⟨(R u60 Z1428 60),Z5335,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2334 45),(R Z5749 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6845,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z959,Z4498,(R Z7848 u64 64),Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R Z7011 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7312 u104 104),(R u1 Z38 1)⟩,⟨(R u24 Z1152 24),(R Z4718 u127 127),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1943,(R Z5552 u106 106),Z1943,Z1943⟩,⟨Z2770,Z6496,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4227 u79 79) u106 106),(R Z7580 u104 104),(R u78 Z281 78)⟩,⟨Z1353,(R Z5264 u79 79),Z1353,Z1353⟩,⟨Z2221,(R Z5665 u106 106),Z2221,Z2221⟩,⟨Z2946,Z6729,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4366 u127 127),(R Z7758 u64 64),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1471 29),Z5358,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),(R Z5788 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3207 u94 94),(R Z6867 u44 44),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z7057,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R Z7355 u44 44),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R Z5204 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z5579,Z1975,Z1975⟩,⟨Z2786,(R Z6544 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4254,(R (R Z7611 u64 64) u104 104),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1386,(R (R Z5293 u79 79) u106 106),Z1386,Z1386⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨(R Z2997 u106 106),(R Z6772 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4406,(R (R Z7797 u44 44) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5380,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u104 104),(R Z5839 u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6921,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z1005,Z4572,Z1005,Z1005⟩,⟨(R u103 Z1810 103),Z5477,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,Z6172,Z2628,Z2628⟩,⟨Z3619,(R Z7100 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R Z7493 u104 104),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5223 u79 79),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨Z2840,(R (R Z6604 u44 44) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),Z4300,(R (R Z7705 u44 44) u104 104),(R Z455 u77 77)⟩,⟨Z1408,Z5316,Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z5718 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6812,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z921,Z4462,(R Z7819 u44 44),Z921⟩,⟨(R u93 Z1581 93),Z5408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z5865 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,Z6982,Z3399,Z3399⟩⟩,⟨⟨(R Z1037 u88 88),Z4608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1844 u44 44),(R Z5505 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2680 u124 124),Z6253,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3665,(R (R Z7151 u64 64) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R Z7256 u64 64),(R u65 Z23 65)⟩,⟨Z1120,Z4688,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5535 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R Z6400 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4204 u79 79),(R Z7540 u104 104),(R (R Z192 u72 72) u76 76)⟩,⟨Z1327,(R Z5248 u79 79),Z1327,Z1327⟩,⟨(R Z2159 u44 44),Z5645,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6684,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4344 u106 106),(R Z7740 u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨Z1440,Z5341,Z1440,Z1440⟩,⟨(R u109 Z2358 109),Z5759,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6850,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,(R Z4510 u127 127),Z968,Z968⟩,⟨Z1724,Z5439,Z1724,Z1724⟩,⟨(R u113 Z2554 113),Z6024,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z7016 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,Z7322,(R u1 Z43 1)⟩,⟨(R u24 Z1156 24),(R Z4731 u127 127),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1948,Z5557,Z1948,Z1948⟩,⟨Z2774,Z6512,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z291 78),(R Z4234 u79 79),Z7586,(R u78 Z291 78)⟩,⟨(R Z1358 u94 94),(R (R Z5270 u79 79) u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2225,(R Z5671 u127 127),Z2225,Z2225⟩,⟨Z2953,(R Z6740 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4378,(R Z7770 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1476 29),Z5364,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5801 u106 106) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6880 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z993,Z4547,Z993,Z993⟩,⟨(R Z1786 u39 39),Z5460,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6108,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R (R Z7370 u44 44) u104 104),(R u1 Z92 1)⟩,⟨Z1200,(R Z5209 u79 79),Z1200,Z1200⟩,⟨(R u103 Z2019 103),(R Z5586 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2805,Z6560,Z2805,Z2805⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4266,(R (R Z7617 u44 44) u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1392,(R Z5298 u79 79),Z1392,Z1392⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5698,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3003 60),Z6793,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4420 u127 127),(R (R Z7801 u44 44) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z5845 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z6931 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1009,Z4584,Z1009,Z1009⟩,⟨Z1821,(R Z5489 u106 106),Z1821,Z1821⟩,⟨Z2651,Z6193,Z2651,Z2651⟩,⟨Z3635,(R Z7120 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7500 u64 64),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5229 u79 79),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2048 8),Z5615,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2846,(R Z6620 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z475 12),(R Z4312 u127 127),(R Z7710 u104 104),(R u12 Z475 12)⟩,⟨Z1412,Z5321,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z5724 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6830,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z925,Z4476,(R Z7823 u44 44),Z925⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5417 u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,Z5964,Z2522,Z2522⟩,⟨Z3433,Z6986,Z3433,Z3433⟩⟩,⟨⟨Z1042,(R Z4618 u127 127),Z1042,Z1042⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,⟨(R u49 Z2694 49),Z6272,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3675,(R (R Z7157 u44 44) u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7269 u104 104),(R u65 Z27 65)⟩,⟨Z1140,Z4696,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5540,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,(R Z6420 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),(R Z4209 u79 79),(R Z7544 u104 104),(R u65 Z221 65)⟩,⟨Z1335,(R Z5253 u79 79),Z1335,Z1335⟩,⟨Z2209,(R Z5652 u127 127),Z2209,Z2209⟩,⟨Z2916,(R Z6700 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4351,(R Z7744 u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1460 u76 76),Z5346,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5772 u106 106),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3181 u64 64),(R Z6857 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,Z4516,Z979,Z979⟩,⟨Z1730,Z5444,Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z6052,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,(R (R Z7021 u44 44) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7331 u64 64),(R u65 Z63 65)⟩,⟨Z1167,(R Z5195 u79 79),Z1167,Z1167⟩,⟨Z1960,(R Z5568 u106 106),Z1960,Z1960⟩,⟨Z2778,Z6528,Z2778,Z2778⟩⟩,⟨⟨Z300,(R Z4239 u79 79),(R Z7597 u104 104),Z300⟩,⟨Z1369,(R (R Z5276 u79 79) u127 127),Z1369,Z1369⟩,⟨Z2232,Z5676,Z2232,Z2232⟩,⟨Z2964,(R Z6757 u44 44),Z2964,Z2964⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4386,(R (R Z7775 u64 64) u104 104),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u93 Z1490 93),Z5369,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5806 u127 127),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3304,Z6890,Z3304,Z3304⟩⟩,⟨⟨Z997,(R Z4552 u127 127),Z997,Z997⟩,⟨(R Z1791 u39 39),(R Z5466 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7088 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R Z7381 u44 44),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),(R Z5213 u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5597 u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z6573 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4276,(R Z7689 u104 104),(R (R u8 Z375 8) u16 16)⟩,⟨Z1396,(R Z5303 u79 79),Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R Z5704 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3007 60),(R Z6799 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z883,(R Z4442 u106 106),(R Z7808 u104 104),Z883⟩,⟨(R u29 Z1557 29),(R Z5398 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R (R Z5852 u106 106) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,Z6950,Z3333,Z3333⟩⟩,⟨⟨Z1023,(R Z4595 u106 106),Z1023,Z1023⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2666,(R Z6208 u44 44),Z2666,Z2666⟩,⟨Z3644,(R Z7127 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3882,Z7517,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1278,(R (R Z5234 u79 79) u127 127),Z1278,Z1278⟩,⟨Z2083,Z5621,Z2083,Z2083⟩,⟨(R u24 Z2853 24),(R Z6636 u44 44),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4320,(R Z7716 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u60 Z1417 60),(R Z5326 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),(R Z5736 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3061 60),Z6834,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z931,(R Z4487 u106 106),(R Z7830 u44 44),Z931⟩,⟨(R u80 Z1651 80),Z5421,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2526 49),Z5988,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,(R Z6991 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4655 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z6292 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3691,(R Z7180 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7282 u64 64),(R u65 Z31 65)⟩,⟨(R Z1146 u94 94),(R Z4707 u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1930,Z5546,Z1930,Z1930⟩,⟨Z2763,Z6436,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),(R Z4216 u79 79),(R Z7550 u44 44),(R u65 Z239 65)⟩,⟨Z1343,(R Z5258 u79 79),Z1343,Z1343⟩,⟨Z2217,Z5657,Z2217,Z2217⟩,⟨(R u113 Z2933 113),Z6713,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4356,(R Z7749 u44 44),(R u12 Z579 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5351 u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),Z5781,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3196,(R (R Z6862 u64 64) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z984,(R Z4527 u106 106),Z984,Z984⟩,⟨Z1750,Z5450,Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R Z6072 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,Z7039,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7350,(R u65 Z67 65)⟩,⟨Z1191,(R Z5199 u79 79),Z1191,Z1191⟩,⟨(R Z1971 u104 104),Z5573,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,Z6536,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z342 103),(R Z4248 u79 79),(R (R Z7605 u44 44) u104 104),(R u103 Z342 103)⟩,⟨Z1382,(R Z5281 u79 79),Z1382,Z1382⟩,⟨Z2236,(R Z5688 u106 106),Z2236,Z2236⟩,⟨(R (R Z2993 u106 106) u124 124),Z6766,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4401,(R Z7786 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5375 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,Z5812,Z2473,Z2473⟩,⟨(R (R Z3311 u124 124) u127 127),Z6906,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4563 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1799,(R Z5472 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6156,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,Z7092,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R Z7394 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1212 24),(R Z5218 u79 79),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5602,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6588,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4287 u106 106),Z7694,(R u65 Z441 65)⟩,⟨Z1403,(R (R Z5309 u79 79) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,Z6807,Z3016,Z3016⟩⟩,⟨⟨Z906,Z4450,(R (R Z7814 u64 64) u104 104),Z906⟩,⟨(R u29 Z1567 29),Z5403,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z5858,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3345,Z6955,Z3345,Z3345⟩⟩,⟨⟨Z1030,Z4602,Z1030,Z1030⟩,⟨Z1837,Z5499,Z1837,Z1837⟩,⟨(R Z2675 u124 124),Z6228,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3653,(R (R Z7145 u44 44) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3910,(R Z7523 u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1292 93),(R Z5238 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5634 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z6652 u44 44) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z517 12),Z4327,Z7724,(R u12 Z517 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5330,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2329,(R Z5742 u127 127),Z2329,Z2329⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6839,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z936,Z4494,(R Z7841 u64 64),Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5427,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5996,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z7002 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z1091,(R Z4667 u106 106),Z1091,Z1091⟩,⟨(R Z1866 u104 104),(R Z5525 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,Z6368,Z2734,Z2734⟩,⟨Z3710,(R Z7207 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41335 ok41335)
