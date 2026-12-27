import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 1153052356423565332) (lf 57349)) (node (lf 6912663591) (lf 900799095143383056) (lf 6912663591) (lf 6912663591)) (node (lf 141300197728441) (lf 9298239976024551850036) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 140750642962500) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899086345) (lf 107212047630352) (lf 8781541981979301953572) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 8264916047727113371672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 137997836746760) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 666607514862911496) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973577) (lf 123158389325854) (lf 1107986671322202160) (lf 1140973577)) (node (lf 64324987297813) (lf 810743593928343582) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 738675560972320788) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259766) (lf 1098953083654373384) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 819738705199775878) (lf 1008911876090257472) (lf 1062957271447371844) (lf 819738705199775878)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130511269750145062) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 747675608838094862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1153029266813255702) (lf 1597579)) (node (lf 7046832167) (lf 7822203192758487072784) (lf 7046832167) (lf 7046832167)) (node (lf 46734412161093) (lf 1008911876090347584) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404873) (lf 138004279394384) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 1135014318145765392) (lf 1153055656032239652) (lf 1006739467)) (node (lf 131403384971431) (lf 8264952076524132401176) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 738675560435449868) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 6789140484234552836104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 918841537910636588) (lf 135247849717808) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 1080962874132037662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827015) (lf 1130534358286712852) (lf 1827015) (lf 1827015)) (node (lf 1711436585126035516) (lf 1153003977374351372) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094446217) (lf 954875276826345507) (lf 1062958370958999622) (lf 101715094446217)) (node (lf 1548467) (lf 8855355984270085161004) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 140754334040102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424553) (lf 1044913185855504398) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 747687703466000420) (lf 13221568645)) (node (lf 1400875) (lf 8265042144118633463824) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1080976068271784012) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 1130537662458789992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 954846689523949592) (lf 9076626837863919976486) (lf 112709673787525)) (node (lf 7583703087) (lf 7527172385566955733016) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 1130533258238197772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837160) (lf 9076545756577952743432) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 954858789453594670) (lf 140753998102576) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1135012667535654942) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101141145) (lf 1062934734277804054) (lf 15101141145) (lf 15101141145)) (node (lf 1720439936224313406) (lf 1062926485121531916) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4362330137) (lf 1008922871206674499) (lf 1071986461069115472) (lf 4362330137)) (node (lf 4362575925) (lf 7527172397661583638574) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 138005084799024) (lf 1892547) (lf 1892547)) (node (lf 3473717) (lf 8560036929110215540756) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 140748494602276) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 819738698689265688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 698139315229851656) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 140753998405750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723237347941498886) (lf 107214463729694) (lf 9076843010646034153510) (lf 81605370723237347941498886)) (node (lf 3691405331) (lf 8855392002071987912728) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 882790748645785614) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 1153022668803866632) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 1135006073083625524) (lf 8781695115361749106744) (lf 810731505810817156)) (node (lf 31339772813337) (lf 1008922871206674462) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 9003074034455920082956) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 6420151563962208682000) (lf 1153056760509939822) (lf 1368227)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1130534360702631992) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 882786896194338836) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 738672807629848598) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1008885487810887696) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922748) (lf 9298059833138968330294) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 1044943975603830854) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 810737552788455440) (lf 1071946878650286116) (lf 110510650499207)) (node (lf 26941189316623) (lf 7379481339386699038744) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 1130533257969762312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192058031) (lf 8559955857719852957704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957263) (lf 138549404860446) (lf 1044942872669356080) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 95662746484766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879316) (lf 137998641790996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716105818216) (lf 9003056017858387312648) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 31337759301653) (lf 918844280247222307) (lf 8707908145663846449220) (lf 31337759301653)) (node (lf 105565532897460) (lf 819749695416352812) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353237) (lf 137999850012710) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 828740400520232974) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1044917583902015510) (lf 1089541)) (node (lf 3825606693) (lf 7822230214356251344912) (lf 3825606693) (lf 3825606693)) (node (lf 97926681115941660810297348) (lf 9298167925027583557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 138004682096720) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 891803990382477350) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 7379517368183718068248) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 85221546786828) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722499121) (lf 8560027915313891016712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731948684) (lf 1008913530458210348) (lf 1099005860212703280) (lf 9731948684)) (node (lf 31339772698647) (lf 918834384642424862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 140754333892628) (lf 1630359) (lf 1630359)) (node (lf 141304224719037) (lf 7305649320498383061004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828746454143238280) (lf 1080976073842098252) (lf 8707908146763358076998) (lf 828746454143238280)) (node (lf 1564851) (lf 1135001672419491884) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 138001863180336) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 9076861011850404134926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 11745468587) (lf 9298077826646756917264) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 9298167931624653324364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162339885) (lf 1071986464089030764) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 918813498284261508) (lf 1008913529116033048) (lf 8560172046994641551398) (lf 918813498284261508)) (node (lf 3288702993) (lf 8855337958876459368472) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 1130537656284774412) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753663525096) (lf 891787497708060680) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5704425491) (lf 1135002774548742190) (lf 8707746009480191049784) (lf 5704425491)) (node (lf 135802102669463) (lf 1008916274136809502) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 747687708499165220) (lf 778315) (lf 778315)) (node (lf 141303419248833) (lf 7231952416195958210572) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6510092319) (lf 1135023662652096579) (lf 140753863868496) (lf 6510092319)) (node (lf 4094074925) (lf 918829986730311726) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 17181925424) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 81369229557780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 83568118448152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 1130493675550572552) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167084) (lf 6789032397843495747592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96216999387271) (lf 105564055535646) (lf 9076870032243798425638) (lf 96216999387271)) (node (lf 16308936883) (lf 9298239960631389061144) (lf 16308936883) (lf 16308936883)) (node (lf 101553310987325458780586000) (lf 85221681266702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 1008906378532118582) (lf 9076861034940148318264) (lf 954862087049461892)) (node (lf 3825655833) (lf 1135030259721961502) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 1153055654421626892) (lf 3383707) (lf 3383707))) (node (node (lf 3557138469) (lf 7379382255796850196496) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 900818886755680308) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 1130512371275055172) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 891794095449096212) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 9076545764274534137878) (lf 1335429)) (node (lf 1035927981061849222) (lf 7084324422609508073488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 1135007169977630774) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1071965573368102982) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 918841536031588368) (lf 8707908128071660404772) (lf 110511187370117)) (node (lf 61026049777679) (lf 8855220865286147522584) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436268718) (lf 7231799291609604079624) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 44531361882121) (lf 878297596391964716) (lf 1044943972181000240) (lf 44531361882121)) (node (lf 103916265447589) (lf 1135002771930857502) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 891797948303196180) (lf 14295916741) (lf 14295916741)) (node (lf 206715971502136) (lf 1153051256106614792) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3825410069) (lf 954873077803057219) (lf 1153049061109858372) (lf 3825410069)) (node (lf 105565532881048) (lf 7527172396562072010796) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338127) (lf 1130533259983028262) (lf 6510338127) (lf 6510338127)) (node (lf 3359007) (lf 1107963581577953294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1153049058022850582) (lf 4630585349)) (node (lf 7046897701) (lf 819734302253563920) (lf 7046897701) (lf 7046897701)) (node (lf 125907571875973) (lf 8855355999663247949896) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 138005219033168) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 864780748853870616) (lf 1071947978161651750) (lf 3020038157)) (node (lf 1071961176664260750) (lf 9297978751853001097240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488510795824) (lf 1153011673687425032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 1099008059235991600) (lf 1543675923)) (node (lf 65424633159703) (lf 1080963973643681822) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745097) (lf 85222217875478) (lf 1745097) (lf 1745097)) (node (lf 9445872513900345131196) (lf 1153011673955860492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279072875734794252) (lf 123156241842254) (lf 9076861042636729712710) (lf 1279072875734794252)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 16844980272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 6789077440436839301140) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3375481) (lf 882795691481890852) (lf 1105927)) (node (lf 15772016811) (lf 8265096187314162008080) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 1135030259721961550) (lf 15503777927) (lf 15503777927)) (node (lf 132507057873069) (lf 1108015261108060268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891648401540) (lf 1134990677303123992) (lf 8781541983078813581350) (lf 918828891648401540)) (node (lf 4362477585) (lf 8265060162915189489688) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192783) (lf 698140415144149006) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 1071931485487235080) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 918833290969448500) (lf 8560181064089500958776) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 954875276826345502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 828752501791981604) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 8781478918390379118604) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 532497) (lf 1080987068958376032) (lf 1153051262549065832) (lf 532497)) (node (lf 8389107757) (lf 1008901980485697582) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 1098959680723877908) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1153022670682914852) (lf 13355835527)) (node (lf 103915460010125) (lf 1134990677302820888) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 137997836484616) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007367613317292) (lf 6051171642093026263048) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95667176464522) (lf 109964249595934) (lf 1153056755678101542) (lf 95667176464522)) (node (lf 1482805) (lf 864785690750451742) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1062934733740933134) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1135041812513849524) (lf 891787498379329544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256524826167014998022) (lf 900825489529700416) (lf 9076897063737167347768) (lf 10256524826167014998022)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130538757407031332) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 6789140487533087719438) (lf 3326217) (lf 3326217))) (node (node (lf 810742502000967812) (lf 8264825971336519286800) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 516127) (lf 8265060178308352278580) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 1130531062973005892) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 1062930883168305172) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 828744800177422358) (lf 1335431)) (node (lf 2617548809) (lf 8855211853688846254096) (lf 2617548809) (lf 2617548809)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 1130538759688732742) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 1008895936393117712) (lf 1153049058962374692) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 7379508360984463310872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 1130481581190922252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946281) (lf 8707538817509052563464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473609) (lf 900814494413422636) (lf 140750776483888) (lf 3288473609)) (node (lf 134702322458773) (lf 918833285130780702) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1130531059751780372) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1153056753664835592) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1080973874818842696) (lf 1153052359644790852) (lf 10268893333)) (node (lf 516139) (lf 9298059827641410191404) (lf 516139) (lf 516139)) (node (lf 6375989279) (lf 1130537658029604902) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 8560117990604973473806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 1153056754604359702) (lf 4630814725)) (node (lf 7046832137) (lf 7822284257551779889168) (lf 7046832137) (lf 7046832137)) (node (lf 7822338331541218279556) (lf 8265096218100487585864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 918817891968114712) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 7822284261949826400280) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523106831) (lf 137998105182220) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363565) (lf 747672310303211528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 1108016358136594480) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 105558351282206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1646745) (lf 891797948437413910) (lf 1646745) (lf 1646745)) (node (lf 210014640652382) (lf 882782497342357516) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 253969) (lf 131954482479182) (lf 1071984262045827152) (lf 253969)) (node (lf 2056363) (lf 8264961095818015064110) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 138004547862576) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 8560027921910960783380) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1062939679261065252) (lf 1543626759)) (node (lf 26941055082509) (lf 9298239956233342550032) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 698134917183275016) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 1130537662861443182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863553039) (lf 95662008287262) (lf 1071947978161913894) (lf 43433863553039)) (node (lf 91882494649641645491191824) (lf 1008889885857792024) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843418185) (lf 85221681004558) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566579) (lf 7305739390291907379208) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 1062950674377605176) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 116553870327838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1153030365653811212) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1135039058432458864) (lf 9076870070726705397868) (lf 303139)) (node (lf 16980123837) (lf 8855446057362144362542) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1130531062167699512) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 8707691946493453205524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 8707745998485074772004) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 7379472332187444281368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490495625) (lf 1130511267736879112) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 639585919246123016) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 116553870237726) (lf 1044936275599491120) (lf 9346855575561)) (node (lf 64324987412517) (lf 954857684640038942) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 1130537656418992142) (lf 14295916691) (lf 14295916691)) (node (lf 974963) (lf 1153030365385375752) (lf 974963) (lf 974963))) (node (node (lf 100615582834823) (lf 107215269249088) (lf 8707755023276515573828) (lf 100615582834823)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 761941) (lf 137999849750566) (lf 761941) (lf 761941)) (node (lf 3162383) (lf 8781388847497343172622) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 783705503086919696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1135006070466002996) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 9003056024455457079316) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 1153055654958497812) (lf 90117)) (node (lf 88859811120685952352403462) (lf 918813493921300496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 8265006136212335362102) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 140754334285892) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899151881) (lf 774708755769425936) (lf 1153030367264423972) (lf 4899151881)) (node (lf 1062952877763625100) (lf 8855211858086892765208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231115) (lf 1044920334828765192) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 6789068426640514777096) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854089) (lf 131948911812638) (lf 140749836845104) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 819750793317302302) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130493676355878932) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 140746615816200) (lf 7986913385) (lf 7986913385))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1071964470836330564) (lf 1253401)) (node (lf 101717107974297) (lf 8855247897879028072492) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 891803996086911014) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 8560036925811680657422) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3440993) (lf 891795194960723990) (lf 1335443)) (node (lf 3825524745) (lf 8264925050528321617936) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115943860034904130) (lf 1080969471202017344) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789388489) (lf 129752774836304) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 89620398456856) (lf 1153056755543883812) (lf 9597722763)) (node (lf 105015105872015) (lf 8855247886883911794712) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 1130493675819008012) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 7231862342004387381256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79724123619464) (lf 94568939372588) (lf 17180524592) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 1135006070465789982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023647) (lf 1098963531162615828) (lf 2023647) (lf 2023647)) (node (lf 14020088509751603462204) (lf 738667307924226060) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10268876937) (lf 954875276826345539) (lf 1071965570347958342) (lf 10268876937)) (node (lf 1548459) (lf 9298077842039919706156) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 101165472088112) (lf 17248821471) (lf 17248821471)) (node (lf 3375405) (lf 1062927584633421838) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 3154485291) (lf 918813494055895056) (lf 3154485291) (lf 3154485291)) (node (lf 12027736546106405347394) (lf 1135019264605536332) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 68727060930605) (lf 1108013062084804712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552868493) (lf 954870333587488792) (lf 1153022670817132582) (lf 112711552868493)) (node (lf 62126769446959) (lf 900803493592891416) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 1071941932861472780) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124990184) (lf 1153012773199069192) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 7305793459875714990136) (lf 1220629)) (node (lf 135802505339063) (lf 918844280247222302) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159531028632) (lf 1071941933532561430) (lf 123159531028632) (lf 123159531028632)) (node (lf 141304224686305) (lf 1071933684510490636) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509813785) (lf 1008922877850550356) (lf 1099008059235991632) (lf 6509813785)) (node (lf 4362575917) (lf 900815588220796974) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 135250333057072) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 8707610881700160389140) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 7231952429390097743908) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 864774695634059288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 698140414741495816) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 140754334695542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370723245044590043146) (lf 100066497314846) (lf 1153049059096592422) (lf 81605370723245044590043146)) (node (lf 7717969971) (lf 9298113859841822457880) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 1130511268139532302) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 7305793433487435923464) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 9003056044246666379320) (lf 954846693886673028)) (node (lf 3825655861) (lf 1080980466318344222) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 9076861010750892507148) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1130537659237564472) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 8560027923010472411158) (lf 1106053)) (node (lf 819750800901554310) (lf 1080943082922557456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441922744) (lf 8265060179407863906358) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 1130531063107223622) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 819744752043212816) (lf 1098968476817162276) (lf 110511187370119)) (node (lf 61026184060967) (lf 783709903281045528) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1071941932593037320) (lf 1679437) (lf 1679437)) (node (lf 131957436268774) (lf 8707529810309797806088) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44533509398543) (lf 138546787147806) (lf 1071964470836232240) (lf 44533509398543)) (node (lf 101716973740197) (lf 954858784151683102) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 1130504671472320532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825528) (lf 1153049057083326472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910025) (lf 918844286085726280) (lf 8781695121958818873412) (lf 1677910025)) (node (lf 864792845495992472) (lf 8264961094718503436332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 1044926383417786406) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 891790796242944014) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3162467) (lf 1062931982679932950) (lf 872488965)) (node (lf 3288637449) (lf 8264952072126085890064) (lf 3288637449) (lf 3288637449)) (node (lf 97926681115943859833552900) (lf 918844280381472840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 134150821412944) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 783715955561054232) (lf 91264834207782) (lf 1155085)) (node (lf 855780147877691534) (lf 819738700300075032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 137998104920076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129454063665) (lf 8707601867903835865096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731948680) (lf 1080971124496269356) (lf 1108013059601662000) (lf 9731948680)) (node (lf 65424767508503) (lf 100060793061406) (lf 65424767508503) (lf 65424767508503)) (node (lf 2023575) (lf 738675561106538518) (lf 2023575) (lf 2023575)) (node (lf 141304224653533) (lf 738667310071709708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 1135019269370642508) (lf 9003056051943247773766) (lf 1269907)) (node (lf 1564843) (lf 8265096202707324796972) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 108862053597232) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 9076870019049658892302) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 9076545771971115532324) (lf 13221666949)) (node (lf 11611234443) (lf 954842291477528592) (lf 11611234443) (lf 11611234443)) (node (lf 12027736546106338197510) (lf 1008922871206674510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 1080953530968047640) (lf 8707745999584586399782) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 9298059816646293913624) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 1130538755796418572) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 74772159791112) (lf 1990771) (lf 1990771))) (node (node (lf 3556974613) (lf 1135014320159031342) (lf 8781532985775163473976) (lf 3556974613)) (node (lf 135801968418983) (lf 1080973869248479262) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 1130494776941264932) (lf 680011) (lf 680011)) (node (lf 141304157569248) (lf 828739302619283468) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 204817) (lf 1135023667417153620) (lf 140753998102608) (lf 204817)) (node (lf 499765) (lf 8265060175009817395246) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 882806692436803640) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1044916484390125588) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 954846689523646488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 747682759421771784) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 630578719991365640) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783705509597364358) (lf 105557613084702) (lf 1153052357631524902) (lf 783705509597364358)) (node (lf 12282388627) (lf 783720896249823262) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 137998239399950) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813060) (lf 1008913531129298998) (lf 1153051259327840312) (lf 954862087250813060)) (node (lf 466999) (lf 1135039055815114782) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1153003977508569102) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 7526956208386795044880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 8265042163909842763828) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 107762542051396) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 8560181044298291658772) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1044917583901753366) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7527046280379342618640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 8265096208204882935862) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 89619861979152) (lf 8781695104366632828964) (lf 110511187435657)) (node (lf 91276186993368266130636814) (lf 9297942723055982067736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 140747891343368) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436235950) (lf 7305586267904576503816) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473613) (lf 810742501865848876) (lf 1062958370958917680) (lf 3288473613)) (node (lf 101716973625493) (lf 819754091852234782) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 85222083919892) (lf 16443416773) (lf 16443416773)) (node (lf 2072827) (lf 1153052355618258952) (lf 2072827) (lf 2072827))) (node (node (lf 31337759285257) (lf 1008916274136809507) (lf 9003074065242245660740) (lf 31337759285257)) (node (lf 499763) (lf 900814488709169196) (lf 499763) (lf 499763)) (node (lf 794719) (lf 1071947981182058534) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 140747018207246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 9076861016248450646038) (lf 4630618117)) (node (lf 7046733833) (lf 8264961079325340647440) (lf 7046733833) (lf 7046733833)) (node (lf 117111747289221) (lf 1008916274136858696) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 17181139024) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 864774695835664408) (lf 1098969576328527910) (lf 5167521805)) (node (lf 1071961176664227982) (lf 7379562404179991855128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488242360368) (lf 747672308155727880) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 1108015258624950320) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1135007169977434142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745049) (lf 137998776008726) (lf 1745049) (lf 1745049)) (node (lf 9445872513900345000124) (lf 747674507178983436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563215) (lf 123151745400899) (lf 1153051260267364422) (lf 2080563215)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 127553751547952) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 6125057704176870785044) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3408249) (lf 891802890870849572) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 9298113855443775946768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 9298167936022699835476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639757) (lf 1130538762238869612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1153030367398641702) (lf 1171471)) (node (lf 7583834161) (lf 8855355973274968883224) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412305) (lf 738675560569667598) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 1098953083654111240) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 98966985883700) (lf 8781541992974418231352) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1008918473160097822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1130504672546062372) (lf 1810635) (lf 1810635)) (node (lf 141303352131776) (lf 9002893890470824935436) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 794641) (lf 1135030259721961507) (lf 1153052362060709992) (lf 794641)) (node (lf 1024061) (lf 1080959575597367342) (lf 1024061) (lf 1024061)) (node (lf 7852597349) (lf 101165472284728) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 7305739396888977145876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 7305793448880598712356) (lf 11208417415)) (node (lf 130304812884133) (lf 6420241640352802766872) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 828747552714588168) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 6124958618387998687240) (lf 1957999) (lf 1957999))) (node (node (lf 95667176464518) (lf 112163272884254) (lf 882806686598234160) (lf 95667176464518)) (node (lf 31339638579237) (lf 900814488306286622) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1071941932995690510) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256632912558071889926) (lf 918839888039215168) (lf 1153055657374416952) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 783720898397323308) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 140748495478820) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 7305649321597894688782) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682631049378) (lf 8855121781696298680336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 8855355988668131672116) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 1062957274601717828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 1098959680724140052) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 7305793441184017317910) (lf 1597575)) (node (lf 7046750245) (lf 9297933711458680799248) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 918839882334961728) (lf 1663171) (lf 1663171)) (node (lf 925801) (lf 140750777180230) (lf 925801) (lf 925801))) (node (node (lf 900803497552822404) (lf 1008913528579162128) (lf 9003074047650059616292) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 7527082313574408159256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 698139315498287116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946257) (lf 1153003977105915912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957257) (lf 900827139401121836) (lf 127550328799280) (lf 5435957257)) (node (lf 6936804533563976614036) (lf 98961281417246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1062934734143586324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037532) (lf 639588116121894924) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094462601) (lf 112161125417036) (lf 1153055658179723332) (lf 101715094462601)) (node (lf 417835) (lf 918828887218683948) (lf 417835) (lf 417835)) (node (lf 778271) (lf 1107976778201088038) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 8781478919489890746382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 747687701318516772) (lf 9463472261)) (node (lf 7046897673) (lf 8265006115321614434320) (lf 7046897673) (lf 7046897673)) (node (lf 8412634141899923931268) (lf 8855446071655795523656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 918841536568459288) (lf 828753596270444582) (lf 95117487743115)) (node (lf 62125695688749) (lf 8265006119719660945432) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806735) (lf 1044920335097200652) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363561) (lf 8560036922513145774088) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 140753461166128) (lf 14161191059)) (node (lf 101717107957927) (lf 954868679756480542) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 1130512368188047382) (lf 15101239497) (lf 15101239497)) (node (lf 210014640652350) (lf 891789696731316236) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 532511) (lf 138546787237955) (lf 1099005860212703312) (lf 532511)) (node (lf 2056347) (lf 864786791201767470) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 130852286480432) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 8707601874500905631764) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 1071946878650023972) (lf 2617368583)) (node (lf 59926672416805) (lf 774702701744472088) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 1130538762373087342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43432789794827) (lf 107214061027358) (lf 8707908129171172032550) (lf 43432789794827)) (node (lf 1466419) (lf 1080947480969461784) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 137998239137806) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 828737103596027912) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108257235077) (lf 1008905279020490804) (lf 1071957873766563896) (lf 117108257235077)) (node (lf 1515577) (lf 123151745400862) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 1062926485121794060) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 1135039060579942512) (lf 1153052362329145452) (lf 319523)) (node (lf 12685058221) (lf 9298167915131978907694) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1062950677531951160) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 9002839851673342902292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 116561319460899) (lf 891802891542118436) (lf 1122313)) (node (lf 1062952877763674276) (lf 7527046284777389129752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 891797947497889800) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856700463) (lf 8559928836122088685576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1140973581) (lf 116561319460894) (lf 1062950674377408560) (lf 1140973581)) (node (lf 31339638464533) (lf 1008900880973791262) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 1130538755930636302) (lf 1990867) (lf 1990867)) (node (lf 974903) (lf 1044909887320621064) (lf 974903) (lf 974903))) (node (node (lf 12282175639) (lf 954868685058244672) (lf 9002902928456405270596) (lf 12282175639)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 8389369933) (lf 828753601303609382) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9076536752677232869390) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 810727101253795856) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 8265096207105371308084) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 1130537660042870852) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 1153049057888632852) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 738672805482364950) (lf 90119)) (node (lf 100617059360903) (lf 79170071937040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 900819986267308086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 108862053679174) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760533807327459983364) (lf 878296495001272336) (lf 1044925280483409956) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 7305577260705321746440) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898505) (lf 131948912074782) (lf 891820483057057840) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 864786790262095902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 747682760227078164) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913337) (lf 8707908112678497615880) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677910037) (lf 1080969474624847936) (lf 1098986069003206724) (lf 1677910037)) (node (lf 106115288719513) (lf 9297969755648862617644) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 8781397854696597929998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3473761) (lf 8560181045397803286550) (lf 1597587)) (node (lf 7046897703) (lf 8855220860888101011472) (lf 7046897703) (lf 7046897703)) (node (lf 97926090784102505085681668) (lf 8265096213702441074752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461640) (lf 138004547862608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 83567380250648) (lf 828753594659766310) (lf 13624254603)) (node (lf 131404458746023) (lf 9297969744653746339864) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 747682759690207244) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 7305649318299359805448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724123619464) (lf 107213927071788) (lf 1062977062656868400) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 864791188308672542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826967) (lf 1130537656821645332) (lf 1826967) (lf 1826967)) (node (lf 141304224719085) (lf 6789140486433576091660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416393365) (lf 954875284275494988) (lf 1098987168514834502) (lf 12416393365)) (node (lf 1548443) (lf 1008900880974069804) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 138001057775664) (lf 17248821469) (lf 17248821469)) (node (lf 3391789) (lf 1071934784022380558) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 3020251147) (lf 8265060158517142978576) (lf 3020251147) (lf 3020251147)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 1008895936929988632) (lf 7305793449980110340134) (lf 112711552835717)) (node (lf 62125695688721) (lf 7822320290746845429784) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 1130534357749841932) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663541484) (lf 828737101985349640) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677893651) (lf 1008913530592428078) (lf 882806687403638840) (lf 1677893651)) (node (lf 101717107859607) (lf 109956397858846) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1130534358420930582) (lf 778333) (lf 778333)) (node (lf 141304224686273) (lf 1098955282677366796) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 4362330129) (lf 1080980466318344259) (lf 1108015258624950352) (lf 4362330129)) (node (lf 532541) (lf 8265042160611307880494) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 138005219033136) (lf 1990891) (lf 1990891)) (node (lf 3522869) (lf 9002758786880050085908) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 7305739405685070168100) (lf 9597689991)) (node (lf 90673421184014633310388236) (lf 900803493189894168) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 1130485978969063432) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 5239505895649074839560) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723245044590043142) (lf 100060054863902) (lf 9076861025044543668262) (lf 81605370723245044590043142)) (node (lf 12282405043) (lf 8855446045267516456984) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 891797947900542990) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329169461) (lf 882780299124572168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813074) (lf 954863187500105782) (lf 1153049060304551992) (lf 954862087250813074)) (node (lf 4362543159) (lf 1135023662652096542) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1153051256375050252) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 6715299469142098378768) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 140754334187576) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 9002893894868871446548) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 9076536757075279380502) (lf 1138821)) (node (lf 1035927981531652258) (lf 1134986279256309776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441906360) (lf 9298077847537477845046) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 1062958374113345606) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 878301992559493136) (lf 1107975676206120996) (lf 84122371432581)) (node (lf 61026184060943) (lf 7822203197156533583896) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 6051207670890045292552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 138551552344094) (lf 140750642249776) (lf 1140957193)) (node (lf 101716973740181) (lf 1008901980485435422) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 882790749048438804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716105818168) (lf 8781713103371979554824) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 3825410071) (lf 918844288233209928) (lf 9003056050843736145988) (lf 3825410071)) (node (lf 101717040857240) (lf 7527136367765052981292) (lf 101717040857240) (lf 101717040857240)) (node (lf 1135030266232471756) (lf 1130531060959739942) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490077) (lf 78070694674446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1071939182068891670) (lf 1409359877)) (node (lf 7046832165) (lf 9297969740255699828752) (lf 7046832165) (lf 7046832165)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957033582792) (lf 138005084799056) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3020005387) (lf 810737553325326360) (lf 1044926379994775590) (lf 3020005387)) (node (lf 1071961176664260774) (lf 8264961083723387158552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 828747552983023628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510992464) (lf 9002749773083725561864) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731932296) (lf 1135001675037114412) (lf 140753058463792) (lf 9731932296)) (node (lf 30239992635415) (lf 954863182198259742) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 1130493676490096662) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304224653501) (lf 8560027917512914272268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 116553870327875) (lf 9076843028238220197958) (lf 1269899)) (node (lf 1564827) (lf 9298113870836938735660) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 138001997414448) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 1153052356020912142) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 1153012775078117412) (lf 13221798021)) (node (lf 15772000427) (lf 1080943082922950672) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 1080980466318344270) (lf 15503794375) (lf 15503794375)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401546) (lf 1080947480969371672) (lf 1153029267886997542) (lf 918828891648401546)) (node (lf 62126769446957) (lf 918817892102406168) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 140754333827084) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986913395) (lf 1044909887320358920) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704458261) (lf 819754099167117364) (lf 1153029269094957112) (lf 5704458261)) (node (lf 135801968320663) (lf 1135017065582231582) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154291384394) (lf 90170355744804) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157569216) (lf 8560117989505461846028) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 532505) (lf 1080987063388209187) (lf 8781713156148537688168) (lf 532505)) (node (lf 8389107765) (lf 8855355985369596788782) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1130511270958104632) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1062930883168043028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 9002839860469435924516) (lf 10134610055)) (node (lf 130303739125925) (lf 1008889885857398808) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368015970476) (lf 8707493781512778776584) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79174434898054) (lf 107215269134366) (lf 9076897053841562697766) (lf 79174434898054)) (node (lf 16308953267) (lf 810742494416699422) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461298487312) (lf 1044920335231418382) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1135041812513980628) (lf 9002893888271801679880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 9003083065844430651448) (lf 1237015)) (node (lf 3825655833) (lf 7084333445201925619756) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 6125057700878335901710) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 684626313432203280) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9298059832039456702516) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 138001863278660) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 1153030366190682132) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1107967979624464406) (lf 1138823)) (node (lf 3288653861) (lf 774698305979777040) (lf 3288653861) (lf 3288653861)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1098987171132375110) (lf 15503777959) (lf 15503777959))) (node (node (lf 684626317392527492) (lf 107212048023568) (lf 9003056033251550101540) (lf 684626317392527492)) (node (lf 91277957943850287122169894) (lf 6715425574329711493144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 140754333794312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 675614716265152520) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957261) (lf 819749701120606252) (lf 1071965570347876400) (lf 5435957261)) (node (lf 134702591025317) (lf 864790088797028382) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 137998642053140) (lf 14295802005) (lf 14295802005)) (node (lf 2056435) (lf 9076897037348888281096) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 1008916274136809539) (lf 9076861041537218084932) (lf 3825410057)) (node (lf 499755) (lf 7822320301741961707564) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 1130534359494672422) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 7305739393590442262542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 1153052356557783062) (lf 2483200005)) (node (lf 3825606665) (lf 9297978747454954586128) (lf 3825606665) (lf 3825606665)) (node (lf 125908377182341) (lf 1080973869248528456) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726091) (lf 17181925456) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 878307490654584856) (lf 1107976775717486630) (lf 42334217707533)) (node (lf 3288719405) (lf 7527136356769936703512) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097415308) (lf 891797947766325260) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312604388730732592) (lf 6789149491433807593480) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5570224147) (lf 864786796906020910) (lf 140753326932016) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 900825483422728222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843401) (lf 828747553654112278) (lf 1843401) (lf 1843401)) (node (lf 9445872513899808129212) (lf 8560036924712169029644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777367054) (lf 123158389325902) (lf 1153056757825585222) (lf 10551960982613777367054)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 138004279394352) (lf 1925349) (lf 1925349)) (node (lf 3260721) (lf 738671705970737172) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 90165322580004) (lf 2617319431)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9298239993616737894484) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 140754334613612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 94568939094046) (lf 1044926379995037734) (lf 25840603766799)) (node (lf 7583703057) (lf 9298077831044803428376) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 747682759824424974) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 140746615554056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 954862087988478004) (lf 1153030368606601272) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 1080976068271767582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 882795697320525860) (lf 2056413) (lf 2056413)) (node (lf 1157563658807279808) (lf 1153029266142167052) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 794689) (lf 1135030262339436640) (lf 1153055660595642472) (lf 794689)) (node (lf 12953559221) (lf 1135002771931119662) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 138001057972280) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 828743700665794580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 882795692287361060) (lf 13355901063)) (node (lf 130303739076749) (lf 6641602569237720039448) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1130504670667014152) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 639585917098639368) (lf 7584211051) (lf 7584211051))) (node (node (lf 95667109314694) (lf 10939383838) (lf 891813885987192880) (lf 95667109314694)) (node (lf 31339638579221) (lf 918828887084204062) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512450370236071954) (lf 1130534357884059662) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 1135041811574325428) (lf 8707754990291166740488) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615582834835) (lf 918841539252813888) (lf 891820483728162884) (lf 100615582834835)) (node (lf 466997) (lf 8264925065921484406828) (lf 466997) (lf 466997)) (node (lf 6241820749) (lf 140754334023716) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 738668409583337486) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 9297843639466133225488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 9298077846437966217268) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 140747421122580) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 882787995705966614) (lf 1204363)) (node (lf 3825606695) (lf 7084333429808762830864) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 7822338327135587500096) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 140754334302278) (lf 7584161865) (lf 7584161865))) (node (node (lf 900803498022609030) (lf 1080953530431176720) (lf 9076861023945032040484) (lf 900803498022609030)) (node (lf 91277957943849737030778894) (lf 810731501045317656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 1130484879725854732) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946225) (lf 6125057697579801018376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398537) (lf 918828887084204067) (lf 129749620490288) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 954862082686615582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728711) (lf 1130533258775068692) (lf 1728711) (lf 1728711)) (node (lf 1711436585663037500) (lf 639588118269378572) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10268893321) (lf 112155421147203) (lf 1153056757691367492) (lf 10268893321)) (node (lf 1414164371881738282) (lf 7822338316140471222316) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 882783597659455502) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 10920940896786848202788) (lf 9298023783451228373008) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112709673787531) (lf 89620398850072) (lf 8560118003799113007142) (lf 112709673787531)) (node (lf 4362477615) (lf 8855301930079440338968) (lf 4362477615) (lf 4362477615)) (node (lf 61028197523471) (lf 1130531059214909452) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 8707610875103090622472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 95668451000366) (lf 1108019656671526960) (lf 12013723795)) (node (lf 101717107957911) (lf 1008911876090232862) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239449) (lf 1044920335768289302) (lf 15101239449) (lf 15101239449)) (node (lf 210014640521278) (lf 76971183046668) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 794655) (lf 138551552344142) (lf 1108013059601662032) (lf 794655)) (node (lf 9224227824150015983770) (lf 8265006131814288850990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 138004682096688) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 9002749779680795328532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 1098968476816900132) (lf 4764852231)) (node (lf 59926672416781) (lf 783709901133430808) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 698136016694919176) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091565) (lf 140754334629998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 98966985670686) (lf 8781695105466144456742) (lf 43433863667727)) (node (lf 3691421747) (lf 1134990677303214104) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 828747553117241358) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566549) (lf 8560117987306438590472) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 1008913530995081268) (lf 140749837041720) (lf 117110136316053)) (node (lf 35737953558581) (lf 131948912164894) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 90170356006948) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1098955282677628940) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 684626310210977808) (lf 1153055660864077932) (lf 417827)) (node (lf 16980091061) (lf 7084369478396991160372) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 1130533261190987832) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 9076626827968315326484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677860873) (lf 734170311808974864) (lf 8560181053094384680996) (lf 1677860873)) (node (lf 1062944631225090188) (lf 774702704026288152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638012041) (lf 1130512367248523272) (lf 15638012041) (lf 15638012041)) (node (lf 7449960495) (lf 8707502788712033533960) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854093) (lf 123156241842206) (lf 1071957873766367280) (lf 26939175854093)) (node (lf 64325255864357) (lf 1080958476085461022) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 140754333843470) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 1062924286098538504) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 954870336271843392) (lf 1153030369411907652) (lf 12282159251)) (node (lf 4362543129) (lf 810742496161595436) (lf 4362543129) (lf 4362543129)) (node (lf 761933) (lf 1130504672680280102) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 747675606690611214) (lf 3244303) (lf 3244303))) (node (node (lf 3691372583) (lf 819734300642754576) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238779568176) (lf 8855446060660679245876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 1107993270875504708) (lf 7449927719) (lf 7449927719)) (node (lf 3490125) (lf 9003074038853966594068) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286739) (lf 3211601) (lf 6789140491931134230550) (lf 286739)) (node (lf 127005875364007) (lf 954842291477135376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 138001997496390) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 783715955024183312) (lf 1062939679261327396) (lf 84122371432583)) (node (lf 26941189349415) (lf 7084333434206809341976) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 1062934733338279944) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 666607517010395144) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473615) (lf 138546786885662) (lf 107757508788272) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 900815587817930782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 85222083657748) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986815033) (lf 8781695088973470040072) (lf 7986815033) (lf 7986815033))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 140750642348100) (lf 13745439023113)) (node (lf 106115288703129) (lf 7527091331768779194412) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 91269867634726) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1153012773601722382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1153030366324899862) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 9297942718657935556624) (lf 7046750217) (lf 7046750217)) (node (lf 97926681079912863791333380) (lf 8855446067257749012544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582820) (lf 130852286480464) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 107212584501272) (lf 882796790993518630) (lf 13624270987)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 738665111048454152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 1071984262045827120) (lf 79724123619464)) (node (lf 1499191) (lf 900819985864507422) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 140747891441684) (lf 2023623) (lf 2023623)) (node (lf 141304224719069) (lf 7231862344203410636812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393353) (lf 1008918479804039244) (lf 140750776565830) (lf 12416393353)) (node (lf 2056381) (lf 1080958476085739564) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 107762541953072) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440941) (lf 140747018469390) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8781397866791225835556) (lf 13221601413)) (node (lf 7181017131) (lf 8855355968876922372112) (lf 7181017131) (lf 7181017131)) (node (lf 98531217785703672605851654) (lf 8855446073854818779212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792429613) (lf 140754334580840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774698310208405636) (lf 1008889885857701912) (lf 882796791798988838) (lf 774698310208405636)) (node (lf 4362477613) (lf 8265042148516679974936) (lf 4362477613) (lf 4362477613)) (node (lf 62127843434573) (lf 1098963530625744908) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541480) (lf 882780298319101960) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3556941843) (lf 1080959579020197934) (lf 8560172056890246201400) (lf 3556941843)) (node (lf 135802102669479) (lf 954873077803057182) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1098963531296833558) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 140746883989516) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6509813777) (lf 1135023665269669972) (lf 140753326932048) (lf 6509813777)) (node (lf 8389140541) (lf 9298059828740921819182) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 17181138992) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 891794094777827348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 828752496758816804) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 918817891967811608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 738675560167014408) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167116) (lf 630578717843881992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96216999387275) (lf 107214597963806) (lf 1153051258119880742) (lf 96216999387275)) (node (lf 12148170899) (lf 9298167903037351002136) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487368) (lf 1130512367651176462) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104664576181) (lf 8560172030501967134728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230218758660702340) (lf 1008906383028650038) (lf 8781713129760258621496) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 1080987063388209182) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1153052355886694412) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 7084234350616960499728) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7527172400960118521908) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 891820488761327684) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 1153029266679037972) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1153011674626949142) (lf 1204357)) (node (lf 1035923583015338118) (lf 6420241635954756255760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 1008906378532208694) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1130533262130511942) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 864780748316999696) (lf 140748494864420) (lf 110510650499205)) (node (lf 61026049810471) (lf 8264925054926368129048) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 6789077433839769534472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175837705) (lf 783720904101576748) (lf 108857020432432) (lf 26939175837705)) (node (lf 134702591025331) (lf 1080959575597105182) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509764628) (lf 1130511268542185492) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105719864) (lf 9076861008551869251592) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1677893641) (lf 109964249645128) (lf 9076843027138708570180) (lf 1677893641)) (node (lf 105565532897432) (lf 8265006130714777223212) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1044913185855242254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 140747555340310) (lf 2483101701)) (node (lf 3825508361) (lf 7084369458605781860368) (lf 3825508361) (lf 3825508361)) (node (lf 125908377215173) (lf 8265060189303468556360) (lf 125908377215173) (lf 125908377215173)) (node (lf 131957033566408) (lf 135250333057104) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5167489035) (lf 819744752580083736) (lf 1062940778772693030) (lf 5167489035)) (node (lf 1071952929991475342) (lf 8855256894083166552088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 1130504670935449612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 9076536749378697986056) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1071986461069115440) (lf 1204243)) (node (lf 65424633258023) (lf 1008906378532012062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843413) (lf 747682760361295894) (lf 1843413) (lf 1843413)) (node (lf 9445872513900345131228) (lf 9002749775282748817420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 172045) (lf 116561319460942) (lf 1153049061244076102) (lf 172045)) (node (lf 2056383) (lf 8855446056262632734764) (lf 2056383) (lf 2056383)) (node (lf 843811) (lf 10402529328) (lf 843811) (lf 843811)) (node (lf 3522863) (lf 1153055654555844622) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 828752495148138532) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1134986279256702992) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 1080987063388209230) (lf 13490512007) (lf 13490512007)) (node (lf 132507057873101) (lf 1130537662727225452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 1134996726496591896) (lf 8560181054193896308774) (lf 918828891447050372)) (node (lf 62125695672337) (lf 7822338305145354944536) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523123217) (lf 698139315632504846) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 1062924286098276360) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 864790095440904244) (lf 891813886658396216) (lf 3556941829)) (node (lf 7010591510958326464662) (lf 112155421147166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 137999715532836) (lf 1827037) (lf 1827037)) (node (lf 141304157438144) (lf 8707691942095406694412) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794649) (lf 1080987066810892384) (lf 9076861061328427384936) (lf 794649)) (node (lf 499757) (lf 954858784151945262) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 891813891691561016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 1071938082557001748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 130303739125901) (lf 1080947480969068568) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 85221278351368) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 1152998479547695112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 109962102112286) (lf 1153055656166457382) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 819749693805658142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461298454544) (lf 1130531059349127182) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1135041812513980596) (lf 1153029265873731592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 30238650343447) (lf 1135007172595253302) (lf 1153052358839484472) (lf 30238650343447)) (node (lf 4362543157) (lf 7379481350381815316524) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1107975678689460260) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 738668407435853838) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 7822338320538517733428) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 1044942876092203076) (lf 16443547813) (lf 16443547813)) (node (lf 3227975) (lf 1044916484390387732) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 140747555078166) (lf 1204359)) (node (lf 3825524773) (lf 8264916043329066860560) (lf 3825524773) (lf 3825524773)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 954870333050617872) (lf 9076843009546522525732) (lf 7379382255801213173892)) (node (lf 91277957880799342247591950) (lf 7084360455804573614104) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 698136016963354636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 864785697394393132) (lf 1107994367903711280) (lf 44533509398541)) (node (lf 134702591025301) (lf 900818886352863262) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 1044920335634071572) (lf 16443416725) (lf 16443416725)) (node (lf 2056427) (lf 1153055654153191432) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 1153051260133146692) (lf 84122774184073)) (node (lf 516147) (lf 8265042159511796252716) (lf 516147) (lf 516147)) (node (lf 778319) (lf 1098969578946330662) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 828740402130911246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 1153055655092715542) (lf 4630683653)) (node (lf 7046897713) (lf 864770298527350800) (lf 7046897713) (lf 7046897713)) (node (lf 8412670172896167502018) (lf 1135017065582280776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 1062977065811017832) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 900827138058944536) (lf 140748628820006) (lf 5167751181)) (node (lf 35737416622125) (lf 864774696573861912) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806791) (lf 85221547048972) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192107241) (lf 7305658325498614562824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 900815593925050414) (lf 1099009158747635760) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 918839882200645662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843353) (lf 882790749182656534) (lf 1843353) (lf 1843353)) (node (lf 9335178535360133824700) (lf 828739301008605196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253977) (lf 131952334995534) (lf 1062977062656868432) (lf 253977)) (node (lf 1400987) (lf 819750794927980590) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 129752774836272) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 738671708118220820) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1044925280483147812) (lf 4764803079)) (node (lf 26941055131685) (lf 9298167898639304491024) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 9298240000213807661152) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823949) (lf 1099009161364930670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789811215) (lf 95668450738206) (lf 1062940778772955174) (lf 43432789811215)) (node (lf 62126769446929) (lf 954846689524039704) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 1130494775464869902) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 1044936275599687736) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1135019264605519902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1130511269615927332) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 8707754992490189996044) (lf 3162371) (lf 3162371))) (node (node (lf 6510092305) (lf 1135030264486920288) (lf 1153056760107286632) (lf 6510092305)) (node (lf 12953559213) (lf 8265096203806836424750) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8560117993903508357140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 8560172045895129923620) (lf 13356032135)) (node (lf 130304812884109) (lf 7084324427007554584600) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012101) (lf 882790748243132424) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 6789041405042750504968) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 13086867486) (lf 101160438923312) (lf 1187857)) (node (lf 29140480991253) (lf 94563234840606) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 1098963530759962638) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 9002902895471056437256) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 105564055650368) (lf 8560181070686570725444) (lf 10268893331)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 91269867372582) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 8560027918612425900046) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682161262724) (lf 774698303697960976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 1008905279020580916) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1071964473856475204) (lf 7047274567) (lf 7047274567)) (node (lf 3375437) (lf 8781695095570539806740) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 8560172038198548529174) (lf 1335435)) (node (lf 3288653833) (lf 783705505234534416) (lf 3288653833) (lf 3288653833)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 860233) (lf 127553751547984) (lf 860233) (lf 860233))) (node (node (lf 900803498022609028) (lf 1134996725959720976) (lf 9076897052742051069988) (lf 900803498022609028)) (node (lf 96218744414351) (lf 7822230218754297856024) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 698140415009931276) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 738665108900970504) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 918828892922937388) (lf 130849266335792) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 1008905279020367902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728663) (lf 1071941933398343700) (lf 1728663) (lf 1728663)) (node (lf 1711436585662906428) (lf 1152999579327774732) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12416393367) (lf 112163272900684) (lf 1044943972181082182) (lf 12416393367)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 140748629696550) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 1153029266276384782) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 10920940896786848186376) (lf 7527172381168909221904) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8412670172895966150788) (lf 1008918473160114252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930564993069) (lf 1099005862830047336) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95117487743109) (lf 83568118751256) (lf 8707691956389057855526) (lf 95117487743109)) (node (lf 3288719377) (lf 9298023787849274884120) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 1062934733606715404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731837160) (lf 9002758780282980319240) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 107214061289518) (lf 140753863868464) (lf 14161436819)) (node (lf 135802102669491) (lf 1080969471201902622) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295834777) (lf 1130531059885998102) (lf 14295834777) (lf 14295834777)) (node (lf 210014103650366) (lf 1044912086343614476) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2080579601) (lf 1008922875703066708) (lf 140753058463824) (lf 2080579601)) (node (lf 1548349) (lf 8855301942174068244526) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 134150821412912) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 1153011674492731412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 1107975676205858852) (lf 2617434119)) (node (lf 59926403915789) (lf 810731499300306968) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057627309) (lf 140754334679156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81604190059559036492267526) (lf 98960543219742) (lf 9003056034351061729318) (lf 81604190059559036492267526)) (node (lf 7717953587) (lf 8265096191712208519192) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 1130504671069667342) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 8707691939896383438856) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 1080962877555081268) (lf 8707908139066776682552) (lf 117110136283269)) (node (lf 3825655861) (lf 138546787237918) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 137999715794980) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 140746884251660) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 6346364587667236257808) (lf 1153056760375722092) (lf 1351843)) (node (lf 16980091053) (lf 7822239241346715402292) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 1071957876786708536) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 89619861585936) (lf 8707755005684329529380) (lf 40133852274697)) (node (lf 1062952877763674252) (lf 7822194189957278826520) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044945627757707400) (lf 85221278613512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927759) (lf 1152999579059339272) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898509) (lf 123151745310750) (lf 1098979471933243440) (lf 44531361898509)) (node (lf 64325255864341) (lf 1135001672419213342) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 698140415546802196) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1071931485487497224) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 1044942872669454404) (lf 12282159239)) (node (lf 466969) (lf 7822230229749414133804) (lf 466969) (lf 466969)) (node (lf 1024093) (lf 882796796832153638) (lf 1024093) (lf 1024093)) (node (lf 3162391) (lf 7305658328797149446158) (lf 3162391) (lf 3162391))) (node (node (lf 3691307015) (lf 864770297587548176) (lf 3691307015) (lf 3691307015)) (node (lf 141300197744825) (lf 9298167918430513791028) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663)) (node (lf 3359055) (lf 9076861015148939018260) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de636787250dd94dde35e908ea6eb09441de52d9a5b21f8a394c7290ddd4dce303841908e2114a9b3c04b26cd4d862d886bb26c14dc634b8626a6df1824948536d882211229b5c029006200b47db90750a2a4da620b85e326cf11dc21e5365a1121aec84753638822180422453618c6242229afc04301a14d762089340a6b7002c00d85ed0a2610f29acc51502c54d5e93187eca6ab145c18b81668f3720743cd5353830606847db813126854d462ac84aa8a4b149428f8568a6974d2c3ce534f823241529a6c5c50dd94d2e3eb87f508914af620c846f25794d2602581a8a68f01dc9005335881e018422c9341266a05ca9a2c5ed0a264afa348c4170d214d0e208844902e24cd699a87f0a68317fc224533f833a0d5e033809a86ab0d541d48356a63300ec0909318a67b01640d98170a677178431553398dda0ba4338477d909e1df299bc00f0016060299ac8430f054cce23e809c864b01c42294321864a0e84190526180ee49825f2d33317ca0f445bb5333878e0f041e18b84a663077c02281f08deb0dfc1bd8a968de304dc0b046718dea16dc378466d8ce216d4336532f8b0a1d0c2d3532d8af602d48f8864b04ce4cae43387a9909a1ea2994c5f103f14c9e05180c6a64b1b3c37753238d2a1b0a990c3f7069d4c7e2d9931d8b6a1a32980c4d526014c4e8ab915b0d324562980c0d90cf63e923d2d3130f494be697c93011e3a044c7c6531b95b21a0c54753198146032a98bc7130e9d4c5688e911f0d32446a989c86310e14c460e581b914dd4c3e1fa92708e6b19e439a530983a64c223eac879073a1f7c3ea530d866a4c2e43987cb90ae1f2a984c1cb037229b2983c5b30d194c161fa868c881b074c206530383a2072c0dc8a62a603041c07d8f3ca5ff028c06452fd835a032297dc0a301d94be60848115023e3c6a97bc1e30496009a97ac9dd037a27c2715c7031c554bce301868aa5e30fd420152ef8032173a976c601088f104422352eb85ca0ef2974c1091cf54b9e0f0860f0b9d4b9623d8624a5c7183c034820ea5c3026c96fc09d25bb019409452db8512287a516d2db145a1b7451452db8dbe1b8c52952d990ba1db296bd2ad10094b563f5885b0ed54b4e6e092d18e063712967ce2d259b1c0c71852cb88d2117463e52c984920aaa963cde305f63492962c3d725054b0e28292c190ca204e42b8812a57f105c23c92bd808210f2368c5cf0e2a1b442b452bb8fd6112295cc4770c494ade52a92b583722d9a959c6030c4d4ac61f183fc90ab219438687618ec22152957c40f084d110e2088442a55b216c3f552ab8aae159c25652a980ce025a7d8c10d0236046479e4195831e062c0ca8fb0a54f27740dd89e6a54b0aac34752a39a2e063c0c28c8300ce34f2950d2a118c6061463052a1831e062c67f529f8d72179c392874b248a14bc376529d881e17542318426a53709241de52998dd61cca068c13702c50336066800d01a147c61e8864b0e411cd62bd864123e110360e581d1157505ae2c5873482cb0594007816a8817077c01f85ef062a07da04fc40d073e102a04ec09f0016027294bc04b08711d76004875d0eb54a568f5881ea527178c21b529183c20d14108528f8c120842946c5e10c4d4a2e17683bca513161c258528785ca0d42942c41703be01340135283849209e241ec85b107933ce67a8cf30ad14a062f8804d087549fe40e87e68f2f21743cb527d8c0e49e209cc139077902a60d680a8a4f7029c07652798832114a93ac60d0c2a0ab2900c41924e91ad642386b49003480440052778c661a2a93ac61508a5084e0f08212a4e704f40c0527184920ac2937c7e50eef213c3bb526d87b210223ffc86f0ffd20de4278836a4d71b3c37647c58b0612b23b3c7670f8949a635e911aa4cf16141ee92658e261cd2931c85d0fc5498630a82108ec71d8c400525f90c61e9292ec8611041496e2c584b2a4b30f5c91252578f7e215c3c45255835a03b2929c6df079a1c7a928c61b03d2415a927c6330cd1493691b86b0a4971efc42b8864a493182c345486d90da21bc3dd524784920ab2317c5b30e0118b631685b30c5d49162df85c50d15490e2d985b50d1549062cb91f4a47f1d94434523d8c161c0291dc677245a48e6359923790da21bc42352358c0618b2425c7631095483e1e7920ea46747ac42f523190e248be4309218a45b165c33b8738a4570f5c201521987964862914c38723d1489e0f181e507794896124827ea447121c2b452218e260f7c3328736a43f186c359521d80ca026400680eca43701b407647698ed21f1c19a52198afe1b7c38f478790c61e1a90bc7db0f7b218c3de5215883610742b452138616482a8f7d1ef0d6948463218266a41f15fc3218720a41b0b94905c24907b60ef2904c8610fb5481e2bf871e8d27178431246918bda10f2079c6910b7a1a4a078c0f1002a03ca902c87907fa1f763b387dc8f5f1d9c3d752038cf21bec39d482b8cee165c37d87388eb31d6441585b0a403213443a51ff8e7e47f614c91fb90ea1eb642687aca3f319e48fbc59b0e7d47d633b873e8f5721bc3d551f3826e009a8f8c6b10e4247be424886190c621823c8c86f0f2147b643b879590521e528f5c86f10d947a61ea8402a3cf0f6c13d478d90da21bc3ec47658eca1e328f2c4850955478e31c83b70ad1) (ReplayFast.packedGroup 6 0x10423c933e8fe3036c9a5806920f6001c0d387f108aa116404d804120e91fc606d934b034e01a441f908d03c23edc003907b0bee357c6ae870321164d1483a9089201204c49a19335064e082c1c6838f07aa0c3c1fa83bd053e1fc2844c00701b601a441f908d0e06422c0d381e120f6357c6ae8345041608441c6838f0c1e0f5418783f521120ef414f8f75097a1bec55553678e0e4f129b2c00d01dd4d2e8339341800e08dc82a526183c20d1c309820c907f078441f481190c62042843c40f0851036e06d9054a10b179c9bc4ea783c23a9a795d34706a93a9e1a2926081b7036c753483f8c264e123adc5f726d9114e02580d081b708e4003d08501b6181c20c800708aa1d6c2298ea68fd706843f5475ba71a421406d86070832001c22a875b208120b62d8883f10ba20b2420c607106b1064229c06b08a51d6e03b845281b7036c028907b0822421441a8ea700ce01a4032900920823dd40ed86011082180c3029089211a0a4425e83310eb5210682a88351d4e4214003907b08aa18ac2ef90870c5a036c0328f7500d2410402893650512180420884bd1e56210442787ef08953cae25e86310d3a1a1241ad085273a4d0483d479b90ba20d23adc2030f36112a06dd07b0eb6036a3bcc85b0ef11e6642788408eb710440038455210a41549a581a70c5a2a6c04d86971f6e010401d90751e561d6c2fa86090c0618148209089211a076c14580630df6080c3cc885d106a4ddc3f3c25d0bae124c9d6475b800e1154842862d0d2e18ac2e885df210e0974249875b0fce207441c864d0c624d929a5d055210a3a9c9a58609043e41029a5cea726834214003845508b64e5483a4a9b83461fae01e809a8eff178c3bf475b8bc641d42e8875b006e10aa06dd3b920ce42149a0900901b642143049067000e11549c88ea7276218ac99d90750bbe422c843934b013600f401d8fb706423cac3ad82ff0926062454f87eb15354d2e84590091eea419c0d18fb7064206cc3ad82ff0a662c7206dd08520ce036c9a0c52b211a4d042f093bea683421430480070f9b1154315477f8a2a4d9a1a5c86f0f9a0e7206dd0850c12419c003845501b6423499d93be81b74154842860903c2419c003845501b64ec4315820f04224cec83a85df053e0d2c84590870efe00f401d8fb706423cac13e875b05fe124c12e8b7b16fe1fae2c384b48eff42142ef9087211616e482a9067000e11546ae80990136048407381a31e5609f40138fb7064209740a0875b05fe13e45bf40dba0ce08d47534007800e036c0358ea700ee4e3a06dc007210a41ec06d806920820194033805120aa3dd480482890c02076c23e934b04060c9c198908d0c0a18ac2db870081b7421400380db2082415410f8ea68eb7178c2f093a320e9036e753875b00a201cc037877f00e640240c5875b26d601bc7ba80732012182483d8051003204042088d5f1aba02143b887d70fea4d040b8908d21120d1c1c6838f041a0f541fa82a1077a0c3406d8fb68eff3dd48048ea70efe41ea06dc02d01b51dfe0c1936b034a3edc08080db8262036c042475b8fd601a49dc44498bbe18cc35b866a82e317ec25e844681b71dac42d877f0ee21f5c3fa876d10ba1d6c208844902e211142d780db00111fae83393891d4d001e84287eb1d4e001c23e80f7013200ec795811320a9001e3f58ea7210a001c9b0c4190c0e11d4229535383c249820cbc19701354a3e0f0928e8fe306cc7ba40078fd63a9c842800708fa060c3f847b7830a3eda003d0850fd63a9c3db907b08fa001a95dc5e10d764aca3c1c4110fc2216c95d4007800e1e0c04c4007800e40240cd87f181361e0e01e803b26a5001e00390410c02018c3c18f2b0fe2026c01e9353a73e3eda3f8c1a1277510f620b843c8f0700ec090809b1eea06cc9a940078c5a10440f0860925220844315933b20120c9c1a385d10bbe422c030908d210e1b342ff93410fda1fc442e8843105a1e0c0b9800726c2423a9e2c52b21191ede3db85d108fa4f129e5c447279303849e3c77d0fdd4f16315860927714f0e2f093c18c0a189a9dfc70521154eee0d78fb68f6f419c3db93baa77341049dc9066a76f0ec415547b7a0f64edc795906708fa1eda9dec6270b9e094434382b08f6f4ec483a80330c1207841078285082218b431586970bbe421c24984270fce20743db905504ba0fec16c53b7a0ce4edc9ddd0412773087482a53b788fa18240f0820f04220fdc01d90670136026431581210bc241547ba908b07f64edc804834d0e0a42329dbc1b3166a48a41ba8b16a76b0e8c15553b387e60d3c1d08402a76318249d7c47b27294d3e42d877e8fd74d3c3f553a7882e011c9d353ad8c6219329d5c31702c94ea62e085c3004d1e6e3cd87f2a74f129c21d53a5894a127c2b453a38a06422a9bbd377210d4e8602b935ca73f06bc79547eb8fd642129cec609271d4e6e42e882d0b614e660f08210a72f181c23693958bc618aa9c9d2d901094e469c490668fd74dcc83d938920ce1fac9c7d041271b087c82a47eb80ae10440f08609252208448048347211a4d043f5885b0ed6015c9b5938b831602129c4c23520a94e1e1458684a70b0d1c1085383881e00c421453818d6e180c347537f8d6e49da9bec0ab02594d9e20b9366a6f71adc347534b88224d2a9a6d34d0ccd)) (q (ReplayFast.packedGroup 6 0x44cc7b18117279240cc8ca840f0066123c9f193cf1f52028402c81d900d601a48d890e508ae12e402d41d9a79240cc7b193d322d2069c89987eb01363ffc01f8131213a076412c80090ee602e29e7d3d322d2069c9e4903300ca1fac04d8fff007e06149e7909ca7c744cc22a847308fa46c48e780610d56088483d93e321c94f267b193d322d244cc033934b232a4f2422a847308fa46c48e291cf022e123c80486ab0fca202411084eb21ca12dc25c834523b24e7c7d453c99ec6019c9e991690fd64f22954c19d25514f4e9f491331ca63944114821d213a4f4c87253eb807e02629f4d1cf046e44ca9f3c0650242067404b53e588fa00fc99f53e380d212dc25c91d910863ea29f0c5ef03ed4f7e17283f706a54f762d99278a7b716cc0fa53d987b648929ebc0c3095d05de0bb8140a7ab019c0cd809aa7a700fc03493c4a7a317940fa50678972419a9e7d19503ce44cc7b1827d095e09642478a7a84e309c40f852118c0648429e6c03f04f94f260d78ffea78b18242f29399041e07dc84481f4a77f17c40fb53bb87ae100c9dcc3ab04fd4eae2f881f4a6c300fc0f844b580d64d82257c4af0aa612d29d3c65f0d854e8e80581851f714e7e153860f0425210e1538842a73b01849b65391870a100a202c3f308094e3e019848f20f51f3e3d487cea0f713ac403880524c64ab483d538980ba05c414693c8a6f31aac34f905aa6ef0b9418d536f8c26083a072c2510b9d038e072800501c54dae0a08026a6cf16f4333534180b24d029b1d08f201149be2eb80a10066097405c926f255d016e144810b00b60284019848f01c21dec3bc8775100a02e416584eaa6ab490c95953438c064dfa9a0c1b301c9421e27f8037210d4cd684784eaa667357496b84e8a65b177c31353298ba24aca976c3f5080d4b8e2c184aa82af055c0a05009806640222ecc5d9210d4ae61cf8358a53b010494cc5e308754a5e2ac85a6a52701a404d52818c0a18aa910c1bd17d5484635d8624a40f01a404c484d909a41a481e8221209d478e2d492ae8f0700cc2fb87832011423e40487e48a331464348508d86d62c9a845cd591ab615a2840c36b06ea2c4a83dd2af0b52111a83ac5f7088d419e2fb86ab088e415696b84eea083177c3125009891e4a727dbc5e908753de61fb83509ee72174316486f8d7618b2431c84f1ee612ec840485d8e92027a42dc87110c2483a42bc60324ed213e25c84b71ef121364269057043a410a426c225046e40ea421c60f041d20c655d81bb14d920be03193629053019493c482780c24d0a40ec3d12659206e38b91e290330f4490847e78d3a1f9a40bc71325311f7e2f192b883d707640f54423881e108a212c40f084910ae207842a8407076c101444588221112225c41108951e3e3ef878e901720a440548159052209a3fec82910291f5e41487fc8ebf1f5c3af47b98fae1ee23b8c7d70ee113d640e84f48fe720743f947fb909a1fea3dfc8570f7d1e8642b87a08fa7218c3e9475790c61d5a3fcc8630ff11536437854c8f8f21bc3e347d190861f42404c84f10111dd642e87748013216c00445b1906216c2406c82f0b61153640b854c9017206c2a647d39032153227ac80d09e91f4640584f4873b1f441ce47cf8fa60e723abc7cf073900263ab80088ebf1d7c004417180ba05c27bac1a726650c9620c83249abf077c9944d5d80c64bb20b5c71302d51f8e20b92968f6f0fd4915475b882e4a4a0a0c1ab02811b5638a86d484a7078c129420f83c2083a106c1e10419122620d848883f3077c0fc41f783be07da0f9c1df03e507d60ef81f4841707841054439882e10e221fc417087d18e638b86388e671c4c39947318e261cc2397c7130e5d0bbe0f282ee83e3077c0f847378e261cda393c3d3240d10ee20b843a886f105c21b45d380e64dba151c417250108462c59220825f01740318f6c81b70ec41d58350800f357c00380db1aba084403385d320f604bc02e80631eea41040f0872720aa08dc833834504160a8c14f9273077a0e341ea838e8e4f084406d819b25c6419a2e9c52904210a0e2d5868484fb09f41d182828423084406d937700d24024030907b085318542399278884f11bc93c421181b604bc003821126d64102187c60d24f10846239806b240104be06d800720f61edc097845920ea4d149bc412fa0aa001c9aa908d025e4cd209bc6330ccd04be3db934120ce04dc7db80db000e1c0c845934520ea00dc84785d300ce04bc0c1907b0822357c6ae81e10eb60d143f6838f071a082c108885d07fe100418785bf0b8216cc2de87e3077a10a4213824f09fe122c37684890e4e14929aac52b0f6d4d063db92e3a6ce001a3dbc12f20121edc82a800725c64cd61109040a5c7036c0978183000e4b8c83387f1211a1c0c845851727554b8e11b8006a41b17a49d3508987ee4832152c06903c24b8c30782a1054a4e223adc0070eb641ea2e9c0db000e174c2ea908b268a41d23f8c069107d04be09793768f3b1f5c3ce413781b6068c01e8007026e4d549bc412f81b61fc40d1803d20f6001c034908920124d04833883f1536423423c870320ea422c28b8317071a059c193812f26694226003908926ce419a9c6c48709614e26108938586760ef23f8c7f126ef4ddc8205379a1161c0c9e25377800e4dae1109054a697) (q (ReplayFast.packedGroup 6 0x5094393921929972d1c36b946b162d502e1ad8385070e2c9c58b861b0df61b7ca059252a9930c9c0fe836b217a52948b054c7a3d2504c59354c58b26504aa61c6fb0e19512629b9448a97f0f7ca3151f5817e52fa2ccc59907e247d2a60c6790e7d52fe05d8026a97b0b9418f54bb8ab212c2a5cc791036952de2f4843ca96b1b9461c54b38b36504aa04c5770e1a502438f54b187fa1f648f59410a4130ff49048720a95f19dc92654ad8abe12c2a55c0c3025912562418494a953186c38754a783f60cca61cc3cd1871518e2c29462a94b183c10654a380de0ac2a50c59b29331bec39e941f0e1527a64f494992891527e27c8140a93b0864856549b840a03a4155549993d214dc55954978fba2162a31c74328c5525642f9252a923166406e81b4a90309e4a39c5eb03ed30e618387bf10ca1c7a520c1bd037229024f4c3d713d2520461c87b708060fcca42948d0d2e51ca4f4c9e9070a5204a42835b292230e2a49c3d7283952462cd83f10c361bec39e948f90e61d843874c39a902166c1f889e907ae30e49f18409013e0fd41ad8387290a4884a3f948d837a2f1261cd481291a52044f48c39070a0e1ca429489290d52363a2948b837a30ea61cd48718720f5c20183f3290a52262cd941310e221840de921917d530e61eb840307e6521461c9487837a30f2a42c1bd180d30e61eb84030752166ca09887110c250940de8c390e4e057436b831ea90707f419954818a6e27a2a3fc2dd0df607f419987cb10e6504aa3ec61b10e61d8437d870ea8f704a4096824b28f3021c07a5477a45251d60ae83a9063d51ce316861b05820dac87c547189061302a37c57b0c8251b61e98720a8d7057418f54658c361c2aa30c06f004d2b0633c8677178527a60db8ac7036e518456483d707e2166c0dc89e928ca2b04a0e8a8928d303cc160913a850f0a1c1994ac1a8ca1d1c56583d30afe1cfc438886124321c9c3908a990dba18ec3208ac51582160406184b1025204b49ec848728cf019407a54658cee2b0aa30c3d7036e2b1c3a4946115961614a31c65d24c951861eb874908120fcc554885d0b3651842978ac4a8c30d6ca2c4ac7837a2b1aa2fc869102a1682a2ec6fb2842504aa2dc36d28b31beca0986dd2841515e094812d04f20194a0354558cbe514e061827ea8a315dc929544f862e19c2a26c0dd18654936926873e95672acca25c1cd03762992559cab3036e2cd2a24c1bd03763062a23cb4b0c822d0aa22c643241e4cac131544387de0fc4583544187b25072400c801097d50fe2cb8483285d50f61e686e502a20c1c3e187bf0eca21940d88723015618ec13f543b8d061cfaa1cc6df286f0544801543585ba0f3436f92530296492c183543390e250c64309252a85f1cfc40084c0a85b0c8ca15c3b104f550a605581b0a84f15dc36e871ea84b1b74393542395c206dc5b154218e1a507e3b088728faf1f5c43b541d87ea1022a0dc3f5056150663dd9417a3d6504aa0ac59728270faca08c6fb0e79503e1e48575016e50360a881b09007182410647af8f5e200aa05c70b28131d844325407807e026aa02c1b716a9500e0db8b6aa8031f5c43453ff8bde07ca9fec8650ec21c429fdc1b715d14fe62448568a7ef219c3fd8498a3d30fcc1c091e8a7eb01240f853f387e206d439e816d0dee0d4a9f8c5e503e54fbe5d380b718814fb60f981f10b66002c10753e387e60e14203539f93da278406e89dca6af1794970c03f03e947ce03691f28a1b203c28651df80de4e7a8e7c071061d46c62f286268bb3140c2ec5133a55a4db2421c06f1085427602281f49e1f4d5c6ae47738be24b82071c049236101663b991cf23be0164787913301c64f8c115909ca7d3002c0fb53e38bca4aca948c07325214f4e00b8160a79f01242f7831903ed4f260238438a78b17c4026843ea6e70fcc91451dfa266038c9b991cf0d76477a9b9c05904723c3a9a0c5c50b6a1bca970c04d08794b56290851d0ad147661939352a38b14543f14519809614628d8c5e522d30c4c0fb50e580ea49f22eec5dd255d40ce24286389fff0b941a94f638c0e0c92236c5e303b311dc31541718c0e11b499d40e3a3b2016478780e30ee6473c0b88fff1ec601140ec4fff8ee6473c00580591e1e44cc10f8235045643948b4909d0ba601248198fff030e471402c8f0f04e24dcc8d851958c0e3ea6238862a82e305c484e85e508aa01647879133043e4394729c6090c5505c602c81711e1d1dce02c87731e1d394630a820e8ee708e489942718bf6015c01584b70222016c22340e380b23c3c07181d9a13a05c6115913281c70164787817122d2038c872821f226505c602c8f0f046a44ca071d1d92266471402c8f0f1ca6394408e8239239e17949e285d303ee014403b806f20660c4c8d88fa91ffe117c016818702e2016e96a808480b3394c728913327a645a402c803b00b611f48e7822d0442427487281d9054a038a0ecc31104e1038e02d84732362115402c803b27a645a40d3913308fa473c11090e500d202540908fa900ba17dc8e284b9088e1fbc3be80f720ce1aac8ec86c3051a2b6c0e180e280b7016401d93d322d2069c899809b013a4cfc028806b00d2019407b9033236243947d491c50c020a2425c93410efa1fbc2254059a38a4f4c8b481a700b2010423c92e080b3) (ReplayFast.packedGroup 6 0x2154393470d8e1a507c39e4b4da3da06d25a3c34b0f46098a563c3c905ba0d7c0f4830329aa09aa554c5eb03e52a660db8ac694cb06dc5544859836e2a621cec7cb07390c36a238b35061a2d2c42c835b168e51145324b4790b20d6c1868b4b288e2cd4a218859061a2d2c5a38b4d288e2cd42b8835b0b260dd458b83d5298e21c443093a2964f0bdc0d84859a9e621943df885f23d60824a238b35168e2d341868b4b10b253345a4859315e62994a789413164e0fcc1e8840324520e8458b81e90dbe0c141cb94f78e7a53d637b817b06a553ce1868b4b288e2cd41048af3168e2d3442c8a65299a2d24a78857124a62c5c1ea93a2a9e315c41e88387070a2c5c59382dd03d21b7c92994e3a4960c12a66ca6515e60f443a4885d070e0e1458b8b2705ba07a436f83050f761efc8f5886529b22d0c2c185a70b1e504a42cc30d1696511c59a8859288b073ca21c85d169149cea6c923f036121661048af3168e2d34a238b3510b22c9c1c09273162e1efc36f88650e4d2166a238b35061a2d2c1048af3168e2d341e886fb10b22c5c1ea94430e92538aa21d41d160e07f415a94cc90b3052c36f82dd10b149ce1e8838128862c5c0a586df06110c361048af3168e2d341e89447166a190c939835b29e22c5c1c09445164e2d2437d94f30ec2519436e830ca9e721cc43294130a8a1c82a78c35b0e3b190c1e886df0e3a219443387bf0f5253be16581e904c653861cd8304a88b511c59a9273070e5382a21c38103d22c5a939cb47169a08245799447166a49cc20183f507e62c9c42d86fb288549cea238b35168e2d341048af307a20f5458b920f10be47ac16581e924e65112a21cb07288619e439d54ed85ba0d8c18254638d2e0b2c30d837528c553a6121885f10ce1eac3d494e590960a54131821b0d5d49ce1cc9272a11b1d940d84b4784122bcc1e78b469c871d1404f4b47a88e2cd41ec820915e6390c3a3874516922d2c0e78a65168e2c5c1c394e90c5a186c8f4908d21f12d1e5a39447166a390c3a38b49039e29942c5820929c953ae2b685a0a9d30aec20183f5160d5396178874516960f64579862d05960dd430d81e929ca41a4a73c1f30bde17ac39b54e5870a415c59381f30df616dc2d987012255537e1c3809e9c872d1ca238b3507b205ac32d8e4316962c1ca6f94d18c5a186c07991d29c87510459a4b47a88e2d0c5a3887129a22d2459a874707b2390c59383eb0df610241fa8b070e76537e3418b44a9a32d1c4389447166a073c53283d911e253145934b4784122bcc05b9447166a1fe45a387470e8a2d245a5856f0c8a1374a6854dd84860aec1334b478f0e08245799447166a0f6404f94dd0e6616142c48b49168e073ca078a65070e2c5aa6ec20915e6511c59a83d9013e1ef436b94dd14ca537c2c294e3839e2d22a6fc20915e6511c59a83d929be2d2436b87bd288e2cd41048af3013e5374a70c1cf14c9537e36b87bd0f0e0f643a380b70afa06c404f94dd14ca052c0a68b17102e2d1aa6ec35b27c60e1c5938b1705ba536e0f48304a9b3192c2bd8722a9af47ac920544b8af647c2a23d44b288d53563df87a6a9a70e6c12b8304a9a312642418b44a99f0e5c18354cb89061262a25c537289553262ce85a693d30f9433b85972499082610483f913d22aca42cc3070e1a1d9e3b38858a8c718b487c5321840a4c82a23c1d5169127a64f4820903aa14dc5a4543d8cb2194632885cea86b0234096540b8dae1c9a9c8c3e50e7949ce9208b44841327a459a83d704122d240e78a6511e22c9c1f585930ae61bec39e887110c249cc5a593a3070e4e4458b8b07243250743a28b4ca747027c201874507522d349298727284a532a939c9e904122d2459a83d7039e29944788b270b261a5c93983f5160e19e49c8862d0c3653229c8c3eb06b60e1ca3f8b16a4e727a459a82091692073c532859307ae23c459383eb0df61cf4439876108060d6ca5448f187e64e42104c9e9166a0f5c1048b4d0e8e518c2c28b4b0e661b5c4788b271c870fcc20448f1a9262c1c33c94430df61cec4398761013e0d6ca32420993d22cd4a67857f07a60f5c10487b708062174583944307e62d2c33c8b270df61cec43888610e4218eca2380c3277508264f48b350afe0d6ca1e8b4b04122c9c1c08b170dbe494c477c61b27f90c362978b46841327a4a1e8b4b06b62cd4a67940b14ca0f5c47888ef064e0fac37d9435162e18b430d94d107fe534c104830d03f6390c41f861300de1c04922930e9c870d6c7228e4324160b6c19987c710a21c3a186c24905560ab40749245247a391472190e124160854186830b24e64e8a104c2491b6a36cc895920b05ce0c2c17482790e0248f48fa82090559534e58382c103fa44ac93090aca9a3524c89682c1160d50f61ad89e9166a533ca058a650afe0f4c1eb874929261024583944307560fcca2b8b2701561bec0fe943d067206140d8852f0f1e2d1c4359424a87b1f243e587c710c221cc42887210e761c3c31d86730c2e1b02a1ac57f2869502e2bf83d728162d2c3a4885d27c610241ad8387164e0eac58b853d05ba50f45a354cf93d22cd41eb8a0103962994a058b4b0e922174a4993e3160e2c9c15f86fb03fa53368a09261216d502e2bf83d728161edc2018b0728860ea41f98679164e1bec39d887110c2)))) (q (q (ReplayFast.packedGroup 6 0x540663b803f1aa953de1a29336a9e706ac0c18193030e3544695834503012dc6a798b7129ee53ee63394a10472083c3048d60a9ef2dc4a7994a1045608b4107860919052dc6a798b71194208b410a8cbb29f232925b8c5570ace10ec02084b3074a0edc13f94f329f6521c0208b7129ee35525b8c041045a08545b884931bde53e46bf54fb9ad208b410a94faa9ff03d467954f388760124a798cc329fb06bc68f54fb9b2638eca7cc609041d53ce2ab8567035a06ac94284b3087600fc1d283b704fe53cc62c821f194a083c3048239197553ce12e94f329ef124c5b8cb710d062e6aa79cc77043e35fc1078609047237baa78c4691bd5521ea789487197d53c612c825d1ac953a6a74828d0512364aa74c5670aba155c2b18cd5051633caa72c1ad01e910ee1d283b704fe159c2ab843b1b6e32a4a7284b11a9a097ca6884911b5d53961d283b704fe53560d581ad29a9522e10a80068877522c1d283b704fe06ac0d6843b04b60974a6a8ca08877522c1d283b704fe159c2ab843b09665334a6854d583ea077c2dc8026a9a306ac0d6891f1242009aa66d4cd0922123465854cd996e124c6f55489836e22a221dc3a5076e09fca4481ab035a4a1421d94c7a91a11eca50d4a1042a08ac63554a19a92087c633548da91a08b41108d48a91b358410a8d8a887706b40d58417004e16ec2b385570875522e1d283b704fe52240d581ad1b1e522c01381df291910ee258843aa9170e941db827f2912363ca45948d842a3592a45c5b903e952262b381ab0aae06b40f08027082e16e42599489197e522c0fa8d64a917105c6f982591242123c71154898aae159c20b84b32912155c2b384170966096c490948b1962123465b548b882e522aa44c5b9082e522412e89212917124c2488deaa91307d46504911835606b4488890f004d521e12d8ca0a90b1d041978294902f16241ee8816a8c70c540f954598d1249e2a26c64f0cae173aa24c1e303c20aaa3e9c5930ae61f4aa23c24f0561511620b841b0955510e2b794caa8331b9c37485ce84d7090c06c826a872b16fc2d986f284d70ae41f7868323fd0996135839504c949460e9924b837a27fa910d17f1df6116c8cf4ab391460724462430d88ae119476c420984120c3455951f78c6a12228f8c57b27ee53625a6c3f116990c361049449061930161e182b7180930de7559091044e4112159d24b06110abe15983ab055d30be2b7945f23e1301e15a8c058486099a280c54d0a02126a5e2c65b095527a637b835090b3036c15647a18c8a131c4f4423d856a43fc9ff904e841308241868859047a14dc3d04ac38b0a2b0a565c67303f60fd415647a18f422b2c1d0839f07aa4884a439489290a29061c2921910be0fc42cd8a4095971e8456588f1180a027c204835b070e0f841fa81bd180e2f145f5859b28fd30164788c0507ea0ffc0de8c07178a1bec1b582b503fa44048528c098c260832602c8f1080648a41ad9221079206f461e8c070dbe166c16e81e928320c123d0cacb29160f644788745013e5074204838707c24884a4694850792166c3d04bc7a3be04aa40ec243057220725ccc6e5060d2e5627e8140948347aca7b47a1848629e211ec30d047a1e845204b7987b21d1c9f14b6f87b24992560c3d90e8e10223d0c53710b108f642c830d041208f43d08ac117322de45b78679132a21c443094250a7a2e525bcc3f115822e645628b790dbe1c9c42f94d717252b0634b83d90e8e5074079862d15822b1a4c9c06f04151e863d08993178d2fa615d82430c8a02dc1334bc7a83a2b04a0e869729a12b1e30d91d293271e8411e8ac70e8e21c4430920f17d22f1c15d899297d323c460492f106b651f2563cac7070a166c2cc941318092b1e3d092f1158226561f891f69327166c1f882430cf21cfc43a87ad0532037461b47a18f420f541ec946317da483c42f91eb0b322fa23d0c4010f411e9e30d82cb151207c499880491e7e06bc7e547a18d2e1e9a11ec697047a2b2c3d084010f4f18b430d82cb22591e861ec86970ceb1d2c04f423d959608f431d86430c8a19d41ad8385290a06f41f48c2f187a162c30d87370dae528233ad2f1037a2f141f682bb0486166c33c873f10ea1eb4a268298847b08f497883cf291a090c15d83ed0b3619e439f887110ea497c3d694e4847b08f41c383852442521416e81bd185e07a41e486970c5a0d6c33a8c3d241e1b7ca7146758596186c8928a890cc207ca11ec0f7030649441ad8387070a4884a4282dd079206f405b8993132a186c16581e9158e09ac0a787a724be1e843df8849047e08f418281ff04021b8436d80850eda4e6c33a86aea4a34bc4a4683cf016e4942a1cc38525e14946a6e87a323d647e61f691f8a3fb0f240f4837506112e5e2f581f4959315fc3218ac8959706f45cb4ac9a9d21c823d7c2990f5e1302562c3f524511e3e1e7940f0dca1e3c43594d895871d1c9324a998af61c82544c2cb24a129e637d82dd0faa1cf2532c2050719216642c830d04122a640db8a7914ca2b2c907885f23d616645614a6587e20f643a3941d15862b04544924104860aec06e91fc90b30c3442c81b715912166186859b15321d2442e835b288616142c08859070229940db8acb28b22b1242cc85902ca19c40db8acb28722b12a21c30d15324e8e3a494c8a3db) (ReplayFast.packedGroup 6 0x32daa7ed503191605c435094fd18ee316463f9009091e045c3f2880909d612ec62e9505825a49529c4c0a101fa12f49c4550382e2013c3198c930d720884635860f0d15540635c860b24ed53f60b881ab035a4a14a66c22d18cd4e7602b936ca72706ac0248162a40318cc9734dc3914e06ec45a46cb868e1c020b8c1711b6632a436592011b5617dc6e18c6f008200fc6d38d4d08b208c410d8da31aee36bc0d3900929ee1f8469892ad2739370e01482330476118411380571a9a368c6bb8049107e341c6e193930306043402dc05b26b94e4e02b8029021a53dc698935d030e016a900c6cb005205c46d98ca9240231bc11993931a9a012468352018d9605c46d9803f08e6353410d92011aed4e4e0d581ad046608ec1138d4d1b4635dc9428ea728b2369c6988467030e36bc80481112725521e0f68278a8b3015c02a80531b5635dc7538d30a77b08ec1198da322d23532365c1711b6606ac0d686cb004e077c0f093a99a9a086c6bb46cb9b5e05c46d98ca90ace155c20b8da7095a123c479861b20121f94404848f08c604540de84f082e332a42b381ab0aae06b40b886cb004e105c20c8da71b5636bc256848f08ae263423e8c6f022204b444846cb874a0edc0ef82790b92078402785df1952159c1d685571b5e1b2c6d384ad091e19ac35b8dbb055a24e4341899a8d971dfc365526f91fa06ec4bf513380c618048994bc9835606b49d4491d852235da0c9c1930c4d05c648e8c6f02e2369c654804f076e0eb46d792ab0222123c232926f08e236ac02b93bd0c0618247298dbb1aee0ab466c84b705222f229dec5df277a4d0c6dd53bd896e4dc49c7526f923a31bc0b88da7009e36bc2328ca9091e044495585df147e049c3158e53876e0eb40d686030c120ab407a4c2d8bbe155c2b18c2d17ce146c375933b173b16f4337491da4de32a221dc04f062f177c3154171809e177c02680411a9a05c463741938d7a371a0b8c219032635da027c43b02e2013c6d3804d008235346378233043236cc6bb85e3032711dc729404f82e232a46db843b009e097c6a680490d95013e2ab8567083e12cc0b88ca91b6e124c2eb843b00520e941db827f009e00fc0248c6f1a0e0c5c48e8da3032608ec1118db31aee18245ce8b91255e1fa43b884711b5636bc02b811101092e7622a933a923b0c5c41cc5ef28c50c5e683841f0aae158c6df851b1239013e2ab8567083e12cc0b88ca91b6e124c21d83a5076e09fc9378c6f009e51649de815f062e2e7439b88391b7d51666378d4d045e368a9dec1a5092629ec0b280830a622e42937c03d0d9706bc6834171887605c465f86cb198e321a6edc117091e284a663c03d035e346a365c171074a0edc13f843b0022004c3658b71847238da365c22b1aca17942b383b7075a087c11a8d8f1bb6182410786cb0b9e18e442193bc903708ac64347b9814203f405c4171874a0edc13f843b02e21ee440d825d0ace155c66384b118fe124408b8b70998f206c020803d198e38ee0d78d0c998f155c2b38041096600f401f825d092606bc6808d130d52045c5d08a13011e2e4410a84571a0a34443079459041d206e62c8041007e00f4a438ca1045a32ec301881b107711f499d481b9936328465883a50aae0ecc2b18cc70646146ca8147b9903605c45d182391976180c65d843b0022004c1d283b704fe0eb410f822b046a329465087b9041e179441d4ba3835a03d4153821f1949206e40d8ba3092208e470f4ba38ace155c258810f04ba01ec1d283b704fe2dc60968a12903708ac40d48398dba2e8a40dc81b00f6528412e843b074a0edc13f85670356155c2b181ad250a01242f284b3046a20e4a31851b043e35fc6828d97092624762818b9c9073087c6bd481b846a05c4301810f04ba10ec0088013074a0edc13f83ad1086083c41c85e5103620ee2e293bc9073210c03d83a5076e09fc2b385570962049c00384911425206e4218603002606ac0d692850bca4b9c3658cdd1b96124c3e6926e8d970ecc2b1883f2a0905c621d801100260e941db827f0ace15741d685570766158c40d8b71055a53f41158239046a1ee40b88d691c761b2c6ef47b98766158c6508cbb195a1b2e2f28609107e542a0b8c5570ace10ec2ae856310360edc1d68b71055a53f41158239046a05c425980290022004c1d2827f021e1b2c41c94cd04ba284c3dc8d551bce1f9e2f291948f73097457a869d0fce20ec3dc9508907335840248833835e345a365c6cb1bde175c3f3849308b620e493f92ae8d9717ec208825d0c621824a808d511b9617942eb87e70926173c419891d0d961d62a80c5d3107e5402a85c5cf2a0b518c36a55018aba1104a79c5630a5905c600880130766158c026804b194235846a88d010c12178c41f94f30b9e1b5499d817108aa35641388006a9fb0edc1d68b71055a155c2ae85670ac6206c21d801100260ecca8294fd083e54041168229190631cc30485e3107e173c36a8477267553f6a828c5904ba0e941db827f08760eb45b882b129fa1a742b38557035a12cc63b87e7092620ec57a87b901da542614280f703760b62a82c3a5076e09fc21d85670aae010401f84b3290e541404694cd2a0f2bd40db8a7aaa0b06b41db83ad16e203b415855038a060c045bf54fd9986322c01e94fcaa035404026804118cd)) (q (ReplayFast.packedGroup 6 0x32dc0b88221042a087470f80071ba6038c014402fa9122352014c1af1a2500260b883b7075a06b4014800918fe3814a81802f1c4e01541568d8701ea0a2c0938ce9097a287a02ac17129e200a40a48609005e0edc1d6820f2a0a0ac2017c04f02e253c401493430291002602a802f001205c4a7880290292013c05c8283084a123c65a80ad02e510966f384b7097237dc67086330d6e180c34782a7043e35fa141c00900aa00bc05c8171091653c40148149009e159c1db81ab074a15742ab8563035a4a1413c8449084a12dc141417382e632d2017c1ab035a00bc94295108173015401480b9196a117c0b89503009e53c40a487770bea17ec9bf8cc28eef015c223821f045608d43fa8ca5194232b43b880e30ba6021464d8187193d02e602a8009091605c4a7880290292013c24780b91bce117c41e8449043e08ac11a8d7f0eee355241ec17129e200a40a48009091e02e441e80551bce117ca81804f076e0e9413c88570d6e087c11a8d7f0eef372c07185d30eed215e027817129e200a40a485df149a049c7298626907b013c0b886970d46215c6fb40b980aa05c4004848b29e200a40a4804f076e06ac1d281ad250a09e422480b927de1a8c141c22b1ad102e60d681ab250a159c2ae85570ac6109435e81ad03564a1422f80b904b235ca05cc47717250156004848b02e253c40148149009e0edc0d583a5035a316463d848f18ee4a1413c8c670892096464586a3096e54845d34009809e05c4a788029029206ac0d6800918b20154633928518ee4d0c141400588ae00cc275938f100e00143ba80b8850731ec22b8033022e06b464586a3096e17ec9c4898918ba201c40280f524c620f41428283255d01560b88009005253c40a4855d0ac6079c11494a100aa31ca004c1710052159c0d5855d0aae158c0d6800908be11946f39285084b08ac845400982e2540c02794f1005205242ef81ab035a002465a8057043e08ac6528ca1250a543ca888cb10d2e1adc83d8173896e330a056c4b91746325a004c171045605c4a788029029215742b180092942542c02ac5d3107e14b2004c1712a0653c40148149001200ac10f82351b06373c30493990ba6038c1938d3902e63442004c1ad03564a14004802b02e2540ca7880290292015c02a87ed0fde1fd4931877510121dc43dc8085043e08d40c189a1096e16a421284ff029a4e4c05645a99bee16a467040ad815a34144218cce9343073c2744055801205c4a8194f100520524027823500a916a64218d7e80ab015c0d681ab250a00ac02a85a913422f9c6ae844723c635fa5f3c4b709724d0c2b383b70aba0eb42ab8563035a0ab4a7f49a181c6015c0d681ab250a00ac2ef86092732174ca8783270d2e1adc3bb938f096e02b40b98d428eef37dc6868d37030e09c22d4c0e300ae06b40d592850fd21dc4042821f0eee20fc2d4935d1bf91dde68281871a5e14ac9d08d9a8b53015c3f48771010a177c30485d30b5212dca8786b72a3e02b22d4d37120f5015602b81ad03564a140158dcb043e35ec02a88070b521f943bb87b919ba210c6ef89898d4612dc27545a9835a06ac9428dcb255e16a49ce4055a4c61dd495787b90b5233742238843096e377a004c02b02e2540c02794f1005205242ef85670356155c0d6825504b200243b6876b0ede498c956880900aa262494284ad089206b40d5928529aa01244d086a309d612dc6e78de71a22518c2ec8e14934337dc0568ddf0bb2518c72b49898ace15742ab85632116354402b94a1107e4d746b74055846a05c2004c17129e200a40a4800900ae01540298d831a72174c0a2c2351b9d00260b882590056540ca7880290292021410f82350012360c6ac8dcf0ba6038c69c81871a2100260b882cb046a0964a8194f10052052402781ab035a10440a284eb100a4ab422385fb00124a149a18d68828b10440b88235043e09640d581ad096e12e400492851a9235a4a7d82a719a500260b8825904aa53c40148149009e159c2ab84ad089237dc00480ad9ad2377c0718d1e801309540158989015a05340a284250fc2002429889a09313050c0a6814b185905262b381ab0aae06b465d8c831c3e3824015950308be104402b919517ce09646b081df250a12b423f8def1312263405680270092345c0a4876d010a087c11a8183030e362ca8a8dd68293498c3ae814908492f9e65d8c831c3e3824a81919500ae117c01585670356155c0d6822b1ac2077c94284ad08fe37bc5c8898d004e01240f68d1717ce052c0a8808525b210928cac1ab035a123c6f792851d4f08ac6b04029a9e2546c8ca8029197606b40d5841903c2009c0258832805305c4a7891951c3e320ca8181ad03561064a8d81e1004e00a46f78465045635840248d171d4e34f48ec81729d4f3a9ca8b417380a604c40c380850ed64d3c0b95525aa42189aa91c2790cd9548635e8c92a32b4654027551b809e546c8cac5df2329547e0c38d42aa3b361c6bf8d49091e09645c8551ba9e205c4a8ccc83043e362aa8bc2351bad5456a7b8d3caa270ab4a725511805600c4658550f8c12189aa86cb8f037a2bc2a85c22b046a3542017c02f00563282a7ecc7b08b231daa78d4fd035606b4a8592852a1a119ca78550d98fe118c63b550b82e208e4a6654fd82e208e4a7e550988fe0822a81c11d021e) (q (ReplayFast.packedGroup 6 0x423c9574ca1837a2cda64fc06f01e9326e0db8a08992f15fca364c8b9916087c6c384b71b05322e6d784b71b5531fe6e3821f1b3d31ee6dd821f1b2531de09680f098e736cc2308daa98c731644d8c4bb0972384247ac8f512ee07244d84ab3835606b4104808f0126009c5598c61916206dc4744ab3839a2aca62ec0771ca1285650a80b7148531662b3855d0aae158c6748cf3096e3392616cced044233525f3c45d20cd05c60b881d5037628225d1c1ab26b126864d08d770472362a4d0c21f044e36ca42bc2351af520ce004800b18de20cc62e806f13420e941db885704fe4f44a504857934200244198c5d00e201b42ef88570c0a54925cdc0e90d1d2686004883318ba01bc4bacc6b18de088464148578aba53ca419c009106631ec03a8c6318de01dc6358289075a034c1db82ab10ad24f6a7e8c8290670024419807318c6034c07d8c7f024e12e446dc1b31409215e06980fb024606cc4fc48338882034c6378009076e0eb463582ab00f20a2462c80fb024627e40d781b718c206644f040fb801220cc654810d01f631bc0328cd890670464089810718b2019464b4283837a236a0b9c6a1133105c69288a3a80ab16e42dd8026805306dc0e681cf16790026027805502e600249a18e1e80130024014817302e20a0c11b8dd3107e102c7158e2e8b5313fc0a693931a250a0e0b9842902e105ce004802903c220f4141883302e6112622e84631bcd05ce419828300520154307820f050a05c40b981170ce600240f0883d03f611246f385a90bee017405084b9279511260d681ab00520784224802702e201544218173022e159c2ab8009107a12b4247812911211126419817105061aac02780290012078441e80552686210c0b98117007e112424790090fca2024275822d19a612e46ac483382e20a0c014800903c205cc0d581ad0832009c01f803d045a06bc6804449807e2682141c04f0052159c2ab800903c220f425680552686210c0b88173022e06ac0d68def091e0a0c20c8027007a20ca141cced107a37bc0d581ad1c12115c25c899f1856290c047802682e701540278173268632ea0b9c171005201544218c97021600240f081ab035a05cc01f8027083232d425c8129112905ce1168ca080ab0a0c004802903c205c40d581ad00aa387c0b98419004e00fc214c22d000d05ce14180551c3e389c004802903c220f46f58cb702e206ac0d68e0508b24e2467480ed0412023c0498bc9004e4e640d581af1a26058c0b0853b23d2112202ac0090052078441e804f035606b402a85eb007e07dc5e48027273210648f4842910ae123c0b9893890af106442b893991ee06ec4bc44298ace155c25688f3037625d202ac171001200a414180550ace155c0f0883d095a013c1db83a504f210a449c8615127a26846ed808f24f124e62b38557095a24e45cd89a1091e24f24d0cdef045a355249cc17310ae123c6ed808f1722115c2318e0890af379c25b8df6885306ac0d6802729a216e42e3866f0cd6249436384c50e8624a202ac255084a015442b4425807e535202ac1e1107a109402a8463197609646b0405583c224e42148054927320f42128939127b32841168cba9273045c12c848f1ac235a49b18988926f115c1044857996e09640034425884a32c23bbc0930c550a0e004847d0505112622481cd1b8500162478004889323b421dc1bd1305109e35e8626850700a4304843a8053112401440558ace15742ab8563196a09648454029876e01540b8804f075a0aac01494e9291a04be3199380805305c409783ad076e0aac01483a500aa09e400482830b86243c12c80b71ab224e421392aa850705c40148055001220f43bb8455291a159c2ae85570ac649f4141483d835606b420b8041004d1dde0b8812f076e00a41d2805504f200242b3855d0aae158c256948d0eee11d4141c2831b051ddea4685670aba155c2b1927d2a3a0a0e10a908a825f01543bb8170805301540b88777075a0edc22482ab0ace0a0c1d2805504f200a40048171009e155c42b8937095a20f4247893d025e09645c8808f1bb504be08b8d49025e334c30084b901420a249e5493d835606b401394d1127a266a49bc3ad076e0aac42b81ab035a01045e480270b9224dc34a94e8927b096425c8cd2926f531c49b4857835606b422b883d00822f2401385c910ae4deca74890f127a0964427483d9aaa33846bf825909720a245b9444980aa05c441e8449291924ee22b8dee90af0e941d9845508ba52dc6b085130a2a096471f8d1706460c044894449809e0e941db805504f200242ef8e5308921adc97292aa907b0edc1d695128eef329410a8ca085070a0c1d283b700aa09e402785670aae105c2568171075a53943bb82ac884b09646aa4283874a0edc02a8279009e159c2ab8417095a00a40b883ad05560a0c21294e90eef1124a464425927624fc24784b919c10a0e6528c97015b12e4144893e80ab00a40d681ab250a159c2ab84ad03be002401f802700aa05c402780ad1962329422b820908fa088465d40b9919206dc48040ad835a06ac0ef803f004e4a142f580ad1afe00fc05c81f7062638ea0a4c47d0c5502e610e8dca815b045c2478457112223cc4c68093036e22ea02ac41900120e941d68cb51bce123c47981af036e06ec68888bb12ea068420140299b0e) (ReplayFast.packedGroup 6 0x215c6bb4ba3843e088c6d146518326266c004800b27a2177c0fb801b025e20cc1d683b30ca20d4c5d186270d7a31fa5d1c3b7075a01bc1069343056119460ef85df0766158c18a86d50ca2189a4cdc0451335064e0978a150c12064c2138c92832704bc50a81930c1235cc213c5df084d064e30485df0456064a559c3b7075a4984a51883e942b52846bb8d4d043231ba46dc1090976236a49dc04b1745240649d89011905049602181249363187c104493b9276362c10c8d609277089c1198d48920331ac10d8c668b53382422d8dee884b24ec70f412f8b520edc1d68cc3084a019403482ab025e021c4808d351b4633746bd810703660a244fc4901884a04bc04385a907660eb46618069069e01941d28403190e24040d989b10212041c6d749b193fe0d944fe490199aa087466c412f875a109403283b700d20aac035800b0b520e942018cd312020274094899b142a26c40978c629363361c6e9821d1b5d266e2f5827503e924061d685a9074a100c2ae842500d60194669930300d2002c0d58557076602240b885a70a7611f40b18a1512f2266c2f581f713624a7c18f4425875a16a41d28403001200ec212809b012a115429a8ab311eb10ec4804425801200ec02a8bc9084a0eb42d483a5080606ac2ae8557035a331c01381e1142a11f404c862912721af435b85a724fa23d465b8c59136212f47134cc7875a16a41d28403198e14dc21dc1bb0875331e29b8900996f16a465b8dce99870eb42d483a5080606ac0d68067001200ec2128cc3142a0784013819d00ce026c6e185351202070c0e089829987019c004803b033a11f404d490191da07544804cbf8372240265bc5670aba155c2b18dab001208a4212908a990f34bc10e8d308b53069c2d44c2da4aa24e609080088b530edc1d685570ac616a4616806500d201ac03382ab1a5e34c46688d39044208541448d3d1a564d0c9ab80e30816350c49c8cff1a8e146c25e8d37179f140c5e74c2d8b52002401d809b1792109423e8a15252234ac698822d1a79109613a842496e306dc502493b927638222d4c5a9001600ec0044a43a6064a9a02ac1ab035a01522d4c5a902da0e941d683b3148601a450a85df08fa4a0431683590d7a10241c74a438b52026c521847d1429290e0b681ab0aba158c0d681e1107e009c20c852c94434a042964a15a91a4ea46d945a9876e0eb42f581f703ea0c4c13a80fb0012019403482ab0b5224e44cd8a21273e28540c28d0694434b74004499b985a33624bccdaf1b0e088470f493988f64a7432f862c8b5309d4004806500d60eb41db8069055603ec189840b0aae158c28d897913364d0c49c94e9011228844f08a1f18c616a24cdc979001201941d683b700d20aac07d8c2d133602249cf8a15a54606141108d0493374b7c00449798ace155c256800900ca01ac07d8daf19b232a46d38dab0972266a49cc3b7074a515c04e404f809e388a491c3b7074a06b406480cd008a09ea40dc45b088d02b601d8098809f24e440d80ad1aca36dc027820908f608b471b404f924633c40278e0d097224e440d80ad1aca0e941d9845d1c6e4d143bf8e4d0646346c1808b1b12a606cc41e80671a81013e40d804f197e011c49c846f00d6338249cc923015a013c65f83b7074a09ec09587e6903702b46b2804f197e159c2ab84ab1b6e206c1db83a5035a00ec13d80ce924736dc0568d65009e32fc1db83a504f61f9c090881a8fcf159c2ab81ad019a031c02384aa815b013c65f85670356155c0d680451246363c3f3928509564bf46db80ad02422852056c04f197e06b402281ab0fce36dc0ef8027083238344918d8f076e0eb467882ab01591f9e3f38d41148636da3f3c9391c1a1f9c4918d8f076e0eb40b68b7119e212e46db82ab021625e496d4b719b6e01946438923043e363a521c9231b1e019c50ac21f190d25e61db83ad01a612e41448079055602245e1493980d6321c4918ce88fcf24e4643845f08d238343f38e36927324e422a804f197e01141d283b300d6383422e84571c6e37cc2f293d1253a1dfc9ad81f701863dd418f4939809e32fc02281df035606b49428027083237cc22b8e0c9247248c03780691b6e24e430489790bca07624bcc04f197e159c0228557095604ac97e493996e2321a491c923035a06ac0ef804f197e011401384191c1a33c425c88f70b722f240fb9399037647a44bc4923809e32fc0d680450356077c01384191c1a16e45e4884303ee39249cc84b723d224e2027c0ab009e33c450a892319ca321a50acd8f00de0022491c04f19e202ac65b404f835606b46678c87009e363c49184bb0972392470684190c1a01ac93c84751c6e285401381df1985285601f8cc29247333c64380ff0ace155c05584b1076e0e94491806b1c1a266c6f98a43142a0a0423c82a2948701ac706808904124a7422e8e369337123c22b8a43011230aa491cccf190e159c2ab80ab096206ac0d689231be6123c4cd8cc6924702ac1db81ab074a06b441e928513360a0405b8922809f333c64380ab00d2013a663c99f198e009a667c0ff01a6159c2ab80ab09620edc1d2807b19d2002413f812700ee333c7064ce99b1e339610f8db699c32f2493c4cd399a62ce40db8ab699a707340dd8a68999f12e450a4cc38436359265bc065009d32d600580f49963))))) (q (q (q (ReplayFast.packedGroup 6 0x146c298920ca0cf13f42b44f8f9e36427418d4f7d90c2509a78dc31b0bde0c7a619c4c909b630ca3d7c3ef01b21a0c2cb84c909061eba778c3d104ce4cac39149d1863a17ac4e84ea787a2509a129c253077939d601e81629caf162c32d87369ca747ac62c4ddb9bb60c72197c3ef0f560cba728c06d030138de1f78e36851f0f9c8f587c7051e0d2a726c24304c139263a086831749177624685dc9c7f19e414c4e3b8b0e12aa6c3cd8704c138de6a88ba49c5f184c3804d3983fa34e2715c2312159389e2f385e10d7d388e75a8e9d04623aea70ac597184138463a992649ad336bc01d8d689bdf37bc82b949d1d9937be6f78227046640ea706c597285d361e0f38d869c13019403482aa82f305e49904e0586f60dfc55d4dfd8e260f6c66a827b0aae0c5439b4df787ce480a6f9ced5216e08648304def9d3e086c7594deb887e4f1402382789bcf17042e3868a9bbf0dac1bf8aac9bb70ea42034d7b8c0a35ec3804dd7857e0b545ec4dd3846a08e410f90bc9b9f19dc6104dcb87d6535a6e3c4591de1370e7618ed504423c2a6dbc2e5069d158e2b182789b5f00ec04a4dab9cea3c6c0888f8c9b4f367c63a82371909367e6388da5047636d26cdce751cce03fc7654d938dda0c726c7c0670301362e6f28e47046235d26c3c1430635360e30287009aff21dc62c4d7b8b6e189a6bbc683189d215e0f788569a730dac69c4d7385620aac3078d6f80d24e626b4c0150191359631d84b09ac305bc19a4d5f84920f7432e8737062a09ea147c28f0e75356632f827c9aab196c0b54d518b2e50ea6a4c1e51a19351e2a794ba9a871c5c12683bc865f0cbc14a4d378f8e1eac0fe83651a6d0a3e1cd828f066535060d582e7241534f636e9408999f512ca008cce9a733e244c990a49a6f520c149c39b052534d60f692fe9a6301cc1074d2f8dda0c7a663c0b30ff6331a66ec58719b934ae21684ae999f15ec3258cce9a3f18cc13d4d1b86ce2cba689c3b107460edc07249d1863a0c7c02481f4939f273c4e885ce9a23190c5cf4d0d85ce009a559c0691565341e1568cf30561094e242848704a534162ab85670fce12c2072d22701ca0ef2680c04527a133fe037883e99e701bc9cc42e985d20ef2140c281064533561ed8cd499e3011c21f4ced80d2082a674c0ff1e8d339612483db0142484c13c4ce187360a5266ec42d095533660f6827c99ab09ec668c30b0779333e05a8cc78992532a31cc24d0c71330e32084e123de2a6265dc55f09552a663208a9885030ec41404cb7849209ea343c6870d12173a656c3eb293132a622b938e97cf042c5f34ca58792534a3c1c45d0f0511261f794c0884b11242124c2d80de30b240dc0571035322e262944284d7165c135471d86ea1c723bec77d29f909c622f827089eb105427a47d1882a1f4262cc59b18b1177601c85dc8bb300dc2ec4c8787a2536263fc5e503ed31ee030935c98ef12f434e85fb051a18c43424c73809a4eaa561c3d9158531be0268d5e98d753841304c678b261344a574c638546483413c4c5987e21cf25d1c3dd02ba1bac18f4ab380ca0aba197d1eb0e760cbc1a549e387560e7c13d49398e8a49b248ec2ad0562028ca30485787b650ac18e44a3878e509a1cbc66502d50ce624e84a30ad10cde19c8397066d20ce41988570472089c7be48579f1e087c7c148339ce639d41108e7a8feb39cc10a8e708f9b3dbc7be82191ce9064e0d581ad03251ee62f3934c8efb11842338de68ef74d6c93c477580da03d23aec1bb183d194603289388b5f030c33344498892381422c8dea8ac7197c064455d836e2c22227c01b25dd07660a8814d13c5064e0ef8045004d0516005925482631754957412fa4ba1c82050c04f00f301e405089a1025e266c0048077005701e4050812f133600240a289a100de01cc2ae8563026208e4676819300562acc29641939c1212e470f413180f202844d0812f1336002403780731b5633640c984b91b5d04be0978db304663532097c2391d4d028603c812f106631bc641899b299900ae31980790766158c4d0860f028a4a440c98239045638246768d3d1ac2104402b81030bd6266c0048cbb0036002c01580a125ce07dc0fa8313062a095468b86d5030e04c4930828501c21dec3be87750eba1fbc3b787b90b5e206c042848b1bde1154151419380f205146398d311b5636cca2c82330bee353422385eb13361fd400480fb19521dc4005802b010a4ef40c38d06828b051411d82391b450516a8b8db280f34d0c0c9899b025e20cc0ec80791b7608d46ef4079825e064c4cd883303b2002442b8077028a01e43e6806f0ca212f42274145828a36aa3e6c6050bbe1f32328ccdd046a3362227c5fb025e064c4cd883303b21944015800900a203ec22387f50ee2113c0424651995208d4656444f8326266c004812f1066076442b806f01f6049c5b841d980f218142ef819313360024028812f106603ec9a193c125022acc63d869708aa113c64581d90ca2087c6548dab1b5e4e3c6d34651994a361c6c1938f1afd01e603c812f0326266c419800900e601d4036934318f624743288dab043e360a48eccd9043e3352328c00900da0eb403983b7055603ec25e865129d22472328c123143d01e60c9899b001204bc1db83ad0ca2181c304860300f20ab463b48579746) (ReplayFast.packedGroup 6 0x8d411c8dd89ba7374c925554d808e10f2aa5c1e304f555262f5866eaa8f1dcc257417789fa05daaa2c99326de3ffa3f1c2a3086e1f8c2f68320aa873b2c11190aaaa8317842f2831caa7f178c21e4281809a0a027d8c1bd0b3e4c240e789dc822b0f74a0c87368227044c7d88115023e399a6e9cdd32a7e088411b8eb4aa7f374c75d821d1db954f62c584aaaa774d3c06742e78182009a0abc2e702ad54e62f592e082ef0b9c0bb4b9d8b662e720afc15d02be0252a9bc1bd11d154d6067812c99430754650542d87b650b2a99c1bd03aa073c53155318bd210da678c5e919e153761d4839f06454dae1bd94dc833706840cd936a947b28e436e8a3ca7d701ac9f54cd1816202dc501431186223342711d5312a6a54cc10d82331c4554d6a98823b044a388aa99cea1044e40f2a98d5312a66085c1178e22aa6742f410c8edcaa6341a482182231d5154be2cf81d5081a073c4f3428187b6011c0258280aa5b0ec41d18322a497492c85290ad04763aca925d24b1d9a0894762524b844e088c87c4db780da01bc6db4a0f83a6075492542d185a2283a686d2271a1a0ef2508c06b0255283e5088b6d05922872168c2d1141d54ae2df85b30dd9364e0ef81e51b2554a630f87109b2717342dd8d92a9bb0dac5924f1b87ce520a697cf1b1a5d283e15e82c7141d47c632583d123e1284615f82b514211e96a6e87a508913d367a681af1fad0a5615a8294a50b4a1443a429584860a52a93c2c105962dd2a3fc35f28fd2b2633c83cf159154966398aa9266212baa90c1e905964182a8ecafb036e2a0298ed2b30c064c72a8dc44924662a6261cc6df1871544e9198720a9ff0b74a6c54e98ce23d2c89f54cd86f6440aa06c3bd06760aaa9b2c1e920d94b762f786ee9e973d2ca668bfe9e971b7ca7f4e6980ca4d9404b41139f6239ac0898eca821b043408a811b1cd104367a5810d1db5366e0328d9b01d936ae0068daaa56b003400580ec9baf00fc04a4ce1a7fe2aa4397416b82d64efa3c5c3cb0af250320b5d2dd07b24ad498493e302d6524c3c594931bae0f649f195172a3a19e437d8df710e621d43e587ad053307f41b58ce1290505ae96e83d926124ad4a0e83d929d205ac9f1951d2a2e090c162867907d60a620b5c63b0c8a05ac0dc8b52a9d306e457d42999bee21d43d6884b0532042435852dda5ba4efaa4ad4e929294efe0e881b916794b7696e83d72926027c1ad93bf17b60fbc5b495130b364f8c1c38c1728fe2ffa9dfc09f25ba524c95a952506b64c24a8b951d070e19e415f951b03fa54849df5525870a4c22a90c0d5132a547e8fd8296a5bb4ad4984809f06b60e141c392dd03722da296ed51f15f62e042cd92dcaa3f1c74a8d551d83722cbaa8dc1b9163d545e0dc8b0ca5bb1b7c96e5515870a027aa89cae7037e2da23afc35f07de51fa130c75f04c206c2a88c227216d4efe9df94e910bd542e10d8efaaa0b07a45d75503a7fe2aa49988c6f09674fd425954ff8dba2feaa7ed3ff15521cc2a7dc291216d53ce1e08306a9e30f1c39054e9879a5272368c6110da1507ea0f8738a9cb1bf429654e18b665262a6cc24307921d5a983c57b24a5358616e83611ac11c8e1e6872285f3497c3ab82f904c54aae9278633260d34466888c491762191462b4d11a556190468852aba5562eba1cbc3df072d535e1ef83bca9ab17b437954d38bd6199aa68c01f003203aaa60c63b298153363718c528da71b4c27e82eea98f1974a60d3710e6152d62cb8b5a85eb52d417a8be2a96b0dc41b18c029e8f0b741824e6f9cde3b547a38111224539bea5a8117023a39baa5dcfa72246040c78154b59ebe043c78154af8b86172434554a38e96524aa50cc0f293b0b74147523fa47e5142a4cc5b50d294dd60a89374a8db51b45ec94898cee2f42a36c6791aed518e01d80c8a75702ac0f38871275609e2a30c3d708110a3e37d828ea8b31b6c37085b0a8af054437183068f9f181c2e7429b8dae0a6a17ac36717c1098617d82f50f9e09823afc3c90ebd510e36783950e011e2e1f783eb17710bde17b82608ebf1e143c5834b0f520e6c1798260829f051c0a7875ea87709e4a17c5eb279550ae10282aa998f331c433541785d60ef2a04c249244a500613d804518fd4fbe11990f8a79700fc0fb53bfa4322c7a1ccc85f24310a6e0f38304852f0a6c1cc8296a77b178431385bf0ddd4eae1208756a753179413e522fa45e1e4a5ccc1511731478e8f1921899e7182467953a18afe0544a5a53938b661bba9c7c57f271350cca595381809a4efa9bfc7890f7e0c0a9bdc5e10ddd42e623190b8a6eb495c1834c398afe30e29b8c27f04f64d8e02293e0a6bb007c00880c8a6b3395c3a9534f808a010c18d534d87ea24e297ec3e524814bbe0058162a5cb0ac4156806f25f54b765d792dd17154b7e1ee86eb0b121cda96ec61b195912ce2c384b30abe146a96dd265007e0c6a96cc3d525e14aae3258c46a54f17942f08320a54701a4947529f9842333c60f529d83c60784156528590961aba936d0fb209e097c79b526586363c6c0fa5261a65609a292ac71726e949462ef8627242716f43345203a3b201cc15551e390be165ca0b42e98e2a0ba28ecc2b10556465630793989b57002c0774d9b801a025207ccd9b1b5603e40828f3ca13b1b643ac44f789ee)) (q (ReplayFast.packedGroup 6 0x1824301862d28aa0ab40788bb7176a36125dbc3b9075e0ab45db8c81191a31c46368c5f05163e3a5dbc45f1b12087c6d84bb598fa087c6d64a218aca1554256899b095517e62fc809900ee56bc64245f980ee02642fc49f1ab4e31f422c8c788e0f4c247d88c9b13e11036206952f13e2073451d45f9a59632042308e06813301dc01f809918fe4e042fc959b1c1517e604c9381007e31fc03b959b0e0d026604c806500ee019c034801b08aa1c5c1dc8715075e0ed40ef82ab0bf2566c5108e0719ce361469d8dad1c160a242f292810b9e0d6470c860306622edc7094a21813201dc2fc959b00ce006c22a87170e2a156c2b081df0e0e17942e785b3144117e604c807708aa0e9c1da8c730be232c41518773176a02740ae81a70bf13e3e25c810b143d2ed61d783b900ca01a41558067074e51540798bb51c0e339c6c28dad1c2612ec9f54bb588aa2ed47c753eb8d460a245e94f8f8ab60ebc1dc82ab0ac23e3c9f58db49f1f03cc7c78d8919ae365425c86a3051a2f4a7c7c0f31f1e33ac67a86a3051612dc5e94f8f81e6156c2b08f8f1c7a4fae302852c9f1f0a242ad8561097a2f4c3518a211c412ed622e8bb48bf34d1418f4099807e01dc22a809b0132105c2dc85c103ee11541d383b52b3617e499d8d0f9c161c1e6f884571c41026622a803f01360e9c1da93eb08aa00fc04c8707003a026c1d383b503be2a6c0d38d0f23ea3e3c0f84d0f807e115404d80770aca0ee404c8707034e2a6c99f83af0152039c95e95452b42343c22b8d851ba208746d64d0f996606bc68755a19b62375410e8d888e0f00fc22a83b50ac2077c3838026a57b0ee41d381f103ee17ac13f4707a67e2a6c0a0407788aa01dc38395b1257a00fc035809b2b5a069c29395a0ab5b115438395b1007e01ac04d83a7076a4fae9c093450bf14af601f806b01364fac3e78df118e617c49c092bd0546057406195ac8e0f01dc3e787071be256ce3e781df0be2557c72dcd8d1bc7087c6da470780ee11a472d8cb12b661c1c3818de325ba38b2ad9c55b0832077c2aa87170aca0eec2f886d11c61396e6fd85271bfd37ee38387031b9a4b746fd4e599cb61c0c72c55b183be01dc63c85f10ab610642aa87170aca0eec3688c910f9e321422a877318cb144c195c703191d01de195807708c631929eecc6d044231c2632c1df2abe2ed66d882211b1117e654d81a7063d01de195846708aa17bc2f585b30baa103c19293dd00a201d403b806b18ca31b46448c8f18be17e4ad88c8d0c620a44101879d8a4e3242101c1db0d9a0cc42d8879d04050cae3e784552b66321403593dd0f9e56cc642845500d600fc04d84190e2e159438a83bb0ab60ebc2aa83b503be557c36885cf1c8a183499f81a71a7e0d4c6ec832b17691f3e0ef85e50f9d56fe9a38358aabf1c5c38a84192abd56f6307871709721a541538c5eab771aac34f8dbcab731aac64055b79c2e1c0c70c52dd8e2a1c4c18a92dcab6b183470555b388ca3882ad8c71707720ebc30691cf05561a52ad7ce0b08be3882ad6cd19035e32f2ad5c4651c0d2d362cd8b4c8f9f1c5c38a84190f9d378e38987031bc6144ca955565aaca1dcaad4c493255d569e23084671bd15696701845b1929568e1d383af0e26100c3a64d838e2a360a28bc5170dd956866ff87071b99567e50793bf141206ec51d4831aa6620c4acec1b7039a2cf2acdd59b08ba118c6f4559b9c0e11646f655999c621c1c6ea4bb59b6a36341dc83af055a38f41458bb4976f12ec5db4bb59b6a37641d383af08060fec5da558b8c161a52658c7170e2a077c20b85f10b9d29667058df108b63212524c48d0bae32c42784a4787b2562a2edc5db14b2192c52345db8c8a190c524406180c2112a000c457091a175c2238001255d049601e812483d700d42ed81eaa6c70c549b1419780ce00f40cb559780ca025aacac87110c2325aa82d50517f9564e33b8adc815b55840565591ab223aac76f82171d795646ac8822f04464112ac8d06b043242fa93fc235045e4162215d27f08554bbe00b92eeab1f030c13e4ddb87aa376aac6c3d90e61562e3a38732a4bb15fc2d0925d0e4d56261c38674ab0f0b941c1946aab0b0f5c4785583859a0ff2819c3d90e8a3552329c653206556062cf957f8ea60e5a3eac2430faa1122abec3f103695566aac846708c244129f4c20d041616cc9f4557b83e207cc00585b3273130ce26f8c3297cf01745f34d5187de3542abcc5e12a1d55de1db80a10c760e9413f53f38b364fca48ed29d123931ae1e48c6a94f30fac53c54ef879253ba83dc45720f555d6116821521a955ce0de81cf114d215e2f08856aae3073c5304519863a146418d556f87a21c7aab6c237046a08a4754443b8b3e10eaab5c39f06a554de0ea9536aad3005400580ce82ef054c0bb55679d960864855443b88760754476554d8bc65532ab2c513063d558e07c810301fa042c7354e65823a045c7325561802a002c063555f8c2a173a678c4a719e15576119821921a9556e76b84591db15566884845b2221555e8a3845b22a10a061408438aaab3b3476384591d91554e1ee8736aaa3192c7ad413b8276058aaa7c21504563ae2aa5c1df2a9534d61ed827b1a6a09fa6d3cdef062236d46388d9f844e35e227ccda71b3d055e27c8156a497197496f4da79b4e) (q (ReplayFast.packedGroup 6 0xc2738005088201dc1dc83a7006e24fc055827f00a200fc92181f480a3342423f86a5186100de38b83b9075e1a2c079860f0555000e00280770d2e0144001899b197a211449f8c988007014434b8005088a01dc01b8e391b6a32f40008cef1086363410f821d190a26bc6ec40018bae017425c810b09d641ec403880500061e6c93192ad0ef2000407085ad056a193201bc00500a21a5c2228a2100ee1c4c2ea893f14f612e46ff8c430fda1fbc93188090262108c275803702161b745db4a7b82be336c11c823718be337c3f8840b19f61c0c67c493f908624fc53d8d79047208dc63689af1af929ee1138221044a31c46d289af80ca04840d38dd6927f32ac1108ca6908b12e46ff87ef101204242754051800a1114028893f0d2e211403b8db919b6175c84e88430fc244cc6bc493f80a2111434b8845015600145108077022e1b244178239201208dc11087e5101213ac278859f262e24fc421860f2b7a337c6b7803f07024af249fc0ab07720e9c13f83af1b2231b412e803f257a48a40e78a7a905f38e467785d7213a210c3f091331b19014600286b9144217ac00280511b4220bc1138de2905f36846e48221190a01dc110821d1bb2102c0248e41193634644178e44908b017425c80ff1951057e6778cdb0442335a028c715108648044cf84b919f900162228a210e2e1c4c028815f0d2e2114725899b0bd619bc66282551b7a045c00284b919ea24fc64689af1c7a08dc1108de11b2a102c3f88e58935f1af472e493f8882156c2b08239046a087c71e8de11b2a174c67f852c908b014422280770bae12344228c8d00ae00c495787e10fd24ab43b8893f1b7a047411a821f010a37846ca80e30ba634840c38d44927f323471e85f727392116222848d0c76057c0288a210d861a5c03b871707721c541d381df0bca4d5c63b84b919ea09fc3f9c03f0c7b048497f415f80a2111451080770e2e1c540ef84e71c9612340af8e3d0bca36f435489a91862173c3048d95043e11f4646415f888a014451084e71c96123422080770c2e1a946208c31097211fc67a803f02be16cc0fa806507720e9c13f812125f5057e30b844100ee2884618847f0ab615846de8237044237846ca92910fe214b2028c445144212dc0af805119c6139c71c869f18822884222844102be12dc028807719c6139c71c869f186a11fc2478cc10c7a16cc1dc83af1b72211411b80691bba083c0d382b10f3304846d7463d888a123c51084e7198215542b08db9046e377402493630a36347472785031899139e38b871329a5014651084450882057c25b80770e2e1c542aa87130ac2077c34b863d133617ac33782550d8e1e64028943d131e267c23f848f195608dc65780490816146c68e8cc90a0626ba028c445096e266c51087170e2617ac33782550f321704028848f195608dc11c8221195e316c653840b0c2633243818cca80a3111425b899b14421c5c38985eb0cde09543cc85d5088201dc615847f09ce00fc95781f724c601423ccccbd1b6a045c00244e78bd6266c01b8033193a45a46558049046e32ba028c4b70bf601dc1d787130fda201c22384eb09ce014407b859f1bae48a43a7463d944211140af86c28b57123c4cf415f896e17ec03b871707721c541d781df0bca1fcc2e7844f133e12342478d3b0d2e18f449f820f050a0ac4221848d002607dc03b87150e261fb43f792630f321a142d5815f1c9e4f3c37690871a39057e246848f19821c4c4de80770bb21b7468e9383135e3224090815e927f36e41dc83af1b220ab4145893e9a771c5c38986671a6b26e43518db88fe7179425b87170e2618243f9866719c621161dc83af055a2112671c48d0d363102422cd911b721a8c1458bd28fe718242f280770e2e0ee438a83af03be1a5c3108c77091a123c31e8d911b720ab41458bc28c7b266c69d444594421c5c3898dcd1be217942228df50cce1af470144459b9a37c46f68717088a1a5c34d92f31bf111166f68ce31bf212dc6718df90bf611146e68df10bca37b451080770e2e1c540ef8c770c7a12444228cb30fe6028c223805100ae31e409080ec99c7111431d8dcd1be2179438b83b90e2a0e9c0ef86030b9e004c0fa827f1b9a37c42f281df0e2a1c5c30185cf002607dc0fa88431b0228841dc8da9043e31e40908d348c7b37346f885e5144201dc38b871503be31dc6d4863d0bea180c3048df91b0218c49c3463d8e2e1c5438985cf089e26f44dc863d1c061aec6fc85fb0d0a0a1414594f91b0131de6208c2b133e18842e744459b9a37c46f6807719c612e422287ef18ee36a2222c05d088931de38b879918ee37e4301868b0d76380a6e6cda9046e08e41108dcd18f23604034883f1bf537fe02e84b920e937ee6fd8dfea2d31c5c38a871303be266c2f58cbd0b9e18843334f8f8e2e1c4c7c78666a13b00ccad44f8f8d7a38d269dc6bd19993476246848f1a3a266c64e4d09991208e46dc482f905e37c2365c7150c261b2a417c5d90fc24ab46848613105d342638a8701068e20be4178d8c809301248b44c9b9c8e1c0c72f4bb79a124f3c6e045f9a13a1f8204ccda1043e372203bc455013217e41518077176b2ed422f845b1bd92ed6640845718f101de04c84550bf20a8c03b8c7d2b5637a22fcc5f9013201dc22a83b9074e0ebc5108c731962) (ReplayFast.packedGroup 6 0x5592028c003000232c49c0831500a2184c96780011962014430480031c410146001800100ee01447108477041101460288003000238c49c083150e0638b2028c001196218140018db11b120884710400380024e04639804d074e0ed4001805108f24d1428a82a3063e069c04d809d00ca030c0944049809235e41128da480a3000c00085f1257d012611082371af9000e000800300920144ad980011962382c3048dad043e3612028c0490006108c00093810092077c2f8955f0c2e0142024c0012702012418a800318fa323c3e7815f1909012600180010be2077c0248c7d0f9e0eea024c00300020124ad98dad046a3742024c61709f1000e0008cb10132182427c80010be201249c0831501c21c5c20b871501324b9c65886130c12000c22692d28007000c71c8e3d1a32266c0c782711979113611c80e18e2e000420b87150be202649738cb10c2618240018c73191231c46428c8d1922266cadd84b718b6045c070865f18ca4f12070c12d149902660008cb109d6026463895b90d4632143018c8c813313ac22686ab0d46026400080e11961113622684eb0d2e000c0008cb1270201dc6dc84e7091616b40288db48b5b35e434b87130c0636f425b8dc92666167c3a544eb800232c403b85ad0bae11342f78db51af2180c6de84b71aba1fbc40485d909d517be03b8001196216b42eb85ef01c3180c07045ef889a015c0008cb10bea01dc10f8d8d1b2a12dc22387ef101226242ecc48b08ee0a8a2ebc3b9075e31c46368c850c060ab464684b705162f0c3108bd28b5b4f7430b800100a24e02226c003023a04446dc899b19550eee6388c852abe16b2098c4b9096e33d204ccdbd043e3652028c07b07720eec1d784f90472369a001c00300ee0822001c001000614d429c8c730aca155431d84b101861c1a001c2a30a624f12000c1df000204c4aaf85d100a21f3c04c800300ee11346f88db500621234957811d0fd21dc42948d3f00a64e2a226c1df000204c4aaf85ef26a61f3c04c807b0472370427c834725a104c604c80010f9e04c472d40e1843e3632028c05100021f3c04c81df1b6a36e411385eb2abe35e2028c0010f9e106404c8a210e2a077c11c821f1c72363427380510c2a50f2000c00101c2382c04c8423847236b2070c099000237a40188003144201dc0ef85e5089a383c2eb848d255e1f9441b80e104aa108c70985d90d2e4aca211c69b275903860008de900061134707848d013200c403b85d7255e1f842f2840f0e2e1c540ef93f127a2004c2e786090846361470b8223062a374204cc0031442000403b871707721c541d381df013217943e78de918fa4d5c070844d1c1e09fc24685d91c2631dc3f985d48bb31c5c38a86030b9e26a435d8e1c889b00043e78a2109ce1af470e40e1800202643e78dad0006288434b86a909ce383a04cc00101c231f40008e0b1b5a026422645d58976339a04cc0011c1636b404c82371ba102660008098889b08846c240e183be038422685d5191217acaaf93dc8b5b0884636444d81c210640018a2100ee1c5c1dc8715075e077c71c8df1133617ac65e955f0b9e36d42478d8d0c1a38f4156828b089a2f02070c0770b5a03822eac0770b5b11cc104444580d611cc293809b267e069c1a9432b834e026a070c0e108321c5c38a81df190a323430685cf0bde323c0afc7030f3903862228c710006111463c848d190a1a6c339863b14420ee41d780e10d862f340af82ad09f201c441f92dd06563242222c0030d3619cc31d8a2100ee00fc2d685d50d8611142ec415f8ce60ee41d782b118ba2f34146815e8bb31a6c33983b9075e176431e82b118ba08846c045d98c760ee41d3827f1966124412e8ba08bab01dc0018a210d3619cc31d8da90d86111624684448b5b000c34d863b1be212343398a2100ee1b0c222c4731861108e2fa86030c0a18247098e191b0a18c436681db0eb104c611c8d9e81c30a141458c5d18d902663f8840b2b6d000e0008e070f9e388400180011c0e1f3c71084190e2e15941dd855b0aaa077c2f786d125ba5662028c7170e265522001ce2d0e06149c71840018002000c002ce21000a38b46d88239046e08846408dd51b121fc496640059b6208e411b8c8108163752001c001144217947c785e50002111451080770e2e0ee438a83af0aaa15840ef8e25000638a400285cf0c1236240288cb91b620ab4145821f043a32046ea87f30816038c6758e2d1a2a146c25e8bce80a3175c84e91330fc1001600993d1000238940018e290c6217ec22285d71442104403b83b9074e1554389856104fe00146ea80e326c6345428d8e2d0a0617644e5887b0bf100166d8801b07720ebc11a821d190236243f982b129f1000e00080030d7638d2001c71725e500062228a2100ee1c5c38a81df000a000c2f286030b9e004c9e880510d16004c1dc83a70d2e1aec13f80e1091a37240008cfd1086026431e8c9481c31aec72a40518e2e1c4c35b866680071114001848d091e014471c899b19790146002844500061234247805101c2266c35c8ccc81c31114001848d1b72342411b82211bba36443f8840b00b21c0c72740519442139c71c893f006d000e00284451442110403b800309ce014471c80371b6a034c42186a91b1a30c410e847f1bb201940d38dd7024220bc65e40519442)))) (q (q (ReplayFast.packedGroup 6 0x255caab8edc83f3131ca6541a5834a0bcc4c48945119207e42e585b90b82171c4e7830b0c4e0b0430d8fca83f3172c2dc85c10b8e273c4a280250036004c0b081a103ee083c31382c11bdd069617988c9004a004c0fc81a502c107e60fc89891192257418585c10b72006c00981f7041e17e44948fd11f8a08547de49298b72172c37786f311db16243a2865d16dd07e61798989119207e22fcc417083a1b5c36f86e313ae23b44e141f98b72004c0fc8929128a257418585c1004a006c10781e9056a40ec7da81fd02c20e144b542f38bf2275c72185cb0b7217042e389cf05e626244a288c90d1a0b0433c895d061600940098fcf21fa05841b1958512d50bce2fc89d70e2626244a288c912ba0f2c18585c70b8216e401280130836172c20e892903f226944e782bb0d1a0fbc33c8fcf21fa36ec82d816905e616243ea858f0ad126962fc8e4313ad17e6464895d0afe26244a2925310be47ac2fc4989931223244ae830b134a275c36f921910ca1efca4991fd125126964c49440932f197465b4989931216e400988c903ee25741e5830b132e275c2bf86df2432219443487bf0eca47f40d8892901564b124cbc95d06ea16e400981f70b8e17042e5871307b21d144e786270c36265c3db906903d224a24cbc61b12ba0c2c0128013070a2a240b089291f72345c7e58249042a0d047e049898b72004c46481f712ba0c2c2e385c10036172c4b5939905ba0d7c38086fb1872275c3a289cf0c4e186c8709097042a44aa464c0b907aa23c400d85c1158a083c4a283870b9625ac0fe870106d61bec86048b78e9610223cec745102d0c2e185879d116e006c00984238a62026a185c30b1312187c4cb430b8f3a004c00d830b134e026a185c79d1192063c4d4879d11920dfc76e89af132e320c64285c10b72106400d8013082e052c4ae89a513060e044b593991d7607f44a283f508460854754830b241607d24d7c419082e11fa4d4c5b90b8218ac3ce89a78a6222da4d2c79d039a2322202c38108091e763ce88f49313106420b861708fd25f6049847e92af556c2308467228523b62c4851a91371d4c0b5479d8f3a23b444d493fa462316244dc9d70b72004c2e5889b11e24dcc1eb895d0dde07dc49486df06ea4d9244dc5c10036172c4b5870127321bec1b5889b21822b140fe894491db275c2e085b90036004c2e581a7070e0e144ae86ef12d64e640fb86df11861c0437d913d04563c52461d05d2092087c756479d8f3a17042dc801b0026172c1ec8745269a4f8c4a2896b0426537c04f81f70e02069c0fe86fb216a412c1158ec09137275c2dc85cb12ba1bbc36f836322e11e763ce8cbf11351e763ce89a70b9616e42e085c7139e14cc4e1815112ba2b144a2868d0cf214e42e585b90b82171c4e78417132e1894210861923151e763ce89d70286230c49483cf11da25740a88533138523b6461892907b2172c2dc85c10b8e273c1c38ac529be25141f782bb048623b431d872506420c7c0f382db168d23b620d84172a79230e20d84170cca030c92d479d82861c643ce88c3138605444ae838707aa1c642e58d2f0752100a461c5b90b96105c20e85870a365624377479d8e32172c2dc85c10b8e273c4d386670f3a230c4e1853f0c4a265c30c84d9236d230e38c85cb028613fc0a8895d070e0f5491483a91a5d059e0b388c30b0202e2461c16708320094009841702c6230c7f68fe701723fd422b88a78a6a0822422c84511da073445348c39186053405c85850dba234a461c8c3036e23ea45bc9c3029a23220b3c1670b4e02e20b3c41702ce485470084191c360e941d688b7127e068c0d28c93080e116c47a8541041124fe20b8e01074a0ecc20e831f1a4e146c1c3850312fa06ec47d48b782ce48541d28733082e380420e88b71a4e146c28189cb0dbe255a45bc4171c02106470d80250026068c0b48c930a7e1e6e22d820882cf0ed41d3800102ce22dc49f80011aea105c701841d1a52146c3cd493f8832387420b81a32b4a14e410448b78646069418e416782ce13fc0128013082e380c28181631a51059e00083a7076a009400988b702ce255c0b18322916f14c449f852f116d24fe20c8e1d082e006c009809b2b4922de45b81cf132d059e0008d75004a004c178830102ce34a245ad2950b4121ee20d8417178921160dd81b7116920fe41f84bd096e3e0241fd0d909723e1241bc5b90b82189a417c82f1352192c495482f8c82190c49048078e261d323f9d11320a6097c79d47ed87ea4b223f2c25f0fc91fa625e89b8817355cc05c47e5892624823e7c5c10b7218aa030c5ff00c11e762e385c10b72172c4e789a70c82275a3cdc5030602255a3bcc0b312411dc62c194448eb317042dc86248da3119c6e3464da3d6354231ec84b0d5917e66a889b48bdf0b0490f45d98b4a168c90a45d787aa10222d6c6dd134913ae275899f09ba26e2275c4c509a226a2028c4b700a1113e22780ee86830d049c244e78b6616f4335444d80d21faa02dd1e91061014e029805a88475564aaa43bb87a2190c2b8872084e3024c1044099845a0262112c2a3018631ca0afc4d71941038604f840307b21d2a04cc077046243da03bd1570452446a028c4571e1e1772002c61b0c3e30ea001c585148d0006000800300090006028800127020e9c1da84770efe) (q (ReplayFast.packedGroup 6 0xeb44a285b90036004c0fa800710f6026a26fc7450d7d113e212812f0ef9109609887ce875b246c4c68645133104c62dc8013075a23842128131075a0c2c22784df237213ac4958677124913ae12d911a89bf113c09883ad0616137c88f825b0d4e24aa26fc44f0832105c212847f02620eb434c892b04be096c79e910f26321fa47c6444f884a171c2dc81310cd60eb48db822d2239109641b8131826210943a28013075a16e40fa8007002600840678f5f224609643bc8884884b109423e812e884b0eb444080130042033c089441d853e0d021d6c025034a10741d6889509be267a20ec025034a13ac098c12f08fa272c096412f8616171c2dc86c70d861d1433740cb8aaa1c4c01281a50616106420d8417019612ac31d81311c52381c20e8ceb097a26f449285930ae20f4409785a0883b10640988e070e26171c2dc8555082e106c06584ab0cd212b42128121176a1072212c4170002001c38985c70b72155420d84ab0cd20e9c2e085cb0042113ca0e86bd1b6208b471041318e26171c2dc8555082e106c06584ab0cd200940d2801b004203bc265813101da107620b841b0aaa10742554131861604c42ea441d874e0ebc0128419082e102435e892f017103be01289c30349032e18584190e2600940d285c70b72004c20b80210cde03bc065841d1c1e392c6fa8e25198212dc2d5441d8026008406580010e26105c21283ad000e37b43f28cb8875b1314269889081df00940d280ef0b8e1c4c2dc866f061610641d684250b5a24842ec841d04b636b425b8dbc883b00042ad85550616106420d841d1ad612dc84545d98002001c12d8db08b5b00041858419082e13140038e291bda381c6d884bd092633ac65c812104563202212c9bd133e192c49243ad86161b0c0008d671c4a36e44c7847d04563222077c5c70e2616e4337855512ba1df471240258616171c2dc8419004a1d243a385a50b4603bc33487710efa013c90a8e0f1c96389425b8d3481df03bc1eb80250b4616943a483ad0c76028490a95a30036004c29a8a590b8216e420c84170c4a260c10443ad93e21dc44918167242903be1eb80250b4616943a387490b8e16e44f880c30cce059c2ec83ad01de100a0b3c3b9127903be01283ff0e921d1c2e385b90b4a168c4f880c30cce0c2c20c841701de25ac923930f0bb2543c61684252a1103be00d8013004203d409581a70a6a026a012c5c10832009400d85cb083a0084a64854f01de059c1eb9493081203d404f83f302561c040d381810a59059ea6485850b0216e42e586ed061610642c185c70026105c010866f019e1b143be882f23663d948ed919723ba12dc24785ad137903bea6485830042004c06485850b0216e42e586ed0a9e03bc29b816681df170400d85cb00420f5ca49840901de0fcc97c8701112a223437d8a2082cf0c2c2e385b90cde1b143be816723b929ee22e84691dc529660d38096948f0e1442e4a21861610648e591e1096e46d22eac30b0832384c2ea8e0692fb030c25648f3800e553cab34897a466512a185c30b034a225c6f387710d7222ee2c194c8912f288444b8de7061606943a485c70b82004c010897d1176291c06748bb9bce0c2c0d28749013e04b40d388bb036e23ca4beca21112e224401080130192379c18581a50e92027c08981a7039622ea44bcde70616069451087490b8e17045238896914308ac10a822d1d75225e18581a514b216044be8a210b8e16e40098021019e19bc53d8de7061606943a485b90b96027c3648f750dda044c4508885112e02dc32586dd1ec129ee6f3830b034a1d242e085b9025a05243644a599bce0c2c0d293a31441291ea49869492fb379c18581a514421d242e385c107b225f2510c30b034a14dc42249f18036002490a83a70772000413c49dba07a413c10f8ea0936b429410d90f89103008400980c9114222442e385b9110a19bc05b9550861722041859572854b0f5c152430b8b82171c34a89b5061610ec4ebcac5041217042dc801303ee18ac003894510f7069c03b430b8b82171c6f3869513ae0aa41858419082e024c23f86bb10f610ea4ebc5c10b8e1a544eb83f50875275e18585c10b8e1a5409480130042033c00d824923b210ec4e7c3850f6d272e0098021019d26d64da84c5138706f447b49b5861606f4479498f936a267c26b898e936b1314265898c8a2f145c18d49afa2ae451422c914e9357446c8838459221d10161ea840492fb507434a490da0c24264110904c91f710848cd48f5859207a479148e183ea001a185cde70836105c185897d1c7612bcab981bd0156167c2e385c10d2a23d4562890d11f6238491f878a93530f444d3d51313292696055812892fb379c35c863b061625f44c4c1bd121925f62cf8c97037a10ec05c885f013e0e148f594c511cd24be4be8208905f171c2dc86690b06471c3bec82f13b624bc32289aa8b531df42d4493d800209ea152c7ed054a1eda2d4c5a91279260e4f88a5892d700041dc83a704f522060de888092bb106c20b84ab09d522060e98880928b106420b8945244211644abc4611dc9251620c841722ea1b448cf4099812604aa03bc09900ed24a62d09431104121ee009802101265184a9a41a590f606944c148c9898e120c9fb487b87f223d2398c1610a3517e61ef865d0e610c2e2c5887a85e7) (ReplayFast.packedGroup 6 0xbf41808d0a8cd3177c2ae419b8002066c6a78cab04be36e2028c0511b5918c60348a9a8abb1af4334455b806e00046b18dd9045236d2198c4192a3900e60008d4e806f00e401b83310ab500e601c80371b69156e00084ad9a9e086c6bc4331807200dc19882088853566c6874331a68e36d46d8845d1b59080e034832a806f00dc1044097845a025a01bc039006e080c214806b00d212b410a8330885300dc2148202895b36346c2845d1b11113646b82b511a910a6020832a866300042b2855b0aaa15846b183312116149c9a28d710e0635b2198c001000e09c622e8208840700e41018331045a080e0008d63047231a20cdc0010336080c6b3419b84b609646604037807200040cd8d63006e09c4198c22b190909c61dc83a7000209e46b1844d012f08546c640378072066c6f88e210002358c13885030aca1554389820908ae11947058c85034e00dc04b83311cd2048465e84ad04b2123ca8343319c7a388467784bb051a157454540978d724aaa01bc3b9075e0cc415894490d7200dc04b433187720ebc8e782ad0c2a20a20cdc001033610a204bc001077215941d385550e26025a0cdc5fd0661025e2569522806f18c401b801300760ed42b081210146066c04b463180ca00da2fec4630411175611c8001045a31a22e0c001044208b46a5444d802600ec1da856103c21134034920727aa05048fa4331800208b46ab4271807200041388d57045a37c2138c5550aca12ac01c8001066209c42f985c10852004c2e086a700021c5c38a848d08c630c4116898b0d8635b42e7860b0e0635c22e0c01300020ee41d3827b0e2e1c546b18e2104b612343548b911742247c22b86c32b6a173a138c039066215542b284ab04e21b5c00083b9074e09ec01c835b1ac6388412d848d0d522e8436187110ce621448f5899515e909c62aa8565095600041dc83a704f609c42318428885700ec04d4271800208b4003848d172209746518239059208846348a3f1a9601a401d827101350cc60008d67045a38e2101c25d194500e601c93470ba900e6281871707720ebc2e080390c0e473c35d92a48073149c294860700020ee41d39397084e4cec315827b0ba200e40ed8d6b1a96359c6b88d2d1aae35b414585fd0c62017c207820283b715542b284ab076a0ebc1ac82151b1236746c88d8104b6123437d8b86807315542b284ab076a0ebc1ac80010e2635e46d88db91a9e36f46e28da91a6637040ed85fd0c62123401c840f06621b34606880d0dba10aa2e0c50300020ee41d385c10b8e18b434b86bb0d7a09ec33386470d0a19bc028cd791b6236e46de80511b511a160d38001074e0ebc1da877f268a4d2c1918359071919be1d783b5042a36246ce8d951b2212dc12d8b9308ae1bec6c08b8926960d62323c00107720e9c13d83af055a10443898d4f1ad6001c6a58d671ae217ec25b81db051618c45b98bd50d0a1be4323882c8ccf00042ec86671a96087c6344667842a08ac63645d9800235e46a7821918e1171e6c280010b8e356a2e0c0010b82356c6c285c7842a36b22e0c605041211b42e085c7042a362422b8d808b8f000400384571aad17066d484571b61140e2e08e470b8e140c0008d751b9208546d085d58ab615842e986cb0a5917060008d75045a3722281c0011aea140c723821b0ba9140e2e08d290a4e398c0008d75074e0ebc2aa83b50ac2181c99d8e5f06460c042368e030a36140c29486fb2b7e2f7a2ead3471b41171e6f280010b8e35d22e5c3af076a0d44295834e8a2f000438a83a70e260ed42f0851726f517060008d750b8237942e3c2291b9117066e480011aea08ac10a8c95089a36822dcc01307ee092417290891a8206b4abb934f004e36dca1545ad87a602dc93945ab8316014a21dc43b0b1f54342b5c1bb15f513ae33685e9095909960f4826485cf004c05e82e6832b065474181851d1d137e00985eb2401064e0098193001112a6650875d16a510ee0de81d515e110660de81cf14b506961c193de8027004c0d285370831004e009843a889f138c212c8b508911066009884486170f4c0d8428387e61062109c381250d02e62c98448804b3e4ca7d913a80430fd4923401ba16a0a4489c40138172004c1eb830b0b8223c400d83f50492341a00dc025034a004c05c83d711e2084c00d802101ea270c2e085cb0e020c2c14181bd11ce1a0c37d8faa8427006c2e082130b961c041858283037a239c47b86fb0d0644e414490e8883722d4a62441987023ffa20bc41720b241ac11a8eaa882f105c76f822b21f5105e93f82291d9d0eb642683ad045208b410a90bc875b26d410b8e2a82e74a54a75412f87de1f52077c6df24b9032e1658dee8027004c29c80b9804a02e2009c2090196004c3ac80ef1289004e065801b0b8216e400981f50c52026c07781a700ef01dc00340ef804a069426584e31371032e18580cb0f9e1b0a065c025034a082406584cb01dd032e31d80a1004a06940979033019605cc25492150b1e26242b8945f192d05ce01281a5025e40cc20d8417095a15ac2c985a1103e20848f58861192e26f46a8894b039e275c469413181da4be2097c025034a04c44c781310b8216e431585c70b7205cc097866a82e70eb4098830b0832105c8d091c1230246dc22c812f02e644721d6c42502620c2c31d844f09be))) (q (ReplayFast.packedGroup 6 0xf54489892d108223de0f081df075921060f081e303ca027c42e86bb124e4864156885f0b26243c8f583ef298a1cf44f48914905b1cc420183d5077e04c40f081e30b9a077c1d6809f26f6234c42e86bb055a20b44b0894903d20ad41ba904e905b077c0f083ad0b864ebc2dd862b0c76004400f864b105a25644a884af018e024c4aa482d83be07841d685c30b7618ac008801f1082024c06386df1059234e0ef81e1075a23162e185bb0c4d2106008802302c2210448d88c506ee052c7ed4841839e164c0f081e5109a22ac393824307de217c53c91eb115e27a439e482d905a097c12e905c905b3cbc12d8f448e6304c439888411059230e0f081df1e66399c10c8f2290830f5446181e103be21ec6f9825b105f3ac410f904c905b1024398c13103c6079439883bd03be078450a47318022007c39880f7018e044a398c40107aa18ec0f085cd03be0eb49bd81df03c218941d685c30b76004400f862b11ee04b4067873105f70bec41747318022008c2c3842d0956157c29f873085f71b7c41641318142489c09882fb080217242dd81e103be0eb42ae959085f70f540f081df013e0bec1c289451226234c6f981e103c6085416588a104560ad44af8ebd108224c2469c94d0b8607840f185cd03be234c16582b512be24644984945813e0e14461894510f5252e1108ea8928b07a42e181e103c617340ef86df12de234c16582b5123a252448cc2ad12321c0437d8eae923307840ef821f0472410c35b904491a707840ef8df2918716ec2e686ef03c2077c312c8c311a642cc10c8ed285f70bec2dd85c30c4a14d4315462583c2077c3128845914237ba312c3d50b7617343778023002205840f081df12ee230c426814b12890bee2e685bb07aa1bbc48c83d50c4a251442281e103be0bea422c1cf109918960f081df12b2246c17dc1e9118504c62e185bb0292028491383d502620bec2008625129625744224919924e073c4544845925a16ec0f080110046173437786df1232024c0b088451f8a3f441108ff89233246430f91d4925707840ef892b20b925de0f081df1f6a3ecc1108fb892bb07a4486c1e103be24324aac1cf1159252e0d3894587aa22b40db88dc8c4b1894441492ba12a08848244625911216ec2e681df0dde07a447b90a085f70bec44483750c491dde83590fb04b23d3a17dc2fb0c4b027c2e485bb03c2077c1d6855d20d642fc10a90fa85f707840ef83ad013e17242e185bb0b9a15749bd87770b8616ec008802303be058417d892b115a11f40e7862510ba256217dc1df032222b417d82ff213524f64ed892f9d8a0864852492b9fb23ff417e8fba924b42ac10d911a8263004400f80f7018e03dc00c801f026124860088019003e031c004491f83c607941eb954b00f20ef248ec95f0dbe276248dc9590dbe275247bc89f0dbe2222473c66507be552a470d53724dd234e11582151d7d158e1eb801103c6077c00f85632a95233e6a8878d2561232e07b888503a223a244ac1e103ca3de2448c98512ee52bc33b84cd237118a62e185bb03c2077c1d6904f214a18a410c80931d892236008801f018e0e5c9ae4885837606e4447488192c2190c4af487b92261b7c496484d915a1b7c46748459226052c45448418d6e0ab241bc8cb0c86233a417c9610dc6271a416c6dd12a9043e263947081f303e4ab18e651cf2043c78e48298df628ca2edc5db142628643208a1a900f0fac53046bf85621afc155443f8a7e10fa0b3c0010772059c13c86b90d951fa600a800b01911f9617293208fab0b941c1831e8ca7094432947cf812604b23bec4210aea143a284c2b72561137e2f0926a84e71b8c284426d849249c4155922509be09e2048c26d04e60ef2045c0910116009a3bcc0a30086004a3b8c5830b4d1d760238cf1087e17b439b40a58c6a02942444013802647ca08ac01302291d660098d488df3004c68640e580260392366c0131a251b2e009891c8d7f004c9004687802650f2342c0130d0d19be009944c8c9b004ca0c4647802647d22e7c01325ed172e00992e68b8f004c2e740278026009a281d2790b7a1222214c03108b6014a0cdc45d20aa37fa024c74b02d500de01b819b0852012227cc03b27cd10a6214819b0c2e00dc27c44298a0600dc0cd8209268e0ebc1d38403262e185c214804100d214dc04d4561808210e22add36f06a6082a2aac64d10bd0ed69198c5883b7076c1da8b7b0c822e0a1dac64b0c862fca0edcbf5170a1914600419b806e066c0ed80011b4a353c1178c7083b700040ed8c75045231a20edc001045608d46a9419b8ab600dc00083a7076a066c28b831c8337140c01b855b0cde0ebc1d3840300020ee40ed819d100e1af413d933f0076066c5bb81cd14e9076e1d787130a0600dc1d384030e9e076c2f180410a5e10f20edc503075e00dc1d38403100e21042aa86050c12076a2aac503006e19bc1d783a70806201c35e85550aca12ac35d88410b8e1c4c38a937b0ac2146c00083b904f62f943a783b50b960d3c1a9806929f21bdc15885372632066c53a8b8516fe2ddc1be8d3c8b97360c6b781da8b8f0ebc1d38403100e1dfc31885cb1b0621040edc3b90d761af400083a704f61a5c2e3864703b60142337c7150e260bc49bd866f007a068c9e98a9b0cdf00043378d531ada0bfc681466fa58e) (q (ReplayFast.packedGroup 6 0x170c0f185cd03ca20ec43e8b7911161c0437d8e61077a0fd4a688837110d20ee06481b710fd20de142889d0b92170c33c868d1ece3eb40d781b70366400443e8199206920b61ae82dd29e51cc632e954a8c530f7c4cb41d787ea247a0e4c1e103ca1bdc37d896302f60fdc1ac41c7930a19e449a40c9919603240f181df07b209e400d40c981ee004400f80c711ce03220e2c1c511d221fc0eb88fc838b07140e481c7111d07164bf81c51131067e0cf838e8bb3186c35745c18c3612b69428994889b0c1c4ea40eb81d6253a1d3c3a711ad04c6aa5842702610e9e1eb81e100420fd4aa5891f268604c20b0c38702c103ae07583078a6e0a320cdc4b903350a360e681bb1145095e0dd81d110fd070e05888c280f301e4aa54181a95e0ab20b0c1e503be0c6c0ae8d9281d707544ac405185220a34855402f8b261cfa00dc5cd005e0fcc2e1870100a2006c1fa8019004603ac1c3818102c211340f081df0df6070c455816f201a085480841c383c20ad40fe88a902de40420b0c6fb03c242d480a81fd11ae05bc45540eb8b9a00bc1f985c30e02014407586fb06d64402075c02f0b9a0fcc2e1870100a207840ef86fb06d6430410a906e80a3006c01783f3122a0fcc1fa8933056a238c1cf81e1003207940ef816101d60c7419183ff070e37cc3f5853500a105862e185bb03c2077c81d906107fe0eb4827862b044611f474f41498d6e416a075c3f30b860fd449982b503c2077c07582190436085c0a48df3107644b20a4c5c30b7607840ef83ff075a052476240eb8b8616ec0f081df216e0ffc1d690a50c5608bc23e8eb2803700bc1fa83f30b7617340ef801b01d61c643778161122a253449982b503d241720b0c5bb0b9a03ac38c86ef005e0fcc2e1870100360fd40ef8161121e24c40f486fb213d05862dd85cd0e321bbc0f081fd0df643b2075c02f07ea0fcc07588d511ba238c0b088d683430d841a587bb034105860f081df056a07f40f4903a81d7058401783f301d606e444540eb805e05840e183e101d6222444186fb06c60b74a6c87c9290503ae2e6802f07e6170c380816103860fd400c801f01d6035415f86fb1f21070e01783f50032007c075890f1262221c1f983f51266170c2e681df0e021bec0f48f7b020e417a0b0c59b003600bc1fa83f307c20584487893112660f2416e81e906be0c143dd91eb282224ca0d0c14b060d05860d0802f07e60f840b083a7038617342dd8256874f16ec2e6896104af000c29786f282c305840de895882c3166c01783f307c2058412b947f03be245417dc1e9056a418212bc02f07e60f841ff947f122a25bc3a28375056a18a20e1c92d29fe25ba0b0c05129fe05820d0c59b005e0fcc1f088710342253437d87410d06254a0d0c02f07e60f840d081c304ae06dc45742578f9221c42cd86fb0e82358434188bc838700bc1f981c310e2166c01783e12821070e2dd85cd12de000c29e86f28343166c0de8927074e259a0b0c927038622a2028c967038622ba012c673004a0a341458f8680371b5c01783f507e60f840d080030036244c48a890f124e164ca3f401b8dae0684001802f07ea0fcc1cf801b0e6e16240288160803706842e6802f07e6170c380863b0dae000c1fa83f3073e058400d87330b1201462c98051037a2372028c3c90dc62504028896480370fcc1fa86d7000605841f085c90b861d141ff93050b26006c4b6894d12660aec22483c904860be4438401b8b26077c37d94c510ea1eb412b81e11262257c12182bb003638fa12bc6fb07920d8c53c910104ae41ba0b0c8fd12ce250c0b08958834300bc1fa83f310f6068417d863b07e612b42ec859b2b2a504a17dc5cd07e6170c38083f50b822474398864305f51cc64b0890912de25242cd83c905ba04ba2e0c3f307ea068425685c1037a246a2ecc6df129917062e485c30e921a54362455d8a224e92256c6df11b90e9e1e4805085f7016436f86fb129906864b0890912de25240b0c3c90b3601461218a78805f00bc02885bb0b9a1c4c3778161074e10240d082fb0a6200da0d0c7130b92077c6b68dc104b6393c334822d1c8105860ef80510b76173401787130dde21ec6b68dc103c208546cc4051805e0e9c2018161070200bc2e685c30e0216ec31381e103be01440d08da1042a35d20d0c7130b9216ec0f081e303be1aec2ae82ad034235ac6a58d7105161bec49941a183c208546ce8d910df6096c48a40518b8616ec31586270e2617240f081df1a9e17646e493af08ea1aec2ae805082c300bc098c1e103be025c2568db4812f07840ef85c1012e358a017c02f0022007c00c81e303ca0f641de8009019e07840ef8a1501420f642ab863b0e6e159c9a2953c805f16ec2e681310e6220b401781a107aa100447b86ef02c2170c2dd884d029218ec36488372006052c440484d8c7621344888643123a1b2448cc5c30b760522488c1b7121123de39881a7105921060e9816a834320b4398813103c607941de81a70c76159c00c80090aae004400f80cf0956004400c8479013500be41681a1070e00ba0d0c82d0e6216ec0f0801103c600642e681e510820ef400489210dde0484155891110f636fc6cb828919ed0586008802303420582420c4010b7607842e681df0dde21ec89f90ef042a4282416c5c30b76100c41688f70c4e) (ReplayFast.packedGroup 6 0x1c02008c1e103be0eb406485c30b76189c35e801f03c60064008837b06ea0dfc45680251161006601181c904aa006a008c01f0022006443f809501ee07840ef83ad0b8616ec315847508f6115406486270d761af482790fb21ee43f487988d7096e1772012d1e70035007e0f081df003e0eb42e185bb0a7218aa00fc0c90b8616ec00881e303be007c0988025012e109c31591e7060e031c0e1847b095e095c48b888f115625cc1648f391e82123479e4257860e095a0e1c02503be078c2e180c9012e109c8f383070262095c008801f018e245c44782c903850c1e2e185bb012e18ac04980c9118a04c429f85630b7607842e681df0dda18941c481d5060e113436e89be8713261c36e897a839323a40e48934812f077c0f0809711d2069c6f74097826200941c1809683930ad4011409792c6170c0f085cd0e021bec04b81c92256086c85a41c9812e078410a822d21c1025e0f081df20be425c110904a804b077c0f08131004a032447480230596261415a89350392523404b894f03d216ec2e6838907ee489c394892b11861a344c341c98262032435d838907ee4a72098c0c90b86006c1eb81310c3900962dd85cd004a1bbc0e485c303c2077c4c3882f0c56230c3128093110920be0e48025130e16ec2e686ef118607840ef905d2166086c894461d81920ffc4264025839207840ef882f118a37bc01288371076245c0498985129e07a44b8861d20ad20be0e480c90e8a1d0ca9b897e8d1b158c06441c983920fe444580c883930fe406481c90ac71d0c47041c987f22224064c0c90b8616ec44040c98392158c00d88d50192223c41785c30b761a3431580930519235646a88e9858e008a417c1e103be37cc0f0882f042a239e1158ec2905f07840ef882e91c7087c75847f58fea087c1158f6c91bb06cc53641c98392006c12a802311a90de610e82291d39072646a85c30b76008c34682c7056a18ac4c3893507a223a414681c918b221c443094270a7e25ea1b4c37906d2258a46bc1e103be414c854821721e90da61b488b091ab07840ef8df312321a32469c5710b22132c49448cb87de47fa461c6df129d221644288e8917b30dc45e90db04323c1245ec23304363af2457c1e9061122ae48b80b712e50de61b28379115d21fe0f081df13b621fc49748a98b161cda319c6c70c661b22451c3e524820b4c90248558e4a1ee2335c2eb172917162e2866a8bbb12342ee869b26691cbe2b886df10aa494a2f0c5e10bbe1cba44fc03f252522760d586472aed224e9c084ae84db0fdc12482ab040a1c4c1ef826d0c8e06aca0b426d87be1c4c1fb82492aee4a2c13648919efa20821d3c3ef074d0c461f383108123000404845ad8afa16b2368c4630da122360008d8a910f0f5c976421387e6084a318c47d0c6121f622e8dfe90af178499241eb860207aa398c59b2af9059e1d58166814b128405246d58bca4f2a366c0011ac50be61e482f884c30f3c13045c986c650821dcc3f728190a661f38298874f0aec5644311857a34da140d531050107961e98b9883af177c42b41c780020c420e2c1d3277d06061f48d6082cf0ee4366416187e624e2075c2ed0da901e61ef866528a5008e4468023004b158c03c4023804a22340f081e30302008c1cf83d707b6071c07582ad0ce62384183898711d215fca1989948047552c31d8023038e23841468307130e23a464b81c90769008e008802302c250741fa816703ad05860b088ab036e235a0b0c94911e205844998931271e0e9a0c0c025111a06042e481c51122251c16a8886830307840f1839f07ae06040e3c93503aa0c1c4a1407987be01e40e34025911a00940f288e08ac70f7c3984555818635620f2c88d004a14dc14641c5838a221418388e8838f078c0f281c711310b162aa9218804b0f5caa5863b01420b1401286bd03c2078c0f281df012e21f41de402583be078c1eb954b04f20b1432f935d08120fcc01288e3037a06dc4b38537115d00960f081df03fa1a3482686b7045600940908ec2858b0f5caa5863b107617241628c9710be47ac15f8d51112500960128fad051243aa162c563113e0b144ec48998e26535a448c1e10042158ca57488d8036245c0dd88d491170c1c3a745c98b9216ec0f181df04f216bcaa54883824209e2146c28d18c1071e2e185bb038e2206313868d83c2243434690b7043644b2346c215045a438a0e3c8c5038e1a3441d883703c2077c6f78093110226144b8861d1121220641d830711c11a3641d8753060e31820e3c1e10b8616ec313888b11a620ec2e4888d07060fdc3468883110208b486e828d038d223641d85c30b76189c0ef838f111a087c10a8221034e3aa2446c1df03c222348218239034e3a72446c1e1034e2282445c8d310760e44444c5370ea5220e2e485c30d1a077c10a82212126071c14582d3128d22062e485c30d1a07840ef90472086071c35082bd128d21fe0f081df10f7276c10a822b1d6920ee2e185bb03c2077c41d862710f621f61ff83ac90f71c4c426c91f003520ee1ec8409107651041f985c90b861a342dd81e10b9a077c3808627109a1bec85190f10436475a426c9330cf22b1a41dd4410b92170c34683f3128e25b40fe81e121d61a0c4db4837819220dc12b888e906f032443f8837037a226241bc747111a032443f83d90e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24161268d1e91c30fcc3bc4117a976238408e810b1cfd03f607e8905022e3e4a176c20505da064c1de491f83ee1ae413d4909840e242248ecb5f051a2caa46bc00f11ad246e395865527f1141e31d892285db0bb4103850692331b8c5b24917838e09e248ac677151523a619f88e89227177c9d4454f8a9e4d42488d4e103ed243e27d8338921b0e34201462f8b6e18ba485c27f0d860934ac541039f2e43dc0818eda92131bfc1aa40eb89f603aa335c17d0cd503ae37e80ea91ef035447b483ba80209fa31bc6372a8608d441d490581fa3e9a47fc24907ae520492c48fd8b664d9a350d31511f646dc35091c091f71a7435391b891ef035c5ea4139835604e203ec07d11ed18ce36386330d2923e606a80d914d117562ea8c8491ef37bc450894b1d3920ee10e8eb88b970fd41eb930f0fda20ec922924324aa172a41dc3f5049247649878017107523ae10e8ec28bd709fc2f5827891d3350c00d4723a9c61c8a2f6c55119750a0621b85ed0501031e2c580c691cf10cc06284ae91cb1dcc13e48e1a2463e4c0828ed48d3346fc34c91c691b306ac83341d983b227bc0a58a288c6f3b6c85d821f21ed0df631b80a709110da61be836911b10df61b4837c91bf05fc0be80188b2b16545a7437d86fa0dc454a48d9954e0ddc5ee48d785de16fc9cc48d585ca0d6207ec8d5021603f47af48d599d2448a468c4fb0a59233691086d112ae45d2463d347239e491a462c01d09fa4fe2461d4c5182106960bd81a49183197491248bf85d6226245cc56d0ade2d42452c1bd11490a6637d8298916f0dac78d48a583a6167cacf8707114a282c2c988b70f6e2b144e7835b13f627f430d8cad0dc614cc50348b783a6167cacf8707114a282c4fc80b910ea212c33c89f90582186c35984d1140922961eb88a5115a2832452c8f113fa53144388861284a22943938a07070e22ce91486d728e922c60bd8282915b24e432e87450bf20eac13d809f062a4dc2455c09712d522964fd828d13f922761468b2c912b1b8c447d4c50df6172220ac3ed01ba10520b9c4c502e63542444c1fd1111222e37d930d29892226341951f1aa12216473904c91030f6447845c58b6e171243fc59b0ebd21361a08779012a0ab241ec6e30e210bde92f83c107c6090c17b94d890774914177441b8b26106a41bc7e925f520be3388f68903348cc2cc480f87a615fc3208cc71531125e2108496901b0f6c3ea4801a41e4cac40c47d38c360dd438847af813a388a3bcc7152515101e2039458829f101c0a74729880e2032346c407273516c620385b08d0f18643874117822e3c7a33fc67f0e7217fc25f468587ea22da337c6dd27fa5092283c0970899105634184c5287d104ea138411a4665312207c6dd11f5101e20781cf03aa06f42b98415082623ac45285930fa6202c4388869298a2394203890b07a64864393942711be1b5c47c83d52b0d101e20781bd039e22940ea88eb082a104c3e98871298a23941c283f307b2101c978874511b202e4482440f882223fc208840f03762602207c4110a0e231c20785331381151e1c092d88a1b02ac6b24507882206dc47f440f88221434463814d0af2103c20a8547101e141a2a3c411082a104c337450d8af21434208841508260fcc47f89690b361bec4058d7e8a1b1044286922912b514362bc84110dc6054447f840f082a151c28645c783021f2c2e3466f8a9a165c4d9464789a216822e6c1fd066d171e4398c588b73186438444118a6e10442e385b9029a191a2e3c5370a5e171a208c5370a5e10442e3c8c1036e23e2208c4110afa103c20a8507101e16e42e685c71215191e2e388d08b7316e431ec59d0b0a169a2e6c4110afa151e20a8546872f1d1c1cb44118a6e14bc2ce840f082a104c2088771134622e42bc814d0a0e203c337899c8a8f104c32344118a8e14bc29a87490b7226444e288f9082226b22dcc52f0a8e1d1c2e684150826171c2dc880f0a9a165c4dd45b98af2151c29b840f082a141c282814d0dae000c46845478a8e23ac29b8547036e22ca208c59b0822104c26685b88ac7133410445478b3a158c29b85470c7919be2cb854c8ac7158c0e68537117d158e2b188a68c9b1b8c285463d839a14bc4604563899a158a30ec0470d21158e2cb84110826158a2a3c63d265e151c30e46478b36153231ec1cd119918760e688d08bbb131c70645cd8afe15e44e445c78afe103c20a94250dba4b0a2e1c74928c116ee33b8e0c8ac7158c97e45b98b32158e33b88008a8f103c20a86dd0aee4b0c251450b8a16151c287447588ea036406a8b5c88eb2f4c06b8b0e889b09241d082eb04f64894022801887131acc91b899486d30d9c1b68363152d0c1e2c2873685cf057c10442b98786560a146c57128665312136c24305721eba12bced5044642da0f1c21f0456412a0f0c63d10cd077e92084d5247107262f3863500350046008826c8387004444e413180221de2045c0110115045600885b88193004417340138022004a063c0110229025e0088686812b00443424027802220f2012c0110cdd008e008864c803f0044323401b8022171a00cc02700230044098801f0519004600c81e103be0eb400f80c90b8616ec313862b00221aec44a929d07ea0da423e887e803307840ef83ad0192170c2dd85cd0c4e1aec008929d07ee) (ReplayFast.packedGroup 6 0x232a196ca6f14c6296c3d08a68854706ec55e409181221c1a099c32d0e61024653688310122237444b859b04aa2b442bd80f707f21a5c26e8aad296621c443b878710c2494c55082a3066e2a3c16c89170f6a02ac56c83d3284a1c9c0d884830db2202c09987d0866f2ab41b58a6d296621d43d688730f961bec1f881fd0b9a22dc0d9839b066e0a72151c83115a215ec44b8aad296621c44309253154221d43d688730f961e1c43b86fb07e2166c1eb8293151e0fd412487b7122e02ac56c83d3284a325c39381b109062b7c31d86d70286202c13d894709e6155c151851a85270dac0fe85cd116e06cc14944dd87ae29b41f991e908062a841e6925310be21a48f58765132a19cc56c8683151e09242f580ab017e1b2c26e81b0912f2b444188a8107a2192c44b8aa10dbe2604643886510ce1efc3d4837503d2329405b826893031b7c64388650f7e0f444c0839b06ea536a4c0c64b0af602dc77848dd9062024457387451272027c1d5896915ce2a044188091269a2a3c15a8831012224e41f98aad0df629b42cd83e1269a2a3c46e82990e8123764188091269a4c6a41bc14328510cde3418ad8850f165c6a8930b050d07ee6c381b081231c1c41888ab07ae2b9456889f107ea09243db835b0afa2b6424184c703f62b9c32083d328de028443288670f7e1fec0fc80ab035e496448b82791542079c4c0809083f71edc1ad8ae50b2e19dc41b887310ea1f2c3b184c101a61fb400881fb155a1bec46e833693e32b945688ad9098e27c2508c0dd1c1927c65728a8f15b2165c1f7867b0e7e27a643a88e1909617ba143c6fb06c6275416e8286853321d43d688730f960a62455cae515a22a04322857d016e2b640fc87f723d620de2cc8a6c8d13141c12483f507ae17ac470883725ca0ee434488aa92a70e6c14e431792a60c5c3628603293218aa18bcb9d062d276e95a959693b309044c549d7aa621d6c3644897a3d22ab444b94b293ab0f2c53c49cb8e8e51024e4c6af092217ba4e3c3df0e6e4b7c9b849c5a4f20c9450849c38722262c1c748bf84920fdc45f49c18c1a4d1c15746f586ea1bd24dfccad155526f605980b713bd245633c89149377120c2ee42a5854a4c3a4dccab70b3248cca3749b7ab262ba24dac14b029a2fba4d9c24f003126b615a8e4c9347093c4b9429b84f60a6c39b499f87024dda4cec5bd1a0d25c6127898a92c31c4c84481150aae357a492c3f3077203822cac5910b2922be05a89708cd70f44209454786ee0f2445744dd828619aa20ac01f118102d6a998415037a073c2a388a513ba296c05a892514de191426e4925924a4d345384925999e29a22a3c1cf037a10544b08547124a06f40e78a6f039e06f452d8645016e137653484dd0b2615bc64587f910421682492ca6f09ba164c2b785a1103e47aca628a610022034c492867714d126662cf94a292c310549a68547882a073c0de8a7112c215bc2a3499790d2050c84645478b26106c92e8a610dbe151c52f499189ce109a4c7c2cb03d241624c6cafd0c962daa4bdc67712f5262e1fb92ea9313081c1c64987816e27da4bbc4c512ed261620d8b329307039c074801893030b6c18142ed80020bb2492c81f0ffe2494145497f86e61bd24bdc0d312491afe3ff810e85f31ef492f82cb05f253ba174cd411bfa18ec33180a119ca0ba400f80e90d7d25de26e8b5c92e704a4095803b019d17ae12492832aee17ac000884c92e3073c4b843e78dbe47c214ac3e703fa0a5220ac1cf082a25c60de8a66882b25b420a81bd039e29bc33c80b910ea212c26e85ee92df2b6c56e83d32a35105620a896d839e06f452e495d837a297a20ac1cf082a25743a2809f12720eac4b4859f0662090c49c83f30b2606f453083cf14f2297c3ce8a6b02e629a24b4c74507b217e432e827f26c609ea4b3c4d704112596262841a92c7092c07a441194c21044a12495d92ba073c0de8a6112be25862628a6892bf531443b88150b2615bc2d0495d839e10548f4856f037a297c538925310be47ac6a88a68916b131449747398b2622d439c495392a61b224adc1d3141925661f794fe92af0eac49c495596aa13445a74953973a18ca145c1cf14d10a2620d8b0280a30a240288f8d05163e024a8ca8328962ba24a7c6410c8a2a124a6c6410c8a2bfa4a5c3ef14b9235e33b8b088513447c86c82891f491ac626386b09117002c46b47f587d6222a3e6c7f50f992496262892491f71aa447d48c187be23023ccc0650f31245e3db824907ea55dc1eb891692930a1469c494792d6335208ac3db022925161ef865d0e6d250e05f812c92831904a784935a3d6354459c4933856e2a0a394ca9328de2a42358c67b0d6113d627a8728854714c415146b18c8a1ac2467c3c7119d14261e18508882b075420a4931803e04a2497c3ef0d0622d439f46b185761ac220ac1cf156a2a1c55b841514c524b637d8aa69257293433c8a1e923f19e46114431886217ca176c24905d923ae124891f1a0d141e05085072aed095e12b91032186087c770425784ae08d44754923868a14b2482c923000d1a3e482868e92530a8c631827a924f08e410f90e291d34d4c304847e8bab175463846c1841a529430486c0830f3c0c81781871fe91bf637e86ff11d124962c894708b9f173c13c4923aaea2492490c7032391)) (q (ReplayFast.packedGroup 6 0x368c4ec426188760f141f281bb066e1f6c3c3940f0a662d820eec1dd04c10a1e3c6833684c306ec58641fb866e485c8fe41dd84c207745c583c506ce0af420341dd84c20a1c0fd8367056e02dc12183c50df614243ec87db0f8e0a3c197925f03ba0b8c17086810cfa3014324868d0f020c4499e85cc83f72f841ee80b704860adc1e2857d07c60d741ad8c0f1aa221c43c3925f03f61d5a1aec5090fb247ac6a88c0e85ef1f643ed834b0f0e497c0fdc2db03f50a1e13082f717160d7416e83c107c60a3c3ec92b1050e2e9217bc26107820dc428487d923d63544a504261812209842b581bb016e090c15b83c50afa0f8c58f83dd05ca0e0c19b87db0f0e497c0fd42618ad615f41f182b7048602dc13082f70fb6142217bc2b7078a1e1c17b81b0880f4ac43ec91eb1c6d0b7e22484a8829f053c2d8840705be0c12224c6b3167a11243598c29184e0f4c320857b1b9e269a359c44903762d9c5b4857b1282203c42f43fb87f645ba224c82d1246112459e83f1184e186c3598c030df60dac453d48f18b11ace00880d30b723082224cbbd1c2a309c16086790c36112443a884b114e1aca491cb3d184e2e3c16586450c36373c25648f983d2416a453c4c71841225e33c886b853237da416c40f03760f141bd82d307ca20b41fe482f8e4a2742416c7d9101f47ac97e8b5a8c670a5c3d588470bdd16b61e594568aeb0f2c3c586e326e9103e0dd8b6682b3056492b878a85370f7c14d415982a2103a0a9c15302b20062207c6e310590f9e30d89c8858702dc5c7409181220b0c18b840f0b5a20bc43585750e9214bc1f386dd0c665074a4983d5101d18ce2d6882f10d615d43a4852f07ce1b7407886330f1e0f5c2e18faf10ba3e4c1d58671062a046413c8d691cfd21ae9a694bf0c6520be2d687490a5e16744f687d10aea27741f386dd284a217c8f58d51296627844f2949323d2203e06689bd105d16b6207833b114e15d4320857b0b5a06e44078a688b5b27744f683d30b591ed61b194948f1f23e454580d714b91ca61f8894a8c6706e452e8a6904da296a2d6c677134d15d64fa81b914e1128e33c8298881f27ac0dc8a6687cf29ac0dc89ee86774c444f943178586024419d87490b3a4cbc29a852f013e0d6c104831715aa2b3ca1286dd10ca1d84a9443178e921674297853513ae4cbc18b85c329260f841f983e70946103c56b886b15190f9ea498a7115262b8c558842103fa2b7426180dd1f3a264c86343178e921674297853513ae4cbc18b941d07aa19c41f38ae308422b8c3388165154a1b8c0a88fe4894754ac99d863287cf128c56b8a7f07ce2a7a251c6dd0842128c26191848a031a0c50843e7816e120c26183e689bb140409644a394fa1e3c54e433b8586024419d859d0fa22ba4569852f15c215d4537859b15b6120c251942510be47ac2a68d51132a3164a0a84f3152219cc37b8aaf07ea1edc010930f0a6a231c49144a395d22a0c4a8885f23d6505455791e90f1e2a8a19dc2c301220cec53388a715aa2b342cc887110c21c9c36e87b48677024416184a3114e137412483d70a5e14d41048929067618ec320922515ba29c457180ab0b321f5c24b433b806e082426e87b706b60924a4983f507ae028449683bd0b5a19cc33b802114d22b5c19d859b0c321b744df45ad925a15ec10484d90e5216b49218a6b24224ce430c86dd2375128e453894f0a5e24b42bd84a30af60f4c54c885f10ce21a48f587fb0eca225c2cc8c5914fa1beca078aab23d22a72251ca6b15ae128c53f492d936e2b745388ae30906131c2cc83f10aea21c470687f901a62602453c59d0fa316143a385a68e5315ec8c1842114d616b61e989a689bb13745388a6914ba0f4c2cb951a89bb24542cd83f1132a21c4430872909ba25ba280d569014603d2251c67713510b0e2518ab5058602442be88a7157e0f4c2ce852f15721404a138a7710be1e448f58ab70906165ca0a8d510a9a2a9c54384f307ee298c4ca8c590ce61bdc923927101a61cc40b68535268e14b2280c64b016e14bc55c857d0dba512c2d6885f10ce1fec55b84830b2e1402251c4a30fa11ed62978ace8bbb007c9e6812c8947024416185dd0a5e52fc3da892d0dba128c432876106f614d44d2c9b10e2124b60dd8a6a8bbb0b0c2ee809090d7120c2618683230e383421080dd14d517762ee83c3114e1ed4a25886b0fba23761f28336914f167499745dd8376296a19bc2c706f60ff2196c59b066d0b0e04882c3065916e624186770bb90b0e52182a3058616e455a89b914c516e616187d1078e2a6442f91eb25fa334a161c2c3156a2afc55b84c714c60fc433b84831c1a034c06e8a870022490443987610afa21c43fc83df125a260431d83070dae16e445342c38f6a1f44161893307be15f41e28cd30906131c97e85970cee0f94706887901a61f7400888dd06ce0ff44d2863b0d4e0c1c36b8cac934b4bf443887f91303131c24189a509310b0e14282c301e619e466984c7223d24ce0dd8a5c91bb06ec530489794b602dc0fc8a68865b0cb455a87d18376299a196c32d05470a8c53744978aea120c2618496865b0cb453b8645156e131c33b8a630b360fc4165924c865b06ec52d82cd06591ed60dd8a708f431e844998abc8f430b0c15d8a768db319e426ec483098e284219bc68301ba) (q (ReplayFast.packedGroup 6 0x5841ee831703422ef41c182e5034a05ec37b829518b2050c43887870401068618b8161079e0f741c182e5183e05ec14a81430342080214ad2db035106060c0883083f747ec14a416182c201640fd8b810b921d141ec809f127250744788afb06b60f845ba8b8b03fa166c16e86fb06661f2c4398e488b9307ec21d45c1938249e21e2c4c30a7e3062149c0e7288d099e381905e83f707ec29981608303060c0c0415585d60554a4f41fb82c201640fd874507b2027c8198939283a23c41ad83e1078a2f8458f8bf117661bec0fe82b504ce18ecac686c1288642d2133c2b5048602dc1e7826705261e8a284d0b7181245021e2c3c517962ee45eb80b707c70b742ba43c5878a0b744ac86fb0f923c6a1e2cc0b078a304a0fdc1fb17c606ec58f41fb82c201641f1865b03f63094371815123fa1f0c3fe87650f1602ac257841f0a1507ee1f283c903762d84371815103f50f8e0c18181184a307c1e2c6e3281e0544284439d8f7e47f21b0c8d9019106863c291eb1aa230820c0c1dd09510586198816100b220c481983d90e8a06042c487330dae1a0404883c905ba0faca0e8263048606820c0d03307b21d1434083eb01220f241b082dd283a1bec1318243069606043dd85ad16c1058602c8831206602443c6805902c220c21aec0c906b90806161857d0361016602c8b6700b20f8c60a83c5184e08041ce86fb158a2f645d782b507de166c2e08d770e810a4e3d587c70525170660a8bd91aee0a62213c1b716cd080602c8bfd175e54141f18c1516ce0b741f586fb06ea0f244e6859b18b229e44388873048e09143de87cb060a0c0c19a83330dc2017e02f814f8402053a1f1c059078a309c440839d80b22d9c02c81b715c9088e2e38b6683030b741ce818080b30f8c1ec805904464bc4478835b084e2e2c30d86fb174a523c415442785960f8c11183d900b223c4a208ac50b8219dc5fb8c0f03d21bec21385c927e235ec82f45c997ee186c1658a89224a4ffc32288a9187d109e0f482cb15522a2482f8605084d170616583e304460f6402c88f1158a17042e4862d27e24d54049856b20b644bc768864504322fc485895791151172630d82cb224e490c92281f3247a2a2489586fb17c1170630d82cb0c7617043578be117ee372c42345c5a6624d8409145c1955215ac9a18a88844701641f183d90b920e1c9b9840307521acc1118bb92a4e186c1b586fb21f24404aa093c084470f8c02c85c9070e4dcc15d867907b2027c20183a9105e186c2e088a90dd203cc87e91270c5a543c04990b104463b422e0c61b03f217142e0867c8b9301641f18661070a1acc1f180590cc20e141ad85c90c362c345dc86bf176517261f180590cc20e1415d85c9112e2f822e4c3e300b219841c283d901e610cc2b593ff155222a42e4466180b20f8c1ec88f10cc21ace5ba82c10e0119863598bb30cc207a4a9387808d670aec33c87d70d651f6630d837508911f5e1ba81e90f03186c224470196ea225c5c546bf8b3632b4371853317ad19865d98363177117160fc864516ea21ac5c541f9979621ac605405983f20f8c1ec80f70f024bc4a2091e906b60cc42e2858b0c360b2c380878d0df61afc33088a925764f0c02c91210d3644e2330c62d08aa122c3309343084e4f04a878607224244e485a91170cee4cca35fc78d0df644ac35f88a90dae32b42cd94b48d7f540435f91268e030b2c30d8a6d155a0fc42cd86fb195a1cf436b88752aa6212c31d86af0cee2b622e2c33111561a343c686450c360b2c37d85c5132235ec02c45c5a24a44ac27385c50e011e063c0833105961e945368a8f155a128c8fc47a58f1a225c131478d836e2cba3c0c3e323d207e2109c38105ca5504313950f0c0a084a0fcc1f906611da6064812883f30f8c0fc86810b160f64a73876915124d5435f856a8ed32a2456c867726aa15aa359c86b17c10dde1b083768d031ac45504263836e2c320fcc3311156098c3468645036e2d6c597882b0afa02dc0fc426387c6098c45583d90e260b2c34686450c361a0406986b30d7f19dc0db8b5a8d6712b43578b5b108e165c35f46b1836e2c7a346c1b716a51a0605089a312491766959905a83f31f5c0fc45c98b9237dc438887512b2212c5f886b117ed17265f08c0b181e0f2405b86450d01098e2e48afb163e2c345a983c90576090c322867903d2098c92f88490bb117260db88aa8b83497c42486ae8b63172439e43e38b620b7c2c583c507c6373c31d8b3d171e0b2c2e045b1878a373c1e28b3d17c62e3c4ca88710f7a16c43468c248b6314cc2d8468d82a21b8c8fe46818b2e1e9233ec3cf17d116c61e2959d157515ae16588f88a13495c8fe4449a1f24fc4827437786ee2f82219c67929110e4e1c98768881f165c34191eb0f5652141a543c5881e0f142b5440784a249221f1c3dd1c210f160dd83c5101e1f6446e435d895e12c421984870031021622a8084865f19840634311a76e0d6217bc3c5161a0f945ad82bd06f648146a842e3857a0a62170c48d21ed0a6e3de829b0ead0ade48886c28537090414d428f83760dc41e08b0d057a4ac43ec91eb1aa22d6a130d40f02a24dfa0eec56b03ba06ec1f283c3165e1bec19b87d923d652d49c841dd812207741e2826108760f941bd80b70afa1c4c0dd8b1f07ba0e0c163833705ee) (ReplayFast.packedGroup 6 0x563a17bc58719ba10b4695855f106e146a17ac59109961682129c56504a50ba6061865f2a8e1552171c03b264d0ace1ee86eb26b2205a14dc0c30cbe224c2aa4125824a1bc2147c57f079202dc126944b10be21a41a58765164d098e1f69490849b192c05b92612895088e121832c840351443728151056507e61138f6c82c305847569095044e41220eec3a1257105860b0821b04663afa0b0d0df04323c22047cafb03d22c7a044c00d196901660478089003100a67a591728047016401181610051060605f8cd8809b156c1a74023809a01641ef87130052008c12492d907ea0ba2011c181005201640118287084e098c16087a4830301348f4802882b3056416982bd17b105665de82c1184d013601181830d020564014804d00b24d3401183770f1a1a3416e83eb0df6088c2e38b5b248216e443980d30f96529c3f6415980b20134124801101d2070c1ef88bf003e09e4912813fa85e04b2026c0290046060c026813f0d021d1402c85f911da008c0c1944302ca0ddc011805902961e3437d81dd1fb904fe01186b1009a016401183df06ee098c1f7814b07961e3434681b705ba52742be8b670f0a1eec6fb81b127560c0a026c05900520fcc026874528c1013601182630d1a06dc5b3867916b6131c4f48d50805300a4011c05907be04fc32e8159018608442aa9455206648941d5824d27ae01349258023062a1dcc31093a7121619cc30792870a722aec56c8a8f155a0b8c6a8404d827e01640ac85550cba4f5c02693e10421056602c813f07be22b402c8317027e056492581811182258405581f9183e30946018b3d18421bec29c8c19092e394c3fb41f980b20c5c0c0813f118202ac0ac924b12c206ec5ad8b2f16a62d842cb86fb272221c43fc84970a722d220c0c31703022ef41f78c1f03f23084241868301ba38342618200830306ec17b415980b204fc32e828f0c52079c14e82f502b216240c08be318062cf437d83cb07d60b7414d8c58830304fc02c89450dae06ec5978b5b163e165c1e086fb1e8e21b49c8415980b20a3c09f829d118202ac0c081bb163e2cbc0ac8b60853b00440748415038622fa147c1f9051e0c5c1f881bb177a307c610848301ba1a0c1e28e0c851f0c5c14781bb17c6307c61286e302a20a74055878b0f12204c3be8200853b016418b81bb17c630940a886e306ea0f2c60f813f0cba09f40f383090f861ff43be87cf18310a6e14d8870851f2cf41478b1e83f30bdc59e413f853a07e409f4337862a03820fcc05902c31994061827d04224eec205812c827f016414e83df062e23c409f94930812027c1d5838729820f8a09fc05907be0a7418b88f1027e2b141c3922907520eac1f08ba301e607e48f393c502c20cdc5b38c4f17b2311c241868301ba0dac7069167091a452a19bc6fb08661cec43987610df609be1b594a883f30f7c31d86630e4a37ac18e827501e605840fc8b67189e2f6462384830d0603741b58e0d1ea2123c8a541f983f20cdc5864161982a302c5978bb90cf20b0430d8389095a1234884931d221504fe02c83df053a0c5c4788161017e04fc137824907ea09ec0fb82df8b66490c683426f827e016405583df11e20b7c1f383c307d610cc37d873b10e21e1c2cd861b06d632b436b87370b1209bc5d9878b17ad09be2cd83eb0ebe09ba1f3cc0b165e2ee460783f10db109be5f886d917ed04fe02c80bb01560f7c47887130c7609bc3958725014a02841f183f525e222642e5835b05b603a400f813f0272246c29c852325aa13dc002862d1252103c37d83e6881f46b48c7893723790f9e5f0857518250f8e16f8337165e0f0e5ad8b1f161a165c3af43378866265430d8875095a212c16086ad1796131c5e842ef9bee0b0425142998b12271a0b0c05907be0a7418b88f12aee058402c83df053209fc12080f300b20f7c14e831711e20cdc5b38c1505de2ff219bc1f9161a2ee45d982ef8b3627520fcc43303f10a6614e831700b20f7c478829905bf2d9c5ec8c1510fe2ff214cc43300b20f7c478829917962c345e88bb91766166c1f889bb13aa034c120943b02450a6621980f300b20f7c47881f9853210cc8fc887510960b040fc83e71e850a665978df705820a6214ec0592afe0b7a143c745013e07764ab89688303300c61282f507c62f8a0b0c24907ea23fc44c800f11160bbc9228020818f1d9c41e405980b20604819858f02c20f740c080591cae1b9c37486d70cb640cc41881dd167a0f3c61080c718061bec62c887110e621d443b87610f5a1e540998bbd012a1b0c30b836b0e1504ce1f882430d0603743ab81330539031e02c818120660584610859b070605ec0638bbd04861a0c06e82b51195077602c818102c20f7472b86e70dd21b5c32d83c307ca06ec5ad81dd161a0254361861706f61c44a4b833683bb0f941e182871aa1031e1ee8e570dce1ba432d80951212194c063418183020774161c183066107760c08b9f02c2016418b81a103ba2e3a0d0c74529bd060602c816103021d14a6f80910f3a06840db8b6083430f3c02c818102c21d14a6f8091080a15e40a6878d0d1a06dca2083eb016e098c0d882b504861e142078b5a830306040d08c03167a20c437d83e90b361cf443882c30a663092161cc1f05861fe46108497040314e460c41a183022cf4ace8c1f079e)))) (q (q (ReplayFast.packedGroup 6 0x30ba063c5cb062a19ac1f9817b070a14e447883bf07420d4c37b81bd02f2163c10480c706ea1cba063c0c716c9163e5918b1d162e1afc36e88650ec2163a182c3c903d20dd48fe830502860b6c5ca466b8b9606f40bc866b079e1c240f49081040222722e5c31502f20f642e5934d0e8a23c4a7e870b037a164c38086e305f7223c17d8b028e170f040de8b130a131bec0fe82b50a11172e0de8573062a0f640bc86f10b9615cc1c292f10a721c2c5b1872b16151c2e385872b018e2d2a395c593089e0822385cb07018f054406345cb82f20c542b986f10e162d8c59686fb0b951c2e371889516620544385843b16551c2e41087bd23f91bc61ec8b210e161bc4589470b8b260e1497883c1089e14e458b46f18df61bc2384cb65112a2cca335cb23163a19ac589470196161d7c59645cb8b962d62378c5cb16351bae1ba81e9059231aa063c6e306ea187c06391fc8dd30f240f494ec8dcf05e45768aff11a62bda372c22d04563bea36cc1e916451b061ba83048d7f509c591450f8dca5144960850e82d306a429f81688c8f0fc42dd4175878a05560ba8154862b14cc18a4595968616545ab855b01dd10ee2c88646862b05e42cf843b0d6206f418a46b3a98a21b47a34315862a0544371837523fa1ef429c885313491ac60ea81bd16291a360de8b1a8cc31d14330468184860a3a33ec36305ba1fd2331c92b0d0619dc512466187b24f8a32ec37528c917e66e5885e8b97134433b873888230e1407041798ae605e420895328ab7135c2658b4e82f30bc40bc802e862b075459d417982f2156c0bb83c482f306f42088179070632840ea82f3964a259459c42e783aa2cfa0bcc59f082210ec0de853905ce05e42e542e7882214e41738533037a167c21d82f302860c542cf85f908750c5632e8593015616844108787079e06c2179c55b02ee0bcc043808d0032039c18a83a9073e4992179c5330a721f8c20882e70412156c09681a90a520bca2e5c5930b9618de0ea8b4085e755a420881bd26d618dc94782f28bf307545a08b3b0b2617e232ec3dd0ab619840d1865d024519860bb812d010e023496d80190752039c18a465d81d2039c0a9455b8822283a2a8c0a90aa110460de865d05e200bc8f495710cc24d34208841b0ab60a2a208c4110a351986178865d005e0f54978835b23d206f4256957128fa531232ec2f1158a00ba329d233284918a60e989f683f7167c3a58b6b27c619e40fd8b328bf30f4444885a08b9732841738c2e878b02a41f180e9019250d400c417987ba1c4c1c181790789172657f942515f1094e2b382528637054c18d431d863a00040bc45c7a84a2cea2dcc0b301622bd20bcc2e502f2054c0d689708b1f187c384457991a21bb2159d033056515be1fb820511a902f610388d48153093c0738487017a02a22a8c059025604b407480c889a70324257432f8b6616d41974433a3ca1a2a216c3f501c1109616982cb14ed104e2a894ac8787370c493951122590c564d991d882e709241ed9486816b1e3c9cf402f87860f0418a802f037a122c05a83870ade0f541e081a108060ea42c9817302ba14e418f82090dae135c92e842482e7122c05a81a126e6164c0b9856f082622d45ac441387a610b42098b2a82e72d940b98b5e805f06f424580b5070e0f54299840307c225dc2c98497005e21d443b884b102a53ac2f78b62862b06f418a43e3825604a404380c8862b0f0c1ea83c1062a0e1c21983e309a606845ab91e908062ca41d494c510e2218439394250dae51ac5a844d396aa02e443b88150b2614cc45c89550b410f8e1c383d507c606848f484030a720eac10494550a6615cc21284a315ee2cac3358b58884b128c5af41fb87de07ec01743e38ae614e410484f70b260f8c21244338866074c5014433886640cc4ad88a50a66074c2698a04886722942b981d313ee10cc502457183a6282a18ac3c307820c5445790330a3647a42b985930822073c534892f0ab7132c291c531041110460e7841114d5146e0e78a7089a7164c2b88d51125e21c4269886113ee3a9c50343159f620c5425681cf0b3e29a433d874b28d113de5ae84a38b22132c4974315915e167c25684a3083201e41d58314895b073c53744a387de164c15d80b910ee20540e78a6909a2319ca75863b25be29aa24bc6830cf22d72219c593125e09ac2688a0a885b15bc45a43c3837a07541e183c1166e22bc2998593167605cc59c41339aa221c443a88770f5a1e5409943c3837a0f0a1f6c0dd01aa293a1e1c3c307da0f02213c0c30f9e0ba21f6c1d507d91056096812900ca026a1f6c59f106214cc1f68b411676509449a885e881f04a4a33812c87db075432d92df1676164c1f783ed0e7e54cc43b881529d62ce4265853916690fb63418b3887cf21c46a843c3878207541e181bd167d0f0e0de85930ae62ce41e1867b0b42238441243e389a2138c5a243c3967e134459c43c1878206f458043c192da0f041e181bd070e0f544788b0324520ea41e98413298a2c2c438815d10c2502c18f43c192da0f0c1e081bd16210f060d081bd07824dcc58143c18ae60f0420d43c585ca05ec14a43c3837a075458242cd859a29ca1e0cb0f09a22c221c4c5bf27250dde1d693611ba50d3e0fe8508866f1a0c48f432d819204b218bc36d29850c561088665066e) (q (ReplayFast.packedGroup 6 0x12cc36f88d310ca21a410487bf0eca121c0d791fc825f00440978419077606f40e780b900f2031c0bc8a5f0e3a00ba097c0b9018e00bc38c8998818f0044a9940b98022073c0ff802f0e3206f42b98a5d081612ca03cc0111f6100be0088fb103aa00bc2cf883120660b9a017c011005e3ec417381d5051a10642cf883102f2125c2c583d9037a0eeca7381e9000e1344145402f8022073c0ff83cb1f6207540de859f10620b9c52e83bb07b2162c1f78593017221c492f802f0832090c097895905b655c41f9825302be0dd417c850d135900be0e7859f106207fc1e5802f03aa030c108866500f24eec36b958f05e60d6c0f386b28023031c00888a482f3075414381788817217c8f58d5105150cde3a281fa84970cdc25141fb834207ea091d4cf0e7901e61f983d901861994108840300f2563c205824b27c232d409144b3a4a629c2256cb6325fa2d62176c24907ee1de404a809784920fdc3bc9247040e0bb404b827a89472efc33b8bba889f28342278b1087db23dc1f64497839e2572243c1bd0f1614c4535444f81b203545af4427871a027a20dc60906a907eea3083ab03f50fb61f68a26878307a44fb435f872a4cea130c3c903d20982179c1bd2ae10b9e0de851a85670e84ab5426185ba0d7c130415f82be07a452d429d8cca4f5a146c0c30cca0f7c91242878186245a0ffc1bd02bd075600888ae82bf00bc52f413590c21e1c1e98c97036218ec05593ba81df125c2e58b0e802314e410480c702be03bc2cf801107ae1a14063824900f22b14ac285930ae606f409a84e3083616845948b13104220442438533165904d6598844f16a900462c9815f01de15cc0ff84e30836168441088610022031c0ea81bd0c6e2c9490c85c70e4e1ac40ae86d7101900462b985930b42207c3ff841b01de1c6406381d5037a04d4592801112f62ce20ffc1bd05cd057e0af80ef018e56140de857303fe13dc587415f81de15cc0ea81bd167e1cac58240ef8412031c01b857303aa06f414e80ef07a2057cac28ac51626113c58c415f966e1ac408a82f281df031c14381bd0ae60bc414d855b051a06f40ea8b410b26057c077429d818e0a741e881bd0782031c2ad84a32b0a0acc5a7844f16550ace2c98573125d0a7614381bd018e15cc178829b0ab6128c146d585051a164c2b985a1103e20848f588612432230a143c59f018e0acc0de81d50ae60a1c9a6829d05e62cda159c42705660a6a143c0c7050e128e2c981bd03aa15cc59c8b05116a2cda243c15108421932227c4d712bd04561c1811487a3197c21380c307a24a24094812d090e51e221dc5b30b6a4c8a1e8c65f0aaa0c5406193d8877f15dc28743bb837a12b21aec58706b908061e58200849b0f44126434387ee2162109c3d504250c9e2b892b6862b0a6ca9241ed83da222a0b9c0bf02e50bee0d588be85eb0f045d9402f85e200ba11ec3f7109907ee1ef94c683e70d0c37e41df835623120e9c5970cfd053e33b81de828f0c9c4a441358b3e12a40de81d516825604063c0c70a7e04d41048147037a1b9a09ac1bd062a0f640f9814702f2060c57685730c522bd457b84c50906164411e8209029e2bf433b81fb10e621d443b87cb0ec6212c25f81d315de0b741b1867d0df60fac1998601104e04d440541fb905635440fd423d828e0c5457b859103e62bd4262857305ea24bc20d882515d62bbc425934d03a507ee577943915d507ce0a381bd02f20c54063853f15e62bb42b98af711a60bd42658aff103e209481991eb1096074ca628aee83a72bf41ec838525e22bac2e585ee829f4d3426e4147837a051c29880c6828f051c0e98179028e163c0a7857312b61b7c92988650ec21afa0a7c147029e0c540bc83d90e8a40cca7e80cd19a207a479841d383a628020a3c0c70a7e08240bc80c703e615cc27f81fb047a164c1e7855b0b2a168405b83bf103e2084411890716be47ac3ff87870ff21d8430f8375090606c464587110cfe15340a3863f0c921b6c27a423d8b262c8c1df8b1883f7031c2b9817903f60c5406381f30ae605e417d838502aa0f141dd8b5f16121b7c0f4837504790eee46984a316210bee48e828d91a6132c4c241fb8d1a128c26583c108360f140aa8b1283e70c540a780c702f20f643a28589269a23c404f873310721b5c17d870a829f07cc0a783bb062a2dac2cf874b2a2a0a3459841f383e6053c0bc859f0e9610ec9f8936127da0f0a0f9c31503f60e8c1cf814f02f2167c3a59515087607ccabd9243055910eea9083ba851331bc41c8aa9266212ca0fdc14f07760c542cf86850e3a07ec588414f87760c54063817907b216240a7843b161e164c12189d516620e14a7381e906ea14fc5a5862d0c3e41a20ffc59309c6113c144414f862a0f641dd92f111e20d6c21d85930792240c59881e905ba531437d89d507d61acc4388873048a091c37087bd0f960c0c19981ff029d10ee06383bb062a0f642c4817929ce14fc3168a88877705e459083150ada2c8c2b9843b077515b62b986f0818f031c2b681bd15f115b60de80c702f22bb4371856d07960544314866b0b92219443487610eca06c4055812d0126082435fc3752a5119ae0bc8aed062a0f64478888f15dd172e24b88d68ae306f42b8458f83a627ea26ec09309ba026221dc869102a10ec58d43bf92ce) (ReplayFast.packedGroup 6 0x70607781c1049522963a687708a2b0c8c172838e88a71454229489d8a5e14d421e489b88ee18b2108d34504211b467e081af1e69115e22b88cd0da229ea44cc61b1129224e4498209135e12442468f48912f082426c8895839a06dc59f4893a29245642478f4e91231904464946e911f133426c8b4e88af2334447846508ae3bca447cee708be45da353d1db0d4e474a2a9c553252d222e8e491d50bfa466a424c849041122060db80908ab7156ca02809090f3072c048455b8a6e156a436c74729911e2e011878a8f1b282c3c681b70a6e27ca435c2d310b30b2ca86484d8e96175a424c4cd09b21e12423c4cd09b2306a2fcc5f9241d1a9e353913a884f175c213483b808e04b241cd53111c920be2cb945a905b0f942dd439386da0e4a391c5c9004618a21c9c6fb07d61b7418b8d3d0726214218ec2e5063a52f2322c59d0bb71d243b845a98dbe1b745bf456783721c222abc1b90e01141e0dc85c6895706e404744338afe1c8a0c9c1b90e1506260dc851a828b47bc64b40fb8b66484a076d02922ae06247f740c5a4ee10ca045c94d15ea190c5ab406f931a2d52021c5db15861e0431486450f19009e01381ab074a0fd4037898301d2194400484030086032404892a11ca20e041a2808a80df0e941fa8403014218ec01383b703560e941fa80ed0a0e55dc13d80c50f32064c365806d00de022c18980a10c7603ec0a284ab0d921d2438344ab89560284950833b0d4a25e2255d5191b650516301846c81f7028431d85670aae12aa076c1ad01da009c050863b074a55843838ac3106e03ec050863b1a0a176a045ca15105a002c0c94027828a0e1404583b707ea009c1568d0700de4d4c5e486090012011c2d48208804f14dc0a28385070e022c8ef91cf0412009c31680050b5236cc9c0948c804f022c0a283f5074a10241c291df239e08241c386bb0b52009c41745a9834e16a241bc749283920be48093810b51009e03280268fcf00240c983b7074a028431d827b0fcd05161fa83a50805022e1d283f5080606ac0d6808b070a05144c180e90012064c0238a1511d24e620a2c387035606b40458145003201bc416ca1518fe26844ba482b9f9a063c76746659dfe062c816404984920f5c024802328aa528a024c82b0dde20b43328048905709241eb865f206609ec28681e710561c04416cac50e0d20ae1e986df243221943df94ed0e12273c3834665842219941eb824926e120a637b86fb11621c221ddc0230a1a0bc42bf83ba8a8f1b7c2a348278a1e1c0406e82f4904b008c3aa44d3804a134a411c5e30bd21b2236dc50d03761b6a410c6f103761aca40fc8fd2081205ea95933a902b23ec35086a30d5647322b9c5710c8215ca408d043043e3aa2407c0510d4215c2406c3c72411202e043820e8fef030c32f84ae88f711ec020843c8dff11943fb40bd87ee1bfc05e44f589ea2c82008c01128d9056600881588047004401147fd8022346a048c0110121012600880488ff30044414419b8022066a002c01100091fde0088a488feb00447a547e3802234423eec0111bbd1f5e0088e048f9f00445f347c9802229b23e1c01115011eee00889d28f57004451947a58022288a3d1c01116191e760088a8e8f1f00445ed44e9802213a23c6c01114a91e2e0088c568f1300446244785802230fa3c0c011148913c600884f089df0044277477d80222ee23bbc01117c11d9e0088c0a8ebf004460147578022305a3a0c01114a11cf60088c448e7300445b0473780222b7a397c01118251cae0088c248e2b00445eb47118022314a385c01116a51c260088b2e8e03004458f46fd80222cf2378c01116cd1bbe0088a088dcf004455d46db802230a235fc011183d1ace0088c268d6300445c0468d80222fc2342c011145519fe0088aa08cfb00445fd466b80222f8a326c01117fd19260088aac8c7f0044572463780222b9a314c011142d172e0088b8a8b9300445d845c780222bea2d0c0111749167e0088b9e8b2b00445d544ed802213b22c9c01118a116460088c4e8b1f0044625458b8022303a2c3c01114ad15ce0088bca8ae300445ec456d80222f422b5c0111779156e0088c468aab004460a454d80222b6228dc01116b5143e0088bf68a1b00445b444ff802230f227bc01117d513d60088bfd036e14dc55144e389c608b41198c7089c732141158db489bb004404881cd036e334c59b84c7167d135e051812128c5134600881cd0121132e0e684c485db18ec32c80a105d913160088c290a6e2afc0db8b4089670034005817301e90ac60b382b0894710e49e480411cd5125e38a87170035121e1cf93b888333e240808ec488170044a8b43bb80222c345978b1f0f6a2da217cc77704b6097479242f3811e0802173c0930c590ae62c1897c851b007c096428b85162c7436e8b2285171b7c48c4287a48221e43ee82b884a700445c7929f185100a600886710051023e008808e83ff00441bd837517c5040e081810b023a39da0eac5b70b7e23aa0e7d481277506f635e883a82f33e2408490f682d71bbc32c937082bf0044a74412f8cee15aa03cc75500f1035e1b1949c81ab004444d40b9802202e2063c01101ae03545e840b983d22e2a03cc01102d628ea017cc21002300440de80b9025e01e40ea828b018e05e414d8419039e297c01787190ae6))) (q (ReplayFast.packedGroup 6 0x2c8c0a582518a5e19c40b2828b1ff108f6892869b224d079629781e4840f13d40f48afc82ff0fd441b87490d8a0e8c36385df055a14ec4c4862a82fb1614011409780de079411e857f070a47a41fb817f01a605f404b840929260e8412880910cfe1f0c19e83150dbe494c0f4835910ca428410382a70f7e389c18286c70aa218aa128c17f02fa025ca49806f070a47a4128829282fb03a4069806f03ca15fc1e9838523d20fdc1d88249053e0d64175817d0c761c84128833d888a19fa0bec17d06b90bae04883b90527486420b409780de10040bf802703ca08f41c291e907ee1de404b8345067a0ab41de86b90d7602542b28001006e25ac66e842f0525025e037840102fe009c1fb877901ce03a40f2823d0afe0f4c1c291e9012e0bac1568207068200dc24b86230d8618ec32b83b90e410bae03781e5047a05fc01380e901ce100404b838523d20fdc15386b90d7602541ac81f105d6260c1ae843505270ee4a0585f2812f0fdc04b82ed054e11341ac417f80de07940bf8293070a0eda1dcc09104a30f4c2bf88690eca094443287bf082e0cc40d7854684a309440d843b7825204ac01d8422847b47a41c287190e960b6c127823c86a70f0c9f882f3910a37cc10a88e2849f06dc20b824f0de10b6e38c94a2851319fc31f871d0f85093e38e8330847b024433f863f0f860a24a9041e5847a07948f4871900de19c41c28165049e0b6c0a5900285b71c643389003029a1e4a127c23d23d21c640db828a847b07948f4806f070a024445d87190ce205943fa867f286e1cda0f2d1e90e3201bc338838502ca0d6c1fb840106a61fd439388650f7e08f433f8737040205440f281e91a46349416d929b0f8508f6037835323d21c643fa84010ce20e140b2835b07ee150c11e855103560bac1dc83bd036e105c12482f30e7108f611e81ab076e009c12782a1126108f6037871906a61d2c8f4838502ca19c43fa83b908020fdc11e82490bd60a841de82eb003d0ee669282518296105a127c1ad004e25ca11ed1e900de0d4c0f887190e960e1433884010a860fdc12783b906820ef411e82ad05d6188c35c84311305093e1a987190b1a0fdc1d8824f04a225cc244829f0a4a0d621a9c06f0e9247a438c8671070a05941ad835309ea1b7ca11820102a23f44116866e86a747a41c2857f06b60d4c3b491e90e321f644328761036e2c7414587d28fb348643c9c1b716391da65358a9f24a6206456b43538dba23bca1243518116263a0f8c1f1266200fc096417f87ee0d140bf817d05561fb4127876912e50a4e037838523d22994074831080df4bc41fb83a106a60f6404f835100de0a4c286817b0e0b06dc31b42938e922dac0bd93fa80df0d44149806f25e20e8ca0d80d307ee0e841a9816d013e1edc38287490dbe486442f88650f221efc3988afd03d20dd48fe820102962d8c29e8a6e8e0b01bc97883a307ee0e841a9941b01a60a4c3db844582da1b7c90c885f10ca1e443df87310b8e47f40a5817b0f910d46149806f25e20e8ca0d80d307ee0e841a9816d07b21edc8f48351088a48bc3984445888a171638e8af6888b19dc34b861b0dbe0dd48b093bd22d90d461a1867706a22bfc165837521f90d0e5d482f983d20b2c3ec429380de4bc41d1941b01a60fdc1d0835302da0f6404f91e905261d2427a82f916460d445fc42f9a3d2027c149874909ea01bc3db8343040e0be45768b1b059619dc30d8643224e4cb489742f9a3d2027c149874909ea01bc97883a32836034c1fb83a106a605b43db82f916fa0d465a6859885f347a404f82930e9213d403792f10746506c06983f70742483c42f879123d64fca149c06f25e20e8ca0d80d307ee0e841a9816d07b21edc14991e90c9a1c0435887310f261e5443088770e4e325ca258c590e0a1fd431d868d2a060be406088de80df01bc04f42f985f249b206dc64d0c8613d2037c3f725e20e841a88353054e01bc05480da882f06dc38040db825604a401d88de80df47a41fb92f107420d4415383d70b8a0f6445f80db0e9201bc9aa812480df4bc41d083d907ae0fdc06d874906a6111420b806e888b022c20bc1b702f60242092c445024a416411b9090824b08c4114912481b747a41fb92f107420d4415383d70b8a0f6406d87e3117e105c1a98125118311f431641258b8a1f8c46040db81b60a8497883d907ae22fc8f483f707420d4415385c506a61a5c35d812511832304222d0fb22be08b48354125825604a401d91e907ee17141a98077118204947b8904f20d205ec3e7809b08e64192092d1e907ee0d4c2e2812b118201dc094803b01ee06740928091118643e47c4819b088a43d2461c25b045a1ac40a58fd6918305ec1bf809085430fdca4d40db8542036a45fc6b90cd90c461fb8310917302c405b878089e3123c2789008806700cc247846502224abc278d08f09e11a9e0a584f48d331a9c34c869b0d3e474245aca2d2005116e8a2914f08b63b6a458c1cb0c91221644290b680531d3c01448af9e7606bc7e341e183c2325a456c16507223f5a10dd3130436459c352916084374c4c10d869f22bd086e34d931283f307e473d8f8304323dda0fcc1f91ce6086c73841f9846607e2113c227219e086483e42278466089c81f48ab800e5574a858eb89153146c3d1867b0de1092e0db81cd166d) (q (ReplayFast.packedGroup 6 0x49605988b90b3d03860db850d036e008c0e586ee80230494193878b002203842aa86f110420e1c9c784f480232084008842d0ae1004600886f101ba1642008c2850022058c193828501e6008c0ed86b30ea20fea0edc0230ce9058e0b186f1050a03842aa899510ea21dc3d68795052e1cc4079832921f9058e142801081c3058c41083f301c1058e4108385024b18fc0db86f0811714dc29a8163025a07cc04d85350a5e04bc096816303e602441fa8ac10ce204dc3a4866d00de010401f862d071a100c1d18377024a048c8ca81db01160dcc449855a83e701bc1fa8e09074624320f2c9c11069058e09681370a5e04bc3a483f5158201bc56292d9025203a4048866d03ca14d4316809b0fd601040f981630d4107ce2ad8209036e2d8c30f814d08423f8a0f2c12923be14d492192e126aa0d6c04881e5041206dc5b1861f0cde2daa0f2c091120a058e10481b7111d04de3db8249025e1d241fa8ac100de0b7c0b1838d026e245c38b85af12d5058e2a0824900de0fd401b8137158a058c0bac1751ae5058e0978037026e2b141fa806f04920f5c0958027077a1b4c07382490b461694096856901860df44ce8488826f0fd40378249025e1d2416f87b70a5e2b041c68d4102e6245c0b1898301861b2c6b99203012204dc950894682ff070c12483d7054a501c4414175811a048447f415baa1e0082097c537011d048e93a9278812f3f247e3845d1f95023e1fa806f084d022e40a821b0d42022c17e91290d4a44c2045d37920ad01be1fa808f00de1edc0458097158247a40f8885d0a5e19c4072837520da43fc103822d03d206dc8b18a830a723dca072c6df0dc63152037c08f00de0fd41a380e507ae170c92387ed2486009c0f940e586b6023c045809707ea2b0403786f7024604bc07281b715fd04be36f91ec8247025c09186df06b601bc37b91ec8247025c8f4808f011607c40378349070a0fd456081e901ca500c3a4815b201e05940c28fbe81cb0e1404783f5158202443228ae88117025c04783f5158201bc8f486970246022c2c1817f068e0e1419f8175004e039401081f103ca08040db812f15b908060978b5e83cb2bfc0db8a8482ff023c091809707ea2b0403786f723d21edc1a1922d10e61d8417c865d0dc614bc5d6408ba3d20fd40478ac1012e048c04587b700de1bdc30d837502fe229c57f417f859607a4224408b82460e140488097029606dc30d869707ea023c56091e902fe19b457f82eb01160b2c9f8912482ff0e140378347011e0fd456091e9248e4d5412840e587ea182c92192452992125c20080e482eb0aac20382ae82471a5c03783f502460f5c12487b705420d1c0e182ad248607ca091c09706ea01bc37b80970246316491685c482471b7c439876128c9025e8f48123011e025c1ad83f515822c8c03786f707a634f42978b1c82b714bc047412380de025c1c28347011e0fd456086f723d2048c12a8c5910e221840db8aa50122483c64b942509ea18ec54f874902fe1b241a987710c164ebc2a74123812e0e148f481230492056a091c097070a023c1fa91e90246170c0adc1b714e9048e0378097068e0fd41558027055a182c19f838523d20fd49219245036e125c07283d714e9025e04783f5158201bc37b91e90f6e217427a80970246056c5c28c5910e22184393853d0b51056e27a86f718b2216c27a86f70596186c5fc923b099a15045f64097a3d2023c42e84f507ea1edc560806f0dee025c091cb2315da483c42f91eb245a2c6a04bd1e9011e217427a87b707ea2b0403786f7036e2a940ad8a74811f025c03786f723d2023c3808c5910e2218409182892b0a0a4c0484123812e47a403786f70e0231644388861192e18ec39386d7284a19f443987610f0e15fc1e981e505ee13dc30f870e811f093c0f2809723d20f34091829b049a023c36f92190402219439c87bf0612052c0ba87c8849b01bc37b8c5910e2218490c80968247025c03786f7024624fc3854123812e4c1c04b83cd03ca01bc37b885f10ca47ac3df824d2b0a024462c851b0dbe052c2cb8122849b217c8f5806f0dee093462c85c6849b079404b806f0dee47a442f91eb0dbe316432583cd011e10cc1cd824c85131ac4a25868c849f093c16d8096849f025c01191e90e965454127828881b7036c35843058d761d2a0f2c35b0f6e025c03786f723d207941ba87010d62316443888611d4e512c33e81750d1907968f4815482b70ed4907415586ea0dfc33f4097812e47a4011864d03ca0f5c2e481e900de0c541a3850d036e18dc0aa802306ea41a4827861f047213fc0498ea082ab008c1a6850d068e193442b837520da401c3fa81b302aa3dc44c1808d02b60c1218ac0230a1a06dc31b838502f64eca04bc1e507ae008c8f4864d00de4fc49fa93610a1a0c1404b8dd2860b0d341a381a90c6e0dcc0ca41e5804623c41824097870a1c12037c1e500de008c04b8385060b18dc153c1b70a19079615381e507ea2b04037838523d20c145918a7116d6052c2e181f115fe1b64297867102ca0a2c7de430580de0e141fa8ac103ca0a9c2ce81b715d2176c04842eb8d2e19b4591835115fd0a9e29a806f03ca0e141ad91e9054e0fd4560861b14e22a941f88add248221cc3b0852f107a2b8a153c06f07ea2b040f2861b0d2e18b41c291e9036e) (ReplayFast.packedGroup 6 0x93e26c8208849b20ac126869b1d96063c7e4424d9da2063c7e742458a5207aa120c02303cd08de2f492be827304e43c7414b829605345bf408f8e92023a110c7f304423ca412d8f568443096412e907e843b243c012421b8e32058a105c37f06f60dac553420188b60c3476b845f228507de1ee87431aa9020e041820883db208c21e41eb88fe115c10441e780be06f40ea871902c622c41f582d50c36053c0e5854c83ab06f48f4840c837b017cacf8135070e073c135818880c310841044053842e08a40f381bd037200b42e383d506b6073c1e780b100c214342bf836b0ace07ec4cb805280c31d14008882900c1073e96c840a837b00b4255417587d616c20b8c65f0d9105ae1fc80d482b716e44c38a02827f1dcc28c413982721e7409ec1b70f4504e609c921910be47ac09e877d07e60e1447883a104021e8a09ed4150ad904e62b581bb0f4504d607b8507005a1c1a063c3750c9901261eb94092686177c0ad402d805a017c09a855704360f5c1e581b9009200443a288f10a1a159c059c0d707310126016805f037204d42ab83cb06ea0b5430d80c7081609244e780490ace064c16e84e1198602cc2ba850d0e720a6431d80d70d69031e016805f0c361a5c0dc81350aae0dd414281390ace0e1407880c711523e6498e8f9a82730a14016805f05aa07f4063818909aa19ec3194135805a2b1402f958508160afc2058567018e22240c4406187de19e439d88750f5a212c14b81090bdd014e0dc850d0e4e509436b95870e7100b6016922900a6021c030848702ee007a030c053010e00b491483a9070e0f5c03080bb04ea0c6a030c21b02721af401692290756014c04983d728aa24a4ac28ac5010e082c1d48387004604a40d1831f00c20c94299952a80c3018410440978a3635443d1406180c204d404b88af035e117479f4135826a08741108f4c826b1b4411b90b880c326ac4d7821d046e4352029c02304361d2c0168387158a014c05f8dd280a700b491495850d2e058c2bf8ac5070e086c30b86bd090e04ac05d87750352050c029877d00c2162a029c57f06d6014a030c13507cd014e37d870f026a214a016d58504360f5c016922b25e20eac0298061027206f49f48dd28273008c3a5821a817f04b409580bb193d0186011821b0e9600b491583ab07ae09ec02992f12b0a086c35e812b1326374a029c02d24560eac1eb92f12b0a008c10d8087011a024c10581cf0186135c029827b00c206f41d64061903e0eb2029c6d5285e07dc120931f00222124407402d8046086c016874a806b15cc3c7402d84360ffcac283d7053604fc12481bd02ea07b413c827b017e19644759275005a00dc21f847e805b086c1ff813f04920f5c0ba81ed04f202fcac2827b0cb223ac93a802303aa05ac35c92471c5e18ec05086cb037a0a1434b816306b603dc12a83f9030604e41de813d048a166c126869700c200d40168ecb1d023b4c7648e9f060212dc287402d8466001c829905f200a3ed4234802d0b5500d6809926922563b347e59057222200d422f805280c30b643d987b10f2e4ab403081710456001c805907d212e117c63d41719d123c240f58ea880c308b411c800702e23a3475284b700c105d6124958502e907b609f821b07fe56141278bc7000209241eb941b1a0e009c2d983bd03da07da127c13f2b0a1a5c0b1835b0046008433982450b3609361f8873f048f21c443087270a661fd2122c51b0e021c242cb86df28b904fe0d3813f017e0904ac2812b1326008c29986710fea1892120c27518fe0ada09fc3d728f609fc09f82788437086c02f83d727c6008ca0e809f070e090417a87a30efa4e3c3c74241813e0e1c01183d727c609141208756848b0f5c20483e1013e0e1ca0e802327c60914286887f0c99091612387010afe0912123d38f0775091637d87b52966143c413887310ea07f434187cb0f5a254c45b42418eee0b142c5421b87ae4f8ca0e840b057e159c103c6fb069d035e37d83eb06c60b748f587c701ae0d2c39d83330f460904565405f8dde081c3d5821b00be1fe462c88730ec209ba10dc3d30afe081c3d587072b3e1bbc9c494b30d0a21c41ea838710c2509438f88b30e81081e383959f0dde0e141f991e908061a141d083d90b0e0fcc5204201a9ea31620fdc3d5133d07ce28781e90b41039607284f483b715fc44841a1805e06ec28d41638022038402f81630342024481981d10dcd06860b1805f002207cc0d0833703b506860e285070342049407b80cd0e8a0f64a7e82c909563c8a0d0c1a1038907ce00881632066076e0e2805e818f031c3d180d90a35049607b812482e3425c11c8eae82c7017c06ec1b90a19017e0b186db02c6017c43987570df63164286405f82c6038431b87570b0e05c4326801101ba172428687bb0f7e1f2c37486e105ba0d8c0f483c906060fa42cd86fb14f20ccc19a8245048e017a0b8c01101ba1724562878f0a1a164c1e7813281bb0f5c2c985970df605c456292290f1e0eac286868318b2515406e88750f121d8c24184c1098614e427f41718c9a0d8c16e86fb0a1a316443887bd0b5a14cc388416381c2004401192f502c61d140fd802325ea0684011862920661e041ec87450f561a141e488b903d209843a0858916de1ccc31d86d729da1f043d48c07269a1e920b1c02302e1))))) (q (q (q (ReplayFast.packedGroup 6 0x498c4048333066e174425b85d880f705241369053060611dc828803100ae01ec008811b00be04ac0988287010a1db43b59263255a0c9c26384b706664ca482d414984da414c181847720a2046c0a442878bf6180482d88432075052634b82eb050e41642fd8148850f1a5c18182eb20b21adc82d84b7066a4b5c40d426d88e212d474f800706124e5c82841319d3e04ac096818f03163ed40989004847f008c3aa9060840f06ec57a414f84a2053a0f4cf0923760c0c8d541c39dfe46e418391a282e7208c921414f81063c1a0a2cc7325c6266c3e2412f817e07440978a6b017e072c503412f817e281c39c812f16c61d240a2949306922c2c59682bf040d051639c812f16c615044d880bf140e02043a48af9028a537c05f8a0705922c740f48375047e1e7c92f87bd051602c46354145817e281c819934d16a22c2c1368b58825f1ce434b861b025e2be40a294df163a07a438e8b650b0a000c5618ce116f20e54a218b2d265a1bec84b41458c3602fc50382d50e721d1c5b28643028a13545ac412f8c3602fc50382d50d2e1ce4097874702e62c2c1f7814f16b105ce562828b0ce20124894412fa9260d240978b0a817f02fc5b181c3163a05cc57c82870e3a2d92143c0bf16c605cc57c828716760aa458582bb01e603bc39c874722750a1e0e18b1d06e205cc57c80bf050e2d8a0b9c739002602fc0b98b3b026e2c2c5b182c10cf2070c14586710c3644a498e9136838702fc5b1873905422cec0e18b6505521d1c5858405025d070e1508b3b03862be405f8b63074e2c2c0378b2d0bf22d62150c0bf16c6070c57c837b050f0a1c5ac41c3817e1ce400981c3161604dc0b98b3a83870ae405f8b6323d204be1778b2c817f1ce40978af903862cec09b87490b862c2c1f98b2d03fa1bec05f90f10c5e14d494089b121c502fe67680be825f1ce415082e103862cec09784051616142459642e185c21ce2150c73905420b863a482b885430a8415cc1c316750a8639c812f16162c74150863d16c90a8612183ef0e7219141478b5083bf26c4387417396ca2d8c0b98af903be483a0b9cb6316ca0f1c0b98b2d06ca228c5ac41df90be47ac256417387f22d8c5b2857f07ca1ce40b98b1d0b3a0dbc16988a5101a19045a841c3839a29ac29b873882e70fe40e883db05722c2c12482a102e6070c4c5800112d6077c13c801d01860bb40e687b905be29aa15ccb650afe0ae40e68a6a85731ce41ed82e50706150409f82bd0e7215045b283c707ca0fe415c87f716a20dec40682e121e50ae65b2873916c60d345a888a50ab20ae21a6c24f0e690d2e011850c86930f5c9f14343851606e4516421b84a21e320e8c1d10436281a0e8c1b903a10d060dc81bb14790cfe1388301230907460e88b3a867b4444867821520f906f68649109042a41da03cc1bd00f10cde22a84e8866b1154277433388aa4aba194c45526d90c9e22a8446863b1154221420988ce0822040c08104110c6e26d82088633133c104431589860822186c4e504110c262328208860f1184104430388be0822180c45904110bf62348208808718ec021428787ca0a1a0e7c477039d0bee23184f0826b04d40e242f9a79220e2175c0310dfd0b8e0c1897e85bf0e0c18e42db8306084216cc12105c506660cc8452859b18248d842c5a65e008a0fbc1f7048106f601181bc856f178c23d42a99396008a14ec06f0d110a6616382bd14e50a5e0c2819120310a4e1f6844e850b1dcc0f54101850a3e840808efa850b046c974421b837628e20f3c84100bd05d6380870903ce00b42e383c901ae05d20f3c7530e9e1a5c10d417582ea165c28d41758e021c2437d836310a2079c0ba81630dc61a1c291873883cf1bec38c86df079a1d3c0ba854503ce1c7a129c3d30afe06dc384870124a6079e06b885e839f024429e875a80ff01fc104414f8c360b540a7419381ee079c0c981d104a5064e07b81e7070e141c0c981cf103a037213ac7a10599098636181790f1908f6095805e82f32054350823d0d421a7c352912e8207040c0bc425983d6473c3634211a60607340e0c1b713fd05f64c182ae80270a140be802310da008c29a81c10025080600780170135007e00f89830251070601194bf0c59004e1ef801300461c4ca5f82010a6a0824048825904c2387c10881c084c3073442342598402008c29a82518c3208220e0c0f3012213740e091b88423024412489c309ba0dfc44c91568403004c1428091004652fc2ce87d11129077e00f85ce8027004c108829c832b029c0944013802604aa09dc6150c1207aa009c023128614dc009826101d2039c011813704b20a7400c82fb02760e2c1b481950a6a14a40a0c201041104ee13080e901ce006413a81c307be092412c829d02fa1c4c37c87590552077c130825101ce092412c829d004652fc1ef85b50b7a1954183827b0c7205043138244802709d4128826101d2070c073824904b20a74011817d07be1c4c142816509661d6400c8013027615a42448635060e050413d42858a6e008a13ac59d0045098613080bb025909be31681ea84c3008c0be877501ea01c4436825903d6008ca5f8261004652fc12c829d012203cc26e81c10cc909862a0862c832b06a40488369032905062af848902820c649a0425984a204b40be83df01861d72128c52f0045) (ReplayFast.packedGroup 6 0x17c1e98091036e27f437d836d1a7a14bc09740af815e1e3402f80df148e220206fc05f0e9210141bf89fb2432219443387bf0f52043c06f89f8821f017c3a4840513f60fcc1f786810b860dea06fc05f0e920dfc06f864b053a0dea06fc05f0e9210144fd83750dbe0fcc1e985c306f6056c1e08265194a09a2057c37f015e017c1c58a04815f0f4c54c886710961fec42f87ff23d619042be84830b32131c33b859703b6074c6a8810f092a1ab425f80af0602017406f93c706510e2e29b888086ff0dfc04881b714050dfe29b805e86fb3be48d382d505fa46bc41d953e86f7017c4fb81b70a6e277a1bbc65329650a7614e888686e7171c05b870a86cb0fc41b242c7858e0ff43ed886128961c2a154c2c705510dc60db836f8fba1c2428d94150df621cc3b081de86d3092446382aa86cf0fc41f286fc86cb120c2804361805e1a0c2b5404d874201321aec6dd025d0d6636e8a0c864f4bf433b923881ff3cdc87b80ff1f110b8619382e086a70e4417c43518b064e321a7c4a506c10d36361817900210d2e435801086370c3418d855a840f46147ae849304be081a082c1051dfd0cf619e9106847708ec8c343498dbe1c8a19dc91502fd0b8619d9180820b0b848c1407f80fe0414765433d9d961e6c887433ba3421e6c77e4337a056062c77e433584b62e9a103c20717190cce885893722290c9e193893706063ba2193d17906123bd20dec1bd126e0cf20d9cfa5036640b218ec51507210bfe74482711d090be617f82f9061217f476e42ffa28a3b6c104915685f33b5c17e914685eb40a4184901e85d701848bf42e18f360c248d142d585aa24dc1818eee85ab3be4184917c80c7018c8d28f010f364612169c5fd04123c02164d1b706123c1215fc5fd04123bf215cd2a7064254ac315406380c645ec1818eec80c70c2403142a986ce52c20a5d3c90ac2052c0c1807f0551052e2b093c9136a060c0a5831b055304b40ec414b8ac254c421b85f1000e3bf4251825f05f2052a151c39f250d070698181c085430c546694291817a03d2145c60713890a1e953862a84f34f242b0812c817f06dc05f427785ca1d3c31583d507025502002c40504f20044316800522ca44b43eb8159022a09dc42c427987020e0c418427780221d5416994cc84eb008c02f42738d8a09dc096426d8cda1f8c89a4267a2ae4514180914e8487060c121834b0e0d090e38c870903061a5c41882530e960f54a0e82ef0f4508f60db854c84773c0c3cd91a6838f0c344f641b1816204e20cdc9ed037229a20c9c1af1fd905fe19d80110b3a00440bf852f15c105fe151801102fe13d48f48aaf0fa22ba4a12885f23d652cc537417f83362b840a8809100220a8c3e88ae90ee2486442f91eb03362b8429a82f10ce221a43b2886510261b7c2bf83d301ee160c0d880ab025a04a43288065032609cc1df8adb1a4a3fcc279841f05f635442b484af1ff22a440bf84850cd1066e2978010832714bc0b241498f4209d4543402787ea09241eb930f25ca009c95a922504f2071ca39413984860aec4004131873e4ed2092c4b709723e6a063c0f7018e01ec09840c790f203dc01680cd024a031c79e8c3306321e12063c0f72b3e04e4098869702c60fcc02f807b005a0e1491480cd024a3cdc33080c68273017c098807b005a064c06681251e7a05247a293ff033600b402f8125019a23d409c419b8a1e13243464149805a1c640c9853f0fe904e609a805e826302440e5805e823b047435482ea823f0fdc1248e0882371574a9f4105820e047c73c4085837203ba03dc07b0389015e02b853700f700b4164850680c73bdc49b8f0080af14dc0e2403982720bd2019c6cf24d609043794031806614d4019805720a611cc74f80070062415c01c8d4d1bde08ec82780631ede041411e4063a6a631740038843083a4de400886c70d861004396874e80af015c018844103d6415c828800700c63dbc04280f700f64de40cd40858212017a03dc057006211040f59051000e415c0318f6f00ba1e0c791887d0fde202425c80330072353407b802303360cdc34b86a5091608fc8309059117e23f413b82a50d1d018e01985390062415c2fb87991e4640243c187e100c64ab481d831d108612dc82d4057806611e423590530062415c298805700f600c44218dee80f73a7c0038f6f020a017c0cd81270d4a33c482c4057806611e474f846b20a6015c01890570bee0ca43f788090a62001c9bc905b002212dc361833519e204447914033806600c482b8e9f05fa001a019c03120ae001c2fe827120a2414c9a2852704ce4172018c26d20a600c474f847d0066001c49b90510a5e0ada019c0311d3e11f41369053000e24dc828807b034e00ca03dc0311d3e11f41369053000e24dc828934520ba1dfc7da82b700f6413c19082ff0a6619fa03dc0311d3e11f4136905300f6414449b800680f7060c003803380623a7c9d8903b008211f4136905308da026c301806520b60abc7b7884f052215b2018c00700623c8c088826d20a60c0c23b9051091e052401992b30c4e416c2fa84b710364b5c19b403384da414c18180311e4611dc82881490ba2177c01990590d36490c82d403184da414c181807b0a7615040a4847720a2046c018818b031e40149af8fb4806300c41818057010a02443b6876f0916)) (q (ReplayFast.packedGroup 6 0xb45628387245205dc1d483e301a6166c04c942510be21a43c88765036a05b414a8143061602ac0d1812c8133165438a872f0266163a02dd22907520e1c1ea815d063e0a5436b816d033a1c9c095885f01a652e202cc029005e1a5c0b1857f07a61c24385805b0e4e325c36b835d0c760164438878705ee1c9c1ae853306dd016e014870900b6217a04bc6970052058c1e9801f012e1c240598700812f1a5c0148163003e094c04b8099005a172c9c786b08133014c02f809105360cc204bc6970052058c00f82530132025c9c78648812f1a5c0148163012e026490c885f23d60544a5985330e5d026634b802902c6007c129805304ea19fc3bb82472965025e12a869702c615fc029805f012e1ddca5988710f0e21841858c9704be09740f88030812f1b7c90c839d10c900be2458029003e00bc42f91eb012e00b404881b700b21c2204bc02f10d21d9442f91eb0d2e00a40b1857f07a6007c04c830b0286025c054870901ae1c02054c6970052058c2bf802f10d21d9442f91eb01320c2c0a1809710ca1efc1e983f129661ddc2e586df051e0e6c05c86c08133122c1b980b72966172a04bc029003e0f5401788670ff621943b0885f23d6122c34b816300a6017c04b809901220e1c91483a9052a0674095812d014654ea04cc1b70e120d7418b409789161a5c0b1857f0a66024419881b7016e192c384941306da1bec2a4870f0936126429885fc805f122c014801f0d2e058c90c8727284a512c36b802f06620a242ca83d5070e51da02dd1eb00b3505428d402f80a6017c34b802902c6486400f802d0122105c0db802f01761c9c1ae8c970c7606044b5805b02561c2437d836d003e00b4029805f0a360dc4a0a805910e606ac0ab87cb054a05b42e687a280b7014c02f80ab036e00a438486fb06da1a5c0b1857f003e146ca0a887110e61e1c3e5830b030a17343d183f51a82260a017c6970052058c029805f003e325c31d83d7025204b49ec827f00ca258a014c02f23d200a40298275005e017c037805b0a1a024e04b921880b700a40298275005e017c0378039010e014c13a823d1aa221c40db8861243218da014c05304ea00bc02f806f007200a4358870103e20ad4018822303e500be0438830805300bc014805a805f00a4029805f005e0a6c037809301321c2c3808097260d0266029805f05362202049c05300be0a6c0488275054d00be41880298052014c02f82752b0a131437e874f005e19ac90c885f23d600144ca8093013219cc1b080e70d8a09cc176402f80a6017cac2802f0dfa0f4435f80a90ad60d9429c831481530f6c1c1811505be145c4464097a466025a046c01f010f14e40024029805214e406c402987f2007c0028830803f03fc06e80c70152014c13a87fd0212017c41881a7010e02341b3801f02ee14cc014401f80a60f1c02f83c5003e0352084c0dd00a61c2428d80a900be031c4188367026a04ac074828d02ee042209ac51b0b2e1c241e382a90b8d02a606e80c701fe146c3d187fd015104268f1870081ff06ec06ec0c707a600bc3af8831282a21c443094270a661caa06cc1bb039a1f2206ac2c70b8d031e02982750db502c6a4590d6815b12dc19940a9857a233a03dd53f00f3010441d405380a606240e2811301ee4c24016956125f601ec09a81b904d601e408b407b838a4c2403d91e9070a155c1ba841880a7071402981b9018e40cc09a850d016215fc05491e90aae1b7cab7886510ce1efc3d486ea815306e40e281350162014c06390330a1a0624984802d00f61c240568f3d05b23e3406c80a923c6155a056c1b90e120714984807b0212069c04f814700f302a40ba40538396014c0dc87c880a7035402983f30821014e420805305e206e40ba405382d6072c07b855700a601e43734053a612155c01681b90152014c00881b10b8d02a61c392d90f45014e2ab824101b90136038927a8067093c18d878c804702a43a8834b04d9001629b8053009a00cc0bd80050046567c05680110a6604b409580a301fe043c4e280710c0e0a443fa888a81ff4834023953f087a05cc34c40ad800a0134029959f025604b429980ad008e07b2056c10f1ec60962011c0530045001602980230a66013402980ad006e00cc0d18004815b069c0ff8028800b069c3ea8321000a0f6c9ab95390d91014ea8a804d82f614dc07f805302b60fcc056808700de013447840ad8a6e03fc02980ad02b503fe1c2815a80a714dc0ad80ff0a6605ec02981a5268e07ac9a4843c8207149c0f540538a6e03fc2998033034a4d1c0f587730bd20d3442185b50b66490c34a874500de075402f87f500f6040c029905c834b14cc0bd83550a4e07ac3b98e2281ff14cc29b803302f618b40ad83850e8a03fc0d285b304ee1fd403185271e5506963159281083503fe3bf81a8815b069c016805f243a02b40ea807b01fe4d84029803082b71d3c011c0232b3d037e36183110d2900ce29b803301be008c299867126e61d3a06fc1d50a6600cc3389341072a1c94acf874500221a4c3458178806714dc01983852b3e00cc1c18537004614cc33840338a6e14cc06f80230ce200dc00285330a6e037c011867105ca54ac0bd8033034a0d54159880b268e04fc087c2d5047500ce01984df0bce1b2206fc1e72b3e0fcc2eb86610ce102be02f8537015e) (q (ReplayFast.packedGroup 6 0x22e045801081a7532400840cb8aa60042063c7d1002103163b880108007000c00840c19586004205dc85d002102e63e28010816f167400840b38b460042055c53d002102a629b8010814f160400840998e86004204bc7490021024e3a38010811b169c008405b8b4a004202cc585002101262c18010806700cc0bf401389ce004c47e4033802214d40088091006604b4060812b0b0600dc2ce804900e2147418789c5179249f42b480a502f10126048803700660124029c0110b3a04b4060812b0d2e07ac44e84a7093e16cc2da817917360d3a019c01100b202442c185352992016c0618121006607940298cd304a2109402fcf8d221e446c25e805e80a7004402d8121012214d401981e5018603042ce86970fa201bc0299243248a2274927923d0bda0d5c296405387ea506c15783a30406100a019c0110122016c061858329921674297853500b21a5c01987d100a60cec0798729248221d4425808d01f618ec90688350d5a460c18091a2811b1a5c3168178806701640198cd30072094433d911b00bf21bc88f405b8122021c02f812901a6016402d4087802214bc2c185350f8a12c403c94b680b7120402d405f8022024409480d30a5e167402c86970fa2014c02f806f026e021c24085bb0c8e201a043c0110b061f1425884eb00f2227202fc011025214bc29a8089081e029c1a894b70f89016e669882d0c8e298a02cc0110b3a14d4297856319a6014e00887d115ae29a456e942510be47aca598995155601bc48a404980221a5c29a862c807324cc54340358022160c30180c480671a5c04880c3029100b629a8010805314bc00840238022167430986150a59007e80e9023060240a200bc31b00660dfa008c02900a60044011801f04ea528a008c02d006a00440498700802300a400b801f002247a40db82428047008c029805f005201bc00b81b70b8e007c008805304ea143438485f90a35008e011813d002d008e00b805304ea0a9c00f801100460aec321920f10ce212c01a861b11521aba01ac1b7002d00b6070801680470b0c00bc01f0022014c13a80170c6e1f2401480230cfe486442f91eb0b321532014c0171061008e011805304ea007c4264023802e007c00883f507e61e741778648802f007c0298275011a5624046805300be00b413a802300de005c2e485cb0d620b741b193a10a66165200bc08d00460fd4029805f00de00b400b801f002209d401487770c9a036c907886710960b2c30d836b0d5e449487c867301f62aa40d3812b1a0e0a7c0654029811a00b400b801f0f4e0042011c08d010e014c13a8039005a005c00f80110582008c2e586b103fa186c1a490ad22520e24106402380a609d401c802d003e004400b8035034e01243d3864c802f007c02982750e96007c01486090c4e4cb40088017226a448c34d92432275005e0148609002e008c00f82cd251a4cb402c80110582016c10983d5283a200a02dc05304ea017c1c6806f0071016600f80111bb60554881916b0d524572011c831002f00a4304801f0022014c02f805b059a18b400b806f0c4e4cb4011838300b2244cac780ab095206840ed80c680b3007c029805f104a09d41a5853f02bd008e00f80290c12016c31680170c4e0814029805f00de09d402c81d7254e008c0a94059803e014c02f805b005218b400b806f104a0b3402c81ff220641c41158ee0802f016402d80290c12025c9b98385041e34c400b800b02d1025e00f805300be209401482cd00b2016c0c1860918ba34c43138159202e178c11f8ed522324434117842922060d1c8a0405b80a6017c01492a319e604aa014c029003e230202cc01f00a60b9c02f4049803e0044029805f26fa04e201ac01f00a609d433a402f805e00c402d893c805f21ec11a83788053007c008805300be016404b8035005e04b447980c30d5202cc75e8215005100d600f80110582014c13a8099006a1d2c78840358132007c008805304ea1f8c01a80490952190436d40498492007c1eb8049004209ec0f792b2806b007c02982750069025e02c801f002208d4115821f012e02a434e86a9000e007c02982750bca4acc3a590ea8153026400f805300be439c85f9045104a038c7e1818f012200b41c393f0812f016410f822b003e0044029805f005e04b447980c30d5202cc8224059803e0044029805f04ea01641798031012e04b447980c3016602a410c90af0d360c1485840a9816602a476740b3803e014c13a92508153014c00f82f3002209d434d83051da1025e04c801f00a6017c02c82f3104a00c447980a9043242bc04b889b214d02a604c801f00a6017c4128ecf012e226c7634099803e014c13a88fd2659025e00f805304ea1f8c246802d11021c2a02dc217045e3aca02cc01f0c5a014c02f82750bca00bc959862711fa01643a5825680b3007c00880e3049a14e4048402f825a030c68040299d56087c822401f8d2e00a40b1805300be007c017809700b206dc1f880990ece0244a59859b005a21c402d8861284a1cf204cc059012e00a434b8163013214cc029805f036e0f4c00f86490a9a1beca59887110e621843b08c970c7614c4054879d02660cc406188e7082902a629892d906b6077a04cc059036e1a5c014816301321cdc1bb8648813300a402c83f1003e025c1ea869702c615fc1e9805300be) (ReplayFast.packedGroup 6 0x14a40548773061a4c0c0fd86a70296025c3648049192a1274015852481671dcc053830d02fe4c0c04b86c9296e483495a80f88103046c9a585290052011c0cc8055015201b43b98081014f07640fd813280e73bec00388ab04620d140ca405582a601547f583031fdd01560a9815705fa3fa2023c11b269614a40a1851f0a5202a405b8037008e01b408d934b00521dcc05984390d2252dc21e80fb00aa066419080730176029c90d89b10201029e036811b269600a43b980c7014e06641904055833e025c9218054816702a499b40a78ce228b410d81e880e7082c0ad810d03b101560898260808f01b408d8029014e011c9e4861d093e00dc014843d0ee602a429283b3074a24ec02a832300e60e343d7406d82364d2c014812d008e10f428f93c90a5204ac01b806d00aa4e94059813c82db03249e4413da41a011c0f6813c8237046c122415d82da241208dc19d0402363c0cb8357007614a401f814501c2046c48294f700ed046e0ae811b068a05b60b681bd0bfa09c4839415d845206bc0bb414582ba05120d1c1a3190a17f463c41a385fa0c246f840ef81de0bd410482fd203906861818307205105a60db81688287068c0a181a106063c2a0d1d1bf234e0c1c78141a184e2050a0cacedb1db209c476e411b8236099a0c7d17d04e246420bac38f041605d4133418983123e2a03dc07b0679062625d833283070ad453b4159839a0a62070c15901c10606095812900d610aa0a3c147012105ee1c882e3023505de79685fd1e4d05d61c7820b023505660ac89370bfa44420b6c22d0379046e08d89370bfa454200ec00d002a007404d832c82bf18c4304828680f301e421e411ba28e09c48a1409980b202642f04111846a08a4751407b80f624dc1848ec880f73b1c1819104809f00b4316404b82da057c17080290eb60124a9f80471a8e02340b6815f05c200a43ad80492a7e011c258856500961dcc08d804f00f605d41818f570222058a0bacf5b035e3fc20b1c27d04420dea03dc0b300f604b403c8511274a4a6208dc15f05c205b43bf8c89009e05d478880b302c6011c08d417582be0b840b6817380521d6a0b6c15f02da3bd477e82711e0905b60b682fd060646a20b6d1b7060e4682060c9e7018227d20b4c0af1419058e73681af1d15015e0bf80570f19057e0b1815f057e0b220b1c15f0c0e4d1c872832502c605a4054886f055e04ac05a833706123a6446d8f0c82d339f41848fa282c74d1c303815f1e220c2486b82190c561794003415f82be058c9a3816921b6087c892416982d205ae93e800b005254fa0b4d34702be058c8c490cb02d2179410c907882d3181c315416382be3ba49cb8f0482bf057c77480290ee6185c9a388bc82bf057c17e80290ee608cc003415f85fa46020aec15d04e217f47ef415d9fd624dc7f1415b87221bd44568fd504e23f4a0a9c2ff1d0d0386070911a827b18b40148153248604f20abc30704e23a1a09ec02903d609e4061837d027a3c0c18391be82a71dcc2f281ea828746bc17e8ef8827b1a64138813d23a244b419a9098827b09c425b91d2822b0e4446a838e814f029c02493c88157132c36e80be814b4d1c1b4408ba04224dc81740198dea0d4a007c00f0bb9004e01b863b00b6004c00c80a1014a149200cc0130a52022c00992a900323edc137408b8026016c01b863b014200348fb85248033004c02d863b006e1af4050801900521494a9881eb014a4aa400691f6803314a4009c0130031022697c808a802702ac00980990d7a025c059805b027a00a40ab81cd098a045460e86dd0112179c8428578822b04f400980970132016c35e80ab039a13140ab80290c760452044c089028617f449b91aa828745ec138918c822b15ec05f86dd022a0184432886710261fec28585050286152c0a9849a82b3441c88482712209055e31d80a1006e029496a415382ae06140a98145828a3fba0a9c48f02a5055e00f848f20360556138901e828f0a84125413d8026025c16d40ef9d2a3a442fe8e9681cf3c241698eec8157004c04b9531027a02ac09940e1a21e0c048834089a3760cfc8d24013802600660548090802718b40c180b30026038402d8037013a07ac8e295311f6e4a84288800d01cd004e07080b300b600dc09e813703d6029446c8029015239d40548091005204dc09e80130032022404992770cda4c3c076c1b701de04bc4d8814d1fed022605f8147049601847f081852039006605480910052215402d80b3006e029446c813701c204f40f580650242055400c8089007e055c076831d07221cb41ed866c82af04dc070813d03d6019402d80b3006e029446c81550032048404480a9028e02420aac13701c204f40f580650152003404d41539fc609c47ef40a5814a06548fb40e181c200dc02d8029015202440a9801500d647dc96a92ef2541054e054927911fa024c099415180c246120a4c0a90139051e44b824a81db03b414b81459fd20c047f0413d80f23eda09ccdef03c6228475741378d7a18b209ac319062a0dfa099c211148504562bb871a821311d43c640ff8ac60c643c640fb809206b491140e7a3ee15a2071d0cd043e3bba045c34106b20742044c08b0111038600989c48023499c00840dd828a004206dc397002103660e78010811f023c00840d78c8a004206ac1370021)))) (q (q (ReplayFast.packedGroup 6 0x7405480010ee600ac05b80470016006c01080231c5e14b427e8025025604b40b680e91325009607f8025061a046c0bf402593da28c40b78a048047029c003402180120004054801d001600a43b98199006200841c094d502a6000c072805306850086014839102861d3419780790265002e004802b00521dcc00e80a900020664005801b1086183c01286c9012e04ac099401b81f223ca005c1550d860e3c1c885e9004a196c25394b7017a1bb40968dab0112054a004c04f01ae013c00d801d000200244378603272a043a004c04f003600849ca86050c1200a4a9f800b001a1dfcaa680b7029602ec011801d015200040048667005e23cc1c78391063a0c64a9694dd03ba0ab428f87750672049c3e684b902c50086027801b016e02ec011801d0152000403d80390276009402585ed00420e3c1a385d30a5900e603d88f300720c0c184821f218900e601c8ea5042a3ada01cc4b7126e3baa010c141004204441148007126e3a92011c04f00460074024801b00961af406940238c7602a402785e50052006c3b9862b095e180c68086c505d2025c099401b88ee006a010c22b046a001c08e906280371884311801a803b02a401180350c2e02dc0108001009200a423e809d0c5a02ec174935701ae023400e886f0d7a103c01d8799252600e402f80ad031100e60ac803900a2001c058825b16d900e64318215107e3dfc25d90d0804700b40118021015200a404e82011cea00ac000804105d20114070810102b2060c01c4045846e10ec95f40418052080473a809d005600cc0808237257e4c7c0bc8894804700840548029005a02741008e7501ae00cc07980ec804301340228023008202a4010802d0136105402b8069044a0eb202bc0410402026c101898300524d6c0988e750ee60c72026c0a9005a0272022c023008202a40268029011e00b421e80450135013601180a908f20272011c02d004501169218ab2804700040548021013a080403680b7008a227c03480c9153612bc05c855f0a5a008c3f884d3039235bc03b8321006601bc0bd40458152027405b8001004201b4070820102ba00fc04d817d0ce6011406e952525c2157c29686f7247a490c3f280bb06b626c43878597283d011604e80d5023e05d2010c021006b00a415b4021806a008402282af254618241fb82b0808b01243cc84af0172156423e8137011900d602485df0a9e12bc3cc804500d20abc01a886f011900d63118034808b00ec23e809a8043025401a401b8092006c8f2864f0c4d00060168001009a037c03e8021008a04b4005830f02aa4ad418780a9268e170441980850169008600080a9009a037c03e934700ea015c01087ed106602d404c80f3010b02140a781088133025c0b84021a68e473c01080f080af013403a805703ea2e5c2d992792ac212ba03ac0df29564f6c4e24001809a037c000807d00ae4d1c04c80a900da02dc28e80fb1ba6006403a838e81bf01ac01f809a813302a4099404d80fa4d1c05485270a52013406f81490f5e0e3c04c80f103f202d44d88083108a3aa206fc51d0a52149c05480b7268e0eb41c78391022a0ebc07d8075830201c619280710521013603e851d0a4e00a405480b7268e013406283ad07fe025c2008093138a00dc0c0803308a254ac07d808301ea048c03783b1071a0c8c3f58def0272058445087031d51013602b807d01524d1c0248149120222ac0d192d5009a07e46f788a101be02d44d8807481bf0fd406f89c1004a04f206fd34713820abc155924302cd026600283f7022901f6303862b0bca0a2c93e8607064a439425a934711e61f3405480291f524cec293862d0b6a177c31280bb01320c6425d8a2d01ae1f34017838f022a15bc4f18695016a0b440418ed080af4e5c0ce93470092015c33381a1093e04b202bc057093a4d1c0ce86670092068203ac0831d51015e0ce934700ea1b0c0bc805700521dca03ad347033a374c306830f239e01d441981a50b6a17c46f788ab00fa042c3c680a91046025c1c7852701bd0696187800b005210f20d0c19d00521dcc48092d4833b01ac0ce407d915637bc45086ab1021015e6f7878d00fa015a004c1ab001203243f3403189c6175401882390d9906762378041013702a404d4199833255b4018822f04623b320ccc1991d4200c411c90688333066476e822d1d89066611593ee810b02143314197818a02420a6c1cb16e102ee014819d032e0684014819d015200b40a6835b0176334a0a6c199029a06dc5af414d829a1b74a12866f10ca204c28585fd22ba4724a278ff4834306640cfc05901a506760548199012201240694199812e02a46694197836e04ba0cac8a11d51055e2578157000d05de25d8f9482b712dc25e8f9682af081c8e14155812e1b1a0a9c1e902a60c1c1388f0082a73bdc17e91a482970d7c0fb8816827b025c364411b837e2d72089c0ff038e05fa086d1a7235e17f48be4101803e06140a240f99bde228407c8ea504e23aa207cc303044d029e3728ecb0466446a023c0a7008d02ce77782fd232102060c682f880e740bc2fe9030803f007c04080732035011e0238e92814f068481282fd2045022e0459026810317f449b902480e7055400f4055806e4b52023ce9704e23a52015c08102364d2c014804700da14a40cc805501521dcc03980b3014e) (q (ReplayFast.packedGroup 6 0x27fc8fc88770f2a28dc131816f0152279a006c001016e001c054802d01e203cc3318029018e00347d280b50526003c0d98a0513fa20bc097400f800e4cdc29492a903864da4082400d8002001c0898001000e03fc0128a4f14620e4c5254003800602a4000800704921e34099801b0f6e0fd406d83d7004e00b491a80a5001a0944014800f03c218ec13d802f0509003e0038a0d036e27d2001c001000e1e34054813300360dec0168003132a21d44258251001a1ab431d8643036e0302006c001000e03fc5b8811280070004003878d13ba28144fe85f90b2e0fac1b686fb141a000c386400b800218b2001c6d70005000600580a9012e000400783f5084d00060058097080a00a400690330ce20002006c007002a00440058097005202a400c840502ca0764006867111690066007800b012e0fd40548426802b001c007800b07ea025c06687e90492221c14e8027232a4bec15540118016025c73780070016025c0548d9b01f9003e003800d001603c405d80a9001e0124048802d013a04d403f8168801f002c04b80d2801b002c04b819e801702a40998007805a002c3168029003a02dc05482c5102e00640038097001a4d5c1748091015602fc0a3815104950036005862d001a006400781210022001c01d809b002a02a404b86bd040200a405b82c5102e007c73a80cf05720e3c000c0eb0001007e0548e752859004600380970d7602a41c886f50021003e005862d0032001c04b86bd015200a405b82c5102e00740948415095e019401f800f012202fc12580ab00c2464c0ab84911ea50066006800b0c5a007400c86bb021d006600e800d021e002c3168029016e0b14006801d102e018c09680bb0152025c00c80ab01210066005801d0186340401c860900810036145800b8056007405b80a90032001c00680330122025c00589c502ea000427d94e480170034054800b0121003600c800700b600dc015801d016e02a4011800d003d008e003805b006e02dc0548023001b0604035851d0ca2026c93c8569001a16fc00085028047061405482010052007473a8144803300ac014801d016e02a4077812b03d6473c0118033031602040c28019018e26c477d8e891d9a3c1ca2786a301ce03948f4831326a6065200cc01d005603bc0548033010207ac096812b01460064038838e804700740f5812b239e04b412c86c300b618ec00980a10942015200ec01d005209e200ec02900f216dc0004011817600448a7815b22b50046092817722a5001e01680090a52008c0038937015214ac008801d2526434a00ec0090a52001c0118937083e04349f29083042a4462008c0090a52008c20f8007126e043401d801d00223d62011c007001214a40118031031d008e01880090a52001c01a802301ee45f48868f9f00ba12e401e84ed100a4ab4295844b0bfe467201ec6970d4648d48cc4035800e0c5405d88c0800f001c0189186800f0024294800900ce001c8ae832b0fd600ec7fa81af1ebd001e00491a7060246fc9f280070452448a011c029001213e405480cb010e024429580230bfa24dc8d78f590022064400e80d11fd9008e014800909f2032c04385611eaa002403381af0095004620f847d0012004449b80670fd6064a008d155126e4532004c011001200f402391cf008a02a40048047019604840438091007a01ac01a80230c5a061454d8fe71fea17f47fd4047801200f403581290076026a022c4b50d8d00f60548009004602dc014803d032e02a40c280451fd900f605b8029015200d40048023018a02440c2818d007a0514022d2ef153500f6316804700ca012c49b8ff5007a0112025ca9b1fcd011e094803b0176011449b84b91f3d011601480a91fea4574977832a806b0024018c0b7005203142b0402f834e0272008c1490013002430b8143002200c478185fd1dde185c0a185271e3249e49ad802e8063082417e91870a4e472c381877b239100460048617028600dc308803104120bf48c38e332396004449040318c2e050c30880371e06324c78c85fd1dde0044017c7031e2d00462d985bf0a260e54376843700b2004424e92d4801300247818f0b005e181c0058034805f0024785802f1e06011477c832500123c2c31680470d6e3c4c78180311cfd011e0048f0b005e3c0c0228ef902e63bbc025848d008e473c08b812b06fd011e0048f0b0d8a18b2022c441006b05cc16a402f80123c2c7818035272a0b52005c5bf0001002601b802f1c6646fc022877f030e036402380090b7e002a004c16b0fbe02dc014821d001214b2023c5e325010116054810f0c0e020c0488041800216dc315402f805e01040878309268e038c88640418606010488c821f21a618249ca404182e600d60248521011900c625d80ba805f0c24059814300521dcc84c93470432438a011d02f00464084016802f0062409c18180351d3500c6017802d004605ac810402f805a008c810903105fa09c474d9027268a149c81b87032071008e011803108fa00bc0a48022806300b4039402f8046107c0178073096a022a017d01701ee11cc23e902720621f3c3558f6b05f6048479040239d3600b41844021815e28d200ec35b007e00f4054809f00da082c37a815f05464dda00dc01b0cee053200dc67703350026aa6841280030074000800903d600b4005c0090052) (ReplayFast.packedGroup 3 0x2dc00280c70002001c01480030f1a094400480130c5a00040038003002e00141bf878d236e19040218a53001a0baa004c029001214ac00080070f1a09443168007000a000c8eb800f0df647a4010400d80061d6c140800e800b001c002800301520704048400581521344001c0070152000c1fc8132800700b40038003001a0014099400d8002001c3c6802d04a200340498011000e00a401680a90016027400783d505ca0e04141813f0205003e00380a903b2003a008c02d001600aa007c007015228b433881651ff100360038001005200b4054840502ca07643168ffa8007001c001800d145e00040038a1d0f1a))) (q (ReplayFast.packedGroup 2 0x140078001223600347d0400f802a004c1fa80a9003200b4001911f24e2003c52d4005802a004c5348019000a005c52e4001800248d200cc00102fd000e1868002800f001c4ed4017a602000a00ac1cb0005004e0dc800280230464001400f859e000a006c1070005002616b8002800b00040794003805a) (q (ReplayFast.packedGroup 1 0x400a80130032298c5348009064d0006016800b002a02a4000802d000e006412880031df6004488d4001802600540548a69003219dc01682510006) (ReplayFast.packedGroup 0 0x2d002a02a400c82510006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h108 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R Z7289 u64 64),(R u1 Z3 1)⟩,⟨(R u20 Z945 20),(R Z4774 u79 79),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1645,Z5648,Z1645,Z1645⟩,⟨(R u49 Z2591 49),(R Z6566 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u20 Z160 20),(R Z3984 u79 79),Z7535,(R u20 Z160 20)⟩,⟨Z1146,Z4961,Z1146,Z1146⟩,⟨Z1871,(R Z6000 u104 104),Z1871,Z1871⟩,⟨(R u63 Z2805 63),(R Z6752 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4236 u79 79),(R Z7641 u88 88),(R u16 Z358 16)⟩,⟨Z1327,(R Z5222 u79 79),Z1327,Z1327⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6860 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u79 79),Z4535,(R Z7743 u104 104),(R Z559 u79 79)⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R u109 Z2356 109),Z6412,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3424,(R Z7099 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7361 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z996 20),Z4819,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1723,(R Z5727 u103 103),Z1723,Z1723⟩,⟨Z2660,(R Z6608 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z195 1),Z4044,(R Z7565 u64 64),(R u1 Z195 1)⟩,⟨Z1187,Z4986,Z1187,Z1187⟩,⟨Z1960,Z6046,Z1960,Z1960⟩,⟨Z2847,Z6795,Z2847,Z2847⟩⟩,⟨⟨Z380,Z4336,(R (R Z7665 u88 88) u104 104),Z380⟩,⟨Z1357,(R Z5243 u79 79),Z1357,Z1357⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6220,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6931 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4593,(R Z7771 u104 104),Z605⟩,⟨(R u93 Z1485 93),Z5477,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6448 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3510,(R Z7146 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R Z7493 u104 104),(R u65 Z65 65)⟩,⟨Z1042,Z4863,Z1042,Z1042⟩,⟨Z1765,(R Z5792 u103 103),Z1765,Z1765⟩,⟨Z2748,Z6664,Z2748,Z2748⟩⟩,⟨⟨Z286,Z4095,Z7586,Z286⟩,⟨(R u20 Z1208 20),Z5012,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2001,Z6084,Z2001,Z2001⟩,⟨(R Z2888 u88 88),Z6816,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,Z4394,(R (R Z7687 u64 64) u88 88),Z455⟩,⟨Z1391,(R Z5266 u79 79),Z1391,Z1391⟩,⟨(R u108 Z2286 108),Z6274,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6977 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z783 16),Z4655,(R Z7808 u104 104),(R u16 Z783 16)⟩,⟨(R u29 Z1501 29),Z5542,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6484 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R (R Z7511 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1116,(R Z4925 u79 79),Z1116,Z1116⟩,⟨Z1828,Z5962,Z1828,Z1828⟩,⟨Z2777,(R Z6710 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z323,(R Z4204 u79 79),Z7621,Z323⟩,⟨(R u29 Z1266 29),Z5038,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,Z6130,Z2046,Z2046⟩,⟨(R u60 Z2961 60),(R Z6838 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4462,Z7719,(R Z506 u78 78)⟩,⟨Z1416,(R Z5293 u79 79),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7028,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4737,(R Z7851 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z6520,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7249 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7312 u104 104),(R u1 Z18 1)⟩,⟨Z981,(R Z4779 u79 79),Z981,Z981⟩,⟨(R (R Z1656 u80 80) u88 88),Z5670,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6578,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z174,Z3998,(R Z7542 u104 104),Z174⟩,⟨Z1154,Z4969,Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z6012,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2820,Z6758,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z362 16),(R Z4246 u79 79),(R Z7646 u88 88),(R u16 Z362 16)⟩,⟨Z1333,(R (R Z5227 u79 79) u103 103),Z1333,Z1333⟩,⟨(R Z2159 u44 44),(R Z6188 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6871,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,Z4553,Z7754,Z568⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5446 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2361 109),(R Z6420 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R Z7107 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7371 u104 104),Z35⟩,⟨(R u20 Z1000 20),Z4831,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1736,Z5745,Z1736,Z1736⟩,⟨(R Z2677 u84 84),(R Z6616 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z244,Z4062,(R Z7569 u88 88),Z244⟩,⟨Z1194,Z4992,Z1194,Z1194⟩,⟨Z1970,(R Z6054 u88 88),Z1970,Z1970⟩,⟨Z2856,Z6800,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4352,(R Z7675 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R Z5249 u79 79),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6232 u64 64),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3197,Z6950,Z3197,Z3197⟩⟩,⟨⟨(R Z612 u80 80),Z4608,Z7782,(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5486 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6456 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,Z7165,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7498,(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4874,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u43 43),Z5809,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2753,Z6674,Z2753,Z2753⟩⟩,⟨⟨(R Z295 u78 78),Z4104,Z7591,(R Z295 u78 78)⟩,⟨(R u20 Z1213 20),Z5017,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2034,Z6092,Z2034,Z2034⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6820 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z466 14),Z4414,Z7692,(R u14 Z466 14)⟩,⟨Z1396,(R Z5272 u79 79),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6350,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3310,Z6982,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z787 16),Z4667,(R (R Z7816 u64 64) u104 104),(R u16 Z787 16)⟩,⟨(R u29 Z1505 29),(R Z5551 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R (R Z7230 u88 88) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7516,(R u65 Z117 65)⟩,⟨Z1120,(R (R Z4929 u79 79) u103 103),Z1120,Z1120⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨Z2782,Z6720,Z2782,Z2782⟩⟩,⟨⟨Z332,(R Z4210 u79 79),Z7628,Z332⟩,⟨(R u93 Z1287 93),Z5052,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2052,(R Z6138 u104 104),Z2052,Z2052⟩,⟨Z2990,Z6843,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),Z4495,Z7725,(R Z510 u78 78)⟩,⟨(R u20 Z1421 20),(R Z5305 u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R Z7035 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z894 20),Z4741,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R Z5609 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z6536,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R Z7257 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7330,(R u65 Z22 65)⟩,⟨(R Z986 u84 84),Z4802,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z6586,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z182,Z4016,Z7552,Z182⟩,⟨Z1167,Z4975,Z1167,Z1167⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨(R (R Z2837 u103 103) u127 127),Z6769,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z366,Z4316,(R Z7654 u88 88),Z366⟩,⟨Z1344,(R Z5233 u79 79),Z1344,Z1344⟩,⟨(R u108 Z2164 108),Z6198,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6877 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4563,(R Z7758 u64 64),(R u16 Z577 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5464,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2384 45),Z6432,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3460,(R Z7116 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7387 u64 64),(R u1 Z39 1)⟩,⟨(R u20 Z1004 20),(R Z4841 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1754,Z5757,Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z6624 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4078,(R Z7574 u88 88),(R u14 Z261 14)⟩,⟨(R Z1198 u88 88),Z5000,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2864 u64 64),(R Z6805 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4370,(R Z7679 u88 88),(R u1 Z408 1)⟩,⟨Z1380,(R Z5254 u79 79),Z1380,Z1380⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6246 u88 88),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3206,(R Z6958 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4630 u103 103),Z7789,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,Z7177,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R Z7502 u88 88),Z88⟩,⟨(R u93 Z1083 93),Z4884,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u107 Z1811 107),(R Z5830 u103 103),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2764,Z6682,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u78 78),Z4115,Z7601,(R Z299 u78 78)⟩,⟨(R u20 Z1218 20),Z5024,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2038,Z6106,Z2038,Z2038⟩,⟨(R u113 Z2933 113),(R Z6825 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4434,Z7699,(R u14 Z478 14)⟩,⟨Z1408,(R Z5278 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6358,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3314 u127 127),Z6988,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4696,(R Z7836 u64 64),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1509 29),(R Z5561 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,⟨Z3593,(R Z7235 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7521 u64 64),(R u65 Z127 65)⟩,⟨Z1138,(R Z4935 u79 79),Z1138,Z1138⟩,⟨(R u108 Z1852 108),(R Z5984 u88 88),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2786,Z6734,Z2786,Z2786⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4216 u79 79),(R Z7632 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1307,(R Z5211 u79 79),Z1307,Z1307⟩,⟨Z2056,Z6150,Z2056,Z2056⟩,⟨(R Z2995 u124 124),(R Z6848 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z534 u43 43),Z4514,Z7730,(R Z534 u43 43)⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6396,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R Z930 u84 84),Z4746,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5620,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),Z6548,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3647,(R Z7267 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7345 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z992 20),Z4809,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),Z6596,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z190 u84 84),Z4030,(R Z7556 u64 64),(R Z190 u84 84)⟩,⟨Z1172,Z4981,Z1172,Z1172⟩,⟨Z1948,Z6032,Z1948,Z1948⟩,⟨Z2841,Z6774,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z370 16),Z4330,(R (R Z7659 u64 64) u88 88),(R u16 Z370 16)⟩,⟨Z1353,(R Z5238 u79 79),Z1353,Z1353⟩,⟨Z2182,Z6212,Z2182,Z2182⟩,⟨Z3158,(R Z6883 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z595 108),Z4576,(R Z7765 u64 64),(R u108 Z595 108)⟩,⟨(R u29 Z1474 29),Z5471,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2397 45),Z6440,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7397 u64 64),(R u1 Z45 1)⟩,⟨(R u20 Z1008 20),Z4852,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨Z270,Z4087,Z7578,Z270⟩,⟨Z1204,Z5005,Z1204,Z1204⟩,⟨Z1984,(R Z6072 u104 104),Z1984,Z1984⟩,⟨Z2868,(R Z6810 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R Z7683 u88 88),(R u65 Z440 65)⟩,⟨Z1385,(R (R Z5260 u79 79) u103 103),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6258,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6972 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4636 u103 103),(R Z7804 u104 104),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1497 93),Z5527,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z6476 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3551,Z7209,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R Z7507 u88 88),(R u1 Z99 1)⟩,⟨Z1107,Z4899,Z1107,Z1107⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨Z2773,Z6692,Z2773,Z2773⟩⟩,⟨⟨Z310,(R Z4199 u79 79),(R Z7608 u104 104),Z310⟩,⟨Z1225,(R Z5031 u103 103),Z1225,Z1225⟩,⟨Z2042,(R Z6122 u88 88),Z2042,Z2042⟩,⟨(R u60 Z2947 60),Z6830,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z499,Z4450,(R Z7707 u104 104),Z499⟩,⟨Z1412,(R (R Z5285 u79 79) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7008 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4714,Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5577,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z6512,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7243,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z7526,Z139⟩,⟨(R Z1142 u88 88),Z4956,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z1859 108),Z5992,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2796 63),(R Z6740 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z354,(R Z4227 u79 79),(R Z7637 u88 88),Z354⟩,⟨Z1316,(R Z5215 u79 79),Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z6160,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6855 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z546,(R Z4524 u103 103),Z7736,Z546⟩,⟨(R u20 Z1430 20),Z5433,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6404 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩,⟨⟨Z934,(R Z4770 u79 79),Z934,Z934⟩,⟨Z1606,(R Z5630 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,Z7280,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R Z7291 u64 64),(R u1 Z4 1)⟩,⟨Z962,(R Z4775 u79 79),Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),Z5658,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z6568 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3990,(R Z7538 u64 64),(R u20 Z161 20)⟩,⟨(R Z1147 u88 88),Z4962,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z6006,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2807 63),Z6753,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z359,(R Z4237 u79 79),(R (R Z7642 u64 64) u88 88),Z359⟩,⟨Z1328,(R Z5223 u79 79),Z1328,Z1328⟩,⟨Z2156,Z6180,Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z565,Z4536,(R Z7744 u104 104),Z565⟩,⟨Z1442,Z5439,Z1442,Z1442⟩,⟨(R u109 Z2357 109),Z6414,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7362 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z997 20),Z4821,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1733,(R Z5728 u103 103),Z1733,Z1733⟩,⟨Z2666,(R Z6610 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),(R Z4054 u79 79),(R Z7566 u64 64),(R u65 Z221 65)⟩,⟨Z1191,Z4987,Z1191,Z1191⟩,⟨Z1967,Z6048,Z1967,Z1967⟩,⟨Z2850,Z6796,Z2850,Z2850⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4338 u103 103),(R (R (R Z7666 u64 64) u88 88) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,(R Z5245 u79 79),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6222,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3183 u61 61),(R Z6947 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u108 Z606 108),Z4595,(R Z7772 u104 104),(R u108 Z606 108)⟩,⟨(R u93 Z1486 93),Z5479,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2467 108),(R Z6450 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3527,(R Z7147 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7495,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z4868 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u43 43),(R Z5794 u103 103),(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨Z2749,Z6666,Z2749,Z2749⟩⟩,⟨⟨Z289,Z4096,(R Z7587 u64 64),Z289⟩,⟨Z1210,(R Z5013 u103 103),Z1210,Z1210⟩,⟨Z2031,Z6086,Z2031,Z2031⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6817 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4402,Z7688,Z459⟩,⟨Z1393,(R Z5268 u79 79),Z1393,Z1393⟩,⟨(R (R u108 Z2294 108) u124 124),Z6278,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3304,(R Z6978 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z784 16),Z4656,(R Z7809 u104 104),(R u16 Z784 16)⟩,⟨(R u29 Z1502 29),(R Z5543 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z6486 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z7512,(R u1 Z104 1)⟩,⟨Z1117,(R Z4926 u79 79),Z1117,Z1117⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨Z2778,(R Z6712 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z324,(R Z4206 u79 79),(R Z7622 u64 64),Z324⟩,⟨(R u29 Z1267 29),Z5040,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,Z6132,Z2047,Z2047⟩,⟨(R u60 Z2962 60),Z6839,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4470,Z7720,(R Z507 u78 78)⟩,⟨(R u60 Z1417 60),(R Z5294 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z7029,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5603,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z6524,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7251,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7314,(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R Z4780 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5675,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6580,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z4002,(R Z7543 u104 104),Z176⟩,⟨Z1155,(R Z4971 u103 103),Z1155,Z1155⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u127 127),Z6759,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z363,(R Z4247 u79 79),(R Z7648 u88 88),Z363⟩,⟨Z1335,(R Z5228 u79 79),Z1335,Z1335⟩,⟨(R Z2160 u44 44),Z6192,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6873 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4554,Z7755,(R u16 Z570 16)⟩,⟨(R Z1462 u124 124),Z5449,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,(R Z7109 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7372 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z1001 20),Z4833,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1737,(R Z5753 u103 103),Z1737,Z1737⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6618 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4066,(R (R Z7570 u88 88) u104 104),Z247⟩,⟨(R Z1195 u88 88),(R Z4994 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6056 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,Z6801,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4356,(R Z7676 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z5250 u79 79) u103 103),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6238,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3198,(R Z6951 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4616,Z7784,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5489,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),(R Z6458 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3536,Z7168,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7499,(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4876 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u43 43),(R Z5818 u103 103),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z296,Z4106,Z7592,Z296⟩,⟨(R u20 Z1214 20),Z5019,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2035,Z6096,Z2035,Z2035⟩,⟨Z2893,(R (R Z6821 u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z471 14),Z4416,Z7693,(R u14 Z471 14)⟩,⟨Z1401,(R Z5273 u79 79),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6984 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4668,(R (R Z7817 u64 64) u104 104),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5554,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2518 113),Z6494,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7232 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7517,(R u65 Z118 65)⟩,⟨Z1121,(R Z4930 u79 79),Z1121,Z1121⟩,⟨(R u108 Z1846 108),Z5978,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2783,(R Z6723 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z347 u79 79),(R Z4211 u79 79),(R Z7629 u64 64),(R Z347 u79 79)⟩,⟨(R u93 Z1292 93),(R Z5208 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2053,(R Z6140 u104 104),Z2053,Z2053⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨(R Z511 u78 78),Z4496,(R Z7726 u64 64),(R Z511 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5308 u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨Z3351,(R Z7067 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4742,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5612,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R Z6538 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7337 u88 88),(R u65 Z23 65)⟩,⟨Z988,Z4804,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5688,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z185,(R Z4018 u103 103),Z7553,Z185⟩,⟨Z1169,Z4977,Z1169,Z1169⟩,⟨Z1943,(R Z6026 u64 64),Z1943,Z1943⟩,⟨(R (R Z2838 u103 103) u127 127),Z6770,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z367 16),Z4318,(R Z7655 u88 88),(R u16 Z367 16)⟩,⟨Z1347,(R Z5235 u79 79),Z1347,Z1347⟩,⟨(R u108 Z2176 108),(R Z6202 u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6880 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z579,Z4569,Z7760,Z579⟩,⟨(R u29 Z1469 29),(R Z5465 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6434,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3462,(R (R Z7117 u64 64) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z7390,(R u1 Z42 1)⟩,⟨(R u20 Z1005 20),Z4844,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1756,(R Z5763 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4079,(R Z7575 u88 88),(R u14 Z262 14)⟩,⟨(R Z1199 u88 88),Z5002,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨(R Z2865 u64 64),(R Z6806 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4374,(R Z7680 u88 88),(R u1 Z415 1)⟩,⟨Z1382,(R Z5256 u79 79),Z1382,Z1382⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6248 u88 88),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3207,(R Z6959 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z729 16),(R Z4631 u103 103),(R Z7790 u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z6470 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,Z7202,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R Z7503 u88 88),(R u1 Z90 1)⟩,⟨Z1091,Z4887,Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5845,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2768,Z6684,Z2768,Z2768⟩⟩,⟨⟨Z300,Z4116,(R Z7604 u64 64),Z300⟩,⟨(R u20 Z1219 20),Z5025,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2039,Z6114,Z2039,Z2039⟩,⟨(R u113 Z2939 113),(R Z6826 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,(R Z4438 u103 103),Z7701,Z488⟩,⟨Z1409,(R Z5280 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6360,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6998,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4701,(R Z7839 u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5562 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2524 49),(R Z6502 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,Z7239,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7522,(R u65 Z128 65)⟩,⟨Z1139,Z4952,Z1139,Z1139⟩,⟨(R u108 Z1853 108),Z5986,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2787,Z6735,Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4220 u79 79),(R Z7633 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1309,(R Z5212 u79 79),Z1309,Z1309⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R Z2996 u124 124),Z6850,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z536 u43 43),Z4518,(R Z7731 u64 64),(R Z536 u43 43)⟩,⟨(R u20 Z1427 20),(R Z5423 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6398 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3372,Z7086,Z3372,Z3372⟩⟩,⟨⟨(R Z931 u84 84),Z4747,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5621,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2574,Z6550,Z2574,Z2574⟩,⟨Z3649,(R Z7269 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7353,(R u65 Z27 65)⟩,⟨(R u20 Z993 20),Z4811,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6598 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z191 u84 84),Z4032,Z7558,(R Z191 u84 84)⟩,⟨Z1173,Z4982,Z1173,Z1173⟩,⟨Z1949,Z6034,Z1949,Z1949⟩,⟨Z2843,(R Z6778 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z371 16),Z4332,(R (R Z7661 u88 88) u104 104),(R u16 Z371 16)⟩,⟨Z1354,(R (R Z5239 u79 79) u103 103),Z1354,Z1354⟩,⟨Z2187,Z6214,Z2187,Z2187⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6889 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4590 u103 103),(R Z7767 u64 64),Z599⟩,⟨(R u29 Z1477 29),(R Z5473 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6442,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R Z7489 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),Z4854,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1761,Z5779,Z1761,Z1761⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z276,Z4088,(R Z7580 u104 104),Z276⟩,⟨Z1205,Z5007,Z1205,Z1205⟩,⟨Z1987,Z6078,Z1987,Z1987⟩,⟨Z2871,Z6812,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R (R Z7684 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1388,(R Z5261 u79 79),Z1388,Z1388⟩,⟨(R u108 Z2279 108),Z6260,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6973 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4643 u103 103),(R Z7805 u104 104),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1498 93),(R Z5534 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R Z6478 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,Z7210,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z7508 u88 88),(R u1 Z100 1)⟩,⟨Z1108,(R Z4922 u79 79),Z1108,Z1108⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨Z2774,Z6696,Z2774,Z2774⟩⟩,⟨⟨Z315,(R Z4200 u79 79),Z7618,Z315⟩,⟨Z1254,(R Z5032 u103 103),Z1254,Z1254⟩,⟨Z2043,(R Z6124 u88 88),Z2043,Z2043⟩,⟨(R u60 Z2950 60),(R Z6831 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z500,Z4451,(R Z7708 u104 104),Z500⟩,⟨Z1413,(R (R Z5287 u79 79) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R Z7011 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4716,(R Z7845 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5579,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6514,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,Z7245,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3946,(R Z7531 u104 104),Z141⟩,⟨(R Z1143 u88 88),Z4957,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z5994,Z1860,Z1860⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z355 16),(R Z4228 u79 79),(R Z7638 u88 88),(R u16 Z355 16)⟩,⟨Z1321,(R Z5217 u79 79),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6164,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6857 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4526,Z7738,(R u107 Z548 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5434,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2337 45),Z6406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3384,Z7093,Z3384,Z3384⟩⟩,⟨⟨Z936,(R Z4771 u79 79),Z936,Z936⟩,⟨(R u16 Z1623 16),Z5633,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2587 49),Z6560,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3675,(R Z7282 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7308 u88 88),(R u1 Z8 1)⟩,⟨Z979,(R (R Z4776 u79 79) u103 103),Z979,Z979⟩,⟨(R Z1654 u88 88),(R Z5664 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),(R Z6570 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z163,Z3992,(R Z7540 u104 104),Z163⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2810,Z6755,Z2810,Z2810⟩⟩,⟨⟨Z360,(R Z4239 u79 79),(R Z7643 u88 88),Z360⟩,⟨Z1329,(R Z5224 u79 79),Z1329,Z1329⟩,⟨(R Z2157 u44 44),Z6182,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3056 60),Z6869,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4538,(R Z7745 u104 104),(R u16 Z566 16)⟩,⟨Z1445,Z5441,Z1445,Z1445⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z7103,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7364,(R u65 Z32 65)⟩,⟨(R u20 Z998 20),Z4822,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1734,Z5733,Z1734,Z1734⟩,⟨(R Z2675 u124 124),(R Z6612 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4055 u79 79),(R Z7567 u88 88),(R u65 Z227 65)⟩,⟨Z1192,Z4989,Z1192,Z1192⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨Z2852,Z6797,Z2852,Z2852⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4340 u103 103),(R Z7673 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,(R Z5247 u79 79),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6224,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3195,Z6948,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z607 108),Z4596,(R Z7773 u104 104),(R u108 Z607 108)⟩,⟨(R u93 Z1487 93),(R Z5483 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2473 108),(R Z6452 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3528,(R Z7148 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7496,(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z4871,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1787 u43 43),Z5797,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨Z292,Z4102,Z7588,Z292⟩,⟨Z1211,Z5014,Z1211,Z1211⟩,⟨Z2032,Z6088,Z2032,Z2032⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6818 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z460 14),Z4404,(R Z7689 u104 104),(R u14 Z460 14)⟩,⟨Z1394,(R (R Z5269 u79 79) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6280,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3305,(R Z6979 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z785 16),Z4659,(R Z7810 u104 104),(R u16 Z785 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5546,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6488 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3570,Z7224,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,Z7513,(R u65 Z115 65)⟩,⟨Z1118,(R Z4927 u79 79),Z1118,Z1118⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨Z2780,Z6713,Z2780,Z2780⟩⟩,⟨⟨Z325,(R Z4207 u79 79),Z7625,Z325⟩,⟨(R u93 Z1281 93),Z5047,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,Z6134,Z2049,Z2049⟩,⟨Z2965,(R Z6840 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z508 u78 78),Z4486,(R Z7722 u64 64),(R Z508 u78 78)⟩,⟨(R u20 Z1418 20),(R Z5296 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7030 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5606,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),(R Z6532 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7254,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,Z7318,(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R Z4782 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5678,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6582,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z178,Z4004,(R Z7544 u104 104),Z178⟩,⟨Z1158,Z4972,Z1158,Z1158⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨(R Z2835 u127 127),Z6765,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4248 u79 79),(R (R Z7651 u64 64) u88 88),(R u16 Z364 16)⟩,⟨Z1336,(R Z5230 u79 79),Z1336,Z1336⟩,⟨Z2161,Z6194,Z2161,Z2161⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6874,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4556,Z7756,(R u16 Z571 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5455,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2381 u78 78),Z6428,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3456,(R (R Z7110 u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7373 u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z1002 20),Z4836,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6620 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z255 14),Z4070,(R Z7572 u88 88),(R u14 Z255 14)⟩,⟨(R Z1196 u88 88),Z4997,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z6058,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2861 u64 64),Z6803,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4362,(R (R Z7677 u64 64) u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1374,(R Z5251 u79 79),Z1374,Z1374⟩,⟨(R u107 Z2241 107),Z6240,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3199,Z6953,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4623 u103 103),Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5492,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),(R Z6460 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,(R Z7169 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4879 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z1799 107),(R Z5819 u103 103),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2757,Z6678,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u78 78),Z4107,(R Z7596 u64 64),(R Z297 u78 78)⟩,⟨Z1216,(R Z5021 u103 103),Z1216,Z1216⟩,⟨Z2036,(R Z6100 u64 64),Z2036,Z2036⟩,⟨(R u49 Z2895 49),(R Z6823 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z472 14),Z4422,(R Z7696 u64 64),(R u14 Z472 14)⟩,⟨Z1406,(R Z5275 u79 79),Z1406,Z1406⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6354 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6986,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4693,Z7833,(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1507 29),Z5555,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6496,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R Z7233 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7519,(R u65 Z125 65)⟩,⟨Z1128,(R Z4932 u79 79),Z1128,Z1128⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨Z2784,Z6726,Z2784,Z2784⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4212 u79 79),Z7630,(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1293 93),(R Z5209 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2054,Z6146,Z2054,Z2054⟩,⟨(R Z2993 u124 124),Z6845,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z512,Z4498,Z7727,Z512⟩,⟨(R u60 Z1423 60),Z5420,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨Z926,(R Z4743 u103 103),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5615,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6540 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R Z7264 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7341 u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z990 20),(R Z4805 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z6590,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4020 u103 103),Z7554,(R Z188 u84 84)⟩,⟨Z1170,Z4979,Z1170,Z1170⟩,⟨Z1945,(R Z6028 u64 64),Z1945,Z1945⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6771 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z368 16),Z4322,(R Z7656 u88 88),(R u16 Z368 16)⟩,⟨Z1348,(R Z5236 u79 79),Z1348,Z1348⟩,⟨(R u108 Z2177 108),(R Z6204 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6881,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),Z4571,Z7761,(R u16 Z582 16)⟩,⟨(R u29 Z1470 29),Z5466,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6436,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,Z7119,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z7394 u64 64),(R u1 Z43 1)⟩,⟨(R u20 Z1006 20),Z4847,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1758,(R Z5764 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2713 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z4080,(R Z7576 u88 88),Z263⟩,⟨(R u20 Z1202 20),Z5003,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1976 u104 104),Z6066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2866 u64 64),Z6807,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z421 1),Z4378,(R (R Z7681 u64 64) u88 88),(R u1 Z421 1)⟩,⟨Z1383,(R Z5258 u79 79),Z1383,Z1383⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6250,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3208,Z6965,Z3208,Z3208⟩⟩,⟨⟨(R Z750 u13 13),(R Z4632 u103 103),(R Z7796 u64 64),(R Z750 u13 13)⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z6472 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3548,(R Z7203 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7504 u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z1095,Z4894,Z1095,Z1095⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨Z2769,(R Z6688 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z308,(R Z4194 u79 79),(R Z7606 u104 104),Z308⟩,⟨(R u20 Z1220 20),Z5027,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2040,Z6118,Z2040,Z2040⟩,⟨Z2942,(R (R Z6828 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z489,Z4442,(R Z7704 u64 64),Z489⟩,⟨Z1410,(R Z5281 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6362,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3316 u124 124),(R Z7000 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4702,(R Z7841 u64 64),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1527 93),(R Z5564 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R Z6504 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3596,(R Z7240 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R Z7523 u104 104),(R u65 Z129 65)⟩,⟨Z1140,Z4953,Z1140,Z1140⟩,⟨Z1854,Z5988,Z1854,Z1854⟩,⟨(R u63 Z2789 63),(R Z6736 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4222 u79 79) u103 103),(R Z7634 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1310,(R Z5213 u79 79),Z1310,Z1310⟩,⟨(R Z2107 u43 43),Z6156,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R Z2998 u124 124),Z6851,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z541,Z4520,(R Z7733 u104 104),Z541⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5426,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2334 45),(R Z6400 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R Z7087 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z932 u84 84),Z4749,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),Z5623,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6552,Z2575,Z2575⟩,⟨Z3651,(R (R Z7271 u64 64) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7354 u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z994 20),Z4815,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5718,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2647 20),(R Z6600 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z192 u84 84),Z4034,Z7559,(R Z192 u84 84)⟩,⟨Z1174,(R Z4983 u103 103),Z1174,Z1174⟩,⟨Z1956,Z6036,Z1956,Z1956⟩,⟨Z2844,Z6793,Z2844,Z2844⟩⟩,⟨⟨Z372,Z4333,(R (R Z7662 u88 88) u104 104),Z372⟩,⟨Z1355,(R Z5240 u79 79),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6216,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6893 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4591 u103 103),(R Z7768 u64 64),(R u108 Z600 108)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5474,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6444,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,(R Z7129 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z7490,(R u65 Z63 65)⟩,⟨(R u20 Z1011 20),Z4857,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨Z2742,Z6660,Z2742,Z2742⟩⟩,⟨⟨Z277,(R Z4090 u103 103),Z7582,Z277⟩,⟨(R u20 Z1206 20),Z5008,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1996,Z6080,Z1996,Z1996⟩,⟨Z2877,Z6813,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),(R Z7685 u88 88),(R u65 Z446 65)⟩,⟨Z1389,(R Z5263 u79 79),Z1389,Z1389⟩,⟨(R u108 Z2281 108),Z6270,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6974 u88 88) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4644 u103 103),(R Z7806 u104 104),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1499 93),Z5537,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6480 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,Z7212,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R Z7509 u88 88),(R u1 Z101 1)⟩,⟨Z1111,(R Z4923 u79 79),Z1111,Z1111⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨Z2775,(R Z6700 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z320,(R Z4202 u79 79),Z7619,Z320⟩,⟨(R u29 Z1255 29),(R Z5034 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨(R u60 Z2958 60),Z6833,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z501,Z4452,(R (R Z7711 u64 64) u104 104),Z501⟩,⟨Z1414,(R (R Z5288 u79 79) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z6370 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R Z7013 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4734 u79 79),(R Z7847 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),Z5587,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z6516,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,Z7246,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3974,Z7533,(R u20 Z158 20)⟩,⟨(R Z1144 u88 88),(R Z4958 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z1864 108),Z5996,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2802 63),Z6743,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z356,(R Z4234 u79 79),(R Z7639 u88 88),Z356⟩,⟨Z1322,(R Z5218 u79 79),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u107 Z3041 107),(R Z6858 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4528,(R Z7740 u64 64),(R u107 Z554 107)⟩,⟨(R u60 Z1432 60),(R Z5435 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6408,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3385,(R Z7095 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z941 20),(R Z4772 u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1628 u64 64),Z5643,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2588 49),Z6562,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3677,Z7284,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z7309,(R u1 Z15 1)⟩,⟨Z980,(R Z4777 u79 79),Z980,Z980⟩,⟨(R Z1655 u80 80),Z5667,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R Z6572 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z172,Z3994,(R Z7541 u104 104),Z172⟩,⟨Z1149,Z4968,Z1149,Z1149⟩,⟨(R u109 Z1906 109),Z6010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,(R Z6756 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z361 16),(R Z4245 u79 79),(R (R Z7644 u88 88) u104 104),(R u16 Z361 16)⟩,⟨Z1330,(R Z5225 u79 79),Z1330,Z1330⟩,⟨(R Z2158 u44 44),(R Z6186 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3061 60),Z6870,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z567,Z4546,(R (R Z7747 u64 64) u104 104),Z567⟩,⟨Z1451,Z5445,Z1451,Z1451⟩,⟨(R u109 Z2360 109),(R Z6418 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z7106 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7369 u64 64),(R u65 Z34 65)⟩,⟨(R u20 Z999 20),Z4824,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1735,Z5743,Z1735,Z1735⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6614 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4056 u79 79),(R Z7568 u88 88),(R u65 Z233 65)⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨Z2853,(R Z6798 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4350,(R Z7674 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1360,(R Z5248 u79 79),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6230 u64 64),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3196,Z6949,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z611 108),Z4604,(R (R Z7775 u64 64) u104 104),(R u108 Z611 108)⟩,⟨(R u93 Z1488 93),(R Z5484 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6454 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3530,(R (R Z7151 u64 64) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7497,(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z4872,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1788,Z5807,Z1788,Z1788⟩,⟨Z2752,(R Z6672 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R Z294 u78 78),Z4103,(R Z7589 u104 104),(R Z294 u78 78)⟩,⟨(R u20 Z1212 20),Z5016,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2033,Z6090,Z2033,Z2033⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6819 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z465 14),Z4406,Z7691,(R u14 Z465 14)⟩,⟨Z1395,(R Z5270 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6282,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,(R (R Z6981 u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z786 16),Z4666,(R (R Z7811 u64 64) u104 104),(R u16 Z786 16)⟩,⟨(R u29 Z1504 29),Z5549,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z7229 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R Z7514 u104 104),(R u65 Z116 65)⟩,⟨Z1119,(R Z4928 u79 79),Z1119,Z1119⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨Z2781,(R Z6719 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z329,(R Z4208 u79 79),(R Z7626 u64 64),Z329⟩,⟨(R u93 Z1286 93),Z5049,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2051,Z6136,Z2051,Z2051⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨Z509,Z4494,Z7723,Z509⟩,⟨(R u60 Z1420 60),(R Z5303 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7033 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z883,Z4740,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5608,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z6534,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R Z7256 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7319 u64 64),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z4799,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6584,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z180,Z4006,(R (R Z7545 u64 64) u104 104),Z180⟩,⟨Z1161,Z4974,Z1161,Z1161⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R Z2836 u103 103),Z6768,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z365,Z4314,(R (R Z7652 u88 88) u104 104),Z365⟩,⟨Z1337,(R Z5231 u79 79),Z1337,Z1337⟩,⟨(R Z2162 u44 44),Z6196,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6876,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4560 u103 103),Z7757,(R u16 Z576 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5459,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩,⟨Z3458,(R Z7112 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R (R Z7376 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z1003 20),Z4838,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1752,Z5756,Z1752,Z1752⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6622 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4074,(R Z7573 u88 88),(R u14 Z256 14)⟩,⟨(R Z1197 u88 88),Z4998,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),Z6060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2862 u64 64),Z6804,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z406,Z4364,(R Z7678 u88 88),Z406⟩,⟨Z1375,(R Z5253 u79 79),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6242,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3205,Z6956,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4624 u103 103),(R Z7786 u64 64),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1492 93),Z5499,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2498 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3543,(R Z7171 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R Z7501 u88 88),Z87⟩,⟨(R u93 Z1082 93),(R Z4881 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u107 Z1800 107),(R Z5828 u103 103),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2763,Z6680,Z2763,Z2763⟩⟩,⟨⟨(R Z298 u78 78),Z4114,Z7599,(R Z298 u78 78)⟩,⟨Z1217,Z5022,Z1217,Z1217⟩,⟨Z2037,Z6102,Z2037,Z2037⟩,⟨(R u113 Z2921 113),(R Z6824 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4426,(R Z7697 u104 104),(R u14 Z476 14)⟩,⟨Z1407,(R (R Z5277 u79 79) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z6356 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6987,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4694,Z7835,(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5559 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7234 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7520,(R u65 Z126 65)⟩,⟨Z1131,(R Z4933 u79 79),Z1131,Z1131⟩,⟨Z1848,(R Z5982 u88 88),Z1848,Z1848⟩,⟨Z2785,(R Z6730 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z349 u103 103),(R Z4214 u79 79),(R Z7631 u64 64),(R Z349 u103 103)⟩,⟨Z1304,(R Z5210 u79 79),Z1304,Z1304⟩,⟨Z2055,Z6148,Z2055,Z2055⟩,⟨(R Z2994 u124 124),(R Z6847 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z518,Z4506,(R Z7729 u64 64),Z518⟩,⟨(R u20 Z1424 20),Z5421,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2331 45),Z6394,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,(R Z7083 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z927,Z4744,Z927,Z927⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5618,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3645,(R Z7266 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R Z7342 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z991 20),Z4808,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨Z189,Z4024,Z7555,Z189⟩,⟨Z1171,Z4980,Z1171,Z1171⟩,⟨Z1946,Z6030,Z1946,Z1946⟩,⟨Z2840,Z6773,Z2840,Z2840⟩⟩,⟨⟨Z369,Z4326,(R Z7658 u88 88),Z369⟩,⟨Z1349,(R Z5237 u79 79),Z1349,Z1349⟩,⟨(R u108 Z2178 108),Z6210,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,Z4572,(R Z7762 u64 64),Z593⟩,⟨(R u29 Z1473 29),Z5468,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6438,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3489,(R Z7120 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7396 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z1007 20),(R Z4851 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1759,(R Z5766 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2719 113),Z6654,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4084,(R (R Z7577 u64 64) u88 88),(R u14 Z267 14)⟩,⟨Z1203,(R Z5004 u103 103),Z1203,Z1203⟩,⟨Z1983,(R Z6070 u104 104),Z1983,Z1983⟩,⟨Z2867,Z6809,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R Z7682 u88 88),(R u65 Z434 65)⟩,⟨Z1384,(R Z5259 u79 79),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6254,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3209,(R Z6971 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4634 u103 103),(R Z7803 u104 104),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1496 93),(R Z5524 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6474 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,(R Z7207 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7506 u88 88),(R u1 Z92 1)⟩,⟨Z1096,Z4896,Z1096,Z1096⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨Z2772,Z6690,Z2772,Z2772⟩⟩,⟨⟨Z309,(R Z4198 u79 79),(R Z7607 u104 104),Z309⟩,⟨Z1221,(R Z5029 u103 103),Z1221,Z1221⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨Z2946,Z6829,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4444,(R Z7706 u104 104),Z495⟩,⟨Z1411,(R Z5283 u79 79),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6364,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z797 16),Z4704,(R Z7842 u64 64),(R u16 Z797 16)⟩,⟨(R u93 Z1528 93),Z5567,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z7525,(R u65 Z130 65)⟩,⟨Z1141,Z4955,Z1141,Z1141⟩,⟨(R u108 Z1858 108),Z5990,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2795 63),Z6737,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z353,(R (R Z4224 u79 79) u103 103),(R (R Z7635 u88 88) u104 104),Z353⟩,⟨Z1315,(R (R Z5214 u79 79) u103 103),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6158,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2999,Z6853,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R Z4522 u103 103),Z7735,(R u107 Z542 107)⟩,⟨(R u60 Z1429 60),Z5432,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2335 45),(R Z6402 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩,⟨⟨(R Z933 u84 84),(R Z4769 u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5627 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),Z6554,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3671,Z7279,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,Z7356,(R u65 Z29 65)⟩,⟨(R u20 Z995 20),(R Z4818 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6606 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z193 u84 84),Z4042,Z7564,(R Z193 u84 84)⟩,⟨Z1186,Z4984,Z1186,Z1186⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨Z2846,(R Z6794 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z373 16),Z4334,(R (R Z7663 u88 88) u104 104),(R u16 Z373 16)⟩,⟨Z1356,(R Z5242 u79 79),Z1356,Z1356⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6218,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6900 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4592 u103 103),(R Z7770 u104 104),(R u108 Z601 108)⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩,⟨Z3509,(R Z7136 u64 64),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,Z7492,(R u65 Z64 65)⟩,⟨(R u20 Z1015 20),Z4859,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1763,(R Z5791 u103 103),Z1763,Z1763⟩,⟨Z2744,Z6662,Z2744,Z2744⟩⟩,⟨⟨Z285,(R Z4091 u103 103),Z7583,Z285⟩,⟨(R u20 Z1207 20),Z5010,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1998,Z6082,Z1998,Z1998⟩,⟨(R Z2887 u104 104),Z6815,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4392 u103 103),(R (R Z7686 u64 64) u88 88),(R u65 Z452 65)⟩,⟨Z1390,(R Z5264 u79 79),Z1390,Z1390⟩,⟨(R u108 Z2283 108),Z6272,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6976 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z782 16),Z4654,(R (R Z7807 u64 64) u104 104),(R u16 Z782 16)⟩,⟨Z1500,Z5538,Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z6482 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R Z7214 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R Z7510 u88 88),(R u1 Z102 1)⟩,⟨Z1114,(R Z4924 u79 79),Z1114,Z1114⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,⟨Z2776,(R Z6708 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z321,(R Z4203 u79 79),Z7620,Z321⟩,⟨(R u29 Z1261 29),Z5037,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z6128,Z2045,Z2045⟩,⟨(R u60 Z2959 60),Z6834,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4454,Z7718,Z505⟩,⟨(R u20 Z1415 20),(R (R Z5290 u79 79) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2322 109),(R Z6372 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,(R (R Z7015 u64 64) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4736,(R Z7848 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5591,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7248,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,(R Z3982 u79 79),Z7534,Z159⟩,⟨(R Z1145 u88 88),Z4959,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1867 u104 104),(R Z5998 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2804 63),(R Z6747 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z357,(R Z4235 u79 79),(R Z7640 u88 88),Z357⟩,⟨Z1323,(R Z5220 u79 79),Z1323,Z1323⟩,⟨Z2136,Z6170,Z2136,Z2136⟩,⟨(R u107 Z3045 107),(R Z6859 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4534,(R Z7742 u104 104),(R u107 Z558 107)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5436,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6410,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3422,Z7098,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z944 20),(R Z4773 u79 79),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3680,Z7285,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
