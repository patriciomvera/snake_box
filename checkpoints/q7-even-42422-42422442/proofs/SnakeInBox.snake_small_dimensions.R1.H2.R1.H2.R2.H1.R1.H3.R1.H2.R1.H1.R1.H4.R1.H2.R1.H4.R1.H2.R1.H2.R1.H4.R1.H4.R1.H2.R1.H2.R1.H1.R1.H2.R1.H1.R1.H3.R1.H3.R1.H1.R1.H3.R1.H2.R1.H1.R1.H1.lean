import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864777994370547742) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 918833285265195060) (lf 13758980235) (lf 13758980235)) (node (lf 7584211053) (lf 134149546344456) (lf 7584211053) (lf 7584211053))) (node (node (lf 1188989885655097348) (lf 878307492533633076) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 1080969471202017344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 6789140491931134230550) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46732801122323) (lf 1008923970718318659) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719513) (lf 6641611587432091074604) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490649) (lf 138003205914632) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565))) (node (node (lf 119309428007063) (lf 8855247886883911794712) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441922744) (lf 810743596075876398) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 13153894427) (lf 16577847527) (lf 16577847527)) (node (lf 3342691) (lf 134156257230956) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1089541) (lf 13087637548) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 7084360459103108497438) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 963869284625989684) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 107214598209590) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 109959484915784) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 17181098006) (lf 3350935) (lf 3350935))) (node (node (lf 47830836371463) (lf 711652309645639704) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1130504671472320532) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 17181229094) (lf 3195205) (lf 3195205))) (node (node (lf 120958896734348) (lf 8265006119719660945432) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115943859833552900) (lf 7896071250339426730030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582792) (lf 16846258284) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424633) (lf 1108019663248212084) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 7379562407478526738462) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 8855337975369133785142) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 17181032462) (lf 974963) (lf 974963))) (node (node (lf 13758734477) (lf 105561438314560) (lf 13758734477) (lf 13758734477)) (node (lf 93696104703966975552176150) (lf 112163071557696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 8855401037858544992332) (lf 2056395) (lf 2056395)) (node (lf 3326223) (lf 1062950674377408544) (lf 3326223) (lf 3326223))) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 8265006130714777223212) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 2056224) (lf 7852630117) (lf 7852630117)) (node (lf 3490125) (lf 1098997068683182136) (lf 3490125) (lf 3490125))) (node (node (lf 1297089471455674392) (lf 963853888912998424) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1035945575462789314) (lf 1008901980485697582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129722466349) (lf 1130538762775740532) (lf 62129722466349) (lf 62129722466349)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 1008900880973979692) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667130412) (lf 8265060166213724373022) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 47834326425623) (lf 7527172407557188288576) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 8707691946493453205524) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9530605704) (lf 1080976068271767619) (lf 9530605704) (lf 9530605704)) (node (lf 9076653869361651826838) (lf 131955086458956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 131949717749844) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 2097184) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768329) (lf 7379481339386699038744) (lf 18143619768329) (lf 18143619768329)) (node (lf 516143) (lf 1008900880974069804) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 1130531060825522212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359067) (lf 129755660517446) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631049378) (lf 105563719991326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502125705) (lf 8264961099116549947444) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210991) (lf 90169080578056) (lf 7584210991) (lf 7584210991)) (lf 83568118751256)))) (node (node (node (node (lf 1138821) (lf 918841536971112478) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 8855355988668131672116) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363565) (lf 8707908112678497615880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268778629) (lf 98961281540148) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593222676) (lf 112161729380396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 1080969471202066496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720439936224313406) (lf 9076545764274534137878) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99516071190675) (lf 123153624596547) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 783720898799976492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589668572) (lf 1130537656016338952) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309881) (lf 130852890460196) (lf 3309881) (lf 3309881))) (node (node (lf 119309428007049) (lf 7527091320773662916632) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1130531062973005892) (lf 16577781927) (lf 16577781927)) (node (lf 3309929) (lf 17181818990) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 810734799982854174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 7379562420672666271798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679221) (lf 17181016076) (lf 7852679221) (lf 7852679221))) (node (node (lf 11610988683) (lf 100066497888310) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 8265105225299742343240) (lf 778267) (lf 778267)) (node (lf 3383707) (lf 8707908120375079010326) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 711652312329994264) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 16845553686) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 107764488110136) (lf 3211591) (lf 3211591))) (node (node (lf 86441664369572614550798358) (lf 900803493592891416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026930679425286276) (lf 7527172397661583638574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 16846340214) (lf 7315742795) (lf 7315742795)) (node (lf 3375485) (lf 1153052362060709992) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 1597564) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 7896071241543333707806) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 7896125297933001785398) (lf 64327135158341) (lf 64327135158341)) (node (lf 974903) (lf 82473304375316) (lf 974903) (lf 974903))) (node (node (lf 43433863667727) (lf 109964249645128) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1080976069077368908) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 13153894432) (lf 3408153) (lf 3408153))) (node (node (lf 118209782210711) (lf 6715389545532692463640) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 900814488709169196) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 130849265942555) (lf 7852564517) (lf 7852564517)) (node (lf 3539279) (lf 1153056756886061112) (lf 3539279) (lf 3539279))) (node (node (lf 417827) (lf 1080947480969510936) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 1080959575597416494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873069) (lf 8707529810309797806088) (lf 132507057873069) (lf 132507057873069)) (lf 878288798956634136))) (node (node (node (lf 11208351879) (lf 107213927448620) (lf 11208351879) (lf 11208351879)) (node (lf 167133284139052) (lf 963857187447881758) (lf 167133284139052) (lf 167133284139052)) (node (lf 12618104422856248672326) (lf 8265042170506912530496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986815033) (lf 14496727060) (lf 7986815033) (lf 7986815033))) (node (node (lf 1163400) (lf 5637783619) (lf 1163400) (lf 1163400)) (node (lf 31339772813337) (lf 15033172046) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 1130480481410842632) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 17181638688) (lf 3211559) (lf 3211559))) (node (node (lf 31338296188949) (lf 7895990173451506008088) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953575583) (lf 1080958476085788716) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 1130538757407031332) (lf 7047274567) (lf 7047274567)) (node (lf 3490139) (lf 9076897071433748742214) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 10603888670) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 7527136372163099492404) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 101164197019656) (lf 7449731119) (lf 7449731119)) (lf 963877532842246168)))) (node (node (node (node (lf 1204359) (lf 963857187447791646) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7527055295275178770462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052438445024641036) (lf 1080962874132250676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140753663541484) (lf 738667307118886924) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1138699) (lf 963869282075697204) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441666201) (lf 963875881695756352) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248813248) (lf 9002839852772854530070) (lf 17248813248) (lf 17248813248))) (node (node (lf 12147925125) (lf 6346391613663047041048) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 783720901484331052) (lf 516157) (lf 516157)) (node (lf 827459) (lf 16845471756) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 1062968270321975332) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667656) (lf 8264961083723387158552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1663171) (lf 819750795330633774) (lf 1663171) (lf 1663171)) (node (lf 7047258185) (lf 140750642249755) (lf 7047258185) (lf 7047258185)) (node (lf 3211631) (lf 1071984269159415912) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 7896071254737473241142) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 90169483231246) (lf 7852433461) (lf 7852433461))) (node (node (lf 1155205) (lf 918839882200670272) (lf 1155205) (lf 1155205)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1080973870054113352) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 1153056754604359702) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 7896026213243641315372) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 137999715434528) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 127555697705016) (lf 3342663) (lf 3342663))) (node (node (lf 122056462221454) (lf 900803496679899160) (lf 122056462221454) (lf 122056462221454)) (node (lf 43435608825863) (lf 8855337970971087274030) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 17181925592) (lf 16040943819) (lf 16040943819)) (node (lf 3473789) (lf 1153055660864077932) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4764803079) (lf 878307491996762156) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 7527172388865490616350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879364) (lf 963870381587415094) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 65428660084791) (lf 118757188173844) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745222795) (lf 109959484866627) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 13422461000) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369933) (lf 1080981565829988430) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 118760543928352) (lf 3408159) (lf 3408159))) (node (node (lf 7896026205551489900690) (lf 774702704428941336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592311) (lf 900814491796176940) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 17180131355) (lf 15638241477) (lf 15638241477)) (node (lf 3424597) (lf 127556503011396) (lf 3424597) (lf 3424597))) (node (node (lf 1466531) (lf 963853891463200792) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152652) (lf 8707538817509052563464) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 774702703288090648))) (node (node (node (lf 13356032135) (lf 95663149309998) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1080950779504394270) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 918839882737614912) (lf 135804250415315) (lf 135804250415315)) (node (lf 206715971502136) (lf 134150351650836) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5570224147) (lf 123151745400899) (lf 5570224147) (lf 5570224147)) (node (lf 3825655833) (lf 16107044948) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 140753461166112) (lf 3326247) (lf 3326247))) (node (node (lf 10330428896601853558792) (lf 6715425574329711493144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 963864886579478572) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 16376332404) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360903) (lf 10604216350) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957436268774) (lf 107761266884616) (lf 131957436268774) (lf 131957436268774)) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 89620801880094) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 8264925058224903012382) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871693) (lf 1080962874132299828) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 98966986260532) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687640) (lf 8265060189303468556360) (lf 123159866687640) (lf 123159866687640)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075))) (node (node (lf 17044108140551) (lf 7084261376612771282968) (lf 17044108140551) (lf 17044108140551)) (node (lf 516123) (lf 7527082324569524437036) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 137998239006734) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 14496874534) (lf 3506497) (lf 3506497))) (node (node (lf 12617678988) (lf 7527136356769936703512) (lf 12617678988) (lf 12617678988)) (node (lf 55531042086981) (lf 7379562416274619760686) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 1130533262130511942) (lf 132506789388489) (lf 132506789388489)) (node (lf 3482023) (lf 1099008065946943596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1335380) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 819741999237611550) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 900819986267308086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443654324) (lf 107761669537806) (lf 16443654324) (lf 16443654324))) (node (node (lf 1679501) (lf 107215269298240) (lf 1679501) (lf 1679501)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1008918473160163404) (lf 1827019) (lf 1827019)) (node (lf 3522827) (lf 11140382752) (lf 3522827) (lf 3522827))) (node (node (lf 100615582834823) (lf 10201186328) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 138001863180320) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 135252279214136) (lf 3375437) (lf 3375437))) (node (node (lf 53328528793625) (lf 8265060162915189489688) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768159698950) (lf 7896125293534955274286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478797) (lf 1071986461069115419) (lf 68726792478797) (lf 68726792478797)) (lf 3383707))) (node (node (node (lf 2617434119) (lf 94563235029036) (lf 2617434119) (lf 2617434119)) (node (lf 7583686701) (lf 900806795214782494) (lf 7583686701) (lf 7583686701)) (node (lf 102762974726246480931749908) (lf 100063880314934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928259798) (lf 90169885884436) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 96217938911371) (lf 112163272949836) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 13422788680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1080981565829988436) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 15838576672) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 774702707113295896) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1130511269615927332) (lf 15906676901) (lf 15906676901)) (node (lf 3408215) (lf 17181474884) (lf 3408215) (lf 3408215))) (node (node (lf 10773348927598900822020) (lf 94568603549726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502125765) (lf 7527091336166825705524) (lf 119310502125765) (lf 119310502125765)) (node (lf 1067481769849749676) (lf 1062924286098145288) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 878307490654584856))) (node (node (node (lf 9740205143286557491204) (lf 95665833492515) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 963857189998084126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 918839885421969472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037500) (lf 8707908119275567382548) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013723795) (lf 123151745450051) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 14362312790) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348640) (lf 891787497707888648) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244337) (lf 101166076067876) (lf 3244337) (lf 3244337))) (node (node (lf 101715094462613) (lf 810731501045317656) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197728441) (lf 7084360467899201519662) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463)) (node (lf 3539297) (lf 134155988795496) (lf 3539297) (lf 3539297))) (node (node (lf 1035923583015338118) (lf 7379472335485979164702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181279307) (lf 900818887158333492) (lf 7181279307) (lf 7181279307)) (node (lf 131957436235950) (lf 14496628744) (lf 131957436235950) (lf 131957436235950)) (lf 878297595452440606))))) (node (node (node (node (node (lf 155659) (lf 878307491057238046) (lf 155659) (lf 155659)) (node (lf 3020251147) (lf 8264916051025648255006) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 918833285667848244) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211049) (lf 135249057988616) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268778631) (lf 900818886352986164) (lf 10268778631) (lf 10268778631)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 105561438404672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652350) (lf 90170020102166) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801155093) (lf 117656066375747) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 6715398563727063498796) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474265) (lf 1130531058946473992) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 14496858148) (lf 3359031) (lf 3359031))) (node (node (lf 101715094446217) (lf 810731504132325400) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441906360) (lf 7896017207143898185774) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047)) (node (lf 3178857) (lf 135255768875116) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 11678277678) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7379508364282998194206) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 8855446060660679245876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 107761535320076) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217674763) (lf 963870381587324982) (lf 42334217674763) (lf 42334217674763)) (node (lf 9002857885867424759972) (lf 109963242962996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761883) (lf 1008916274136907848) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 1071975468637208598) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 16845537300) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 1071975469710950438) (lf 3293509) (lf 3293509))) (node (node (lf 1302559) (lf 8855301930079440338968) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 8265006131814288850990) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131957033566408) (lf 15972810779) (lf 131957033566408) (lf 131957033566408)) (node (lf 3449251) (lf 140753864687732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 7527136360068471586846) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 900819989354315830) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 1071975468100337678) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 107215269625920) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 12885540928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967398977738) (lf 963882478765523020) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195157) (lf 1098979471933243424) (lf 3195157) (lf 3195157))) (node (node (lf 118209782145171) (lf 10201563160) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 14495776795) (lf 7315693637) (lf 7315693637)) (node (lf 3359055) (lf 1108004267937939512) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 83571205849112) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 95665833754670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792233005) (lf 8707493781512778776584) (lf 68726792233005) (lf 68726792233005)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 1080971124496269356) (lf 11208302727) (lf 11208302727)) (node (lf 167133283991596) (lf 8855355976573503766558) (lf 167133283991596) (lf 167133283991596)) (node (lf 65426781003799) (lf 900825483825446976) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 9002839851673342902292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9530605704) (lf 1080976073842098252) (lf 9530605704) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 13691224140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054863) (lf 1008923972597448790) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 127557845188640) (lf 3309861) (lf 3309861))) (node (node (lf 31338296188951) (lf 7527055291976643887128) (lf 31338296188951) (lf 31338296188951)) (node (lf 516127) (lf 94566322126892) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 1130533259848810532) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 134153707094086) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 109961766567966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 8855256909476329340980) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 8707601867903835865096) (lf 7449960527) (lf 7449960527)) (lf 107212584894488)))) (node (node (node (node (lf 1204357) (lf 107212987547678) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 6715398556030482104350) (lf 15772000427) (lf 15772000427)) (node (lf 51132458639373) (lf 918833288352202804) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363561) (lf 9003056017858387312648) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13490004101) (lf 107214463942708) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 123156845821996) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 105561438453824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419248833) (lf 101165136543766) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12147925139) (lf 131949717749827) (lf 12147925139) (lf 12147925139)) (node (lf 101717040857240) (lf 7895990184446622285868) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668568) (lf 1130538755527983112) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359035) (lf 134151425392676) (lf 3359035) (lf 3359035))) (node (node (lf 828746454143238280) (lf 819738700300075032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 7379517380278345973806) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959)) (node (lf 3342697) (lf 17181868148) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 13087719478) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 8264952079822667284510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 7527136373262611120182) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329415253) (lf 1062968268711362572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758472331) (lf 100063880175670) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 8855401035659521736776) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 9003074039953478221846) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 94568200896536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 7527091331768779194412) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1130533258909286422) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 108863999754296) (lf 3227975) (lf 3227975))) (node (node (lf 86441664369572614550798350) (lf 900803493995544600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026932878448541828) (lf 900815588220796974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 2097179) (lf 7315742763) (lf 7315742763)) (node (lf 3391869) (lf 1153055660595642472) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006706695) (lf 783720897659125804) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 8265006123018195828766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 8265060179407863906358) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 8707538824106122330132) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448981879698046982) (lf 109964249694280) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402717) (lf 117653516222542) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 118760409694240) (lf 3424537) (lf 3424537))) (node (node (lf 118209782145159) (lf 7084324427007554584600) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548469) (lf 900814489111822380) (lf 1548469) (lf 1548469)) (node (lf 6778560549) (lf 138004682096672) (lf 6778560549) (lf 6778560549)) (node (lf 3293523) (lf 108864805060676) (lf 3293523) (lf 3293523))) (node (node (lf 1351843) (lf 83571205898264) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 95665833803822) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 9002677715489687502856) (lf 132507057823949) (lf 132507057823949)) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 810743594935025710) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1008893184392675358) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 8855337980866691924032) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 127553281785876) (lf 7852597305) (lf 7852597305))) (node (node (lf 1147016) (lf 13086916686) (lf 1147016) (lf 1147016)) (node (lf 3825655861) (lf 16107044942) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 1130481580922486792) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 140753058463776) (lf 3227943) (lf 3227943))) (node (node (lf 31337759285257) (lf 8264925054926368129048) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 94566322176044) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 15571026024) (lf 3539291) (lf 3539291))) (node (node (lf 10847144907794593103878) (lf 117658348077086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906121) (lf 864790089736650804) (lf 128107668906121) (lf 128107668906121)) (node (lf 110620845065368920025317422) (lf 972878683709046792) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008889885857701912)))) (node (node (node (node (lf 1335431) (lf 963877533244899358) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 783713201815928862) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 98964368638004) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140753663541480) (lf 118756651302924) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1006739467) (lf 963877534721294388) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 105564793733166) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622395033) (lf 1008911877969543232) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 107762206408726) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 810731505810817156) (lf 6420178589958019465240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499763) (lf 6715425585324827770924) (lf 499763) (lf 499763)) (node (lf 827427) (lf 1130531059214909452) (lf 827427) (lf 827427)) (node (lf 3375425) (lf 8707908128071660404772) (lf 3375425) (lf 3375425))) (node (node (lf 972878684850651272) (lf 8855256894083166552088) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 16845946950) (lf 7584161865) (lf 7584161865)) (node (lf 3244399) (lf 1099005866923688040) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (node (lf 3154436111) (lf 7379517371482252951582) (lf 3154436111) (lf 3154436111)) (node (lf 12322920488879339946054) (lf 8265006136212335362102) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727329169461) (lf 91268994875406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 918841539252813888) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 963882476215320652) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 11006148640) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301511) (lf 105563317338136) (lf 87421443301511) (lf 87421443301511)) (node (lf 1126004373065187498) (lf 8264961094718503436332) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 137999849668640) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 129754720993336) (lf 3375433) (lf 3375433))) (node (node (lf 122058542669974) (lf 918817892102406168) (lf 122058542669974) (lf 122058542669974)) (node (lf 98530627489893313900199942) (lf 900815591307804718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 9076897093423981297774) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1543626759) (lf 900827139401121836) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 900806792530427934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200348022960848916) (lf 1008906378532208694) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1062930883167911956) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671480967) (lf 109964250021960) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 117661166649416) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305037) (lf 117656066375758) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 140750776483872) (lf 3440927) (lf 3440927))) (node (node (lf 7896026202252887867526) (lf 7895981166252251250712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592303) (lf 918828887218683948) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 17181925408) (lf 15638241445) (lf 15638241445)) (node (lf 3473749) (lf 129755526299716) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1008901982364893230) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152620) (lf 9002686722688942260232) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878296495538143256))) (node (node (node (lf 7305658333200028598407) (lf 963865983540813870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 86869740781598) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 7896125303430559924288) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 135249863294996) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 8322138179) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 1015892) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 140753863868448) (lf 3457327) (lf 3457327))) (node (node (lf 10330428900450345598984) (lf 7084360455804573614104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543137) (lf 8855446056262632734764) (lf 4362543137) (lf 4362543137)) (node (lf 7986798663) (lf 1130511270958104632) (lf 7986798663) (lf 7986798663)) (node (lf 3440993) (lf 16510550134) (lf 3440993) (lf 3440993))) (node (node (lf 127005875364007) (lf 6641602572536254922782) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258696) (lf 8855301945472603127860) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080995317913796782) (lf 8707745983091911983112) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 86869740642334) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 8855220868584682405918) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 98964368687156) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 972867688861040652) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 98964368547892) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 8855355999663247949896) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 129752439291926) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 7379409281792660979736) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 810742496161595436) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 16845488142) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 129753513033766) (lf 3522881) (lf 3522881))) (node (node (lf 14765162636) (lf 864774696573861912) (lf 14765162636) (lf 14765162636)) (node (lf 46734412128261) (lf 7527136368864564609070) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080992019110461640) (lf 1130534361642156102) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3252619) (lf 140753327816812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1597524) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 7896026205547059920926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 900819986669961270) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 14496677902) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13758734477) (lf 963875879145463872) (lf 13758734477) (lf 13758734477)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 1080976068271833164) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 891813885987192864) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879239) (lf 10201235480) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 864785691690139692) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 108856349032475) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 17181376568) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293663) (lf 8855355973274968883224) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023060679) (lf 918829989817319470) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478765) (lf 1130534364192292972) (lf 68726792478765) (lf 68726792478765)) (lf 3408255))) (node (node (node (lf 4764917767) (lf 94563637682220) (lf 4764917767) (lf 4764917767)) (node (lf 7583834159) (lf 918821190637289502) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509764628) (lf 8265105215404137693238) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259766) (lf 91269397528596) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 96217938911367) (lf 963882476215304259) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 13690896460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 117656066375764) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 15972810784) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 6641611576436974796824) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309023) (lf 918828890305691692) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1130512369127571492) (lf 16443547845) (lf 16443547845)) (node (lf 3424599) (lf 1153055658179723332) (lf 3424599) (lf 3424599))) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 819754093462863924) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994217999302828) (lf 1098953083653980168) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 900827138058944536))) (node (node (node (lf 1188989884648439812) (lf 95668451377198) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482805) (lf 1008893186271871006) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 105558754050112) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585662906428) (lf 10066591766) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14161207443) (lf 131948912214083) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617616408) (lf 131956428636256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1585320401457348640) (lf 1130512367248523272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309873) (lf 972878685588095012) (lf 3309873) (lf 3309873))) (node (node (lf 119307280507029) (lf 810731501447970840) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115624304824) (lf 7379508373079091216430) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375)) (node (lf 3162467) (lf 135255500439656) (lf 3162467) (lf 3162467))) (node (node (lf 1035927981061849222) (lf 7527046288075924013086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996939) (lf 8265042163909842763828) (lf 5167996939) (lf 5167996939)) (node (lf 131407344877742) (lf 127552476479496) (lf 131407344877742) (lf 131407344877742)) (lf 810734798842003486))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827138461597726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 8855211861385427648542) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 17180983304) (lf 7584194665) (lf 7584194665))) (node (node (lf 13490004103) (lf 900827139937992756) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 963875879145603136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 9002749780780306956310) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10182836929063844724740) (lf 117660831416406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864792845495992472) (lf 7084333445201925619756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 1130533257969762312) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424567) (lf 127554355527716) (lf 3424567) (lf 3424567))) (node (node (lf 119307280490633) (lf 7084369463003828371480) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 8855247898978539700270) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 118760409694235) (lf 16040911015) (lf 16040911015)) (node (lf 3211625) (lf 17181802604) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 7527082316872943042590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 1008905280899776564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 14496661516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1207006482449645572) (lf 963877534855512118) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9002857885867424759956) (lf 12080234548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 1080973869248577608) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 1098997066401480726) (lf 3482023) (lf 3482023))) (node (node (lf 84022336846697872777953286) (lf 8264852997332330070040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2056381) (lf 810742499248603180) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 8707908129171172032550) (lf 3342661) (lf 3342661))) (node (node (lf 18144022421519) (lf 864774699660869656) (lf 18144022421519) (lf 18144022421519)) (node (lf 918844288368394372) (lf 8855301942174068244526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 16846274670) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 140753998905462) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 105015105872015) (lf 864777995108745246) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 918834384776822838) (lf 16309182611) (lf 16309182611)) (node (lf 974951) (lf 1098997065864609806) (lf 974951) (lf 974951))) (node (node (lf 25840603750411) (lf 918844280247222339) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107957927) (lf 12885590080) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 8855446073854818779212) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 140749836845088) (lf 3162391) (lf 3162391))) (node (node (lf 100615985488007) (lf 6420241640352802766872) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 864785694777147436) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 138004279394336) (lf 7315693605) (lf 7315693605)) (node (lf 3408207) (lf 1153049060304551992) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 963853888913047576) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 963865983540953134) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 81372987424776) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13086916643))) (node (node (node (lf 13355786375) (lf 94568939749420) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667130412) (lf 918821193724297246) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 52232641372183) (lf 900825484228100160) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913385) (lf 107762072190996) (lf 7986913385) (lf 7986913385))) (node (node (lf 9530605704) (lf 112158508154947) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 688206) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1080981566635507798) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 130856380121120) (lf 3326245) (lf 3326245))) (node (node (lf 31337759301641) (lf 783709903281045528) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 963864884029325356) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167)) (node (lf 3440987) (lf 135253218738246) (lf 3440987) (lf 3440987))) (node (node (lf 1026919682161262724) (lf 112160789856286) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 819754096549871668) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076637231) (lf 91268592222216) (lf 61030076637231) (lf 61030076637231)) (lf 83568521404440)))) (node (node (node (node (lf 1597573) (lf 86867056287774) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 963869282075787316) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 9003074032256896827400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13490135177) (lf 98961684193332) (lf 13490135177) (lf 13490135177)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 8265105220901695832128) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944352) (lf 972878684648570902) (lf 17248944352) (lf 17248944352))) (node (node (lf 10268876933) (lf 131954482577520) (lf 10268876933) (lf 10268876933)) (node (lf 105565532897432) (lf 8264925065921484406828) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589652184) (lf 1130493675819008012) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391803) (lf 135250937036836) (lf 3391803) (lf 3391803))) (node (node (lf 972861642219094152) (lf 819738700702728216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 7527091332868290822190) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195245) (lf 17181884534) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 8855247890182446678046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556295) (lf 864791189248278582) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 8707908114877520871436) (lf 8389566549) (lf 8389566549))) (node (node (lf 11610988683) (lf 107214598537270) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 12080611380) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 8855446071655795523656) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 9003083047152732979222) (lf 3211529) (lf 3211529))) (node (node (lf 87421443301523) (lf 95667712540696) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 819749695416352812) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1130534358420930582) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 972886383511781432) (lf 3260743) (lf 3260743))) (node (node (lf 86441664369572064459407374) (lf 8265042148516679974936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 900815588623450158) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 2097403) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 1153056760107286632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 810742495423397932) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 8855301933377975222302) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 8855355989767643299894) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 9002686729286012026900) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961593105864873598982) (lf 963880284506996808) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107859607) (lf 12885917760) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 123151745450062) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 140750642249760) (lf 3490073) (lf 3490073))) (node (node (lf 6715326495144419672198) (lf 7527046284777389129752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548461) (lf 8265042159511796252716) (lf 1548461) (lf 1548461)) (node (lf 15906709733) (lf 138005084799008) (lf 15906709733) (lf 15906709733)) (node (lf 3375445) (lf 9002902928456405270596) (lf 3375445) (lf 3375445))) (node (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 8855401021365870575662) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 6789077433839769534472) (lf 132507057823917) (lf 132507057823917)) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 900827139535339566) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 1080950779504345118) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 900825486912454720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 129752305074196) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1204243) (lf 117653516173379) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1015886) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 1130485978969063432) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 1099008059235991584) (lf 3260711) (lf 3260711))) (node (node (lf 31338296188937) (lf 8855220865286147522584) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 16845684774) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 15839461484) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 123155906297886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044953874296258756) (lf 864790090139303988) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192090799) (lf 8707691939896383438856) (lf 132507192090799) (lf 132507192090799)) (lf 83571205759000)))) (node (node (node (node (lf 1597575) (lf 1008893184392585246) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 783713202218582046) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939107644646129676) (lf 963869282075836468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753663525096) (lf 1062926485121400844) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 80396297311661228071944203) (lf 1008905279020367907) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702859493557) (lf 109962840309806) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687688) (lf 1080969472007602240) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 108861718052886) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1237015) (lf 6641539518842936737816) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 7084360466799689891884) (lf 499739) (lf 499739)) (node (lf 843811) (lf 1130533258238197772) (lf 843811) (lf 843811)) (node (lf 3408193) (lf 9076897052742051069988) (lf 3408193) (lf 3408193))) (node (node (lf 253979) (lf 819738703387082776) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 118760543928347) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3285391) (lf 1108013066178445416) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 13691543628) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 7527091324072197799966) (lf 7449468967) (lf 7449468967)) (node (lf 12322848423038629232654) (lf 864791192335286326) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443654372) (lf 972868788506902542) (lf 16443654372) (lf 16443654372))) (node (node (lf 13758472325) (lf 107215269249088) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 12214501430) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 112158508171340) (lf 2056413) (lf 2056413)) (node (lf 3391755) (lf 118758261948448) (lf 3391755) (lf 3391755))) (node (node (lf 100615985504407) (lf 109961363914776) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 819749698503360556) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 138001057775648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424585) (lf 130854232637496) (lf 3424585) (lf 3424585))) (node (node (lf 122058542669966) (lf 918817892505059352) (lf 122058542669966) (lf 122058542669966)) (node (lf 98531217785703672605851654) (lf 918829986730311726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712141) (lf 1130534363923857512) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539325) (lf 1153056760912593012) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617368583) (lf 918828887084392492) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 8265042151815214858270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 100063880265782) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805995245751) (lf 140747420729364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745222791) (lf 112155421147171) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843421) (lf 1080987063388209230) (lf 1843421) (lf 1843421)) (node (lf 3490079) (lf 1769504) (lf 3490079) (lf 3490079))) (node (node (lf 7896026205551489900678) (lf 8264916047727113371672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592287) (lf 918828887621337132) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1130494776941264932) (lf 16443613413) (lf 16443613413)) (node (lf 3490133) (lf 134153572876356) (lf 3490133) (lf 3490133))) (node (node (lf 10773348927599370608674) (lf 1008889887736987672) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1477237857281687620) (lf 1080959576402952238) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8855504637150434525356) (lf 9127067656) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783709902542848024))) (node (node (node (lf 1122313) (lf 963877534318641198) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8265105202209998159902) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 8265060184905422045248) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 17181081620) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 117653516222531) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 123159664394326) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 882780298318929928) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 140753998102560) (lf 3178801) (lf 3178801))) (node (node (lf 10330428900450345582600) (lf 7379508360984463310872) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806208975238779568160) (lf 1008900882853265452) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 1130512370469748792) (lf 7986798631) (lf 7986798631)) (node (lf 3490145) (lf 129757942218856) (lf 3490145) (lf 3490145))) (node (node (lf 819750800901554310) (lf 6715389548831227346974) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296242312) (lf 864790092823658548) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080995317913796782) (lf 9002893888271801679880) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 774706001822973982)))) (node (node (node (node (lf 1597587) (lf 107212987924510) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 783713204902936606) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 107214464319540) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 131953073193006) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866572952) (lf 918844283468480584) (lf 123159866572952) (lf 123159866572952)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 7526983234382605828120) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 810742496564248620) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 1130533258372415502) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 14765490324) (lf 864774696976515096) (lf 14765490324) (lf 14765490324)) (node (lf 97926681079912863791333380) (lf 864786791201767470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582820) (lf 2056408) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375481) (lf 1108016364713328750) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 8264961087021922041886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 16443539636) (lf 129751902421006) (lf 16443539636) (lf 16443539636))) (node (node (lf 11610988677) (lf 963877535526600768) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 12214829110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 112158508220492) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 12348489760) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 864785692092792876) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 138001997414432) (lf 7047258181) (lf 7047258181)) (node (lf 3440973) (lf 1044953873154637880) (lf 3440973) (lf 3440973))) (node (node (lf 53330676293657) (lf 918817895189413912) (lf 53330676293657) (lf 53330676293657)) (node (lf 118210990497927) (lf 95663149400110) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 1130537662727225452) (lf 68727060930637) (lf 68727060930637)) (lf 3441023))) (node (node (node (lf 4765048839) (lf 107213927120940) (lf 4765048839) (lf 4765048839)) (node (lf 7583834157) (lf 918821191039942686) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 8855401025763917086774) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 101165002326036) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 783713206178758790) (lf 963882483530252364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 117661435084876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 1080987063388209236) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 16375513120) (lf 3178789) (lf 3178789))) (node (node (lf 13745439023113) (lf 6715398552731947221016) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 94563637772332) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 11006148635) (lf 16443547813) (lf 16443547813)) (node (lf 3473751) (lf 14497136710) (lf 3473751) (lf 3473751))) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 819754093865517108) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 140746615422984) (lf 1957999) (lf 1957999)) (lf 918817891968114712))) (node (node (node (lf 9740205143286557491204) (lf 95665833664558) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 1080950780309930014) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 963875879145553984) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585126035516) (lf 118757322391574) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 945853788350218387) (lf 8322187331) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719541) (lf 15033401440) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818464) (lf 16845438984) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 8707691955289546227748) (lf 3375413) (lf 3375413))) (node (node (lf 101715094462601) (lf 7896017195049270280216) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 7527082325669036064814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 891820483057057819) (lf 15638257863) (lf 15638257863)) (node (lf 3195235) (lf 17181769832) (lf 3195235) (lf 3195235))) (node (node (lf 8486322024707295297670) (lf 774706002561171486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214667) (lf 8855337974269622157364) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 129751499767816) (lf 1974385) (lf 1974385)) (lf 878300893987373086))))) (node (node (node (node (node (lf 1106053) (lf 918821190502998046) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 774706005648179230) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 8265060178308352278580) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107241) (lf 1062968268442927112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 110511187370119) (lf 918833285130903604) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568007182266614972436) (lf 109962706092076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 1008911876090396736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 91269531746326) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10268876947) (lf 1080987063388209187) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897460) (lf 7527055302971760164908) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1130534357481406472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178809) (lf 129753378816036) (lf 3178809) (lf 3178809))) (node (node (lf 119309428007061) (lf 7379517368183718068248) (lf 119309428007061) (lf 119309428007061)) (node (lf 581699) (lf 810743598760230958) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 138003206406212) (lf 16577781959) (lf 16577781959)) (node (lf 3228009) (lf 135255903092846) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 810734799580200990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1080962874937835572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 1155211) (lf 1008906378532118582) (lf 1155211) (lf 1155211)) (node (lf 9002839869819446395028) (lf 12080283700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 109959484964936) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 1108004265656238102) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 8855148807692109463576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130493676490096662) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9076897053841562697766) (lf 3162439) (lf 3162439))) (node (node (lf 86441664234464075638292494) (lf 7527172385566955733016) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8412634141899923931268) (lf 864786794288775214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 16846323828) (lf 7449976939) (lf 7449976939)) (node (lf 3219847) (lf 9076870068527682142312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1335420) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 864777995511398430) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 918834385179476022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974935) (lf 9003074035555431710734) (lf 974935) (lf 974935))) (node (node (lf 43432789794827) (lf 918844288233209928) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1008918475039309900) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 891820483057057824) (lf 3277079) (lf 3277079))) (node (node (lf 118208171532423) (lf 6641602569237720039448) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 7527172396562072010796) (lf 1581245) (lf 1581245)) (node (lf 7852564549) (lf 138004547862560) (lf 7852564549) (lf 7852564549)) (node (lf 3457359) (lf 1153055657374416952) (lf 3457359) (lf 3457359))) (node (node (lf 352291) (lf 1008889885857841176) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1008901980485746734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873101) (lf 972858892499451912) (lf 132507057873101) (lf 132507057873101)) (lf 711652308504789016))) (node (node (node (lf 10134610055) (lf 94566322036780) (lf 10134610055) (lf 10134610055)) (node (lf 167133284139054) (lf 86867056377886) (lf 167133284139054) (lf 167133284139054)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 108861583835156) (lf 7986913337) (lf 7986913337))) (node (node (lf 1163404) (lf 112163273277516) (lf 1163404) (lf 1163404)) (node (lf 35737953558581) (lf 14362001486) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 1080987064193646688) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 134154915053600) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 783709903683698712) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575599) (lf 1008900880974118956) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079)) (node (lf 3473755) (lf 17181491270) (lf 3473755) (lf 3473755))) (node (node (lf 8412526040113556504708) (lf 10603839518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 7379562419573154644020) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927759) (lf 8707610875103090622472) (lf 7449927759) (lf 7449927759)) (lf 963853888912908312)))) (node (node (node (node (lf 1138823) (lf 107212987596830) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 7379481342685233922078) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153092) (lf 1008905279020580916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507124990184) (lf 81373255860236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 900803497552822404) (lf 107214463991860) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702591025331) (lf 11543740460) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509721) (lf 8855401031261475225664) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248944320) (lf 8707691947592964833302) (lf 17248944320) (lf 17248944320))) (node (node (lf 12147957909) (lf 86871619387416) (lf 12147957909) (lf 12147957909)) (node (lf 105565532881048) (lf 8855220876281263800364) (lf 105565532881048) (lf 105565532881048)) (node (lf 843877) (lf 1130512367516958732) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 17181212708) (lf 3522875) (lf 3522875))) (node (node (lf 972878684850667668) (lf 7896026202248525037592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630403) (lf 819750794927980590) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841)) (node (lf 3309933) (lf 1062977069904658536) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630618117) (lf 13087801408) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 810734802667208734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556239) (lf 864791189650931766) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566517) (lf 9529720846) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758472331) (lf 900827140743299136) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1008916276016054344) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 1153055655092715542) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 819749695819005996) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 1130537656955863062) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 14497022008) (lf 3293511) (lf 3293511))) (node (node (lf 104464276177038) (lf 8855337958876459368472) (lf 104464276177038) (lf 104464276177038)) (node (lf 47834058006599) (lf 8265042160611307880494) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 135254426697755) (lf 15906726091) (lf 15906726091)) (node (lf 3441021) (lf 1153052362329145452) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617319431) (lf 864785690951942188) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 864777998195752990) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 918834387863830582) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 9932374036) (lf 7986896983) (lf 7986896983))) (node (node (lf 10671480971) (lf 1080973874818842696) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 8322187342) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 13288128544) (lf 3359007) (lf 3359007))) (node (node (lf 7895918115861830975622) (lf 774702704026288152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 138005219033120) (lf 16443580645) (lf 16443580645)) (node (lf 3391829) (lf 14497120324) (lf 3391829) (lf 3391829))) (node (node (lf 1400995) (lf 8855401009271242670104) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 963865986091106350) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 82472499068936) (lf 132507057627309) (lf 132507057627309)) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 918829986596020270) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 86869740732446) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 918839882334961728) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716105719864) (lf 130851816718356) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1543675923) (lf 117660831105102) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 15033172052) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 137997836353544) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 140753326932000) (lf 3309863) (lf 3309863))) (node (node (lf 10330428900450345598996) (lf 783709906368053272) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226783) (lf 8855401020266358947884) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1130531060959739942) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 15973679214) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120685952352403462) (lf 131951999451166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 7896071253637961613364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192058031) (lf 9002839845076273135624) (lf 132507192058031) (lf 132507192058031)) (lf 107212585271320)))) (node (node (node (node (lf 1204363) (lf 1080950779504255006) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 7895990176750040891422) (lf 7315234853) (lf 7315234853)) (node (lf 112713566560397) (lf 1008905279020630068) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 6789140486433576091660) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 1008905279020490804) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 11677581358) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 918844280784126024) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303352131776) (lf 14496743446) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 17044108140563) (lf 6715326495137909162008) (lf 17044108140563) (lf 17044108140563)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1130537656284774412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 1153055656032239652) (lf 3440961) (lf 3440961))) (node (node (lf 221195) (lf 7379562404179991855128) (lf 221195) (lf 221195)) (node (lf 46734412161093) (lf 819750798014988334) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404873) (lf 1130531063107223622) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342703) (lf 1071986468182671468) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 7449468943) (lf 819741998834958366) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879339945998) (lf 7527172402059630149686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 134706416615604) (lf 101164599672846) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1417357) (lf 105558753960000) (lf 1417357) (lf 1417357)) (node (lf 65424633258007) (lf 117659958689846) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 963882476215369804) (lf 1827027) (lf 1827027)) (node (lf 3490059) (lf 1062939679260966944) (lf 3490059) (lf 3490059))) (node (node (lf 118208171548823) (lf 112160387203096) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 7379562415175108132908) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 107756703186971) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 134152767569976) (lf 3457353) (lf 3457353))) (node (node (lf 35736342749209) (lf 7896125281440327368728) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821732469624815622) (lf 918829987132964910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712109) (lf 1130537662458789992) (lf 62129722712109) (lf 62129722712109)) (lf 3359103))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 4764852231) (lf 4764852231)) (node (lf 4362461229) (lf 8855337962174994251806) (lf 4362461229) (lf 4362461229)) (node (lf 12544308434414017740820) (lf 1008906378532257846) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805189939383) (lf 6789140490831622602772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745353871) (lf 112155823800387) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 131954818023496) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810637) (lf 123153624596558) (lf 1810637) (lf 1810637)) (node (lf 3522847) (lf 15570108448) (lf 3522847) (lf 3522847))) (node (node (lf 7896026205551422750854) (lf 8855211858086892765208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532543) (lf 7896125292435443646508) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1130504672546062372) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 135253084520516) (lf 3359063) (lf 3359063))) (node (node (lf 10773348923200854310916) (lf 1080947481775046680) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532526851584983048) (lf 7084369478396991160372) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1080994218401956012) (lf 118756382867464) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878297595049787416))) (node (node (node (lf 1188963496369373188) (lf 1008901980485607470) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16308953267) (lf 8855401012569777553438) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 8855355995265201438784) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037532) (lf 1098997066267262996) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14161191059) (lf 117660831105108) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818524) (lf 1130511267736879112) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211569) (lf 91270471270436) (lf 3211569) (lf 3211569))) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744825) (lf 6715425586424339398702) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 16845832248) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 7084324430306089467934) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302231115) (lf 900818886755680308) (lf 5302231115) (lf 5302231115)) (node (lf 131957436268718) (lf 108860778528776) (lf 131957436268718) (lf 131957436268718)) (lf 878296495940796446)))) (node (node (node (node (lf 7158066364012550996100) (lf 11544059948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 6715425577628246376478) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 8855401024664405458996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 8707691942095406694412) (lf 16443662515) (lf 16443662515))) (node (node (lf 909820592747806859) (lf 100061195821110) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322458773) (lf 11677958190) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1008916274136858696) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 711652309242986520) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 135251071254566) (lf 3178821) (lf 3178821))) (node (node (lf 14765490316) (lf 7896071238244798824472) (lf 14765490316) (lf 14765490316)) (node (lf 97926681115941660810297348) (lf 864786791604420654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 16846225512) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 140753462034542) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 819742001921966110) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 8265042165009354391606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 13758472325) (lf 1008911876090257472) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 109964048269376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 8265105227498765598796) (lf 2056403) (lf 2056403)) (node (lf 3260687) (lf 118759604289568) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 123155503644696) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 7896071249239915102252) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 262171) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 1071975470918910008) (lf 3457357) (lf 3457357))) (node (node (lf 1297071879269629976) (lf 83568521494552) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 127008023044231) (lf 963865983540903982) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930605) (lf 1130538762373087342) (lf 68727060930605) (lf 68727060930605)) (lf 3473791))) (node (node (node (lf 9597689991) (lf 963864884029186092) (lf 9597689991) (lf 9597689991)) (node (lf 167130062766124) (lf 7896125284738862252062) (lf 167130062766124) (lf 167130062766124)) (node (lf 65426781003847) (lf 963870384137617462) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 972878684514353172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9597722761) (lf 1008918473160097859) (lf 9597722761) (lf 9597722761)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 123153624596564) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 16509747232) (lf 3195173) (lf 3195173))) (node (node (lf 31337759301653) (lf 7084333434206809341976) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 963864884029276204) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 16845668388) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 127556637229126) (lf 3490135) (lf 3490135))) (node (node (lf 810742502000967812) (lf 100066161770526) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668906183) (lf 7896026217641687826484) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211023) (lf 6789140484234552836104) (lf 7584211023) (lf 7584211023)) (lf 918841536568459288))) (node (node (node (lf 1188989885655097350) (lf 864790088998453300) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 64325255864357) (lf 95669054717996) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1008911876090347584) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088509751603462204) (lf 1062931982679539734) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1220629) (lf 13087244372) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 16107143280) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556802080) (lf 118756382826504) (lf 193520556802080) (lf 193520556802080)) (node (lf 3391797) (lf 107763145932836) (lf 3391797) (lf 3391797))) (node (node (lf 119307280507017) (lf 8264952076524132401176) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441922748) (lf 810743595673223214) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 1130512371275055172) (lf 15638257831) (lf 15638257831)) (node (lf 3309923) (lf 130857722298476) (lf 3309923) (lf 3309923))) (node (node (lf 1400875) (lf 774706002963824670) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 900818889842688052) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 130851011411976) (lf 62129856946281) (lf 62129856946281)) (lf 878301993499017246))))))
set_option maxRecDepth 524288 in
private def p30964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c89ec47d0cb919467868577038a0e1c35686b30d621e9c388876d0efa1cc437783b703da07ac32882310a2e16942d38f090af217ea89dc07b227300840148eff071a154489bc3e5075144d60b68eb2a2673c243058f0ea26308cc0f5512f870e197c800845d1e1215bc1db512d870e07142bb81ed076e0ab422e865ea1eb0e1c0e28e830dce1c9c87a910b076e0ab4786912b88ba197238dc007002a1c6a894d0210e51449e14d8112a24b1db4377512383123c0a890c4b90841447e0e283cd070a16542fe85ff1e1217cc37486f10f4e1c443be87210e620e741db91070b6a117478685170b02185c32c45f3838a07b488581eb055a3c341188581200214ac2f9511d80520e7288dc52b0bf511de23b8473098544668418782a22f08d40f5511584ce097c30082131e0e174c889c52b0c6942561f28f0289130e3c1ee9094890f121c25b8488a06f01c481b404b809638c2396c38500b60f3423391070e5a04a2888c1631d65443e2ad9096a21b0584759510b857243fa884c387076e049c396d0f10e59441e2b98467076d44160bf910380c2023a170c58700ca0f1a16fc2df064e0b82880c54f0b3d43fe0e290f4a1fb071411981eb01961bac87dc79b0d7943e623d83c6a1ef07140f590b100f943d62b5805903d90f061c783c0a1e70714077815f055e07b409486ed21e31e5436342ab80d60f12153c2ab06420a9a877c4ef0a09407e038901ea1db04dc2798484a1d711e41e050e9a1ce2fd41a08b14a1cf0cec19b83391649394675f815582d639420a8c1550022054231ec1cb007e077a31cc63d0a3a18e22edc017015e3f522ebc5db0a36175a872c62f0c62322a871c19b01e63f52870c68f0a15437e2af81e6a1bb16b42f950db863e436627881b4a1af135486150d586d60b62869c0f3029d43462ab841f0bb5433e388878a8cc303cc089465d8cba14943304fe79fce130a866c4d50a0914361c684d30755142e28684af0a151c3e3e1831d0e3a1c3a15fc2bf0f7a1c163d18704a1970e342ad83aaa19314642f950c7871a157c1d550c585a2120a861c4f10a0943060e78209003d428e02890a2a17f0ac40f650bd86ce0dea85dc57721730e1c1da4fa19f4219ac7a150b784de0cca79ec6671e7942d60e685850a6942ce0e28161057201dc0f690b18bf21aaa857c0fb08e6111a856c08f00be039a36fc6df21571e9c35646f98f361be2854c59503d6429e2fc8782a14b1e9437a509fa122427c03d50a3870e0ed403d90a18e4e427e3d286aa8f6f1edc3dc874ca13b369c3328da89a4b35e413e8d24a137114484cc7af0ea31e8c3a85097871a0f9c84ac03b0751424e29a86730c42130a848c387038a1b9c39381ed0c9a0eda847c3e50b3542362bc859ca1170bc417c8c288f431ebc33686a38d461e82844c33b0cf1421e2658676a10b0e141ce50838f4a1c9a840c2b11561075e0e181d6a0ff092c2fa507d8916126a83dc33f0cf141e62bc859aa0ef0fdc26484109fa70db47e95075832a0d6c08d81a8a0e706541af80c9035541c63238680a0df0d042e1867ca0db1dd43bb8718a0d7131c27b506988da40643694383839600e42ae829903c90e061c1831f0701419e02283a48d3b001434e869a8b6316c4201447f80de11fa832c4fb0d0e418e7e1876e8d971e8c365447f871e11fc2c383c8a0c315441d1505f839a0b340fd505d8a7e075a82dc277066541660228112a0af005c0a7505581e6054a20dc55708360eaa829c207044941462af8047074d413e3d386dea09b186c32f504b8afa411a07ac0f506651b9623c865e8d431a843725049871e0f0a823c38f0789410e2c1858b049940de1c790428d9f40dc3674fd18bba09423a3cfd10e8d41162d685f0a087162c1e250418b1207ea81fc1cd03f940f607c814ca07703cc0a6503989aa3ee281bc7b90edd40d62958636a067081c12850318b0e40be1c783c8a05b407427d502b871e162c1e45029839a162c0fe5027868e0dfa3a1c7b90e85409630d8634a047134c21150218f4e1c8280fc58b03f51d5e3dc87568d4b1a943a3501d8f561dc280dc7570f721ea23afc7770ebd4066351875aa02f135c80ac347033d1b8e391876d0dc53eee26b8fbaa0271c843d38784a02318bc19f867aa01f0b94806c34706f5402e2d685d28c3b19cc30e84c2a013081c12645a38a32196a2d0c5a10a32168a803c5250a5617c2802c5190a3617c2801c4e91f9940062c0865a8d531aa43db86869fff3f0c3d44ffd89d2177c3404ffb868a0dea7fcc3031f813fde05f819e9feb073c0e883329fe70bd427483570bbe3fbe7f783749fe3081c1154fef9f7a1a1a7f6c6a90e060afa7f5cfd906e93fa619d833916a13f9e07d81b28dff1eb437f4fe587220e4c2614fe3887a11527f0c43d08d93f7e1378fdd840e0d241994fdb81fe05ba7ecc7ab0e293f5e1a5810f03393f560cf819b0696044a7e9c13503651c6e2ad83a88bf31e9437345f78bee148c2fc46a78d4e1c6a3bdc5df09d2192434046998d321dec28b4fd18f321efa379c7990de53f3e27686869f9b177c3434fcb81e6007a3d5c7ad0f553f263898fc78f721b3a7e2c7c10dab1ddc36a4fc38f721eda7e0c34306f53efe28b87830f4a1dea7dec7b70f721c4a7ddc0c11f730d340cf4fb789ba13ea27fc3ff084113f627f849f09f9) (ReplayFast.packedGroup 6 0xc2c18681f706860d9c1208333051a09cc72c865f08ba049a2b7cf011d063784718856f1e05049e01280ef024e01e22b7c1592272061c72c80ef00f2049c22e8467037f3c34167865c810f06fc781808700c6017c0308e831df20fac8888ef71df23a0c1578e31130e08cc8a98960810f018c03080871dee3be474182af22b106fe7808de11e063be402481bf00da019c77b8e31227244d42bb90f6837f44e477c80491d0615bc0df8ef68adf059485841bf9df23a0c0b29139009201a47188eb3034a01e4357879b0db206fa28ac54d0b5a181c2ea43b38ade10c485c41278d561e9436286b30e221cc435687a70d360e1c1db8127076614540638004a1ef08cc87b518186d206ba8bfc547089e0e7a8bece591df23c2c1538281089e2a9a0dfc373037d42c603e90b104cb0abc328408181023784782826522f70e3c2be83e3078945e60e6901ea2ef034400f5175834a38c28b9ce591df23c2c153828112e9459672c914982b63aca132cf0501023784132914922c945c6279916f86d206d28b6c65d1e1945ae10c8f06a2cb4594891808f006e3c0c0cd84d5093945a61c683a8a2cb00d4891808e84cb3be4132914922c9459e3038f06a2cb056404780371cb205a475945a98ca201fc15685a91e19458e1c386f10e221cc41db916188ba126a8a5c36d21b10996132853722923be42cf857f0af63bdc78682b122964562132c2651d0645248a5515f8af616728a5d14b011224d28aec6671e15456e1a3819884cb3be408a82651dee0abc8a491599d663be41b98ab1229a2afa8a9d0d506d6451e196824a84cb3c048a38e191df245241325125a1060eda132d1251dfe00bc2bf81cd03f208c41c385a10b3e17f42a68f07081a0e74391876d0df608648a28264a28f451c78051518cce3c328a3d14722a2454c741515783d6099c852d0a50dcd454e8a49152a2ab40047845153a2a605fc78151539df23acc1b98ef7132e037c718823312c20d9c1bd83230495454677b857700ba3be41c3909f055e3c34328857b0de21c4439883b708ba3c0c1f5914f8b3e147432c514d86ca0b64190837aa28f00d48a38e832292452e8828f02a28f15fc0e681fb03f20dac8a3914987d63c0a8a3ceb3022a037c71881af034a278a892c57f07d242fa88ac2af03d91c261c680410e1101fe0e2807ea1f3169c2e250dd81de04a2850c57d071e0f7c87c509f870e0ae488386510f8b44943974709883e0e9a20ec41d082e130a2d4c47d02a5143e2278f0a81033c1428780808a2742ac7834511a1420002287c5a90a1d0b4e16982d50665143e2878f0100a2427c78090dd1e0601443e2913900f614442898ef68a231f1429b91491e1a0144288913900f61acc3888731220e3a0c82f8ef9039a1ac43b686fb0f8a14dc2a38f0b0e1207f411890ab228a4454822d0451e111c2678680510a2244e403d86b30e221cc48838e830d621db4384905f1df244d415685471e1618e48a2827b05f543768a38f028a27144c28786b10eda1bbc0f58231046a3c2430390dca28f1f1429b91471e16151c8a4ceff2156423a8a3c53720491f1678385431dfe0e348a3857d0f89451e8a38f00a13f15fc2bd8ef71e1a3c0c89c909ea28f3c1c2a18eff0a6e14442878f0300a20e3489c83e50d6a01ec1d490610d6601043888731076e117424a84d3033545063d3877d0a2d44be0e681faa25b15f41ed90bf8aa2167a85dc29b0c75428e72c825f82ce3aca040cf050b52097a03fc575217d000603f80010101415616781fa82f305e482a45f58c0e411212fcf050bea097a35ac38d0d6917d678090bb1dee44bc2bb81c500a245040f58231070e01ec85186ad0d661aac3d387110f4a1df439890911e1a15ec896852b0c2e145c2f28f090c0e17d28a0c051226f1b9c3d286ab00f644be89c8f02a17715342bf859d21571834787425f9e0a097c2d4c5a91e05425610783328f8b0f6c1e24629a1561c822dbc1c50aea0ae40f645a98afa0e3c1ef83c48ae70694759425f9e0e3c14780838700a23c0c89c807b0d661ac4388876d0e621bbc2d482ad0ca23bdc12f8ef9059e0b3478691071d05097e7828051227201ec358876d0dde16a415686511dee15fc12f856f1e123c3c30590050b39097e0288f05227201ec35987110e620e1c2b98e83220e0594358876d0dde16a415686511dee1bec38486ad0f4e1c843be83b708ba3c34782857f039a0ab41c381f904621d14785914505f6099c12f85b70c511d1630d86588c5318c41408629073e396428b8eff0f8a154435ac045226d15ce028913900f61ac43b686ef0b520ab43288ef70d661c443988387227e3c342b98647076d19460e2857703d916a6028913900f61acc3888731070e01d42d48e83220e3c348978ef70aee45022d4c6b10eda1bec35687a70e421aac3d290951df206042d486511dee16ae2bf905e8b531ac43b686ef0d661c4439886ad0f4e1a6c3be83871aba15ec89f847d1dee197c0a981c50aee42ec30b80ed0a2e0edc0f580050b4e16a42d584e3046610dc3a280eb0f5a028435a8094a12b0e1c89e8f0d0ae642443338ef71e16153c8a2857f039a07f4118826704be17f42e0859b212a0e7477f514586e63aca8a1c125000a068c04880c701ba38c2897c57f1e1e44bc8a1856f1e12182c8035143870e450689583b6a27f)) (q (ReplayFast.packedGroup 6 0x159c2ca86650bfa18143018f0b1e0e3c242b9c5550adf16b42e845138d66433c2ca4511830e126a23bc00307a214421e2c6050b2902960c180a487431bc428b87110f010bee03790a083fb17ac28b87910f4e1df2040c05921e501e61c781fc8007000c782857d00f20f2c1c7808103fb01941e2408181023bdc6f0804f00063c1417d806f1d0607f42a88eff00520e84786857521663aca1d0c0791e0a3c0c001857d071e0f2c87541fd80063c142be81fc85f7000c03c83cb20963c12040cf05000615f41c78079079601c41e240038006012478083871e0a0bec6f0806100c6017c7418ef71c6207142bb83a10af215ec7848f0d047610c423382b901010e8617d8de11e0a01e478083cb0b3e153478385a10006017c71880631dee01847418049226608cc2bb81c5070e10c41d087930f2e1e6c388872b0dd61b041dc81ef0763048c06643a18862169c30085ea85f7000c03c8f01079e3bfc78283cb0aa20ac600a8007075102060f787c50771000e78080031e060e1c03c83cb1e0a0ac40c485a102be023c2fe8e59007600d477f8e190102158c2bf85790af63bdc7848f0d038a08d402e864903de1ba43d3878d0a2608642a1840d21f1020603c83cb1e0a16842fe859f0a6e15347838219081a0204391876d0f1e17142d39132856301e47828de100a20f3c89c8eff0126396415885630afe15e477b8f09038a08d40f586e70f4a1aac759816700ed0ac66f08f0500f20f2c1e790bf1dfd0a3685282628007000c7814265838a455a001c0031e01057e0c280a5806e023a049c5510d6902062a88eff0a6e0a3401883a080073c14049854f1e16000c04080a51bc23be403c83cb04ca4542049c081014a3784001817f1dee3be42bb805d038a0e1c03c83cb1e0a057c718823303d61bc437386eb0e221e943cd87310dea1af4049859b0af215ec78484310772033422e81a302a2053c07c82db1d660d941b5837312be434c0b48e5882bf02040528de1000605fc77b8ef900f20f2c7828d5f056203cc01b82fb0dce1e9437a815f0b36149c294801f013a033c86984771e1e140c24e42fb80ba16a2158c081014a37840018ef71df2017403c83cb1e0a39641328f0d056201fc37387a50dea1c1c0af8eb30b360dcc0b4852505f6199c13d86371e1509960bf812b88fa126a001c081014a378477b8ef90aee01741c380791e0a3a0c15782650dd21b9c37586ed0f4e1e943cd87950e421c1c35e86c7076214dc2a8854f0a9a3bfc7858f070ade38c4119857321fa033400183af025515be06f8eb31c32058c1b9802f081a0bec31883a08763020477b805d1df23a0c13286ed0f2a1b1c37387a50dea1bc43888731014a37842bb838700f20f2c78283b11e1a0b7c23390f3077239640c280370ade38c41198431012641e4784456f855e01e41e58f0502be166c75985270a5215e40b18f09025208d4076917712b90ec60408ef700ba3be474182650dce1e9437a807907963c142bd859b076238c411980938bfa024a1d8c07907963c142bd859b01023bdc02e8ef91d06099437387a50dea02946f0815f8bfa037c7598e1906e6099c13482350432459c78440a59dee3be402e807907963c141e78eff0b4215442fe859f0af215ec7848f0d046a01fc37387a50dea024e8a2826681033be403c83cb1e0a07342bf8f030102014402d8057076237847418e31220a167c0fc9101006e00d42a6823f1e1639641538e191e0e08a414082191635020677c8f050ade3a0c0408f050afe073477c80790796024c6f0859f03f207ec880836b1e16029404780371cb20a9c146828102be25ea052cf0b1d0638c477c81851d6606bc72c82a7034a0a341408a28812738c47828ef900f20f2c1e7913902ca3bfc03b838d0aa21ab43d386bb0752418402084051c32024c05240819e0a3be4040856fa27e3c342b7854f22b915be782857f03fb01e41e5859e810f1ee4385831c81033c142bf81cd1df201e41e580810b3e07e4880854d047e3c2c78381fd006e00d404341fd9e0a15347838f0b1df201e41e5808f01be0614043ce19045239641538219051a0a0458e40819d063c142bf81cd1df201e41e58de1079e44e40b28eff071a154484785fd00ee1ac4355876d0f4a1bec36283a90d6a010470c8081055a07f411890ab22d6098a040ce831cb203bc77c8de102ca01e41e5812908ba062c24d40799e0a020403c806b1c6201946f080711dee012400a8f0307be15f489d86b10eda1bbc287857521d63c3203cc0811e0a3c04043807900c63bdc02f806100923c0c7188e83046615dc89181c507d6458c0f782ad05723c342bd859f0a3a196a093d0971dfd01e678280811bc2049c77b8f010aee01e40338e31009244dc287c1c5226101e66f08e83221a3c0c6f09139024e01cc741850f1e023bdc2bb8387009201e435986b10e221db439886ef076e0124328812301a6243a287c0870a1e0604781450f9e02049c77b8de1010e01247818159227201f40c38e5922723a0c2bb83870d5a1acc35887a70e221db439087310dde441c1db8f0d08ba15ec32882ad209a197c785851d0b3e0f948bf8efe851b15442a7850f1dfd049e6f08087009201b4034856f1e0601b4741910d010e44e40348e3100da3a0c2bf8f010092004c1c38d5f00f21acc3888731220e0ecc7868f09059e) (ReplayFast.packedGroup 6 0x8fc8ba444b8006000403186af1e1a19947858189039a3c046af82cd03ea07ec185830d0b0a0d0c14783671e120ccc11f8e31086219244c540cd846205440d180d71c620ecc218872b21f60332025c04b1e050b5626f906480973be40018f0100020b541e68eff221e012a16acef91cb2000c78085690002357416a8e8302fe1b0477f853d0e463bdc0e286691e1a0e7c0f682ad22790e7e01883870dd21bc43d387110e421cc41ce839f076e0ed4226844b09c60fdc256875b08d91c8e00082d51d06000c0308ef90e0e0b5e0e682d720811b06000910f07ce45ca16acef91cb23c0400087231dee018c72c80ef1df2000400187231dee07343a2893507ce3bfc3608f0d0b1207ec16a8eb306e6403449947459cb23be400187231dee00043348f0d0b121d3c1f384911dfe1d148be474f80063be47598373157e07342c481fb05aa19ac7fc86391e151c8e00185690002427c1d4866b1e1a1bc47858711221e1e2c77f853d00621bee88f86d980fa3c1a360c2b30e591ace36085948d630b3c18645db89ae176a357c1cd0d5d197e2c390ea8b6b1dc42d4c7ad0e9d16962ff85948aeb01c4815451180060e1429e839d0a2e165420285a50bfa16d478385550ba10f261c2839e875307142b5911484bf0b4432e41bf8df643fa03fc2d7000619ac32f861b1e1501f62aa902480ef071488b400180fe3c0c6f0800300020f2c1e98eff00fa06fc22e847908f63c34741910d07920e3c12f8e59004a03bc75980030ace42cc03b8ef70d56073480f87a5055a1b14094425f800601141d4855b0f9906fe03e8de100020f2c78185111cb2097c6f08f0300020f2c03e85111cb2009403f83c9071e3acc0df8e8300de0f0a0dfc38f00ee1ac43b686ef037e0f1c2b185870b163c348598ef6837f000c038806b1dee143c718407d800601fc7818ef90db23784001800107a63bfc1e5807f1df20e3c001807d078e161c383407d80061c6c025c66b1e15000603f8f031bc2000c2d48e59004a012c77c83c90002117423c847b1e1a3a0c0ae80ef00fa1ac435581bf0eda1e9441986ef0d8a442c0948ef7055a407a000cde100fe16a472c804b1df2009412f80008793013c39181cd1ded06fe35683c90d65000603f8f031bc200043e589350e4601f40df86ad0d663c341e4c7a70e221c843c58574837f06fc03e400180fe3c0c6f0800303023a0c02680010d621db437781bf1e1a442c77b80e90b161aea0dfc587037e3bdc0e682cf203d012e78180030db205ac1e48e830002411478685870f2e1aec02550458cd2000a3cbc587037e3bdc0e682d7203d0f26001870702d60094026807d071e161c0df8ef700e20f223adc75b0f461d922d4c07f1e061e5c77c85a9000611e4787cf0d0cca3c2c782c29b0c7116a678187971df2061c03f8de1000616a48868e8300de03cc0a982ad059a0b4477b8f0d038a15ac02781ed0dd21bc43d387110e421e2c2ba849a8f9b1994785457580060f642ba8eff080a0e1429e911c837f000c2b586b10eda1bbc35d81be8b533c0c3cb8ef9030e01fc6f087cb0b521c8e027804d1dee3a0c166901e8b53378403f8f030f2e3be40c38003126a0f6477f80290a7a1f342d4807d0d5a1e9c390839d080a15d4391450f8ad6143a3cbc07f1e06000c36c807f000619a4391cf0d0b0e1aec07446d988f21c1a35dc06b205d11de29e85650c06165203fc07f1e0506fe2878e3080ff3784780805100060f442b4838700fe06fc77b86bb1df21b6422e83b70e5e1c9c23b876d0f4a1bbc3558651055a0c2c8868e8308fa3c343328f0b05363964012807a8db306fc77b8f011bc21c8c85186d91d061aec77c8f0100fe000c2c780f309360fc4022811305361e4e785878f0cca3c323c7c2d122791c8e00183d10002014400183d10ad21ac4355876d0f4a1bbc84886510df63c3236cc6bb1df206fc77b8f0100fe3784001858f0db20fc4886800307a2014484f8f0d0e46396449d878f1e1618b44a1478f8c36156c85d472380060f44028909f1e1a009403e86b10eda1bbc32886fb855a197236cc00307a2443449a46bb9bc23c0403f80030b1e1aec1f880030cd619a47858f0d0c36156c31a46bb80060f4489a8934837f3c0403f8de100a2000c1e88569070e073435d8ef9037e11741db872f0eda1bec36c8e8300da0b340fd830d03ea16141b882311e12180c13346d980063c042b483871bc20f4402881bf08ba0edc88684768d5f162482a41bf8d763be47808de1037e1abc74141bf9bc2443435d8ef91e023784028800307a20e1c23b9107037d1aee7808de100a2000c1e88569070e1aec22e83b7226a11da03fcde100a2000c1e88569070e056423b83b708ba1b6435986b10d561c443b687a50f161bbc3918ef70ca20ab403f8ef9030243d203fc07f22d91c8e0018569070e0edc22e870b1df2060474184671e1a162416786c1209a165429d8f0a8e17000c2b48387076e117435d47078cd23c3236cc15900060f4400046c1800617f43028603208a3c1a35dc0030cd619a47858f0d0c361ad62c486588d5f1abc166818100da1ad2357c05100060f442b48387059a06040368477076e11740a9815101e6068c72c802500fa1abc3cd86d91d66126427a81c08d6b054c07990a28b5300a43c4859b8eda1ac403d457580060f6477f853d0796))) (q (q (ReplayFast.packedGroup 6 0xaaa201c1cb21bd0f1e1c990ae87870e442d843b989d641ca1d8c38d20cd0eae1b38ffa87530e3420d43a7871a41821d2c6730c4908460e7821083f307340fc41f7839a07da1d1c3910805079e0e581e683cb072c0f241e1839607820f1c1cb03c507d60e681f4873f0e341d2439d871a0eaa170c38f078d09e60e8827885af0e4c22341df8396077a122c38d074d08be1c683a283f701b416b407f80da16aa015c0712051000e1c69050800308bc0fd8f010056017477b81cd00ae38c4000800300c2357c03f8ef9059a07d406b8245047e40f4199830b06860c3203fc00303f63c04015805d00fe3bda168c1cd02a2035c0fa422f83f63c04015805d1dee000c000817d00fe3be2114c12d003d07ee000800300c20e3c78183e108f60f0a093c0cf003d03be1148323045d000e09380011e06000c0318e8300b603bc780412780023c0c0018063005603be2c583e1208d000e7418ef7024e3c0c00080590056000c0258f0d01de199478591491e0a3962077c00100b200ac0258f0d0572062400190ff0dda1e5436381fb025203b40778e59006e449c3e641fb80020f84032838f08ba0f0a093cf031d063bdc77c800300b200ac000804b0e0d0336032807d8b06411a025c3e1071e11e4170402b8002000c78080cd00560f347818eff221e3c2c33586650c2e3be2015cf03019a00ac77c81271cb2012c0018f010ad20e1c000807d1e1a1994785910f1dfe00c40fd8ef70a22424478487a50e3e1e0c1ce83c50b2a101478385fd0ae507ee066802b1df2000400186651e1601840e682cd03f60a3e29285190c6901f60158ef90f1e0332015c0cd022a00ac0018f010ad200046ae866b0cd20bc47818f0b0096443c77f807f1dee01f4328839f1cb101fe001807f1e0503360158e8322ca000401b8e830056056478080031abe03341e583cd0b22164c7818eff071a443c7859097074a127424d866b0cca146428d8557080a13bc269845d1df23c341688f06819b3a0c0668ef7051e012c781428f9e02000c84f8f0d005615a41c385111e12160434d87110de2194408f83b70e5e1db43c4828e819b000400180cd1df207b478740cd80063c042b48f03019a446402580030cd619a41e28f0b0db23c32066cf010e16033477c41bf8aae1c22092c36b1fbd033600081ed1e1a018c0e6802b02b2000c7808569070e0edc883845d1d060b340fd81f50b0a0334784402b9e0600ac78080010006357c0c2804b037e0f2c1e685931dfe0e34887909720ce3c2c24d849d0a42146428d8557080a0494269866b0cca11742778f071d063be478682d188e2130c20b8e1903da3bdc0018569070e086416886e90de21b9c3d387110f4a1e3439886f50b8a0ee413185e5046217ec78442d1800643fc15686c483db018c35741bf8056012c78081ed1dee01f477c81271d06427c78681bf0f4a1e0c147c0030ad214442ca8f090bfa16042f9869b04cf1c4437841bf800601f477c81271d06427c7868569070e1b9c39383b708ba06fc00141278002061401b800300c203cc8938f0b0cca3c34168847d02f101f602580030ad20e1c33586691e163c3430d807d1e0e049c74183a90de21c44398878b076e165422e85ff0d663c22093c04b00020614001856900c203cc23e81270d661e9478487830b4907b6000802b030a00dc780800300c607b474182671df21abc0af8f0d07ce199477f8f0b05360c2c08982ad01da1cb2133c04b00063c042b4866b0cd23c2c786870b0e5e1db43c4807d078a3c1a0f6c00308963be403fc6691e1a162423e807e824f07141c386e70e4e07b41db82ad08ba054a092c03700c20416079801f0172135c2008426818b0b14199404b8002000c29b853d024d00ae1478ef700963c040018f03018a0f2c1e68eff0b26000c000910f1e16199478681891cb21e3c74180ef00560ab487f86ed0f2a1b1c8b081288057396407780030ad2049436286e90de21b9c37587a70e221e943cd86c30e621bd435e86c11cb203bc0008189000615a41338371061209ec37d8f09076238c406f8e19005604121d8c38708620ec41dc46fba002147484b46c5838a07ac360c231046a3c242c0911b2001049687f86ed0f2a1b1c8958128818b012c781828f1dee39647808125018a3a0a359c5810cb103160018569070e427c78680c51e1614ec2888f090b021a6c38886f121fe17cc15685fd0cba165422e91250f051a6e00185690f161aca062d09f1e1a03bc00185690002443c30d8eff0a7a00c406282ad22aa14460e28510818b000c29e909f1e1a15a406286fa824b396408a8f03000604943c946178f1e3c32288c2350c0642a21dad0a70b2904960008f03038a000c2b48387221e3bfc29e8031024a0edc394872f0f4e1db43be87210f1216543028f070a22155430b8634824b071422e81250ca20ab4326916c824b0004781910f1dfe00c4001853d0ad2357437486f1073e1e9c38886430efa1c843c58510818b07140018569070e00043c287830f4e1e9434d86c50dce1c9c002812503de0ed406282312286017c718444d80760f9c882428f9e06000402580631e02000c0c4828f07960f34047803b1dfd0a3e000804b0312018c3578f0d039a39640018f010ad2357c3328f0b221e3bfc2258e8301de119c884872d055a07d4185830d06860a3c1b383331d66) (ReplayFast.packedGroup 6 0x45162f08686815302a400f51438972109a89fc401084e44f6211913b8aae45a228dc51b0f6544e61368633223944de276905ea09b133c336904d0cf512f625e8426a26b0fdc20751178692445a056c4d5015940e63268fe0815b40e40ce803d015a041c00f5097869a425a899c26d223b0cfc88e5131891e142a895c4d5033943e61a690f892eb0d344ba90f92249449e3238684a24b2b540dd8abea24702dc0cc822b044a043488fc55903c9447614285f322371ebc33d5119821e0a92879c34520f12dee3de86a30cdd25d68798975068a2dec05b8199030603aa5bdc4ed06c60d141bd836522322dec6218bff0c920bac34287bd194e1a8c80fc6310cd92dee88c84ed06c60d141bd836507562dec80f87a91f861a1c82f85e91871407e4d3901f194643ec5fd501fa03e421a88cc345222f043c84bc0b70331407e2d980b70eed30f63238649187932b63188ca697571c8c2134b7b97662dec5d68b8b212e43ea4d5c5e10bbe2eaa4d3c62d0c5e2fe24baccad12ea26bc1a290f3135a138480f8fbb098a269c4d589b10b7a18b48888676a1ff017c06e4975995a25d44d883450d160dfc1b289870dce13b44d582e5220d25d61a284ed135a407c05b84c5135626c487f837b05ca18b488589871f8225d488ad01122231ecc886c6af09ed442e32490a120bd43fe1a2832906ca08ac4c385b321eb417c31687bb0f56421a656c1b703720d3487a8cad21fe2b52884c2f1220f192482f862d214143fe0ac868b06fe0ca405b80e701d60894822c05f208943f62e780bb045543ee2679010995b43cc65650f989aa407a87bc62d0ced32b60ac80b70332328c6578cad0d1a12743168f051f4532b665684ed06c60dec1d58365175e30fc2f0811b0d0e1f0436a81ad0192327a87ad0df09aa31a2879c0b7200143ae68481611a5d437e1a6901ea19f13c47e9505586de4152863c3630d0a42fe7e281aaa17713a41fb8746a16717a434350b18f7642be3d59010a1570d1480f4a9d95d617a454e47478d0e1d1c21b50a9899e18b433d50a7a0821a22851cfff0cf54286336909f8d461ef284bcfff20bd1a6e34d87c0a123146c3e0508f8ea2114283cc36706fd41ce27483af0ca610f4234507189aa1cb2833c63119c141963298684a0c313a482fc35d20bb1924342505581ae4362828c57f03ed413635187aea08b00e404750418ebe1f0281ec58700f140ae3d786a30ce140a61b29026a04b1ec43128412a03f02dc0cf4fc186ca0bf47e050138086077a803c1150c7e0b72800c4d520293fde0648a9c9fbf13540cf4fcb80de412279ec36506020df2787c17721a53c362a98f0b8072078a784c0671f953c1e2bb81ea88b315cc3a684589e0701ac03e473b889e1cea2c8c4370d4a164237ec6fd05091bbe01f81e28b371bbc1e5859a9bc3010c6f04f0180da417a14fc0430aba0a7c0f24eff8eb211a277cc041073d3bde1ec91688f4b14fc3d24eb386ca3fe21e1c09b07853a0e2b483d1004e14fc289c51300f539662af804722d111d623a846f098538c62098e198c4a164203bc57100ed37862a98d5f852e07926aec54b21091f3613782dc8f8b15f4155477f87961dfa157c2af15611ee6165830c8f5b162c0fc47a7a10a404c2ca47a5805a08540eb47a387d600e4882479b8ea216923ccc26f06d60b723cbc4af09091e5628c90468f2702ec212478f826203f23c6c06102fa023a3c5c55303c51e2682787850b291e0625b85048eff152c0eb86e307911df62af81e48eef0d141bd8775865208aa3b6c55f03c51dae032917a8ed3043c3b3c34b0857135c0ce4425884a12cc215412781e6049c8694623888a188c07e476586020dea3b1c4f908961dc23b0c0f320b11d6e2c481f88d7f191c4e045b18b621afa3aac5230ba10a5614a8379061d026604c82108e9f401484645f58af217d23a5c4f509311d162a6859c8e830c8c0cf473f8b0640ba39dc54707911cde0de8a54848b1544122473589721422398c063011d1cbe2bd859e8e5b0d1c0ce472b84e203f2394c57b229d1c9e257819c8e4712e428247218d6e12b238ec4f103611c4603290488e1b15448b4470b8802027a383c7070a7a00c43c290210791143e191819c80ab015428747098ad607aa383c53d0b291c0e3e284168e031b9c2d046fb8c16168237ac36720191bc6053801e8dd7401c35946e78d160e0236dc519212d1b6626a834b033d1b5e26a819a85a301b4168453980aa43f2288c56b0a210f1629c83c48d9b011c86346c7830e449a362c387220d1b0e3328f3c8d83070c82e415582da055235ec4e520e106ae0ca81aa8d73135c7fb41d5838607520ecc1c303b106b60ca81ac835306540d441a7832a069a0f7c1c503dd0ede1c383b683d707140f540958e3a025235bc71d0dad146e3bb851a888f1ddc22346af8eee1dd234fc7770ea91a6e3bb87408ca31ddc366443f8eda10fa002c76d000918963cc873e8c371e6439b46178f461cd22f9c7a30e01112e3d6844a863b1eb418e45e58f5a1cea2b9c7b90ae517163dc87028b631e5436d45178f02145a2d5c77f0a2d12b63b584ac8b4b1d9425645918ece12b22b9c7610959146e3b484ac88971d8c256443f8e9610fa18ec70d0639025635c8094888f1adc04a40058d3e001220dc52b0ba50ece02b83b2882f017432842ab871e)) (q (ReplayFast.packedGroup 6 0x19d4105833286371ea43da82b3856648c2114c133045108e618d8239057949663d5867c9fbb09c47ee524d81b64932826c62d209946f608891bca4af18d415252558216044400f525385de2ae2928c2f9127d12b621e84aca49f474c0d9524d81b2007a925c109003d19463288718a49316fc5ac524784e2007a922c10b003d48f6126923d04a1490e1ff84010421490602083f4a47f00fc3c5523d80d244ba139c273066508b611682a8a47747bc83a523980820e72310c6210a6948de03181f485170a2c1995235852e03ba919c3511fd548c63538374a45f0d540d5522d86da0cca915c12309ce06a28c9c5bd232508b6196822c8bdf0d2c0ce41dd8692077410382268bdb17b42f78534a2a3445c8a85229898e115287ac4df21e9176e00485daa28b0d848a2522789b63f8233fc33f0cfd069e27381a6a18f13b486351198696446221fc38b087d111e0cb8446812b065c04a521d89da4872832c35d20c935760198d5c9e0f0174783473b80621cea787c0611e1d45de1a091769def011477b465f871e197a362c05b0d893e861b490d89e833e8433286691e81088e2ac82228edb011c3b64403808e100a912c3692381488e26484faa44313b43d48fc71f8606ac90fc2371f9d48761b18684a0cb139483242b389da3f1c7e181a905661a1290dc4df09f102b61a680aca4330d2405b8125096a0682834d0690351485e273811d0351485627892138d161422908c4f920c61a12256c3f7099a12b2907c13506da0b62906c1b50e6d482e19d90a8a413135c0cf42c388be112a111c03f0446079a160c2c3062e0b0221ac4e3087a10d42354709809e1c22903c5590442078a902c06101e605dc0a9520388f219721dac007208d07ae1da81eaa403019c06e46e38a9600cc37151ff8066152c0eb51fd80ea03a2371d0850dc6075a8fdc10303b147e6816867ca3ef00fc8fb51e98a9a47a28fbc5590446078a8fac493091e0f028f9c4ed035547c600380dca3df3f241ba47ad80e21eb28f6c4ed226e3f1483a51eb8f4a1bdc131428d846a0a3403b51e98c1a167233fc1030cfd479e11285d6a29315fc2ce4fb79f6e45243b751e58a561762741c0511d05144602e8510a3c716b485a51e1859e196a8efc5230bb11bde82786f6a3bb13848dd50dd809a057486e51db8afe07e28ecc2350ae2013c13190a503d51e261aa83748b971e2436041a7823a069a2e3c5c70b9614d28ebc1cf039a092a8eac325033d474e0a08147003d47461068250a39f0e341c88420a39b13248b651cb89be455483184f8a3930db427981490365471e29285190c7547161fa83ef0afa40ba8e1c36d026a06ba3aec4f3026e06c221ac4350d4a1d728e0c4f3026e06ca8dfc36d028a06ba8dec0bf034146ee0d586cf8d9e13e28dccf511bf60f3c7af519b83761f2239bc73713c6466c0db8934a24b146429185d90c1d44360508fde8cff133c319867f21323f8a812c5af07452016268902522ed1cde40289e30e6e449281ac555206a174a129c4c92219093e1298329049d461e1a59186a0df1324888906ea29f139c8a751b7887a15ca8dac55303cd427e26a89aaa03f1a1484f82f5203d46ce3238fe08e6f1cdc8d8c4d51fad46be3de8684a353452439c47378e6e466e4028abe8e6f1cdc8738ad909aa278c1aa89ab15a613b432386850f761eac8cd4ad7814203fc36b4ab18172066a4d5c4ef091e1412402c3470e6e278c40289ab156213540ce91a915ae1a2c0c3850aa35b17740f48367049946a63738ad695630d1c543876515aa13848d48ab0a357043c88c8199054202c42ae81e2a3532b64568917b21ea170c56751a78b1207da8d2c4cb202132b63178caca347110c07e51a18bae3ec28c6c4ed06c6194c8c649ab900a278c39b89ab150d467e1a38764a33b01a40fa49ab93561eec3d58ad90682466e8548ad0935726ac18084ed1f9a417c61c49ab868e42f44d58fcea2cf459c3d74fcf86c63f3a8ccc68d0701465e2fe868ca32b1a347d85187821e06627cdc3671ff120164f18737100a24d40dc8f9b200246548bd9187168e16f45a851958e6e278c40284ed06c617f48bd85d7232a17f43d48fc30d0e180c2d08f74a32b2b645678a870682464e268867c9f3717f45a6917b1932170434685d7093a3e6a387c64904da1c3c34251918c8e463e336909f0d09463609191898d123f140d6480593c6462456b84d50d1620128c5c6491d61462656a81b912693f460618fd0a30f16fc2e080b9193907862ac81e0a30b3ffc854518386ca40328bfc34701fe06628bec303070145ee05c9016a2ef170c268867ea2eb13448375173862e0a128b6c3f7082545ae316866c9447126c4bac4ef0a112016284850b09de126a39bc9751446201448d90f90e6d459e3a88454a1ab07c486a51658c723e8a402c975100917262e685c90a69458e1ab912789ca449a8aec64721570d5c3424805900a0d3405b8199021e4544075476586ca1d92511c975148242ac26284d514b229545298a4109be458c8b28a23222245728b2cfc120be28ca8b1c4df22c344343e0515d867e18cc33d5159a08211b28abc76f1f86455626f905ea2a719243365151869a02dc0cc8107021a020c86091228f6f10f432384550f6e1a128a7c363224d02ce2698504815302cc05451499f863f3627583631f99) (q (ReplayFast.packedGroup 6 0x1dc43bc87ab0d4e499c3338374a6ab1e8493344078c5a134421e84db20d61dbc3b885a90f56114433d8677062a101c2b9535386ea41b427e53518afa0f029a7c4fd20da483a8b3d0fb0c66459a9a6c36303594d2e1b09210a68706dc9a152f986b64be2859c36121654d2601380008f6f13943db470f86ba1c3a891c34d2245049e0338126a517132c8fc501f86ae407a145c29725160a2a910c35d17113c8e1a992209c8706e440145c7871e07342e34e359e4638d411a8e42a68f0d0433d5345863645d292cc33b24b109c68e58b2682130424138534386aa485a9a0c06f05c14cfe2c58534a473107c91c41fb83f61202116c22d073d4cf628c82e0a6771b341f8533986ae0b5299bc3d31e9d4cd61c985310a4e196c2405333a4aa0672132c23504c94cc61c985310a4e196c245532f8992131c5db532d9cb21092138c44304e1171e2c585c69c4f085c10a8e26a227155488985d884cb15c4132532ba6460e7a994c4cb098e322a993c64d1d4d4c9634f8718845b011c11648d98992131c46c521189be4842991c34b022201040cc51e58a3a4792990c4d7084149761f080e8816b02d400f4f0b8a4214bc2ec478f8ab23c2a138c2710f1d477e28c91de9e674974799524b807a492a98fcf5d1ed60f446fc531d8aae08ba91cc55724714c6e4f082ef13bd1b3e94b89e08527138436781a885170a4c145531989b613e2498c93105de24ca116c34900820114116531784e2042407e5315826e124424153138996132453253118996132463c524786963fd49238332a61f01940744f23846e08cc791527d839607460e8927ca61b16641ce52098172482293ec5330a4249f27f5d20b06763faa985c7ab22e94c268f781aaa60f20243fb917510394c1626584c9098e32f2981c25712594a5e4ed825713b146ee27083552375495e94b9256a5ff132c97f53018676413297fc33b241619f44a885c313694bf626d8468a5f72c141a08ba6900b170c1a088049fa33f0c7e3820706d63f4297cc4e7024606b231dc5310a3e18ea243c1b7090d11b62369010a23f08ac021911e83c31db40f0863d08494bde8a28fff23254bc67ff867ca5d309b497441a78c7a404c0cc4173834e04740b952e58aba18da612d2f125ca3092978c62f25e102f605e810d033118867f2862109854bd60fa923700da062a05fc4d7021a02fa979c3010701493e279924ea4e70d74939500786d6401a978c62d182d4af62df92bca5df0cdc14240bf817e066a976c33b0cf908e67e182390952417a975c24d0662130a849c58721254ba6100833d06394b9e2689010a57b18bc33c529186c64a4489352498012005c089500ba01616b48644b7396e6331c5ba85c119cd2dce5b985bd24912dce95e8b72a5cb18c466f461f8c3e18da243c363090d3fbe1ab8feea5c7470432e52e19f8e3f0c7e852df8c66133c081911ca5bb1a3487952b3866e483a939c4e5256508e6136823897a349cc5e88bc18bbe2f02939c5e124e54b6e08f82bea5b309d416e42398c9208e2907c357241d4b5e38992d59f86449a93dc57d0a69483e17a8374857f0d7432982bf20c904d68e1813524f6483a969c03f0aa60792803cfc71f86401c1968fd0a5a33ffc89352cf86a20dd27e8c3631fa148ae1ad922aa59b42c489b477d808e1df2965c54f0c6d4b2625c8422a513192494452c786ae400a962c53f03b14b0e2768363035147ce1b191f2a5830d2c8d54fc987963572243c3751f92121a95fc34321794af62e18cc488db128423643bb87760fca057c20d015e1c2a95dc35709d20dd47de905ea5731774061824e856f0adc3d452b78aaa174a95ac1cf039a093285fcfcf06c613b485f52b38ca61a2284ac67521294ac629185d2856f3f0c15b92af8bba3f3a15bc35b032a3f1c7e191f3056e030c04381ff04a105160a2813f003d4ab6955806d04950ade1ae84ed243a0adc0d442738ce609ca955c25104964aa62c2912ea37b135c1a591bca54f410423452a58886130a922c6d30d9605ba35cc34b09ae1da435c85db248a17ba951c4e50ca6419421e811f22b14a867ff9276a53f4a5c37782a0a53b1eac854500789da0d8c803529b8f5242a294cc6492099401e7e38fc3200d4a5e150855d054948b6137922ca52b0d0485452938f821a22948c7c10daa485a11cc3591f86171411c8086a51f12ac236527ba4f60b7222ac4a50b521152834c43d09ce41a286ac5970c1d1d1e2748746827304e486a5251a4a22b228d3c34903b6469a946c5270a5a17c293ac57b24ea196a0b9c1730da5498e1b184ed24c63f3a945c4b50bdd4a263238c5aa50f0f346fb41738d9605ca942c1b300ce06d2941c349022202f40cc52818f5249fe7e19064a4fb18d4151527b8b1201a40fc527989ce0d8c832812324c549de1b09126a4eb14742ce52738bd23352148c291066549c60308152a4df1c1416046c98b521b22936c25104961614935c063225d354e6a98124a4d313948a241dd8b9a07728d3c0bd0449121e27690748057469c01581f500da121a0a3c1470361499e19d867a9aa71a446a9423984721a0a932c5cf01dd42ce27490b2a463017c033818c8f8748c43e152639f8a06a2803d21d200e06a2930c1d1248d497e0f9900886370d5c18d4fd19f9e3f448f9525d881a3ca28a1c4af2285496e2628fd68417) (ReplayFast.packedGroup 6 0x13bc2dc86f7119e0e3c1c6886d07de1a2c00e8015011a053c3f48cf70fb2191c08e8ea699ef06dc3e748e38c8e3b7a467ca9f09aa430c67b486d90da149c28f859c919313bc240486d919e2a7c47188af11a61bdc39b9055119221b44658cfba1663ffc90548e3871e0e341f6486399f6238c2e1886299f716f42df885699ef1cdc37b48cf953e14b428f838f0a620e341f6850b0d16234c46786f70e6e430c26988cb0c6a231c2e8862d0b7a3e02678c4ef090533b610b91fe99d70dbc8e047e98fd222f40db8812953f0e3c7ae83cb0a4e147c2cf838d153d2b3e10a8e2a953f3d3c1e68f6a934f16d4229483b91fe18c444e48318c5a3bb23d1c36f03691e1e26991ce8def1bdc76a476d8eda1e1c1c78d3d079a1cbc6a247878f0e0e441c98ed50a02140c26147878dee3ba23b6c38d1a723b342cb8eca8e5f0f2c293851f0b3d07261e99286838f071c0e4831c8e0f3f0c85946f79a82165c770464f811a0fba315c6651ea116e629385310cb1165e28185011fc916161a1837e8b030d5c1ba42c9806a4902062c2c90189158e03180a48a8b14fc2ca453b868e41e2288c3410b7e132c33e4299a19e4b8a0eac54904fe0dcc37b81d483af15140eb40718b5a43242e8404995f6164c56a40039b3a01240018d9e809301c41f28e588007000c6bb93772709000e03893730efa0a640018589213a01c49b980030afe367a001c0710eda0cc419280491b3e0f9400190fd0b41012602480711b521df414c86651b4d0126038877d053201c49b985810af6161c0248d931b4e35b46cf8da50a7614422aec3dd0e21151e0de9356809701941f0804b011e44140c482dc889f0624047407180e2364c9cb8d9f089e01c46c993971b3e0e3c33a84c1097612d40e5855d21264b949bc444f9b4e0a7e3328da9272a3672134c67506620cac2f885f70b0a092a12ac5850bf501c66c1829f0aa6151c03882550092072c9c186750ce6369c315844f04d22bcc41d85bd0a6a165c578429f8a8e01c412a8049053e15746cf85691b4e113c5798adb0b7a1c1a14fcd9f0ad2151c03880490ce6181414f454780e2095402486750ce636842ac85d10bfa158c6cf8569053f1c1c22786351b4d01c6691829f04aa0eb40248da700e2151c68885b907e218aa2dcc29f1b4e16e43278da08b73154c33a85630ba1151e14f8da70a8e09540248675066219cc19581cb23ee36842dc85531bc218ac39788490a6a15fc2bc8d6d049a369411a8a9e8e5f19d43398dad1b2e165c29a862d107518ae568862d15b116e61d683871b3e0fc42b4860515a220c456c8acf0b2a18ac2dc8fbe80e301c4691464f881a09a6571862d15b501c60218269052e404c05b807084d309546ce864f053e012425d832b04d2367c1f587a3078b4db46a042699aee3684192832b0ad20f1430287870df20dec6a08373159a2b042e182688c9f0a7c6d386750ab217440408d770ac619ac6cf45638c1a36b2216c42d0ae5157e339858923c1145e4d38ad887430b6c84040818086357a024c3cb01020e840018049077f33f41e78d82809301246c943a18796396412ac4c1096a108c8fb842084774e0467d83cd19ed07be67e83d11b250206040808300924e2c9bd8d9d00c200541e586750ce612ec25f81cb1b3e154c29a85190e5e41f20efc4b523a902061e58d9d02be0c9425a819c80e30cc419281df03ca15641154049a73201240389373010219a43328d7925ca369a040c4bb071e072c25a86750982157c8498da880e319cc6c380712722363a038c6690cca35cc9728d8c80930e3c33a8331098219cc25d832b096a0cbc0e58385273214f41e98071267e424c29a85630b060204024806f00d601941df8ced05c609546758cf11a16341c15c823b038a2e4c5c781ef0bc6193c1d04081a7320f4c03883cb19fa072c3398675071e14d42b1933f0072023c6ce910502be06243888d6d1a52348c6bb845d010101c69cc83d3079615742ac85190a7a0e141558795009201bc038806519da33c46808d051a1233ac2b5938d1a0e169c11d8267272a342a133c1c50c320ae428b826703dd4e6e11b8b0ea733367c9cbc1cb0aa649ea372c6730b0e1b9299fc6750ce60e3c99f46b58bd22e8223ec47d0d694dde33993768d6b19cc35a53958ce64e429c9c3cd0e754e462c384790cb14e3e02a80771b4a364c7818d1aa5cb19cc14c92e4a71b19d4198832b0b063c0c12585faa7170f2c72c53898c020a329c3d08b130e0bbc4cb527b8cea19cc1c7927aa70b19ac6d353838ce618d26bcc665051e35e29c0c3d107a635fa9bfc6471725229632388a49b2f0c94195837b0d1d35ee6cb8d7b0cd637026cbc6691b2d4df623d8fcaa6f7364c1e68d82a6f336a43348d76a6ef157431a53758a3219629b9c6750ce6072c1c6855f0a690f161e2866b1b79365e3328d789b13365c6c483cf1a05075e10b81d69c37085c70d46f78dee09a29b8c5bd251507ae2b581eaa52713b41b083b90bd21b54949535786ae132c9ab521b898e486a9b7c3410b7e4a2a9b6c1b30e6d4dae17792cea14b13c41b481b284c3017411a8077214a09829b4c0b908494d9e0008f3726cb0a0c72e53638bbe270a9b0cb690b8632ea9afc06303f14d762e08a8ea49f0da4927535b82360d6c149535989aa068296dc26d25b54d5e19d921b2422))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c3bb88448f93149c28f838f071a16741f8477789e21dd626a850884c31a3c00ac261002a1f24296851f016e45ec2e887c90a3e00343bb80ef06060792130c7c9002a0d14296851f016e45ec2e887750f920054296851f016e45ec8068d2922b6174491a40c186ca1f3200cc4df2289005606087c9068a078c2938765002a0d9c103923c802b149c29887c9068a03043b2865b002a40fc00c8369244a3fe4452863b10761f242fe821306e2078c1c78f691f66098479340198f92005400c80dd1af11f5e05b8224847745848aa40c18f92149c1c78531016e40546948fc1095e196c0609335114a3dca060c23b108a1f246948fc1016e4054257915b01fe030446c8345071e007400a8499266203ac26f8115029a01d41b487d906f60b9427b876f0ee63f0c36581710fad1f3617e87cc9013191c7ce47f7a0c641aa3f7c80f09be41aa3efd1110a211f268bd87c88fb30da40f1852701ae09448c0824f06463c041bd47d78fc642cc3eb47d3886238ba3e4c23b108a137c8ea46bd918e214c2e188d28d53000c10b8000847714b428f85b904761a2c28185010d52174c3c388631b423f92354c3450b7208ec28085030d1614b428f86a91f761742354cfe50cc70cc48cd423b89aa08ea214c4291b4a10c468d4429871e364a13cc3bf1b2508ee11d917b21f214b428f85d510c6149c298902706560d947f284ef0cc622947c1423b83c614b428f90f91a72176430841e38a5a149c94681e3108a08ec3458faa8477078c422823b09aa1aa47f2800306620c94214928d0bba1af43048279044e1e1c401885111663f3c3b6cfff22e91af60f1884509aa1aa4447423b84f208ec0f1884509aa1aa47f28429251a1774296851f06ae1af40db90f91a7214243fb85d910124c1c30585c30f523bac6d98dbd1f86199434146bd83c61bdc422423b847617743e48fcf0f761eac214823b03c6211487c8d390fa645d43ef46a98476078c42285b90a4e007400a853109de1404278814f0d7a196437b87d90d5233dc3e446a983c6211411d85b90a0213c4277801d002a053c35e85270a6219643ec86f709b217743b687a906ae1aa23ecc8030fb204743238eb08edb078c42284f1036e43e469c93068d7b078c42284f109de08ec3f486f68a1f133c21e810322cd10a611d81e3108a16e421488c30fde234c1ab848d11fe24142728647224e1ef43e090190daa3f848408115023e207445684f106da06ca214c23b03c6211446187ef0eda06dc13c881c8477078c42285b9091e46c411d88c311fe2414161889c847708ec0f18845236216e4249848f115e232c44288cd0587191c272901e84770b0c0f1884509aa16e4946838f071a182c2cb8325047606140ce42c383c621148d8863b08523e2a13cc1e3108a14b429390550bf509267f283250662000c1124243906e21242e1882083c7078c69c85dd11b2092485f827906de090c7a242799c864ce416a83631005092629685270bf64a3469c88d909be177428f83670a7618248e7827901ae092213cc8d9223213da124c4df22e213dc3b78fc30d7a20fa121c4df1a72177427b876f05863f0c2798e431b11078e69c85dd0a5a149c2fd81e30186035c12182490a1e149c298882f201a0d1c18082790cb620ac19986491b51143e26f83570d0e1f0436a850f267247cc26488088a1f0d5c1b890af037642ec40541e38a4e14b42fd8d390bba03a428781e3069e0d9c46c882f09be4ce434381bb0f82203c357906a83c734e4293852d0bf603a4287808d09be35e4296851f001a0e340f180010bb221a47648ed9042e215c429839710b921a639b8a9f03124034434450f802a0dbc7a291c30eba06bc25792ab240a143a161c5dd0ede1dc47e187430d0e1a0418c8357116622f445a83f7058610ca8f0c4af091542fe29685270bf53eae29d85fa8f4f14f401987a69e93030c85f47a381ae1e8a7a2c0d7036924361a088e7a5e23f3a434d09d099613dc3b887ab215e4c1c83781bb10a119ae434866b1f5a199c7a2466b8cca19ac7a448699e8e3ed43348faa907710a441d486390c6243443485c111cd4756410883720de212213cc01d0a621d947fc8278a39f0d3405b819901de020480648a58c9222928cdc003044d362616a8fcf233508ee11d8d88a3370d5c40144498892112a88cc76f0ee23f0c3d58fcf260d44160018331064a089a766c33b2325390e721919b0fb1390e0de8e428e5f0e343978ecca193132427081bb09ee41bc45c877110a21eac88b90fb110142be45981bb1011427640e81bb1185424e1e88df0a1031fbc9a18904a0fb12647744d4587963512836d06d06e941e604680e89fb342bc3b84fbf8ede13f27a8c4dd09c2202a1bec2fd06f93bae28f85310c693b4e3248f829c5713343db4d8f871e13cc09b91c92661361e06b8d79816e039a6b9c0b71fe1357e3188fe29a8b127454f40c187220e342e780c09a530074006834d1a5134e61c8838d09ae02e42114d29816e348e08981989a1748d43bb4d098d1a0dfa683cfd90f1134061ab8d009563135c5584d01866e4b5c9074b7b89e64c52467c26f05fe4462214c62d08511cbe1c78ed30e5e0f34775488f9b5a3f92214c62f111d030626b80c108511fce3d590fa8c9f0e3c1c6864e8b73135486185b90fe521b63238b7b224d16e628590c30a0a) (ReplayFast.packedGroup 6 0xc33a86730aae06fc2e985d90bfa18242e38269000234446d280b51ad909a60018d611a06344c6da8d6f042a4762133c00306620c9411281bf0cc5098e0348d9f04ce36b400186750002360c019854b04d236942b2860304c60a3423b87a70f0a101482785d903b215546568da6851b4dec339829f097e369a131c603000600046c1803306620c9410982250d821b8482786f90f0a11dc1e98cfd051a35b411a826284d3360c00180010cea18241348cfd07a6153c10985d720164adc20282311b4e357438f85f90e1210822a7c3d30c12000c00080330cea1b8c36084050dba01c42e885f90462155438485439b4e1086332842084d309a4001833109820c9425a842323cd09a606f8268897f155431a428d801a00d419784bf039a158c031878d01fa02a2133cd831b420a3413385670ad610866d4855f1ad90a360348d9e84cf12d4260842100060cc4192822704ce4dec6ce83d319fa01940c4828d081a34441dfc035011d0a363548a8884cf000c00086050a8600cc10b85ca80d300346d680030cea0cc4339832509760cac13381cd0afe01fc29a85a123d244042a8860b044e0a34034936d1a8e000c6988217150d01a603485710a9e0efc81b8d7e8ae300343398675039a14d429b855f1b42369c6d486191b4a000c00081c3070a169c2b686990dba33b22a7c325096a029406f81a085f70864686428d84ce36b42d083310c160cac12891db00c603a2133cdad0cea0cc4195828d04ce15f4781860b20fd099e6ce9395065e0cac17d82e30afa000c1988325225a47a4880859f247a089c29b854f1aca35546b18d691a4e35646b382350ae2169c02c838504cd153e197832b05c635b42a785b900b20ae47c18dbf042e4e222dccd2d0b7234aa2a7ca91150608d435e428d9b5a18ec2d085fd0c1618342a78da51ada017414682171b411bc637885e90bbe2f32378cbbf0bc2334235ec0031aca085c6dd463b9ad6000c6ad8331064a0cac2d0860b0c1a09346cd82271b3216e611a821714fd153e0018000816b08d405a452d8ce6153c31a43a186560cbc31f83a08a4f03dc7f3831f033902d610a91ea8157003405580b48727003405886f0871f0e3449982f5125d0e3617b82f915410076006855923c500567b68e25081a3d3a006c01d002a18ec29683570b7221141c6800d0c920e3c08a813d0526131c450438f801a00742938393071e18fc31d91e11fad007629683570b7221141c6801d24210ee68598fc50771149e41385b9108a14b41c686bc802b18ec29683570b72211400a838d001a203c263921b24221dbc31f85271f8604f440590b30ff2193c3fe86bd866e4d3a327c2ff0f3118ee29685b9108a00547a8838d0c7642ac3e086af09f918ee32385b9108a14b41c69357120914c617290068a4f005432487fe8a3f119c768401d8b7200744224015801a16e46c78015071a0034293851f0a62196434886351dea3bcc45288cf107516e637b838d801a149c298864f0b72123c26a91b10c7619641c690cf09e222947f2883b1b810e3632785270a6216e4006848f0cb21af41c78737071a23dc32388eb075e3d921c6c64f0d7a1cdc00691b10c7616e4247838d0f0e224c69c863111ba0e5c7aa47878f0e13b429683550c9e1af439b800d236210f43239127203e1ef480c8469075e222a3c3c64f0b7200348d8848f0a5a203c40982c30ff91cbe323901e8c9f2114327852d0376005440787ef0ee21eac905909c8c9f00346c784df1a722364296864f11de13dc3b78fc3215642cc43a80d723862292327c64f09be4574296464f89be34e446c91608a5b00541c78393001a14b43278b7b117a1af429385310cb2191c3488f8c8c9f0054401852d001a1cbc3b78fc3243a193c248864711791cbe00a880309da14b439786bd8d7a0032397c845002a41ac45c452d802a22bc29688450f0e1a44397452d802a22bc54f800d091e14b23c3c015001a34e445988af153e13d424a8d8f10064324461477581ae470a3a5c7510e791af624985b88b2f191c216c4e5087a131c27b876f1f861d5c342868108d20c64216452d802a22f400685270a6246c432c88810c7622e432386311b82165c7da44298c5a133c3db43919db61f4c767427981ae0dbc8194261866e0bcc1ba42498bd20b52121d1bb046e0b520f1c4f30f45007669c88d8801b003400a801d108a078c45787db037a4d5c46941e39a8a0076006801d0b7214040f190f91a72165c19583250dee3f7c124824301be06d413042498a5a147c2ec86bd1b41090e1c7838d04f100762dc800d09aa288a006c01d001a090c2dc83eb03c6184c0f185b90b2e0cac37b824921b2098621487d8849316e4280850307d6078c296851f07220e3406f860f0492408c2ec401d848616e424682610039090e3e688451dc200543e781bd105d0036121800d1e76005441782f90f9d00363e685b9091a090c006801d8eea0054293853109e219647708f8d0c8e1fa2006c51f0a6218d42dc801d001a140c2cb832f064a000c15181130339090e1c7838d0f920fc41f7874b0c1a1f343c390f90b2e090c6d047d9802a1f6445a47cd802a1a423a5c38d071e0fbc00a830d0e961f3424688451c863b823e6c015061a0e341c783ef0e963b8400a85270a621fa432c87cc8fb31f8c0db880a8f9b191c7c6474ba392)) (q (ReplayFast.packedGroup 6 0xa8e1a582a28fff06ec8dd43a5867a4af213bc27707491ff680387128ff3132c2638af28fdf41b427c47e9817649923f1c1cf03961f5e1a687d68f4f1e9c3c441cd839a073c126824b0bba3d223edd21f23e51f6624990c28fa70b9c13692ee8f9f0dac17147cd89e206ca3d3c7131f8e3f0c2974761899606ec19d82f51a0e40423add01d2631196e3b08e150432085c708456b84da4b7a297d1f325723f3a14fc7ab2349074627084cb09f1006e0e681cf06de1f32009c533053e0d94294865b0ad614bc1b38369069e0734009801b03a20c0c0a687f109da208c3e5864902363a241198235231107460e5829f063e0744297456b853e0d94414452f853e0d94414856b053e0d9c1b488230fe2207c412819509da0d0429745d389964d1a2b5c29f06d2206414f836710f615ac0ca829f06ca0d3c2e988988e1f17a4064918c8ba7219497488a88ad70a7c1b288a90f7613b414f834f20b914be100870e853f1484299875b064a1f3c31b881f053e0dfc34685fd0f0601a41e5852f039a072c6b38d71042a085c68b8dbd1e160abc202841f1b6e36342b587a6853f1d6c192837f103e14843ad852f0d16174c14f47cf8eb63f04192927d05ca211c41c881f10520d0494c47cd81ae092a3e4cefd042a387a0aac1551bd605a46e3415582aa059c72f47b782da0584746479989a62eaa3c3c4e7023a171a3c1c8250c5e211a3b0c219042a3ada3adc3471fe900761b5820704a20d34199827504ee02a400e47098afa1aea37cc251256a098a37bd1ef03511aa600780070d510a9613782ff05491b96267844a8dc7047414946e1a2c242ca36dc36f01ae06ba360c397099a116a35ec45301fe17ba35cc6310f6d1aa6278822901a606c234cd0fb203a41aa331c3971ea518ee1a384d51fbe18ec0ce465189b60eca31dd0a50a8a3e822f6c4df098e40b487d401d840e092c7f8801d0449172e0ba865106e9172627890d9001a06ca2e3c1b706aa16e692281a88b4f0d5c908459f8c5e0bd49aa4571823a41a2110c2cd246d087e10f82210665151604b803d0019150e0da8535863e067a23ec06b20910f16212840300010ece26384f8874310f426d846a8663134c284409b8b5e026c1d1400d801a3c22197c00d249d0a8e0069332854300349304299801a491a146c00d24950a060069254828b00340a24229801a08a2134c00d0d71098e006924c815b00340564255801a1722123c00d0bd907be00691d28153003405441eb801a4542093c00d024d0416006810483cb003486041d5801a42d2095c00d0a69007e006801e816b00e40f2406980d20a8c6ce80b503aa04aa0efc17b0ec107560ea937d03aa0cac19782d90dca4de20eac32f03de163c131910f0ce60cac22682d91af61b6c32d412b8256075403480b509760cac1978d331a6a06d40ef89e30f820d8c27686d50352045414641df80d202d409581d509760cac6998d35036a0e8490e89e28257075403482a3016a000c0ef8ad902562b5426584df09f21dbc7e18d3319de34c469a804f0a7e0e84908934b0d020c440f585ff044d04ae03480b5018607546ce84bb065634cc69a83a1218e353c4f18299025606ca113c4cb09be47e20efc0691b3a000c1988673064a0cbc02f815f05422a8c14086370aaa089c1348a8683ab20cc25d832b0e6e4a149b68325096a06740cf80f3072502d681b824703aa091c05a80690546367425d832b078a095423e90370766037c0ef43b38a8612ec195920d1a9612ec195920d0c0615141d98d3c8a8b000c2a28570876712ec195920d0f06420c1d98d188ae3355c3348d688acb472424d4247816a36b403482a3048e163c81b82631b2e00ec2b282558cea0952123c2a3206e07ba05ac2a3206e02d40f780b5206e0756151806900062b646d68d9d1b2e17f4192832b06f61a4455f81d5126a0be46ab8d751d0633ca0eac357091e2b4456992d1241502d66d680691b3a0a8c192832b03aa0dec3489055016907562c7903704c600ec6cb81d5048e159689d860e83ab40dc6a0832b0b1e098c8878d970bfa000c19882510c1235dc0008da7053e07522afc43d0ab7133c8b3454f80760e7a2a1c5670aca36fa16ec75b05ba07d2296c7070f5112fe7ff921c890f40f4241447788ee121c58c85bd1645121e2e185bf181111de6058b250b82309a151cd9f00d236b4001867305464b2c6cb860d08ee00046bb827f1b4d11de0018331064a089c14f8a808547000c192832f0a5a0a8a210c03b22d10bee1768486850700dc330428180060a0c6ab8d670502347a141cd2504fe0a0c69042af8a9a18342e9428d85b20aba133d30b0e29098e9bd8d9e80d3098c03481bf03bd02d639b8d4080d301a413180b505f6018c6b6833100c60cac02f824b0076099c33a828d0bf614648b442fb884202d2146c3310656183c1268d9f051a0bea210c325096a02940ce42fb8c1e0bec14f8da52736346a146c0df051a0bee3028da0851b0a3458782351b4909a606f828c816b098c1338069016a09a46cf81ef150d09a613380030cea0a7c2ab81bf0ba617f400082151a2633a47418d0e816b36b40348263016a09a414fc6a91b4109a61d680031b3e000467e802704d21b02146c003051a0bec6b1428d842e085468a42698dba17e41348d6d039a4cfc2ad854284d3013c9c740b584ce) (ReplayFast.packedGroup 6 0x115a431cfbb09aa219c1ab83391166240c4d587ed0bb60be455880ff241202e418f80eb00ea00dc2e585c9036e206a3cac22d11c9148605f85208e670ec477c93588907120c2c382aa8e430e7c11780070f290f5e1c2838b21f618cc84d422d87ae08b486b43d7845a0f5c406819509aa141447e88b510c50f5e275885d11a2217440d88a310ba13341ab838507160e1c1c4819509da15cc22587ed0e661d343dd888308a2114c90e83d70e41228e42e88b5213e240a414c8291dfd22863a1874c845b08b4450848f11061f940db880d20aa43e4438825710b5220e87c84cd1106217440d88c320aa095c43e48a1916a22e442e890291070e2c1c4819509da06dc2b987ed0fa21af63d49174845b1af4441822c80370ab400d4883891e22842788fd30cba3b7c45a8649114508b635e840506e213ac1c28387093608b440d87ed05f2472445586491dbe480c7638ebb26560c22116c4eb09361af41ab840509a20cec42e880d11060be41ba87150f5645d4933901110b6189c446822d070a0e1c8e48ec72406214c44f479b8f36114a461d0f910cd1af62768195070a0e2c1c486bd118615cc39c874d1106114c07f86d701421042441c8bd0fc91af627584ed032a0d5c1c2838b070e0e2435e88c30ae620a439087130e661d343dd8261243a2234441845108a60f5e332815d07ad1af6276819507160e2435e8713118615ca35ec6bd1187133426888fc8d7b13b40ca838b071215cc41487a90f76487435e884711f91af61c4838b032a15cc3a684d5070a1af245ec48f117322d447a48af8b260f52417c82f073d228645a881090e7123487044eb89d62284479885d11d113ae27584f10f4622841c3838909d221cc43e90b30bd21ef43df87050d4a10e406190d90e3a0db408a88ab0c920bbc11982c090e713c43d18873091a435a439c8a1116a21cc67d88f489d72284275881b06ae22bc24688b3102122d61ab88b2913703fc08185ef1135006e32e801a91670e2c1c38647224e139495348af914213ac86b885d1019223e225888e915b20a43ac846a9143227427588a10c42206a450c4eb113a0e141c488a109aa43e480a917b0fea028440384d1115345d42e188a58f62189420a48a18c422272383c7070e9922761c2838b116e43e442788c1099e0d04316909b215122663ac85a908a520962768363104a485a449ce1908212216273819507160e2437288848e4306541c583890e41209636990191049223e3dd912691170cec3c448858eb22092440c2f91fd511661c2838b0712133c316845890f715cc94d47218e4206a2275c87b1086240c27784ea90f7210c434887589aa20ea434c19511ea2196276882c90c71364277882d11e921761c2838b0c5a133c84d920a908f0cec93386670f1113ae27590cc8943112c25044eb891a124c27588430fcd20b6267882c9087139c1c583870c8e210c234483d8c260fac07444eb891a13ac2d4883d09ce2094421d0190f7a453a41ec385071623d448188358c5a133c22844eb891a1d64275849f104a23d4267890289d7123441a84eb09ce23b241ac759032a209447a8903105b0e141c583890c5a169684785a4904b0e2c1c3811d08d512863ac882488af115c250845a843b087414546ef84de1bbc15447db9f8e3f0c3ed482987120e2c22548258c8e11a2252d0fb0ab61ecc25286af0765208e2f48746903f0d346b947f185de0bc417589728fc70cec91992668e830e4c3a0809e8f97041c1c9478d89e21e0e0a281b28e77132c85891548a4f149c26146a98e761e3231dc5df187115162aa85af0255004e00985448c6f004c35445c980261722310c0130c750e4e00983928157004c055400d80260032197c013065d16de009927a8547004c151453380261882146c01305190a060098280828b004c0a24229802608a2134c01304d1098e009826284ab004c12a42478026091a0f7c01303dd02a600980a8815b004c05641278026049a082c013020904ae009812a803f004c00f452983724d6a02cc0590b6d14862698505097202e489e8798839f06640cd831f039b12bc0d941cb817203aa00dc64d1dbd004e009801b039e072c42e401b908e1fc400d80131059006e3f1881f0676006c12b8823039a0c7c1b5920910524d1441a401b8a5214840e785330396210c009882d00361fc40db84d50f9646c43eb8825103e211c31b8783135620f432c914f0c8e1eec78a87ab042e41ea00dc01310c6207c41682570036208a431d0f91087218c009884290c7073c0e5801310bb20b400d87d710b9004e3f1801290bb207c12b882290af0d2c9044843905a1fc40dd884290a7192476f4851a4161ea47e191629093428c8a7484586760bea0fdd17903f520fe30985ad0c2920ee24690ee83b7076c15047278e4e06ca41cc159093520de13a91a2906715441ce482f800e4122415c4cb0c5e1e8480848278602197229ac1b1035e12bc29a473b8016001c0a946c58d8a44a439d41d5859a0b1407e401d86d6475c103824b03e2075400e47fd8ffa1e22311c77d0849173624781850c4619620eac36b040e092c81986730cea44140ea85cd2009208694e8770903b0bd43f74819a22e448a10fc003043d204e26f915c901f0ba496d480b809e01da2a9c4ed2699026e20c809a816b154c05a480385d64282116d31d0459))) (q (q (ReplayFast.packedGroup 6 0x3fc47c83850716212c4218452909713b40ca838b07121d342b98843a2f610d21ebc1df09e60f5c07f8843117e48941b489090fd606cc47c8115100e1b240b7484386ae0f5c07f81df12120cec1ba87150b5223e4403c3850716133c22943d783be1e5445f88f923922424453833b099e0f5c96788970e2a0d2c2f787ab0332135c33e80b711be1fd62e188608f2b13cc1c2838722e20da48ad809703660cbc0208ecb08f63b1a116c3370c6208b41ba4759814245fa3a9c3d907611cae00981b28d371374837461787160e240ca84e103721d8a2d2c4430282042c395455b89c2132c30b44a386764daa244c3850712229497643a183be132c26888de85330a643ca8843074110d60ef88ad11f2133446f43a183be0e84262849f09464c147eb85a512110e860ef838507160e1c21a80ff021a041c1d0881b121223f4451845311561d343ab865325f90e8621a8107021a03fc1c2838b07121224229874d0ea61d5c31283a1014202dc2ad880709421fd22adc0b7014e028444c82292302212c34d888c8743043c0ef83a11022225a1d0c10f020e043407f8387074204542ad8535913214d2244c1df11f22034451889f0ca6122221ac1df07160e1c21a88f911fa203446b84db0eb206640e7834d022a216c235901b22e91d6605880a71166212a21ac1df086a242446f88150e7a02c4053869b116622fa39ec1df070a0e2c8c38199112e0d34319886108a242648bb469b83be02c405380b70452218436d825710ed10d61c2873d0eb2206c4728435014202c405382290db621f434d88f2886b0e1c1c4819b0332073c257831f022a06d4061843511e51d6626d838b070e212c8c38199069a21343ac846b022a073c40887fa909b0e141c585a90f561144319888722ea2132425c0a10162029c05b88b504521b6c42588b110aa095c437484b870a22a442588590d3741dc34d90b291530e141c488a8916b0e141c488358fea22a4403473d870a0e248ad80a10162029c05b88b310361fd440385c3082a1cf43a88834916708a40e648afa0ee23ca456c4c70992235a446c3850712213c25088b09107467c44f45a583be23e42d288968f2b0a640ef84d722f602e47eb8ab1017e041c1ea8883102a24243ca88f9112e06542d2488381fe220c2ad888c87ab067c18f8899035e150c09983d50451226606988989147470c33f8899819e007a2adc38b101a156c3fd488d916a2302441c4db01fe065444188858e6623f2441c1950996185c45b85a510fd219e0ef8769102f225c47c8811899e0f5a3cac1df09c623c22d2c38507160e2426786330b491cce1c2838b0712131c3cd42998532077c3f5881709961fb233fc0d3237d185e1c58389032a06ec3b1448989b60e2c1c392fd0e66406418c91ae862b0e2c1c484f90cfe1dbc18a85728533122414c8617116a22da3adc4cb0eb640423a5c33705e619fe1c583890fde0c643b14617a2f6235c26488168943170c20a44978c8e185a244c29903be23e21eac4b90e810a660ef83d50912205424b81df0942237c48484cf0cfe12bc25a829905530f5c44b42998d9a0e141c5834b26464cac865874b0e9a114c07f82a903320c9c19680a7250a0a623a5c4e508ba0e2c1c38757102211ac4338161110919fe26781df070a0e2c1c490df10c2170c33f8897069617bc0cf80ff0142114c3a584148943077c48492090696143c44b449783be122422e84a1092e220c44684e5070a0e2c40887950e9a114c0ad8eca91071174441449783be0e141c38d851afa33d41f084968943077c24484a1111b133c48444a189ca11742508867070a0e2c1c3816102ce226423544a189ca0e141c588110f2a1d34451448988ba077c1c28387094212246c28d7d092e0f844468cf48913128422e81df070e22b424b8d95091233fc446c88d10cd22b625084c709ca0e1c442888d09f20e141c583870ede1dc43ab85a908d6228e0ae8452911b131c1c2838b070e05840b38899074122164428d9507ce33e2442c3d907ba33fa250c4c709411226032933d0911220e0ef849890cf077c1c283871a8634ec4338d36839b0da40e6872c8b6b131c1c2838b22b603fc22985b509ed21a607f8ab090cf0f6424b486590520eca42ec1df10ba22fa414c7710b5220d2412c10311050f5644281df104a06e448441df83be0f5426784cd111a2394275c0b920010f5644683d5102e240c43484ea902f128418c88b290230e2c1c484e50ae51cce1c583871051077e1ea88f503be210c40641df8c42077c45b461785ee19b2275c621102112861c583870712139425043d587aa223480080a109d610141a387330c420e1487c861b0d16360476485d71ea6185c47d890b10ca205a30bc6170b82219a30dc4d512e90f5644684ef09d60e141c388a30ea6186c26a88ad118a0f542c9921311c122b68bd888c91472234451917b11ad228e44684d50e5a03fc1c2838b08a6133c44ed17b11c920d61c2838b106922360ef889c8c2f0e241c284d108221cf430b84eb0e6e0e1c457486389de43323cac38b070e22b2116d32508ad077e0ef879510ba0d5c45e88b309aa08b427589ab0a42236a0efc79510ba1f943ca885d09aa08b42758385070e22d446b88f509de14149048ab1063e0d2c31c888d0c5e3b740db880d03664df40ef8f4c8f2b218c3ca48838c62) (ReplayFast.packedGroup 6 0x982445c07320a20fc2148c0030521222634388830bd245545c441c9a37207248498f4a910f0d8491044a582061292442c4b3013d220e8aa8c2c8c9f04f43274877827621da43fd1cb186921f6194928503c9098e279836f036a06cc0a0826290ef04c400f487185e2442a437c3bd07dd21ae31886178c2e4552433c35f019216d242fc4df10bd094e12987c090cb1374835486189ba1a622b5c7f721650ba6174856a90bf458400c485d818a1f9c123824c90b70044003811290b3273c2ef89c08f9f07cc3e748558c6219c2116c2f3020608b2427c4c7099232da426c631020648a2425c6491861210e3248c5c906b1a34813482d8c922ada11dc4df047520ae18d92ec8e4f04b40838726905349bc3de441b8a3a106a411c4930165206e26784d1196d205e3d48fc3216631f240ac39708212046317862d182902f61a680bc901b3ffc87d4005800a073a403c649166120061b4900c8ff70d0422c47f58c924dfa3f6c34109be11623f5c5bd0b7e2d5a3f3c67320b51f9607e801e8fc342cc66545aba16633420e7c1cf0b551f760e79140800b073c002469d839e1a723eac64918a11f4658587c7a1662d7a37cc5930cdd09ce77c83b10dad07761a5870681b70bc4316916b221611543cf40d9840e0d341b781dd04e6469c12382510df2036c06c8fdd096a0a8a3cdc4dd13811e5617b882a8eb33f048e58c488ea70cfc9b8438b8716317a3a5c2ed247507f60e783410ede1dc47e187ab1f9e48749a3867d0c3215b42a085bb03f91cf61a383671a111cce4b483b913811cae3248a3a8b3f200c82f849f0b3d1c1e26a8fdf033a00f4372c36d0f1a025c86c46178c92200a2dac5e9217515ce854855b9ffe4552244c2f90fdd10d6265843488b342a480e83b288a7180499c44398bbe4ce221ad02d22e90f5e19d905f1f7a4daa1eac68b0a750e2e32e885287131b443dd921d258618fc08a80c0870f0bf495f4385913206d218ac36909e61cac8b842a98162226214ccab10172135c05f810707a9077e0878109230e0e4c09d80830319073e14c82a9062a0e1c21a81df039e0e1484b87d0870b077c55881cf0fba0cbe26f906e839f073c19784cb07120e2c26f81950ae61dbc27b432f9562132c1978199014202dc45a432f86961fec408880c839f04dc8e0875d039e0c9c18f83d683bf137c07f832f03be01142298811100e11643a68319032a3f0c3438385021e041c21c87fa870b1f1c0f187d50bd21f820efc0ff08a6077c1c284590d223642229c8b70fca156c0868107101a10e644c875c865f03fc26584df07160e241978195089611643dd921d0fca19244414435870e10d42658617065f132c1c2838922f610e48ad80a1016e02c41974439a2f6132c1c283890872028401e80b7065f029c19788348873405426f84390b6a203221cc4af01fe0e248e4836922e2078c94280c3019e0a04229889f11d210e443844539022201c444870710d510d62658617070e10d44088489037a200443f84f30696169490488b10dca067c0cc84b30222114a372c4cb014202dc454884e891310d426584df091110d62a388b6870f10d41c344a19fb213e221ac4df086a236c25088f509960e141c486e509ee1dc42f285a908221d6440346e5899622ec0de87e7230e445c05088a910bd128626f886511e9122641484f8886b132c21a87e722f6482445d834b037a1d2c44844358ed20e1e448881111e90c5614c8903062a10d415483890fda0e1c0dc881b11e613cc8b891c90f46030c455887d08730d744114387862a0aa426f83871036227421a87ed0552132430b4387870a0e1c27983690f2a45c40d980ff11fa004c39990171a6e350c3a98d3a862b10d415484df11821fb40de843911ca132418a443989be23f426b81bd1136122218ac2f9062910d621c82a90532240c21a84a101fe137c0ca88848943137c1c2838b07122304912872d22b6206c26284d70142065447285730e7222ba21cc2a906e2137c0ef838b071210e447e84c70ec61a446a84489870a0e2c26389a7076510e615482990376240c21ac81b074304dc8e0875d064e0c7c1d081cf07af067405884b101fa22621d0c10d020e2262154c29903be24041eb82a90fd610d445f81df1212219c46f83a10872122439e88f88913077c05080b70fea122221cc1df021e205a21ac1df053224041eb81df1212077c15487eb244a1282154c1df12121b9445f82a910c210d440a84f322e20da406181b30282077c47c8369250a0e1c1c487a3072623c443b915b09d217a407f84391142201a21ac1df070a0e2c1c4819509da45ec46f83a10b8615cc39c8415014210d2154c1df0dca22fc4848fbb055220540ca84ed016e10d68bf84348553077c279917106d206cc47c81411f760e840ef889925060aa2372c1df121206dc40a84f30f4621dc12b8861069a02dc86f88f9033212cc408889702164a0c229c8990a6a06d40f78329013d10d60ef838507160e2447c84350f350f5e0ef890903be24041eb84530dca128640a819509da1282372c1df244a47243f582f1114d114e0ef885d11f10f5e0ef83d7102a114c45f88f9121213b40ca838b0712222c37287148943077c41688f888a7077c1eb881509da06541c2838b0712114c8bd915b11be10d448480a1016e15cc43087390941114e0ef83d7102a)) (q (ReplayFast.packedGroup 6 0x31c0298909125a00ac0dc8053018e137c50e8a150c5a21c45058fc11412218450948679292233c32487bd0d4645ac4a840c780a6242449a88ff125e031c4338928818f219c48880c7122d219e43388cc925f24bc4338938926b014c49a8909868e242249ac935005623fc0dc84c9134e288e11d8a3e934f06e44d349e389be27d4438862d13fd269e1b084df134e45d43d48fc321661a143248a36934f132447c4935805606e4497d1c911b2279a466c94f13861db4466490386f20cca47fc053068a23fc4818909125e245c129c4df04a64552497c0b722b624bc68585b310ce270c4c590f5137d24be43389c313161cec4bc490b8f523f0c859891e91ff014c0158345120623fc484c1f5118523fe0dc84c909be08ec51c856b11fd241626e86e0920702dc8ad91c904133f0442d88fd04120374073468189be458434045fb8bf61852480c85b014923f61a380b70fae447c8ad48c189be116452e42498ee21eac8d28fc1144900ae01582491776092401588c12392313c98291ca918332d41dc8a64849300ac0298249176a137426584f923961dbc3b88b8d1f8e3f0c3d588c1258648748d281150c7e03045be4249805623f48e48361099609248e58c4491fb014c0158361099623f41248a5a91fb0d8426583b9136647b40e8934b052631143b8863f022a1eac06091a5180117ee8ef85fa91f308ec4fa48b586ca229e27a88348d8b2cb4294894e8057229c029802b0d8a22d2460c7ab23923f0445f48b592023f04481402b89fa1dbc7e18053114e13d426f83610d0e177445a802b11f122d627e876f1f8642cc3b887ab0d8a13248e48fc111f91b1648284c909c213ec3b78fc31f8e47cc7e780c30d8a23042188ecf24ba3b52362c4c909c213ec3b78fc3243a18fc7e392c3022a47cc06189050ee61b2c1e583650182403476a80e905ca01d41f083e70c7222d47678ec91dba1b140ba490589c2132445484fa920713240fa823b1415240627e87730d961dc43d588bf06d213cc94281b3028204548068393116a0b947ed915a91ff08ec51b48fd944e404453748a98fb61dba11ac8a9046e08d471948fb950245d455648f99db608d475c48f792ae45d44eb48f38b7a17044ac48b98b7a170450348a789ea229a455c5df142522a678e82331c7d1aa619c833b16b5027e0f2809e8b6b0d842da429d82fa1aa20aac15511710a4614e8290914713749b7478d86e20e3a37bc36d0f19006e22e801a83a306e40e8444f80c6113a1d5c1bd04c10a2e1d5820706ce0d14145428386aa1bda0bbc17705051b8e0dc86e28733132c1cc488786aa21e6265833b0fdd156e0de81bb123d112619c848887330cec24441a985e60cdc3f740c78ab645d2029c88707321124451932f1156276c02993571775014e1aa87ff09c213ec3b887ab0ede3f1c0d488f309ea1a442d393390ada045c02985e511524d5c3208bc30bba031c2f18879000a44d42d9861091e723cc21c8bc311eb16f497648f3a6ae2f52455c96f1226137c2d384fb0ee21de43d586a7108d209617983371fdd19c607f817500ea0392224c39915250e6e89a8449210d0e66451888707324c4c3ed8fbe87330e64451888709be4ce427d85e90ede1f6c45543999146221c1cc84c914860ee4637439989be221c27d876f0fb623ca002c39b073200122b3c33d05ee18c408188250cda19c4144817500660e641cb85670a2523ce44388a309be13ec3b78fc321662912478c3b9136523be61a9175164d22be1af88ae91db39041198f2091d70be49a948e986724daa451c88709ea1a440fa88a291b707bc0d94887910e06ec0de88db11cb244c48f84dd0ad6248246dc887037a13d48e481f50fe20c2434888db11c318e47a388df8c5e18b44bd48dd92ca1abc43248db8c72260c4e586311e6d234e905901d10c9169605480e683eb13cc2d281f50162029c44c81ef036107d627985a5111214d40f7889903e9221e44391c911a606e45228a0d1486236626e88d789921b82469c99912be266c433891891130d2c0888198910f221c61593110475221e26f84c922c2137c443888891a319244c248cfa2aa2522442c5e1190107d60da8329110a150a039cf411f2500ae3d6802b233a48dc0fa849d000e01b403948cda2aa262a13fc27f26c9232e3188a72850f232c4948a2f14e60bdc0818631050d232e80890870c5a28a2145c28b0449231e2579120918b0fcc1f785512119230e1b4922523920c2c1bd45a38a3a168a460d1cb171d22fe50e91a51411195632a812a84ef110413b4837828620da13bc65504ed22f63248bd89177300c8088cbc917339446eb47558a321d5245bc8b71eea180c7bf48b78c0218147bb483f899613244de45fb8c2620fc2fd48b592ce256c2f6896e916739a46fc815d1d2d22c611585590449027e00f80a9013d22be06491dc915b0fb401d83f291574d5c53748a9a6ae2f2a453c49d1da922961ab87ee890739640774137826e13cc24190ec9147472444ec3090fe23b122ffcf7d0bfe3e1244dc03b008a0632419c3f310660fba0fbd0371e3101ce039888b03ee14641ce47f1913a1fc444d48a194424044527489f8c72225c7d1489d8fe20be417a89709137261417b8bd6912f43945fa862d17d922461788aae85670d5c3b782b30ef11e5e2588796911b09bc171426186ae) (q (ReplayFast.packedGroup 6 0x136c27c87710f5617943b78fc30ba20d1c01584f51f82069c24c86391d6a3b9c3718821042a085c8e68aec904349dc58846e3a2ea49dc3168b088cd7137c911876f0ee23f0c3d587d122ea187e5e790b319a517461b480b721be456c257916f0366033c00685ad806e03aa104c2090992137c27c87710f561dbc7e184fd0ace3f0493b88be8413137c264820924461dc43d585ad071719741c58edf22ea201a2d6c7710f561dbc7e08581179e1f6c53c4581a2ea469458f420989be13e43b782090cba3b7c3fa87db0e55082605b820922b5159e32e88e289fb0d8c37142d389be472c27c876f1f86238c105cb9321663142063d2771415014e1af86e28057031c029804b133226f49ab80530096031c4cc802b0376078c48e40e5898e1fba063c02b03c6014c06380e5037a137c1ab8399189e47b453240e5818e014c072820b0d5213f4063420b809613d434b802b06d6081c1a680b70892159c2e8822b0006082c2d681250c3e402416980c5229219aa072c0c7037a012c029802b09ea0a1c35482f909f6160498980e50e2513f61ab81bd11d5031e02580530056031c0dc81e314850a7e1a090a918e1031e01581e30096014c521804b00a6031c8f68c2a818f00ac270804b00a613d4072876f076631c2025c02b0096031a124c29f0ee107f61a08572809700ac0f1802b00a6012c48e89bd09c20a2c4a68341136a2084835404b80a6012c0dc931314ca137c423824909ed012e01585fd00a608c414581fd09fa1dc402587ab260a211c2948c4f16564a54623404b80563f0402983670ede1dc43d5804b14ca4694512404b9f863f1c01592e123e63f3c19680c308623b3c07380e91daa02c402541fd996a296c46a8b53099607f40e84847847628d241bc5c11929156e19c84fa80a7014c27987a3005513ee26f835709110e6e11d8b26865f1a6c2ad405380a60cbc1cd802b09be24a427d906f122113ee48c84df099213ec493911111e913ee26482870476245a1cdc02b00a60cbc494828b122245d43d48fc309be417c4238916865f0cbc27d81bb00a620dc4d289a3133a0e6c4cd485d9f9a266a41bc02b06ce229c197c4fb0376014c42e883712960cbc4d2485d80560d9c41b84e100a6132480682e5108e2174837823b132921764338958908f13247e0884720de250a148c0d50521211e4ac9115128d20de27d81bb00a600ac14589a5050e207c4c285b321ea2672251c95909462522362c2e5200e2522159c25d05662aea27dc02b0d8a014c26484e109ea13ec41b836309c213ec3bc86a70ee21eac90888d1108e19244ca46c58056014c36284e1086a250a362c28b06ce13844ac900d05ca219c7e086c5128d1f9e50285c314f91f5e503901113e517661b590b683a71844309854d0bb1014e02981d3037a21722e8c34d016e3fc42e88567869a081c05b88b08893081c3eb41d380a6074c2b3802b09be0d5c26487e7037a112447c47e78ee21eac1a680b71fe216cc9768a2280a7014c2b381d30fce455c51848a181ea044a0e9c1d30fcf132426f84f6850f0dac1a68207016e3fc445887e704aa091c92f41d391421dc43d586ff0ace00ac0de84c903a6137c1ab8449037a087e1cc8a0683a70dac1a68207016e1f5c7f881d30006087c2d9812504d60a1a450c02b00a6159c3b887ab099222844fb9175149d23fe06880d5003d22861b58207103e1f5c10f826f1141159e26484e1037213e42b388ff125a1dc43d581b909c21dbc7e390751576132447a8abc925b23fc02981b909c21dbc7e390750ace2aec2648fb7185923fe02981b909c2488c01584f5037220da47ec397226923ee667917516b920f664184a518f520de072876e8acf014c41e416f85ee040c2b3811902dd0a460f8824e8343486414887d681cb3f0c90e863f1f9e17747e392c3022a47cc061852f06d6401c0f892e123a20c3c1918281106e0e4c0d084b1095e1e5c245849d07c2039241ec4c909ea1a441b181b909ea477477482d5018612742ee883c919f0c3498d8ec490bb137c91140db861e0e3c762405380a600ac063c367114d014e01580c713e2137c264805310ba036c27b428b840e0a2c47e40db8ede1dc47e187ab01b645d414589e290bb014c1b3900d04f60c2a029c367201a0d1c7e0805310ba23364f9869b144d21761a38367201a014c42e886113cd21764ff869b14cd031e0dc802b09920d8c063885d0a520b548ee85dd0186093c8bc839118a921760158367201a0b942648fc1155a0d8c0dc84e109f247743b980c30d962bcc08191fd02e9031e1b181b909c20d9c80684c910ba0c2c14584f905aa47743b885dd01861eac127917522f20e44063428b816e0a2a42ec1b909c20d9c806834709923f0402984f90ee21eac47d81b909c21b1626484a080a702dc02940dba2aa287a063c6c513f9014e10390531162000c42e402b8056031c0298963037228440fa91c917762df45c682e9176d014e06d890900a5036e06d80c700a626f441f88cd129a26d41a088cf2151233605b915b136a2334467c7a91f8642cc4d948cda1f625dc438cd0b0b6643da06dc053018e00ac0dc8a5b0372299498990b30f761eac06d89fb0ba618b452e40db816e456c52e80ff21f628947e08a350c92036a1cdc5bd032a137c26483f71f9a1eec2f287ab0735217e264885e818f) (ReplayFast.packedGroup 6 0x13f66608c4d20ca047c32987bd20323f8465d439b8996458214fc20b0372031c06c84df0056297c45a8a3520ca047c32987bd20323f8452e420ba60a0a7c06380d9005613d41cd93190ede1dc47e187ab20ca1ae4349820b1576313c27e8c2a8417031c57180c726321dbc7e187710f561d6400c802b09ea144427e8b391736082c063875b17d11d6663b935719911ae601580c701b20a7c1cd93190ede3f0c83287710f5613d421c8abb189e00642888b8d25ba2caa21cc0d911690e6e6618cc1073631cc21c8cb28737330427a8cb311462d5c18c8820853f031c06c802b053e132c9898cc91986047493185df19690a7e1cd829e89fb0d5c976860105a90e6e27e80c726321dbc7e18834853f00ac06380d914be0d8c66084f5053e1a3463982d50a7617845dc40d9a60a03620b7d065023e05ba06cc0d9018e00ac0de839b053f4d5c66140d98d720a7c06c47438f7a40647f0429f8372137c063802b0e861dcc63c8a4318e2442430f8c2b16721d647ff829e8ee7031c26f8fc11566419408f86530f7a40647f08ada8e8731cc6618cb722121d0a3acc44b0ee5036635c80c700561d6498c84fd0ede1dc47e187ab106a217c63c829f24ee2ce406c8b9a90bf00ac7e08566906b2994893831111811d663ac8c728e873f0462446b98e8606e406388350d722fa46058a2506d21744323900d16320b941a0904d18051ae60dc80c7101e217c35c8795189d1ae6063844b0f2a2eec65e836102061ae242fc79514c920d60158c731986301452f87d1234a32cc2968bb88ee72e6c8598c6e8e8700ac063874326321dbc7e187710f56137c3b98c0b224e0c4422c88ba8ee700ac063874326321dbc7e190650ee61d6c6274773818e00ac3a184fd0ee64c643b78fc30eb649dc2258bba8ee71d6c532474389be330c2508c0486fb0d0c1be420d841a007a371c11f2071187e1a680b705a622240cc90df021612bc44c884c8b4f13d483e445fa6c23382209c0d70f4619fc36d84af097204fc3a082a285a702dc1a692831f72066433f84b50216079491640c7818e00ac0de837109ea0b4a1cdc6470b4d0e2e19b84fa84a7198496c81128417049424c8db082df194c8ac40c7818e132401584df0416094c1cd8413071613dc3b787711f861d0c0b7906518590e2e618885f17421e8c63e84af0ef6437c3dd8b3f0f560e2a209cabb191e4194329811f0f7a40647f08c888737137c264839b09fa13dc518927f0edd0e6e52485291861094e10584df018e132401582530736104c27b876f0ee23f0c3a187ab003205bc5ce80d7003a0822209c4df0c3e112c5d0439b89be320446b8ba501ae00745a1906f1929094e26f84c904a62b1c27e84f70ede1dc47e1874302de2912129ca4d09fa323a105c4df018e1324015845f03721b8c1cd82531042082c27b876f0ee23f0c3a187570bca00640b79065171e2cb43d186db0b8212bc08a90150142104c323928e841700ac37180c708be06e41cd820b01ae1e8c36d84af0ee520861b480b721be456c0bcc4af201a4a140bc81b28737137c264802b09ea20841cd84f70ede3f0c00c90650e7a282a1cdc02b09920e6a410cabb14ee4194329811f0f7a40649138a708dc7031c45a445f818e00ac22f425384a62aea22fc4f509321a34774444b81ae16021cdc23b14750c661b2883482df0fdc2ef8ffd200610cc22f83190895031e015816f018e06e4371839b104121360d88847a40a03821cdc4df09ea211c42680d70b02132443384f707361dbc34d8fc320ca30d2433c8831ffe0822426c84d173a4a84104484d91ae2e9c34d8b048f2b191c3ca458186da06d40d784af0b01211e1a680b721be1a440cc8499095e12d444f9283021614d444c887d01c248b49024821805605bc0dc80c70dc606e43238a45085a291a371ca4909921b8c06b87a30db612bc2c0823b18611b8e26f8ba10c3f235c63e40c782de0d1c0dc802b09ea031c14590bd05ca1f4430f88210cba054424c86e3147e191c08f8ea68dc7278c32383411d4e413437148218fa206e44f88fc10c8e0a2c3ca88cc8fa3035c3d186db095e16043b9c72d0cd74814074461f851606e45008a790d3629a2063c1b90c3e031c2e8866b09b613243e887728faf194c21647d18ba2136c264916120ca49dc581869b171d19ae1b4900d05ca3f0426d84c90cd61dce323877322c249da3b9cbc3085a2f2a335c6470f2a19ac93b87bb0f7a1eac351917522d62c72335cb7f0d362c02063c66b018d1b8e08f8a38818f136c26481b922c24194063466b86ca40341728fc1037219ac3dd87bd0b521eac35186e3145e29cc21e884c8dc74694323916b145119ae3359277143919ae32392770f2a282230fc66b0ba2187a105c4c909be45848aa820a8c3f132426f91610fa2187c34d8ae68cd7285c46c8a688b0319fc09f83931faa038401b819a8413320c8ba8b3a82df00ac27a820902de0b4a1c5d175192105be0b780d70f461b6c257872d202a03cc1c9806101d105be14584c909be05bc27c876f0ee23f0c3d584c920ca13f41c58a3f22ea27d21c5c4c909fa3f043eb917513e105be26f92230ee21dcc37f85a90f561b2c351828b07160a2c2fe8fc10b022dc453c8c2102de336a104c4f500560824169c69120f9082601582090ba219ac264802b0dc6197416946e38992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188421c8071127e1a2c1c082e5069e26dc48e89bd0c8e453c3de86a322d626d21a7c93f21f224fc21c80710d16409c1a7868b20e20f5481380ff06ca22ec44f893c869f0d3c494892310ba2442105c4cd0c8e10f4848868880e3250421c893f0c4224fc038891d1366228c87c894c80e324fc42c843900e243e447985d70416134435b84d520e220ec1d886630e6d1ade49089bf114e2542105c20b138624a44e583f71f9a0d8c26687bb0e8e179406186b690b324fc87c88589177270c4e8892912de1c3c4ca48898c8e222245ad0651f8a4be242cc439127e188442c48b186c2217242cc439127e21644dd894d123a26cc451cfcd0f761eac4de83411145216683880ff0bae2162453c5df121921664538859139e227c4934859914e134447988b112a621644868922916313442728647113e3e0c488891f12421bac1a083f70bbe36e441a48a79386274449489cb095b0fdc274819506c612b2451d0a91369227e2688363229e21743dd89510b521a52441d2d1110521ee1b1885c906b10f443d4439906a10e449f488fa06e122a42ec76d224d10e64cc90f9129626941a085c310ba267c447891920aa257c1b0843890bb134426a883b133a265c31690a9072e1ebc3d887510c4a2172447c363133226944cf8439a1f2252c1a091270f761eac21c488389a245d48088946906b24dc49f90f9127e01c441a88828a5b14b48ba4835a0aa222c447894512de13a48ba87a91f8642ac83088350f69223e82a888b21661eec3d58867067610e2445c87d12c9220e26a8883067610e43d487af0f621d44312888b10761cdc447894f12a218b41cb85fb15ae115a447c5c309a224e489a83971275222e7e18357224e24f2441c88312de24a427689c309aa222c4e8883b13961cdc1cb888f132a192490e901f0f76260c2f2834b221a17ea447c4d51076223c366932b01aa052c74981a51c71223e4e589830c720bd4318830f1e6d222e1fb892909da06541ab84ad13952226324898e9107219c19d84390f523f0c859887d84ae253a21cc4d122ea10e433d486784ae256235fd0b30d7e42aa42fd28122e9217622b845101fe12ac20a86d690630fdc2ef8746902b138c8db46b7a2da028407346958c5a3f8a2fdc4cd07ee2052256c4cd09f906ae2f083f703550ad615a8552894707a41274415814210521ebc4f311b506ae064874680e324fc87c83d7127e01c41ea81ab12c61a2c3109027136624741b28695252506ae34584a3035613543108509122e13bc00d89228357128c373830b06c613b40ca81a30d16142c26a90710d9a17ec284809309de054424d83df07d6222c06181ab0d6e12b23efc64712a51ed632389688cb7191c4e844a38d1640a21ebc93f21f224fc251865b20aa2474276899906ae26f41eb8989136a482c7f585310f51196e32d894b134a415448c84ed06c645d43d484d51f8e3f0c8f9852f224e417c061899f130a039c074883b03e20efa32dc65b125512b649e8939095a24ea32dc33920aa135432d835722ea1ea43da8fc71f861a9c1ba88310d9a4acc3ef483181aa03a448780630a5d1f7e17287f1200e2452366c34b0bde042c1c9819e8cb7415449484ed032a0d5c26a89c307ee272c26684fd13a220ec4d883971d924c743668ef90cb513f621e888e8947128c4cc894d04ae258a251c93f0fbe20c426884a312be251419d85c306ae19f43d487b51f861a9c893936b09fa20d68e4895c894720d44a5833b129621744a991c903ea128c4a487f1128e08e4389485d9a02006c4a381dd129120d612b91750f523f0c859899a906320c44af9303128920c6418894b12223c8c90589509063095c48c8821a2ea1f6c3d447df934a25643e1c25712dd0ade15b91748ee7078c3e8475b86724d1230fc1f50c3d1d663e190aa8d730ee44cd46958c92262218dd04705564c3a14fc3f50afa0fba060c98b05de266a038c07101821a32038c0c1137227544e985bd053e14ec4b585e100e1030649b829f21f2175c4a1831b12ae23dc2e187a91f8e3f0c3108927258644dc90e8115132618fc06089c90c7220c218dc94321f2175c18d44398c5a254218dc5bd1db101c677780711de10a7e18d829f13aa269487c825d12b10a7e18d829f1342266487c894b22ea1ea47e190f91296217448c905504b2257a14fc31b053e26e487c825d12990a7e19d8357232609743d487b504b63f0c35392c706ea0b9435c8695053e078c21c429f86ae097419d91930f52096c7e192c70f6a1a9c1ba82e50d2a1d6487c8949053e24423acc925053e264234ac6b90d2a401c49290f912211ae64b590f912890c6e4dd89a313a61ae455d89d7067643e44ab88f70636249c12b905512d91ae64eb833b06ae43e44ab88f70f521ed4353825706ea25b41729055200e249a34ac96520aa035c00e89548a23401c48f443989fa419421c899089fb273482a8968887341544ae439ba4f2265214fc4d106760c6c47a420ba6c6275a06cc4f50d2a41f200cc4df01b2031c015820b037a06e414f8c732622290c63c80191856419408f86530f7a40647f08c70803331dc26f8c710a1e13dc5f4876f08263f0c00c8b9a853f031c06c84df00560a7c21c84fd0a220e6c65a8c4f0ca610b465e439b8996137c410839b20ca1f7c595451199863124410835d19662d5c8018fff0a21) (ReplayFast.packedGroup 6 0x4ec88b86a9196e1164661413b803226da064c6f3019207ac42b82090056445c264802b021e06ec0849187072604ec3ff42098de603240f588570056445c015810f03760d7c27081090d524c148c383930fde04ee041813b05ca062a064c6f309c2215c05e80c900560d2c087819904122b0405b906f150908261a5802b021e06640508c791916077c88b84910e6e41ac3b885e50f5617ec10440c990ae07ac37993110056445c1af84e123ba032447746f390ae02f4015834b021e066405b86ce8403065485987bb0f7e1f0437986d5040123e61dc89c28fff13841af88790ffe1fbc064833916c523be6418c7b0ff62cea470d0ad01d5237607390ff01d5235e26584c714e5230e1af82428b6b00644cf435b8996131c66742a98682116464241eb8a8e02f450481eb03762de48bd85b5265e467c15441eb8a8e2e1c26580bd1412235c46185b5068a1d945bb835b016e07ac07080c323b9235e2a3890d16f1230e2a38b01017a28242708b810ff62e1a444c08d01d5151e2da85471107445c3dacff9064e0c0c1a191aa8a8f1ed42da80bd0a8e220c0dd8a1511a6284a441c34b2412445c5cd8b050d362e722a3c7b526ae02f42da91170a8d1ed62da87b51fae1314759823b172d1ed605e87b5143a06ec5d347b58b6a02f43da8883174e2f3c1aa925b11e5220e5068a1706ae23cc2638a148f6b16d405e8a1d174e0d542708109021e461c88b87e9014e02c41c98b1110ee020c19c818b05ca1fba072c33901c916d62da895b003245ec2da895b017a28240dc8b7906aa13841cc8b868b6b02f42da8663122613d48bd8fc1005625744b487b50932054432e81231d4d1fa626584c7179516d605e85b48a8f283427085468b6b215c01585b5003225a4489896303760d54393c4c911e5151e5cf8ba725f61162216d2af0c1d0aa611d8b76817b02f4154854703622de49128b830c8e2dfc2168b808b6b257c0638b9a8a8f0aa42a385b512b6198e8bd80188b6b3f0442b8019107e08ec4ae4547855202f45bc85b512bd0aa639388830552198c3f4809f244a22242f488c304b2151a461c4df11ae302244ecb23181245d461348899822096458d48838cc6137c3f4801912ee235c4bc47e9a2f61c9e33180bd11062272154c7e911860da4806834711121c9c07482a901d5230e3f48663017a220e26f829917d2235c5f547e9913a198c3f488830272006498289790f361b82441c34511851fa644e866322f6242400c89770fd225f41b08882913b198c05e897300323eec33180bd12e6006444e8bef24ee1eec3d59209066a2fd48548bec913b198c05e897300322fac85987bb0f5643a45fa84cb0cfa16cc9048ab126d2176c18f804507ad22260be81830399221626588f28cc706c4331484b8bd22212409c64710951a064778c2a8cc702f4340917b003245ec492883f22f607d42e889051366198c4e046818b6a215c4cc861f1296249434d899a8b6b215c00c431585e2454a025c04b09ae1cb418a819e84df30b48e48c7c817b09bc05e868116fa13242da84df07422e0c8b088128d030a642dac0bd04de256c0de890c89bb0bbc47c40bd84de02f426e8299074217a412b809f0a8f2c7c58c864709921a0226ec29918020e841a98c13181a217404f8b1a817b09bc05e801912ee16d43f440bd817a0d4c1b884f50d223eec55880ff0a8e13740de898312fa10a44bd44dd89ba0d4c47a83991111151e1b891c90fe20c2444e81bd11c2260a05ec9790a8e304a04fd09721be02f408384b3013d222612b8b248fd3302c06389828b6b25e42da90b301861eec3d591751af2251a2e7c0bb0b9e4cb43f4426f84de06c442b802b003225a44b3881311ba1f0235fc25716bd03061b882f9018109be0d886be826b0db413782ff0269210e32388428d7f24ac35f801900560dc427a869105a6197424c88891f4924ae7dd86bf90ae006435f4927a6ae196c9a546bf80561e6c49286bf0f761eac97f479b89b61e6a492c4df0696482498286e1138506c67eb91870162029c0d8490da6ae2e1a47cc64d260123d69ab898291e74c6496a876e8c47194c8329041244d04e605d85cf0c461fa2068c0bf15624824083832102720342336c0b901cd11b6317866d0f3a1e7c3ab87ab08d9069e1a381a68bcf178c2f387dc8fcb02240c187e4825f04bc96c40d1803e0344057478386da1e0a475c4cf1069238e19080fc90df002c00381568dc737b476081671cc11ade033905724010c7600491f085bb30947a342d98dc6410493942b585ba0b62146cac90d6e2bea11ec083092221ba0c7c18f0316023424a41ab86c606aa0d8c229096212bc0d981b1064e034c44c828d01f908061b182010bd2032418e82b504791b8e27286e28ae30d8c323857091b703448e8424184ae2a6a062c2410189200e401868491b317845e0431386263fb23a5c351036e1d2a46ac08d01c5193e31f864e91a30bd455548cd8666090417148c1a28e0b8a09bc1370eb922fe32390a124ed07e60fc82e28e8f0bfc3a3409f816e226429a8133013d20661038818917704340cd48a7816e07ac07548a3887a4244939489f818620c242cc083003d1d1e13792c08d6f096c54d466392ca22c44a7420b87ee17a410545918bbe239a21cc62f067e21221a7c4e30b2101c621c893f00e21a2c30d8439127e)) (q (ReplayFast.packedGroup 6 0x45ec01589250032071a070c7a1268d0326057812310ae06ec0dc80c9129626644d2899d00560d04379862d10910326057812310ae06ec270827b0e8e0d8c07080c90c8e1a143dd87ab0d02063c56240e1824602bc3a388570376138407082e50316077c59e8c71185e1db482f41df8e8e02bc42b81bb09c2077c0fe8c2b0d3630b20efd107164d062e11d8c3481c3461c05380b10e8e043c1a591ab064e0a8406a808301c2062a091c0af0372068c13d84f50f6a031c0ef836322f600ac24c892502a219743238ea7024626544a4885d1311077e1b382fd04560df20c7c1230c4502be13d80af017a032426d818f11ae077c27c418f80a6496c0c7827b015e151c1af80c909b6014c27c82930ee2048c3d5810f15621d1c340825706a1063e13d805324b602bc2a3835f0192117427a8293022a043c0c742318462293a0efc76f1f8649dc2a3418f8606063a072cc91024630d2057c1df015e014c13883710e8e4c6c26f80e484e3077c05780531f361fb452741df80a61d1c7eb84c509c209c41aa81df05522adc98c87710f562ad49058abc85530d540298fd7098a138432881df00a63f5c26284f90ee21de43d586a711d20e1a0efc0531fae13148c380a1021e2ac40ef810909220b9427c88790fde1dc419c86a91fd217945b585fb16c509c602987471fae13140878ab11f36138413882a909f21dbc3b88fc70f560e62154c05305523242138c4e100a63f5c26284f90ee21eac08482ff021e2ac47cd827110fe45d4560443f96de1fac5b84399a4561a021c3cb6524162dc21a8cb3524162cba159c3550672138427c87ef056614c43b742b38672138415984f88687132c2638b6a84e3014c994836304e2193c9084231948e1fec4fb40e593c227a44ec89df06a20392115d2bf0d21083679584671e710386956832301c1073e36d8133025a1dd406b836f01120832070d2ad0cc60382057c1b100a702bc13d805309ea073c2b341a186d6081c0d041cf870e354a001c019015e0d2413d8053040e43f4057827b00a6006405d8349040e089400185d909ea1a3487981cf045616cc118835709c20e640e7827b00a602bc00c8349040e02ec11280030bb224ac2638529157908c627093290a5230d42d38c2e839f13d400c868d04f6014c1a180af21e60d2410380bb044a000c2ec88ce81e300ac07889d0838f214c940891681e300ac3cd89b7086a254a06cc02b136e274434d8952815f0364057801904f6014c11883430bfa00ac2e387ff09be065427c877106c61eac16a9211052647742b6865b0fbe0d04113867b038e16ec2a08619039e1f743c885eb085e1d8c0788463215210fa057c4890b8e0d0c13d80530ffe138427c876f1f8e3f0c96191f3243a0454061863f0ece02bc140888d0b8e472c2ad45c78996131c4e5455b932a26343fd89488913156c8bd827b00a60d8c8f68489099607449ab829323ba48443b88115018618fc3d591bd0ece02bc085801f111a2c9c617862d0ba512262ad91ed04f6014c496876701fe042c3fc84e105f2171c08a91bd23da0d8c8ee92110912030c31f8339015e007c4468b34925b156c8bd93290ece042c8de836304f6014c14991dd24220454061863f015e007c61a888d86d607c444641f383e622323f6c9f70fda291a2adc55b22f6132c26f84f90ee21eac1a1935713ee0d048548a468ab70d0c46b917b0686293c2ad8a06925747b462c49278032275c4ac825d1349214e48e892922ea244206cc857005603647e0856790ae006401585670cba214c4c745a78c5a169a454c5bd22d9221682186ba8fef107c07345a7899640b484344bd896212f21a1c34308ba1fdc2d3484f9caa05ac6ee47f78fee13d47e086908fef0d0c2b3c45d0acd083610692aa8d7f3a5c2338f5c8cc70cb494f4407880e18043018f8e880f3e5c3028f9086870d0c42784068687101c1a1804a880f215c0158019133e4d5c4e840c7819207ac05e80c700a5087e1408198818f031c10f86bf08ba13d424c917b1f82054432e8663132a263420389888d7f136c49083610fee449a331c123264d087e42b821f03762664121c99d080e269210fc9191242214449440c7803245ec0de81b910ae031c521405380a63f0410f80c903d602f433188a90485198e48b892906b22212328c1230525090e32884db09f2132c4e5421f8cc6014e0f580c900a6087c05e86bf06a6249c2658242924f11744e584c7124d1afe1a988f3098e248210fc1eb00a602f448c80c906be267426388f280a703240f580bd043e1fe4029421f80323eec35f825706a6136c10f46bf8d7e4ca402946bf8032293c7dd89f70682136c22c8a468193032435f892b222e3f041a1917b016e00644e88199131e271468585b321e924ae3da8fc1124b45ec00c895313a2263c0fe89c4909f45ec7e0884f0032472c4c7490d93ea15cc4ff46bf81921afc18181098212043c8c380a701620e4c43b8083031524164fe8a3703fa299a477c08910b122be00981908d7f1afc06447ff922224a43f689208d7f45ec01542098bd2178453640c98192215c0f580bd04121ffc47789050376132445791170d7d241688b8257140123be26480c7124606ec45789c08fff215c06482090de6324488b8b3f0d3631f2154d11705522cfa379c0c7133d08260648857017a297c63984e10376) (ReplayFast.packedGroup 6 0x4ee4c1887b128d03c621c89ca81c304ec064824300a600ac00c80e1094e25da070c0c90486014c06c801901e203844c084111305038607880c90032038c207824301b2138419b80e10736104c493841111ee0acc3d4439ba4f20e6c2088992882703642708fd10ede488a078c0c90032038c207824300a6036401580f112fa260c93c833b12e212dc25f86bd128d03c6064801901c6103c121802b0992274407880d9019200ac00c8287103e263c2d984128993090c68044bfa00e0b941a844b781920064207824301b20a1c40f839b0b66089a253cd01136d0ace93c835105661b12207c0d90192090c01580190e66032412180d90032103c4788962881f03641b18727048703640dd813b819200644cc8243081d03860158019139e04ec3a989d081b3032400c84b701b2248428980c909b6036640082e501920064071802b0ba213241be84a701c203644e040e18032038c25f802b00321e6c37089c30c8e18bc07044b78192006425b892109ee144e06480190056248c2898915015e068448f87d7122d144e0648019123e218449444f78192136e00c88e4896f032426d87a301ae1b6c25781150b02437c05784b7005600644bd897d0c4625c2253c02b00321e6c25344db8192031c00c837d00561e6c015801909ea126434886391f4618bc44b89d10e5e272a264c0c900561f4225fc02b00321e6c071911512b112de0648019005612fc25b89b7133206c44c444b78192006401584b722ea1ec431285c301ce02848e68938897f26544d281b113a112de4a9894b03622522253c019222a25ba1bec0c7017a2452104c20906fa286a244c36b18b1118e44f875c88b708a490044598c8e20b2229cbb30772328221ac1bb2611104e19d81bb1055032645380c888230cec26584e108a64a2a115c4cf0455062e329818a881f00ac2da440385ee21521dec4cf0d2905be272816e8733133c89c4319a1f20c6209dc02b0275012e1a3804a870f13948d9423b8246112a0e3d1170e8d04d63ba813481c720fc038400382b2000a063c27b018d00660ac80188193071c06480af163a038c5b5919f0e762cba064c0e3019213840e3919f047618c430b8699166908ee07181c7015e467c263823b162503260e380c901c602bc4f98a07067e467c486437d841222aa197c32f0432386a197cacf1e2108c6457819283fb03a400980ea838f038c8bd9305038e13840fe911501c645ec0fe9305233e08c211ec08d092241e40758097016221dc0c687cb047a0ef41ce859907e508c6118863104763162118c617157907f60e380e322f602bc8cf81fd04361ea47e1921d22aa22f434d8bda84370d048ba90a9180507f6982823b17c9071e071919f22f6032405781fd0462071c10d42bf897e42a2150c4e1099245848a7423194e621ac51f41fd945e28a40fe8a1e84370afc53240e3854202bc0718b15167a2d144308b3a81c70cbc15080e3019202bc27a9311080618e444b8ee7046212441be84e109f21dc42f285a90f5645d410d8c6c86fb293c1be8a4084630cbc150840301c64c44064838709f208c43b887ab22ea0e62201c32f0542038c06480af14862fa463884e1067a116463c432f8542038c06480af09ea100c20885c3082610d444b8639092202341978f991f46103c306810720f203ac1f9806b072510d639b837da2ea1ec431287b30d5e170c1be906f09c2291a209c0c90542100c208838720dd104615080e31581103e248808d0326063409e830688070a8405784130806124431c88971ee1100e06482a1149e138421a84c9015e13d439b84f70ee217942d4821b99162fd41cb86310c7211442558411081e086c3488f5b08063c5a21ac2a101c631e2209c2a101c6032463c8a4f073332446458195190613241fb8865102a1dba197c5d70d2e0cbc31c88971f610e1e26d84e114910cbe2e1883685530f4c28942a1870e0a8407180af05520cbc26483550376138405790e710390cbe05790e703761384592845916390aa658c876116b5077e26381de85430cbc05783870552132415042a989c20aa4556438781920e1c4f488d313cd0e1e06489f086fb13241cb906b094e103a1a8c4df11490cbe05780c901c627940dd84e106724c140ef8c0b08b2300a15fc73b14690aa60dd843485430ce40efc3550376077a149c5c319c909c658d90fb16b908ae31990fb2132116a071d20906462ac408380bf0172135c06480e311fe22240758083227e0372071c70b10b2038a0efc4e1103906c613682e7057d063e25b88e281930e8414c84df024606c406481df031e2d920efd30515b649dc3dd86e10f5623ea064cbc5177a2edc99780c883630e8426f81b103be15ac57341df8362131c09180bd09be1b8493b87bb0f5643ec57641b1824602f41d081b1177e21845e741b18246165c54b418f99b61f843b68cb682471e8c36d80d7095e12e4099812d07261d0445d801e8193136c3708b0920de2f2a057c0af098e13240648857003226d2064d25b015f063c09180c9015e215c00c81b11232244448e832f125106c613d818f018e215c01587a30db6035c257834b082619ac0ce418f8362063c3a387690192288c1a081df146a15cc52e41df8192071e34d8904831f1d1c09180c913ee281c19d890c824709ec3da80c70ee6048a0c5c82920c9048e3da80c91f82))) (q (q (ReplayFast.packedGroup 6 0x13c426a86d706fa06743728bf5063e436c61a81b3012e08a40f789a5101e32421cdc00309aa324a1b0c54d0add03963af8c8b01ca269408e838681cb000c6458c930ebe0234249838706c6139422e811501ca064417f82e5112e4642105c003080a139464984ad149e13c482a820b174e01c41b085e905b230d41b681b3022a191c8538fe08417000c6498c8b219e30d482a8ba706b2193422e84e50cba0e6c3de90191906082c8398daf092631b21cdc003192641545d390cf186a49cc2f48c82825719cc33a812a87171f2410b82191c2d0df626a85ee86bf2ed482a8a5a86b749a48019065171d0d4626990c2868701ac39f42e78a3e3b7a16ed18521650b560018b2116ea43ec5b342b389da48ba137cea5034a3912124c249145218b451742498c5e232a039c0730c4e1b0c7a08f94848717047694239834a0792113cdf9266e3daa0f5c0030c720b720f2c00313d9077e00188d1159107460018c6905ea2fea0dec1bd15e618bc55341bd8c5a18c455640a9869a079405482248377203490e41b988523062071c21b16390386249850a81b318c47d181871e8d0326273819511d5031e0018ab910be2b7a05ec64706c6463a057d0990779014e17582388057000c944401998fe000e06c80af0192000c00c81bd0376215c029837d00562452029c0af00a6090c0018019037a03240dd890e80a7014c05e80c701c202bc0018fbb019200640de896704ae2542070c0c9000600640de90fb0c661ea43d78fc30be642cc12440c7815e000c7dd80c9003206f444540bd800602bc7dd80c9003206f40dd837101c6095c4894053815e000c7dd80d9019200640de837101c227444ac81e30f8500662538053018e02f41218018818f000c05e81b913c102f6064893280a7129c02980c7017a074406c81eb05d2077c5c491c9174107ae06c8c8523921cec61741dfa1f60ba43d48fc3216609ba0e8c0c7017a032402981df12bd031e06480c700060744207897283a303240f581d10192000c02990fb0f523f0c859899b037229120f5c00312be06e450641d1800626740dc8a468353212c0e840f1863e06ca029c4a70006032405780d9241202e41a18ab119220c7c2ed85ad07ad012e24b879d0f3e3f0c37f91730d0900ae0f1897c8007014c02584a70056000c0d480f121d213ea0d4c4c70996306a029c4a70056012c0018bf5003202e42898b1521d2089c2d983c48057012c00c802b048606a4029833700960bcc46b8350835300ac02584e100a60bcc19b87890e321abc1d9874b035212fc24441a980a6138402582f3066e00641aa8435018602e43c487130e2e1b2c01592e1064619c42154053894e014a078c5130095014e2508acc8097032425380530736129c06484df0b8e012c19b83571039012e4d285ed133900ae01581eb0056056407881a9017a13243f4838a805703c40d480d9019225a402580f101b203244af8969005606a405e91c9156225bc4b3895d01fe0b9c1cc41d1974a177c5ce40f183a207ac0784261a096183a078c1d1035202f413081a903a2137c05e84f901e24ca2130c76f0ef23f0c35390b3075620f20f5d17b0031074625381d1035202f406480af1f76077c43e90b304ae1eec3f9895083bf266c85987bb0fe626720e8c4a703a1012e912804a83a303240578fbb10ce26920d4c1d10352137c064891303d6129c50682610e321abc1d98a148353077c0e880c9018e06a4265836105660b542f48a268567129c26f84a5056506a60ef81d10192031c51784a706c2137c15984c70352293a159ca67148e17a441241df8192074406380c9122a2484494890b21f507460e881df0fd20d8c27084a703d603240d484c883bf0744064896703d60324253852912bd074606480c703be0acc26583b9094e07444618bea85670ee406480c7094e1ae479184f683bf0ee41af84e10192031c29881df06b606a460941df819214c41dc82b3066e077c4df45318772129c6414529866e077a250c4cb09be1282289cfbb003113de4bc91a511f113d636a84db8f82449a264c1eb12be2e9c2528b9e897f0bcc270888686870d0c4d244b781ee044a124c0d9015e25a455891c901fe1f4c4ae41d184920742253d17b015d10e61858380882701840a7419b8c7a404c0cd44118a321aea150c4ab0865036e1fb88150e7223f206cc0d901b60a842078003015e45ec20892911441104606c80db0542103c001835711e6131c9488a28881f02bc0dc81bd22f6215c51042a1815e036c15043c59c4e0f1206dc0d90f2a036a1a1c1b9037a293a078c0af24120cd47dd82f306a21fa412b834281b702bc8bd80f104f613d434880c901b503c605780f122f603640de81b9015e090c52740f1815e45ec06c81bd04f62e9c17b8897117d0366057917b019203c402980d9073723d44b942b38192014c1be81eb077225e2078c0af01e245ec05780c90566215c48a81bb12e50ace05782a1817a090e06b866c827702e4336805f01d503c6057917b01b103864d281bb1251036613d845d019213d434886390932038406c8fa281c724440dd894a81c309ec27a8639093218bc7d140d98c62272a057c0af019200ac00c893c815f038406c801901920a8414580af048604ec064801901b2038c27080f10d32250a150c0c90032036406382a10487038c4bb84391379) (ReplayFast.packedGroup 6 0x11b6272864708d91a66272874321550c4e324835d0c5a0c5482683130f3908c606f82308c4304748a79041070d148e7b786eb1ee5039632380e489eb0d5427a9342897718bc3168b1c866700340f242118a324ac20fcc8b913f616fc53241cd8fce298a006c9090019067e815867682f30a5c0cd41459bfe058474e40f98dc603e46ec81691b9103e60b5816d1ca50036006814502f246040e680d30f9603e20bcc145014e02c411480f8818f113c063842a81f3188424c80f8828b0da41a3819902f2067a006c369068e00340cc819f095e3f4c8b781b30b5a049a006c67f04760da40588393016e029c0a2800d04ea084429585230cb207e207cc621005619747b9400d86d20d1c25d916f036603e40068333096a1cb225dc369068e12bc25d80f50e591a561b9865b050e1d1c344c6910c7219c47794681880210ac12e83b88ceb15442ab861489bb0a3c88044c982fa1f92210c62f09c1098e1f4842083e70dac32b81f2814b309c26e8c1f09920294516862104c62fca26ecc19014a28b48e4867509ba132431086390fe20c243168f468ceb13240528a2d0c421a3a26ecc190cea2fcc26480a5145a433c5f183a109ba307a33ac0a5145a1884264400380062f42339c00311b10a36001828c8483000c1204071800601c2024c003009119c60018c248cc7000c5b9465b80064942329c00324a519460018c5a8c9f000c4aa463d80062c32315c0031431188e0018bd28c33000c48346178006339a2fdc003198d17b60018b948bd7000c5f045e58006312a2ecc003187d174e0018c328ba3000c65145c7800632e22ddc003138d16d60018c568b53000c64345a780062f1a2ccc00319bd165e0018b6c8ae7000c654456f800629d22b6c003197d15ae0018c8c8acf000c67141c1800607022adc00314a9151e0018a608a83000c51e4531800628aa294c0031495147e00189a08a27000c6494509800631d2283c00318d113ee001889489f3000c59044f78006301a270c00312fd137e0018c1689b7000c60e44cb80062fc2264c0031845131e00189cc897f000c4c844b98006274a256c0031359129e0018b32894b000c50144a180062d8224bc00316b1122e0018b408913000c5b3446b80062102234c003127d113e0018af4886b000c555442d80062a6a215c0031515103e0018ab88803000c56443d780062bf21e2c00315dd0f0e0018ade8773000c57d43b380062b521d6c00319ad0eae0018cd48737000c66643958006314a1acc00315d10afe0018ba2855f000c66242a380063372150c00314d509ce0018c0e84a7000c53d4219800632ba105c003193d07be0018c988373000c5d7417b80062d32052c003014a308c26a90df03722fcc8bd817b0bae11dc31c8eec83730d8c0dc8981014a306417c8feb184d06e61b181ef183e309c0018c2309aa437c591885d18122ac407f81b883df000c61184d509de123c0f78506814b000c61184d504162c8c10c898104a6307c277848f0a0e1a3c6138c19014a0d0415f4253843226040f7825317e6309c131c8511831094e10c898118220d1c29d8f3d170a1c3c5f14219836e2fcc1b1917b1812082c5918c27113a1ea442e8fc3183e029490e420b800643e461140a5800618fc61184ef200241c41a3803d0c922f8c1b2820b091e123442d81130cc2094c034827501ea029417180e90886122c11f87ac8417000c4318c2283df000c61184d503de28b43479071184e26ac07f8c1f06c606e20f7c0031846135460c87d90c6e0e8414c8bfd04e6412460f8c1118120e5c1d78f4a82f7309c3168c1881cb177c1d780e4800f001c0088d2282df213c76240db8d1e41c4346404581b6011463640e589c61a243de87bf20321a94150846881b7036c0048a4e81b70394001839b1076324a022c0db00060f2c64990f9008a135405c885702de32540bd913b206a108c25c83ff0a120abc44b85931ef105ee00180b91926215c87c83c5168905be55880ff10ae0f2c64580450012293c0b78395227645a42a8889708ae1d347e1842c82df000c64984d524120c8c18f885717ea02e402283cb00124da421184b90802141428486090c72225c0b7813b0cda03ac4d580dd049a113c4d282f71e6d036e0018009149e324c26a90f9168a31e41e58045073e322c1cb817b192a13b426681951b06036c2d98217043200047118c8307ee082c4498c91087613bc26183c3247e183a06dc0031926135487c8b4518f20f2c022839f19160e5c0bd8c95099a002452781951ea6320c06d913519221ce42778fc30a12444c3068f550c5648720bdc5fd0b82175c7a9416f98da32440048a4f09ce320c1d78647229e1ef480c8469087a322a072cc9106c6039426d4045808a00dc01e80ea808b000c0228c928013000c649816f0012011605886d68013000c64984d502de002400382a321ae13c40228037021a00f431c8fdf063e06cc08a817b1916324421e89a517ea126c44b826303de0fc2131cc831922138c1d6846b0eae1e7424b41ef8b1e100c3ce8757070d05ee8e483090fe2225c79b416f8006320c64984d502de32448e48263135630d45d389a505e20d642748649231e07d444b416f800607bc64990d709e21174645843d02de43640d9817b024d05be0018c9309aa0c7c1b6819f186a05bc4d281070c6e0e4a0f7c0031926)) (q (ReplayFast.packedGroup 6 0x1b2c0ba8171022a06941768d1d0189028e25b84c2800b14ec8cb844b06020b947e08143022a1b6c0d3828b22f601c4338842b0682067c27d853109ee137c10d81170232170c268904d0f521ebc3d988e70c8a19047e3875123e609cc0ad83f70bc6115c00282030146111a0cfc34100e2045436d846b03ca0f0c1e285c309a24134081822b11ce067c32286410a7a0e5c2ca83590bce1e120d3c1150db63f04338863904723b720a1c44b06023f0411d85350186050c0d386710c72126475241a7860245ec0388fc101d23c3c3388639093239dc21a81030789050e06181a70296050c1c980e6834f112c1458fc1034e45ec061837906d60bb416286710c7234bc74288cd1d5a10ac1ac83c3042a10bc40245359f820a2c8bd867103ca154c36887ab0a6a13e497384968a6b0f0c8bb87a91f8e154c0f245138ce20b549a39175099e171a225c36b20190c26184838126ba2b8a1c0c5bf0b7a2a22184cae1151a170c57f42ed86d62302169c57d2249099e64e85c116a107ae2ff838083533ca479583cf1bd104de17682f30bd504ce32485d8825b1a44338916481970ce41338374815b1a440f54049801a0124056809f212e437c05b84af01960b4c0fa9283021621340938534819717f40068049013e1a4c32d81eb0612472424c8003019501260248d870855012600680d7026e078c36d804904ba15ac096851f0266112c2e94133826e003442f880f0a12215c265412da38604cc09685d310be142405588d4826f0034289813703c61b6c1d68567022a06a42cc429f8b3a0a7c2d044b989722baa27ac5df0bc22a5a25ccff713dd12ce12481b7112d12561f0871089073cfc0b18ea288db12c43c04463a2761e62221c2f9112110e641d9168880739fc6ec815d1ca50fe627692f68757036466c438781b232aa1c0cfaf0c0a3ea21bdc8990e390bd62598734855f12cc39142a38f2e26aa0c0c4d3259202ca090c11b01c9036606c81810545036606c90f9024229c45b4905504ae2f220c0c8510c2d04861bd81010586029206cc37b0193036427380c913ae46c4052872f19c1032606c810102420dc419d80a505ea060457880c915c20fdc5754181814a18bc55890e10c72061c79b4121820202940388ab101fe157c4e44101a362215c03840d989ce065425c8617067603647eb8769098a0abc151883507ee0eaa06cc61706760dc434b8619014a0bd431782a303d618e421e855f2602133c9058101019203647d186430c961ebc55881810ea20abc757845107f60fe4090800486f70dec27a8a7d10a229c21bdc3710d1e1ddc15188510c8e1a64951811515760db43e6861685530d5c3ac428985ee11b2116c4430225073e081863105e606dc1aa833709da4acc80f85b90e2a1c5c11685cb0c8a046437f86a300520a24201854b055106be27c864f0b2e203c2534049801a17f434980490ce617dc7c4413784b6188a024c5fd0d26035c1b7804903c6361c2c081af026e2ac405c8846826f17f409b418f8d1a1612056c0ad0c7a096c24540ad84b2097415f4049809217f40568381039e02240bf818503120a341b4918106f606cc0c78898870317f41c08387087217da1c3c0ad070e19cc21cc0d701d10e1e05685fd0d263e221c0c0ad244a1254024c5fd015a01249128ceb0d2619cc065c5f71f3d01262fe80ad070e1a349798381104e012406543878bfa02b4349809f053204de33185d71f09032e01585a11f5902b61c38137219e003406590550bfa212c2fb80ad0b4219744098fa6826f123c09b4433969232841d28bf687430e842194137826e12c48614433886606e421c8d8702f510e6006825d0a0d10ce006825b0a0d0e86065800d070e096487c8b36870f096c065435f8c6e13c426a87cb021a22642a140ad86be18dc056435f819600342c9825b04b22cda1adcb7121522d92189c6470fa90b662c28438838301040754197a63a120a065c00d019641545cf80cb20aa097487c8b088197032c82a819703820b648e4831300e22574269883b12c2164c17786490cde1e747e1877b12c90c4e0cb81c105b2472482a90f903ea0c4c12e8b0286270c4c174825d16010c4e12e8b1085b3415487c825d161507060cb8851038241545e141c183820fdc26690550bfa17dc271843d032e177c9638da32121070627882d9038206ca16cd055063e0db418985df05b248245c64313863e032c9048070832f065c278836d0366472482a8ba1173a070608a81a98c8e0e1c8208ffc832f032c82a895f0bfa2e245ce81a905b22e843bd87bd0d4621cc5cc82f10c921be2072c2f10625032e14c80cb20aa068c1af80e507422ee2072c5df20aa433c5c680e524e61ef480c90731752124c86b40cb8c6e433c82a80cb001a2e2412e80ad1605032e82a85fd0bee032c0cb83a1177d065e82a85fd0bee032c0068b9d06ba433c1ad87bb0f563b345e140cb86ba032c231889f1f41032e1fb84e90bbe0d7407284cd02b2068c963825d10621efc06186a50eba10cc02b869b1146065c6a481c10b62032a34dc63720aa02b458544638bbe0d7407290550d36118c5d0469b87ee13a42668da31145039682a8bbd20aa1a6c8678b9106ba03945e2848f0eba0d440618831176d1a6e34d905517591a6e867905509e217f44118493176e2e44285835d0d1e3e8406188311779) (q (ReplayFast.packedGroup 6 0x2d1a09ac4cf09a2325a065c0cb04ba04d40a3810121f2032c1428b17066e3fcc5a44147826a43e47f4815901960e841ab828505f20dd438987151f861eac8018433045a3282065c1a3046207441ab8285019629644d891c9026207d428b82388197068c0a3833b04d604d41ab828505f23fac1388c97019643e45a54271826a294c2e790551696095c5d6426b834608c40e8828506e2246c8e48131270e4aec4d441a384d6068c0e88285045a18e428b8edc84d713b40e88135050a26c426a90f91fd20bec653813105f2073c14182a917fe045431f86cd111a114a0e8c135213e08c20a3ccb1028e0e1c09a8371091e43820a3c357050a26bc17c8feb194904d609a83b904e2096c0dc881904ba05ea09ac135026209ac09a813105de0dc410c833b028d04d61b88219058204d42ad835503a206e434a829c83a30af412b817a826b09c43ba813503a206e2160c2bd02f609c439b877504ae06e215ec271057a027c39b42bd84e20af440c81b8857b0af40e8c35306e208640e8829c857b445c138c27104321cdc1ab83710cb60a767f585d084e30a141b8827103ea1a22116c28506ae0a747f585d1050a0d5c14e8feb21f2215c5a58a53045a325a14ec3710cb60be408042858e6e09ac09891c904e213c486784d509361412138c2190ae621442e8426b84e209ac39b905521f209e45d9825716a109e6324862f0b3d09c632482ef04320cec82685d084d71924177826b02022ffc9808bf884d71cdc0ac84d504d607d424d90c284d743e47f48bff209a2fe211fc2f10c920c548c7879f093e115211cc2f1047219248c784e9194108e63f1849f221508b61ab822d019508c656c8ad110a22b4a116c2e522ea095c3ad87a90262401c54a4221874231aa0fdc11d02362ada0a6c40105e610d20a0c4e50c8e0be41544131828230a40fd8a330262261c1aa814d1886422c7f58c3a83f730e40a08c291886176482a8b8b06760b7461d414d8bb21cdc82a8b8b029a42cc61c414d828230a462187bb0f56482c61d4141801a1cdc2ec81410d16186c0c54141a2f630dc2ec8c41074228cc62184d10b7a43e459483410c76239a098c1a30e6e04c2099c9ab031504c62ec909f031501b64cb8c2923da2902024c06d009207ec0998131029904ce166806d225e07ec024807f059a01b40f483bb0b16162498f8133028205361c980ea82670454172814d0e6e03ec24084d909de156c25685d920ea1b4c3828133058107ee02482cd00da05f411081fb095e13cc81d872d06190886166806d009208840be80fb03c60532024c5750091062e32e8c3d1dbd012603f804907e608b416681e9022a0b94118818b0ae508c6166865d045a01fc02483f3187a435c39b8ede8317062c2ec404980fe0b34036817d24d608840a892a9053a0b4413c905507da01241dc860f0fee477a116c07f059a0f2c14e931e84570fdc28d917683ff42cc1ac40878c920d74175826d1f86171402980870d060af431581ff2359038e07180a484370cec1a0848a841719242da41478416141c95d85d881a713cc06981468407174c407856a83771cdc62091ed14ad06b604184c8834f3e0c3008f86833f047408f8a3682eb05846e441438a3a4dd207ac9ef15e206ec57f40e38c5e419a002c0e3018a4154002863f22f60a2c07a814302ea48747fe89e682eb0cfc3dd87ab23260e94544414381ea031482a8175028627c20bac367068e001480682c7212a031480080b1014e0b3c26a9071233e45ec1ea8fc109de195c11683a30be24baa0a1c00506ce4034167919f22f601c406283d515c618fc90e87c10daa0d8c27686eb049e030c0d68831023a334a07ac0c522f60f540719055000a18fc5708aff067e18bc268867b0f523f0c90e89ee81c73f045568fc106ce00148bd900d05160b940718fc1028603140529055000a18fc90e80f481c718fc3dd87bd0f561a8c8b580e282870f54062411989262224046823101d103d67fe8a26818b03141eb80050c7e3f048bd828b001a07942768363243a1eec3d580f50c5e463a07ac4f922ea13da062c367201d0016062800507ad031600280c501e9045e3238c2081eb0f5457f40c5800a41547e080c513e20d8c8bd907109aa2b8c07f883b037a2bcc7158af8818b00147e085fd0b4218e455680c515e618c47bc40c58b262b62002c0050a761a2c225837920aa0c041728fc1051640048bd80db09aa175c058807101fe03140528ae1067e18bc2689011223a1ebc13586cb0ea203d40e68849023103d61b586390cc2044c6de8eed1d560b8c07a8161047e045c4f7411995c2170c21f883b16d21b045a740c5a2f60a2c1c080c50c5e0cfc002853b0d16112c06d80ff22f60a2c2eb837920aa0b947e0836b1f0619e432387a90f5e3f0c36585f3050a09ac18b90952006050c08c89e68287400405880a709aa45ec07488ff07462b9c31c84ef1b7a4a9208cc44b060245ec038868b0516175c06d900105ca3f0403a80df022f03fc31c817502e2069472340c5800a03143d48fc320aa3f044ee8fc11f9a2a92062c00522f60a2c82a8fc1022e0d8c06280c304362c644188270818b3f04002853b08960a2c8bd868b08ee175c7c1864720aa045c06d80ff060201c426a837901d201d4062824f0ac620ec10d8b1e822f28948ba89f2818b17741728fcf0f7a) (ReplayFast.packedGroup 6 0x3f0c09782b509aa067486d833520e2437c573820109d242cc3fa90aa825f0c8c18f926d04a21acc09740e18dae029c55884d521be03a41f887d909260384918818b01b90fc6074839b076e01ac1a182d305c10f4e07581851ee10f4653c80d7179d0ebe1d78044879f3ca46f480091e610f3656581b713dd0f2e26a86cc879311fc2ba82da877b19741898ede840330c463e8a49167e08045d043bb93d227844f5885113e10ede7b18e0105823d521d9c0091c010a4e0048dfc81932b84064829316dd0ebe2e18a8487572f7c5f280af17b90e960009349006637c21d1cc7d173a22c459d43a19e6638720bac40302ea059c0ad8dd082eb05d4725435d86ba37520f9c1f301b90e6e77c854f01d5055606f815485d712bc25890c509010a26120840084db3cc479482bd1e55012e144815b0095021e324862f067e021a029c26d00a618bc17586fc872f3b3c76482bd1dad0e5670282c11ecd09868bd8070840f0ee413080710772268c269868f01b225d44e74125840e0dac09288a087131afc7b9438784fa39c21c0cac50c5a2b321b7c41f06dd0de60fd89ea81eb03d4052436f8c1a080a039c28f00e50d8676f8ebf0cd23b8a1afd00522d10d7676b80091d910d5663d813318dd0d4e3aa8744869f1c4423e80e885d30ba42e342dd96aa0d3c038835705f20b7458380d713f606dc7f58b5a85bb2d4c5ad86a905b90d3e0ac849700e2040458c834f16ae0b0c5aa434fa13e125a19bce8d1e5a119c7a142398cea40120c3c1f913d102669218099084d034655880d1030e43820d8c5fd0b4206c411c8f5e815f02bc8544333a24e15aa18bc65308010c562d390b307350c462f690b307290c1e38182c685ff13bc29142fb857a3d52179c4ef08da121c15142ef88c60602154c23913dd06b60968183830613540ce83210dae0624053846d035905f62728647055104b60be830105fe0624096417d82fa0bbc18380831fae461c1c984b1262d0bbe1818435081e060c396833307ae1314966407b879601ea176c3cb0b290b9e1e583c885a30f2c84242cf87960eda163c3cb217100261e98008858b0f4400442c1879e002215ec3cd0011078e0f18f30836b410c0da42a3891e0a8a003c34d000d0aee26888a8843f0d2c10f42b7820e0d7a14fd1c30b010a76303836084c71544131428b82fe1732095c12b0a650a1626a86d7006e3f520a5c14b01aa07c41764241848210aa141c25d04b629fa065c4e90541021e065849f095219ec04387a884e30b9c73e422b887a08aa135c2ad0cba00340ac81510236462c8bd84d521be0ab432e868b0bae19241848f8284cf02e4038426189d601c20fcc429077a18b426783110ea2446a0e6c1f90399092e2868438847f12f48a18427090a0ffc32a41558026055211dc1351e06184a030c06124e2452c0a7401191fe093a005c00b0022023a11cc593001108c604e80e6845b471c8234227853e080a110c58b0afe04d20d4c1a90011086600b801101b9080e11383f5001107be27a84b883c7180c79a41d1949a047464741c9875632220ddcaf701b22b2a0dccdff1db6059c73741b58aea1aec12541b1875e00220d7c26303960e720d1c1b706aa172a0cbce631d86059c6f7407d80fa09820bdc17b2091062e04690790926222406a818b238a48e4020930d0c1d062e305873f028d05ee39f90d5205d05262218930828f0fcc98f8008826f19d48b4412380de1cfa06bc00d04760dbc06b86db03c6048c0da84af0cd617ba091c23b02461b6c08a81e320aa052482a81e3028e035c82a81e302b2361c0d7866d026e0f5c1ab836f036a136436d811502f617ac328850f0b6905ee0bd856d09b645d413687a91f86171434382bb0bba128a0bdc80f10be13da0a4c4e10a3e12fc0d884c6828f080c265413587e207240044133872e002205ec4e7017904c621e834e81970d74401404b85ee191c272804a80db0d7411f4009801245ec065800918da215c5f3862f00da1cdc062c6391db901b606580090a0e31b4904831f05320d443e6899718ca126c08a814901ca04c2004c0cb00da1cdc00680c518c2318c87c9055166e2e64296800880db04cc0658c63026601b406580c521f22cdc5cc8c610a5a31b2036c0cb026631840628c6307ee4154520836309da065487c8b3709aa3194266806d135613f4633406d8196318482a8a4118ca133463184ed032a01c42b88c6709de31b48ba806d0c5a1ea41158fc71f86401c21d852f0d620b344474133826a031487c8147169e003452b8c9b026600145d88821196104ce09a80c5028e003426a8133037626ba0a3c0c509aa1a2c813897506ca062a062c0cb0a0e07bc00687370ab6051c0dc83670516031410c817b02620d0415b41478196141c006855b0e6e07bc10c84d1028e229c05b849d0ba2065c7658e130c5a1f6c20687a90ced051e0658507043200342ad8737104205ea09ac3b3026a068c0068737028e17f411090f90bad04d656c81a3001a1cdc0a384d51fae01c409a8a5103a21eac1184135a1f22b640d1813509aa3f5c038800d0e6e41c40a385fd0bae08b43d5823114a627e43168eed04b20a6c37a8a0e846347b41c48130845b45d433b862d1695088631c85171dd9074609a86770c5a325a0d1c1470bfa43e42eb8ed90bfa032c1108736828f43e413385bd0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x417c18841f98f761eac0fc843484bb0a3400c83b904ba09e400682991032129214cc0190772097413c83d705322064250429986763f343dd87ab2326206414c918705a90a6640c80b9092d00662d4827900320f5c267800d0a52174c83092cd0f76132c3d59117043642a213cc46907ae00340f2840f108a1002120c4a722ea179211cc23d03290636006818c84571c340e0c03b038107e61e290fb07ad07d66ea81631bd107ae08f811d147e07e451c41bf8f6e3afc0b28e7c83370cbc00a8182832b066c898819b032a04f40fa822b077203ac0748097001a06fc128831b00d607cc3388f8a837f06fc020870d22d208e40f5422b83ea066c07480eb0452010409b422984a21f1411d41f583ea077e0e381ad03be02b20fad2f30337066c24781f506021a420fac19b091e460c348419b827a066c0fa819106020bac4d5869083eb07d41b281ad201907d6348813d05e5066e09e903703360b7c18082a30d21068e2be831a8337195c18d4195838e18e20c6c36306ae14a20c3c0190bd20afa05ec05d060d027e24685fd00da124c038849308ba482442b809f22f602e4558813b066a03ac07f90d3061e01d40c68187032a26744e5878d11be02f20cac1f9008a0b0c4c14187830e24a20c6c639071a06341248f36831b18e40d1811d112e3a420bbc4c70b7601c443480ae829b0d0c16986ba81fb03ac05880e9031a1f2c03580fc80a707940ca8052822301ac09a40d1a4720342085c45708a203fc25584150331041e07580f9a472080a078c62d13d102fe05f8ab10cda3eec08384a711fe095c54840cf89063b92006c2f5001a027e05c920905322ac4075831f0bb600dc2e4400d801a0bd427884d5056e1b5c0ce80b1014e08a40784053886a0f0c1ac83c507ae10ac22784e3099a18cc115400d85ea00341be810b022207d444c837b00c203a2006c09f016e02c416086e500a6003418280710c720e340de8ec2813f035c067809f04820aea067c4f109aa033a029c2f509e2135402980cf9fbe1b5c2a1831f019e16b42e4405385ea135402980df21b61c740bb819c80a70bd405880a704f20034372830501ae053426a819b09e201c41c680e91132014c293809b01f109e626a832b064a17240ce40f981f237b400981611d1d014e13c838d00a6085c6ef4279950a2a0454782791505014e1c6816102ce014c10b8e810026395a029ca8515022a3c5418a7f21ce014a190c30f079d0bd60a682c18576035c12042bb801a100214fc67f053e1b3406784af043e02c43c1414da1f2027e7dd800d212e437c05b809f01fe12bc038861f029a492415d83d7086a103c1cc83c4857716b43c142b5a47204d2027c04f0b36202a148c02700f509ae7a98f75057a3d820eec1dd1d9109461ca8f5884873d3c6fc82c11eb908061008f52846f004c07442019ec20b046fe41dd9baa0b0476741cf9d363b640b08dfc835f0aac074418385ba2ce2072c4d521be01b407280c9202a003405081cf030604047e0865d0bfa175c0ee83410fd6206c7c1872b04d606ba0e7cb5f16ae28045b891a90575060e03680c9001a03940c184d521be01b42fe80e50bae032439680ff001a1bd400282e50cba07741a087eb039e3e0c32483aa83bb330c1218c5e839f19743f5881b10223e0c899872b035f1644628418393d62b745548af915320cf41fc40c981922b1a072c0c922f62b1a064c06d0bfa0dc406480b9156203ac34790e105ea061481180e187ce126a064c0c900da135486f825d16be4b1c3dd87ab1d9a2dc2064c06d09aa437c12e8b5680db038457b80c902b213540c1806d0cba0394345921502a2116475840e5990a30c4072804480db060c036834b0796215c07084d521be3f040ee8b3f149231cc6428045099e0d042e181af11ce2e842ee82908307135403685ef02160f2c088885701c2032486f811506f60de47e08b3f149231cc642804506c613b426792950682170c3d488e71f861a1431f888d0d6a0e8a036c0e115ee03240368183008a205c26a90df167e4a5464241af89aa437c59f92090e0e31cc52484d10b8645d427688e70f5208dc7e3934c83070564373868b025f0d1c1bf8365061501b60648af701c204bc0c18ba117061a2c1a381030c620dfc03683651725060e0708af707aa2b1a097cc8507aa2f12070c0c902b20dc417c80e10c7204bc4088183035e2f1406b89e9036e0c3c76141af819203840c1812f05f20d5c1b88feb036e0eec06b8a988307038426a90df21ce095c1ad87a91f861f1a097c4d521be03245b88cdb1842073c12b83d081c3032417c84d521be17bc1e580ff01c22dc419c825707a22f3c0d180d523f9038626a85ef01fe1b6405383cb0222032417c835721be0cec097825701c2035c06a80e900ea068c4f5412f86760be45b28feb209a06dc40386f71401038619d82f9178a3fac82681b70fea1bdc50b40d18c260d0c09a40c9927a03846728cd9099e040405290110f523f0c31c863309aa437c66885ab20c22f3455d80d7233e29dc647868f01a203248d040e181c22be2086c4930e120fba070c10109aa437c0708107021a204431c83d30172029c3e588ef01d20fc4035849301fb0fbc0a38551035d038626a819d066a0c7c19086d7014e2ac408088110c72206c07080df030623bc0418f7102fe03f4222867b0f52) (ReplayFast.packedGroup 6 0x8f404181c72092153c15b425985062a1412c8a9280e7023415d82c1035a0c6c2c3807285831dac15d42bf875e2b0215dced5016606b4046839b056e3cbc0fc806d87360adc1b9806c856f3d3c7ae82bd1ed501b626e83811ee1000e03680028193032400142b38796000a086c10d0005027e04f8002855f0bfc00142a399e2000a0c5c18b00050a8643a8002850b0a14001406180c2000a14cc2ef00050a3684f800282330464001428b92ea000a144d0cd000504060808002850f0dec00141818302000a125c24b000509e6236800284e70abc001425d86fa000a12dc3510005094e411800284831ddc00140b38166000a11fc83b000508f6290800284730a2c00142298662000a112d0710005087e852800284373e840014219a3ea000a107d1b10005082e8008002840f438400141ff8e3a000a0fcc701000507c6373800283cb1b5c00141e3a1ae000a0efc50d0005074e8618002838f13bc00141bf8a02000a0d5c48f0005068624680028333124c001419589e2000a0c7c68b000506362858002830f141400141778a06000a0a5c4d5000504f6269800281c30384103412da1f2000a092c49502430d0c07440e581ca000a087c38f061e078a084c6bb0aea093a05fc0b9017d04167e48629052103c671e8f751ec210c437d8f7e81c3000c03884d30bfa45ec070868f12e90386001807122f617f4870800300e202e4075885722f643e426985fd01c24da4211841b0422151406dc30f071e03460de8f368197000c07580e9028e02cc101806b09de107c39f88b6818f15348a440bf800603ac1f583e9030102de464800281533d5c70180091ef5024e001801301e621d40304087a256000a029ce931d2a0af474c404380ca1cfa019c0330efd00ae0df8dea803343ac6a64003808600ac21680030772003400c825300a617ec0d583ac80330064029d17b00850066021805300060ee4043831900320cfc1fc809305d2179200cc0030032021c1dc84f7035609ca043c00d0032000c1dc85310a8e0cfc06592f68087000c1dc80430802096c216404380a6024c0ac8003069a02dc0cc90df096a097422480430249006600c8003010e0a3200cc0530692000c0c783290152089400c829722b502a605b8052810f014c001808703420972029c00300a61cf4054408786ce021a056c575026902a6215800307720964216409388d2229c001868122f601c40018093021e036c8be4093800645ec03888a70bae198c31c86712329021e001818e80a7000c340402b8a76000c346401980064662007c0eb017648fa001c00300320f5c006917b00a6003c05f8547005613448ba8677094a16cc05b8d0b22b5003e001801922f6024c2e38093001e000c1eb801900a6021c08d9175226e1f0436a8553018635e42444093801e000c1eb801900a60484043d17b0bca090426892e7016e17ac8ad88710b69014e001840f0f5e1a8c3d48fc3001e0f5c00682f1226e19248b589e880570034015400f800600648bd83d7001a01c4441800f005714c40438540801f000c00c8883114e45ec1eb85130f521ec43d98fc30c4a1a7c0018019114e45ec1a383d7243a44dc015820b094e179411e84cf0c5a170c099810a800f0c2c37a400380063f040018005085a001c8bd800f0f523f0c0ff400f8a260f5a001c0070006011410d800f0f5242a42d4400f800600342948fc31f9e061c3488003001a14a47e18fcf0bba1844309854d0b1e16cc90e863f06c60ccc007865b000e01141b588db0296014c265862f205641ea029c34b10ae087c14091130ddd003e007809301d5003e0038003091600342948363008a02e4284823910ba15aa003c0070692229c0068fc10cb61a4414380b71af24a0c46e82190332003c05482971e75001e0298345000a229c00680b71af20664003924901b9014e3488003008a132c31786391f15000e1b8800d06ae0f5c34880030c2618542ee85b300a6196c05680c70f523f0c7e780cb0d0d02b619d835706ea3fbc38a849f24b1014e1b886910006006402980ad0039014e1b88092803b185407480d101d5000e1b8801d0006014c049c1df0031014e4538019038e003407580b900a5000e00183710cb600742c78357001a024c0db886d0add024e1eb833b02ed00761b886910032007400180f10bba181c2bc8109036e01c49b484d701722ac409d867501260704082823e82130f5c19d8357001a0a8427486870f761eac85489e881e30dc41eb8691003a000c078865b0b1e18442d9902b018d03c605f81b700e2215c21040c787ae0cec33e9089099e02fc0db85ba817f0034078400386e2196c1eb833b06ae0034001837501861c4c7e382b31fd627a200ec3710032065409e808d003902b60ca813d003b124407e4003801a0794276801d07ae0cec1ab86910cb60dd47f787130e2a17740018fc30f5618442d992ed099e0c5200ec3d706760d5c00c836b003a0a24276865b0ffa0dd47f787a70e2617740f892e111b6083c348830f05021d9c0e9868080330c5c14481f907ae006413c818d015a031c32880bf1032179442e84a6818f031c06188b5089d031e40c866d018d02b60568279025a097407480eb017208f41cd8691045102b613c810901590a2600681e483f300640fc800d0c5609e412b88a7094907e613c81f9222e0a220fcc4ed03f2)) (q (ReplayFast.packedGroup 6 0x540cc8099073600740c481f1030a05fc0d5820f0c7202c49a880b50e5204cc00080ab022e02a479b8e8b041a2042054c6671dba02a473840b183e20d3c0584133816a1ca40008f391ce63b7c054c373015102c631c839704da0b0c1b988968133026400ec1cb033206ac1cd801d26a202c40d783b68163083c3138199073606ac00e935101d609440c7860d112e00b409680b1236a000410b84bb16d60b740998b24835f083c31c41ad9786095c5b1418385f2035c19d8183171e19248268bbc83070cec17c8257165a19248268b5c826f052c0c7828a803729bc680801b18260a7c62a40cd879e05940fa40ab83f24d9a00fc36d003e06ca04ec36902a101a6034847480fb05ac04e404181561134075804122d214741e38ef9019a01a420e81bf008204dc03e40cd88f64d0428c80cc8157060c0bf800b0156440a0cbc5650619060e9be81348013373c74c80091d2505c607480e700ca0efa06dc3a1030503660cc81ab069d03360e09168815309f455040a5833202641cd401d81d204d400e8f03002e183a01dc199073603a40d585a1026a01ac17087550b0e00ec42180a881330614558403b80b200ec05288b701d23c0c09a8059014a22dc2fe81c106bd00ee01d809900b2029413580cd116d02962fe80590b4100ee13188b700b200ec8b485fd2009026602c863901320292055c035050902662fe85a080b3016409483eb013218e4052c1bd0c0a3de204cc12907d6066404c8615031e18e406d4099809a029417b8199034204a403a804d008a038c31c83e7010a022c02c8f37061602640968365204e117c0df80ab039a188407240ab803e087a04cc00506ca04f42128793264213fc46380ab045202642608275120501161c781c9001a03640b884cf008905c605281c90206036464781d102e21b246af40d9814a040c06c878701c9036606c8a7682eb009c000412982520164075812d01720c2204ecde9013a3752097c0e901d604b405c91b503ce104499d4027804e075c36f82908253013409481a1033203a4075812f061e0e3c0b58ebd007a049c0b08e8a82d705ac72e816d1c9d05ae0b3816b1d7904a60cc8129025f063c09781f08253013407480eb034206640948175007a049c0728639071e00346e68def023a09220bac129009a18e40de8ddb032e05a46e5412983320c3a026c1990099016631c81bd1f01013604f80e0805b0134016822b040101360168dfd1eea0b147b0402d809a00b41498f74809b15f40d7402d835a00b40ba81291ea6013481b8f251f1e07dc9be865f1d523e0c15c80590dd21bb482790f103d211740e3846f21ba107472c8e791c5a3c4c77b80230a6e14640ec904704f6216a026c04d1ea506b63908f5282eb36cc6c585510b6d04a60168df31c1201362a882b1209500b60268df31c0e07a423d802d076205d40d6402d83d239646f1853f08f6374423c8f8308de071c682841d1b8640dc0168de700b21ba482781d904f61994706871b045901367a9801503d2013423d81ce809b3db40fb81e908ba11e423d8e591f063a6c0009349206e013429f8f1b0572016437486ed209e43c40ec90dd025209ec73680ed20b107a682481e9078107de0d58219209207a628c82b0835b01c40d5882e8337058c76f413f81be0792059c49b02960a2a03ec5a100c73d9c70282c51ef9005600a822f0172018c00a803b053101e60c7818c80c703ac00a81c100c604fc0a380b90489018e09e8ef8802b018c2d082b7040601e40318e3b1ed6037c781818d03023dbc00b8603002901e603e82b700f20d3c0e3819b03d2030c03e82b70b06093c119806301661d5414784071ee22f243168bd480f301f40d68079056d005600a8ae083b705a476a41ad818603a20cdc1f7056e01f62d0806380fa09cc0c6860d2642066c03880630346090a0cdc06d04860566146935080fb0adc03e813f830e071c1a7407d831a080c15b8065027a005c03e406384e64c840c6818f02b2182c031819b208a039a031c15900c604ae0968f0c80c7037c01a8f6d011e018c1278e350002085c0968a7e81f709c4378406182fe11cc07d8060814f0e3c190409d82d23712044c0611132104a041cf0f240a00dc00fc36d027e0e1200bc01700e20a341a7827f002e01c415e931d0c1a04d400f82c301060a340df81770112050c1608659047214ac8f288ef0b4a02740954089830a0624304860d014e06f40448083054e1e3c903825524ae0a942c6832703b6236c97a40a7825a479200fc1bf02ee155431a82310c39005e15e818f04fe05dc0df860d0c124c74174801705de04b488983810585005e177813502b201a40d6801f002e029c14241ad872e06dc09a805f00c6034c1278231098611c4220858d04aa1b3a00fc13500d208c495281ad003d0bbe034823108e90ba641c827e85070a0c73542df9c160ecc6fa42d582ce056c6e942c39ef20bec7b14231813608c481241338c6204cc7aa427fa63a09fc30682b706360b0609691de84ff4c743aa827f06360ada15ec12d0bad0aee0b48e688507399c15e8e6484ff18342d0422f874e08bc2a7839f0a320ed40a3423d838e061c13c83ed03be168c24041f984fe0e1a0d6c037006a07920cdc0ef033501ce444809701d101b61418083011a08f403981c7209206b40fc8f2f00da3b52141c073011a) (ReplayFast.packedGroup 6 0xacc187401580063d74767804d00163a540ad8e6700123cac0d08f050cba3d8c008cfc10379002e0048f2b000600bc7ae81bf0342020c005825f1ec9002e0018f5d005e002479583eb1ebe05dc00d86651ec60a540ce400980063d74017804d1d9e06fc0d0816902c6399c0418e9480070024016812b0012168400b802d0066037c01780030c160e4400485a1002e00b401980df0072040400d800b005e18340968003006a1cc43058011002a063c2c78001046a1b3c0db8b05042e03c201cc02f031e182c00d830f071e00c2019c02d0036002c1424015802a00242d0802d005e063c306803b00aa006c8e480d3032e05240318039006a00ca016c055002e094400485a1002e01540ee84dd076e03a4075801b0c1a063c0168041017201c401b80d5025a1b3c0db82be8083005400485a1031e00ec02a801b2392065c0a481a8806f0acc25940178346002600d80090016005c038801b02760e4c1424017802a002402a801b002e00dc1cb4017802a002402080550036005c01b8052802f005400d8017006f05c403280df02be079200bc15b02c6005401781770036002c020803b00aa0a0c13680370d8e24041438857025a05e4161801704d61584184818f0c1e0c341c08277036e091c94b4009802a010402a801b00120d7402b80e102c237ec00a804100b6087c02a835d0012006c070815b019a058409a80e91e060aa408d81451b8a180c55d8f0505fa038c16f405b80aa0054020800900360384066803b026a03ac0748097014e0c348e4806c80af015409a80e91e0603ac00a803b0476183c0bb8017083201a202ac39b0382006c05c88e08067109406d403180063cac0548f34805f063400d80a50116068401780311c82037c07e4031805e029400d80c301ce024c05283e71eb239d401880c307d63df429e802f015e068404580850036013403080891dc205a479d80330dba1c7c9c982e71f16040c1c192c5000100ce02b85690bf2420c02a82c71e4210c40ea92a91f1100be05780a507ce0fac75080910186037c026805b1efa3d647708e29018214f40ad802f1cea00cc16887250d421e94000829701020162019c53d0ad236ac2058409081a3e140408001042a1e9401986dd209e420c3c282c7059e0bb430181308103156404040919d4202bc05283eb010a01340ff80c10166006c7be8e411dc23c84476856902b606944ed8e750a7214ec0488281061d02ce05281a1015e3a8402680c103da02ca060cee102c63cea059cea101ca119c7c640af814a0f847b340a5803602ca02fc05f0221027e15a80ea813b119c0724045821e0112047c0df0415023642b830e80df0b2c04e830c80db0aac03581f2807700ec24d40638036023a025c47b02a100761f78242803700ec0c6801b003a1a3a01dc01b003a1a3c06c803b0332018c1158250807700740368189011a168405281ab069e0e5c07281ab003a16841a7826d06e600ec00d81b1158500ee00d801d1595006e00d801d041e08941a3917b030a1d9401d401b80da0a2400d8147009601ac074404b813e01bc44d828d205e412439f8519013e02bc181919f051a19740ca801b003a012a037d19f015e027c181828d0cba065400d801d10de01bc7e58123205e1464025c39d1112032c20f804a815f06548cf801b051a064c0c880f302ae01bc0a3404b9086012a04fc2030037027c180801a813f02bc0c6828d003a1684060908d018a3fe404f8253032a089c444841f08b2012a04fc09f003a16840608227038220ca062c3770231030600e809f0b4215441f740af8af60a3400e81430b39027e0ac83db051a0434074404b834e03d200dc1190029000e00d8003003a052c025828b013e126a025c003048200740258137068e0dfc1b281510cba0c4c072819f1d61012e02580030482052c14580e522c61f0436a934314de21444f4404b800609040a58a45051603943108c7a80370634001c01b0006063c05780c10096031442892a30c422fac616829f14890316001801b015e063c06280c0809718bc19f804a818b31ec0db800d13d1030600e80c5133502be00e80af00e2270409e82a1038e061c09d80b91562057c07540af8036000c07280af031e2b0a057c1b713ce472409681828037000c0c7801d1386320c0db8a6f01ae04b40d64003803a02bc06080031386334c948801a80070304057801d0006039408b80c590a226fa001c19501820ef41b69285015e0cec00e800302823404038826912f1000e06085fd0005030657680af06ae007419d8ae51fd642a407f82e505f203043d480c52392144207fc33b06ae3fac85482f901823c8c8e4891e818b25945e18881177902be0c780af19062fac31780c4815f063c641812d16760d040a585fd04ba0d2c42b8c7b01fe31bc267862d252a02bc2e187af0f62000c3a88625047e0d54085411785f24a440be833b14dd03be0e3828881b703bc1c580da816308dc12e4073801a01cc00e838f016202d207ec12703c902d631c84b31e6d01ce00e80eb01160a840588071013e060409c81e107ba00740388139027a0e3c49e90e31df60cdc31f80730c7208540de8e208163007418740ab8c7206f47a340a9886238da039c95912964c044a8401d803a00340cc888920f2063414680730172062a039c19900da01cc18e845b01f902660c78612803b))) (q (q (ReplayFast.packedGroup 6 0xc0d080e9012e003490080130046049414e81348047003400d815106d6093419180868043000c15080e901d6019c00192392389005676a8015003f000c00083e11ba900560018075002a0f64000401d88b23b7a00ac0e9002a000c02c81a1026a017c092817b206222dc76f88431f8206ea00ac00300230f7c000400b8bae0162004c0e902aa03aa000c00104f2005408a82a300120074008800b000637e476a81631e5e03941c4811f03da3c642bb80bc802b000400f8e97003a00040058009000601246fc8f19011600542bb802100463dcc05e864d15cd008e12f802184f2000c11f80b705d649d411e401f80023a5c79780010022002c6fc8ed500460aea00ec001003e3a5c0008011003a3b540b18f2e803f00740088001003e008c0108f2e8047078c0018085003603bc869402183b639a200ec12d0006000401088ad07da007401181d301ae096c1d485f7116e0c2454e8f7e8047007401285f70002008c0968279016e3b54008802700522bdc54e88088053000c0008021003a00942fb83ed025a22dc868820a804f09641e64025800200840118279016e000c0008147010a000400d8017000a05441c480e480470004010814703da000c31f88ad07da00740048f6b1e3201740118371004a3dbc157900503be061a012c60304c9008e0018085002d008600e80010012007c010874f1ede10c40478e3a8043007c017801d0d1d007e000800b1bf10076000800b1bf20056001808500020acc03c801b071e0c3c79740118002000c00d80e100e201e4080838f061e3af4007c0b900e5000600a800b001e3814004800b0002003c6e7801d002237a467e80030342006c0df817701d23754075815b1b8a00f400f802100b2028c20c82b50a9a04b42d7860d0ba900867e080c9023a005c09680d50d9d007617281f50029004600181a11b9e197404e8e02801f00040018085001e004400e80150006068400d865d08b23ce474f830d02b607ec10f81eb13d5007600d8ebd05660c2a008c003002a068432e845903363a7a007c003005e00540428001001e0b9400e8fc106ca063c002914d1ff60164108935e801f003c00180850566006c187863901a1003e001802f1f82063c02c812d22f6175a000c0030002003c017808b037e004475e8021003e460c001802f02ee005404286cd0169008600181a1003600340a840118006000400781a1005e06fc041813f0036000c000800f03420054042801123060076159838c8023052410d8150801f00540fe807c8003002c004800f0036000c0d0806f07d60004075805325a5000600d8003034201bc1f5807f1bca01741f28df100020e94075804d01d2004c6e280110dd2105c03b82ad1bfe00a4305874e8023152c810904f23f60b9a007c0030342006c0078085011602240798225002d003e09a802d01d5002e0048075001e0094005801d01d60044010802d0269008603a80eb0006068400d807f004200fc3c592d3043a0ddc3dc402180ea03ac0748013008215dc0e280670142030c028800300364d2403d80210d5a1aac15685f92106054c78382cf058e03b4271869d07fa081404a8749009e10da008c00b003a009400780110012014403a80031cf6059c724802307ca37840009349004e00ec74d822123d1008e0088025003a39ec0b38e4900ea03ac007800900a2000c15a81291d360a5c0ba401d80223a5c007804900ea051c00e800b00120094011803326921544001801b061a063c07488c522be03ac0e0824b08b2004c0dc804f1e3d00ce2a880030036011c0ef81d3047e0542011c049055a0b2c019934900463894029877c8017002c0c6403380423c62005c241001500a600d82d90619002e001803307ca009400780110012014400d80350072002c18682ad00aa3a4c74380290041015600d830d055a0c3c1658f2100aa00860288021000501569a48053843a48fa020ce5b02ce3ae201dc00300f61ab48278e931d0e009c08291ff009e3a6c20282130a2a3a72005c003034201d400580e90a76006c35b400b80060f9403a8e931d0e39ec014804f00f6059c0a286ad1c9217d4827800b025100e6008800f006601fc750403580ea03aa019c0030342003c008800900a201d400d813504823a840a8802d055a0b347148f2100460082016c003247202c4094400f80ea002400d802d01c201c40198035002a003c79d4035805a01d400a81468067006c01680e103e204041c7402d802200cc0b6802d1cf500ce0088e8b005b01d407480eb002605aa008c011004a05840b28ebc804b00540c6801b01c201c403a81470012003e3068025001e0002012c00300a2009c7b640218b36105a008c11500ea006c00880212692008c012802d028e37843c58e0f116602ec038402d80ea000c0d0801502c2000c7278297025d005602680028023000c008804d003603840388079011900460b08ed500ea03ac0ae81610012393c05080030342014403d86ad209e408400d803d0016016408985b32472088c07280ed1a7e3b24000846508c2152c08281c305ce133434e83fb1c61002e001827b05360a5c00092c503b2152c2a48f7907ca3d52004c0091bee006c0748ecf01d6099c0b081671d2a004c733400980123cac0018f5d009a3b3c0d0808500163a540ad8e67002e00547828f651ec6004422c40178036) (ReplayFast.packedGroup 4 0x6c00e80e10006021403a814b0d9a011200ec003010a004400d814b0d9a01cc1c7830f01be00c2005c003025a1b348bd800a802b007400f80008023000400e8011003e37542ae8014803f010c0904015803e00742ba824f0212005400183e101be06043aa812d0299007e00a8003004600bc012860d0a9a457c00d808523b6007c00e800d00423c3c0a8814f04ea0b6c18f80868043006c00a8003004600bc012860d01c20f8c2a6915f07d6008400f801d01f6033a012c0010006008c00f8085003a0f8481883608043008401740238022375200fc01f0046063c2fb801b003a09841728011001a3b6c0f7820902e61bc2011c011005e3772010c6090bed007e00f801b061e0acc0088003010a375a00fc011003d007615080028023000c150807501d20044009c7090001004603a80eb002a03e4008801300ea03ac0748097002a003400181a12472017c09a80dd206200741b582e3065a221200ec07501d203ac00a923900be000c0d0813520620072008c07501d6005400180110042068491c80ac804303ac001814704060b242ba85570495004600880c70029004600a80030c1a00440c6401380ea03ac0748015001a000c00d801300420684026923902a2008c11082cd0aea04d43a2860d02dd008e03a801501d602e407580212472)) (q (ReplayFast.packedGroup 3 0x1e002800b01d2035407580030036001c3078613002201c4026836e8023027c075809b01d2004400680030036041c01b81a1037e05dc02580c90d761494147801905aa130c0f582d701ee3932003c0030542003400d815101c2002c00880071c0a058475040078d1e0016005800501d2035400d814b0d9a001a005c00300160f8c000400f800602fc1a9400b800602140178011003a007c817800b031e052c09686cd001e0b4a005c00b003a000c1f082068017002c00fc003003a0f84077401d80060a8400e800b800602640428011001a052c096820b0d9a45ec112800b0c72037c2eb8f0f116e27bc071826e803b) (q (ReplayFast.packedGroup 2 0x240268005071a016400b800f0c1a02aa008c00300120684003800b01d2035400880008013002c07480d50566005c002800b01d6006c1c7800904cd005e002800b01d2035400b4013801603a406a8003013e0acc02c401186d640bc81881b5065a1f3a004c0090055001e003800b01d2000c0a5823f0025) (ReplayFast.packedGroup 1 0x2a002c07480eb012e003400180dd00d60002001c009000e0dac00b80030342004400d800b01d20354006814f04ea0f2400982b30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30964 : (runProg 6 (evenMask 217) (s30964,get4 s30964 0) p30964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h40 h44 h60 h63 h64 h72 h78 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z5216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5617 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u24 Z2844 24),(R (R Z6860 u40 40) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4428,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1323,(R (R Z5314 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2236,(R Z5728 u103 103),Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7309,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z469,Z4675,Z469,Z469⟩,⟨Z1445,Z5418,Z1445,Z1445⟩,⟨Z2467,(R Z6004 u44 44),Z2467,Z2467⟩,⟨Z3566,(R (R Z7531 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z601,Z4987,Z601,Z601⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5514 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z6537 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3774,(R (R Z7809 u40 40) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4256 u20 20) u84 84),Z35,Z35⟩,⟨Z1139,Z5236,Z1139,Z1139⟩,⟨(R Z1971 u104 104),(R Z5641 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),Z6989,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z247,(R Z4488 u106 106),Z247,Z247⟩,⟨Z1354,(R (R Z5341 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u45 Z2298 45),(R (R Z5766 u103 103) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R (R Z7376 u40 40) u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z530,(R Z4930 u106 106),Z530,Z530⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z6192,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5007,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1737,Z5536,Z1737,Z1737⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6612 u40 40) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3860,(R Z7830 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4293 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z5258,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z5668,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4547 u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1384,(R (R Z5364 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z5803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,(R Z7439 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z551,(R (R Z4948 u20 20) u84 84),Z551,Z551⟩,⟨(R u29 Z1509 29),Z5459,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3677,(R Z7715 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5030 u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1812 u103 103),(R Z5561 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2750,Z6704,Z2750,Z2750⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5280,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2204,Z5708,Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),Z7243,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4607,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1411,(R (R Z5386 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R (R Z5848 u106 106) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z570,Z4969,Z570,Z570⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5483 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2574,Z6380,Z2574,Z2574⟩,⟨Z3733,(R (R Z7771 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5197 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1853,Z5593,Z1853,Z1853⟩,⟨(R u63 Z2796 63),(R (R Z6798 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4091 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5222,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,Z5621,Z1931,Z1931⟩,⟨Z2868,Z6869,Z2868,Z2868⟩⟩,⟨⟨(R u72 Z178 72),(R Z4439 u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1333,(R (R Z5318 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2240,(R Z5734 u106 106),Z2240,Z2240⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7330,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z488,(R Z4703 u126 126),Z488,Z488⟩,⟨(R Z1462 u124 124),(R Z5424 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6020,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3586,(R (R Z7542 u40 40) u104 104),Z3586,Z3586⟩⟩,⟨⟨Z611,Z4993,Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z6548,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3799,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4266 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R Z5240 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5653,Z1975,Z1975⟩,⟨(R u60 Z2950 60),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4506 u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,(R (R Z5346 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z5774,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3341,Z7383,Z3341,Z3341⟩⟩,⟨⟨Z536,(R Z4935 u126 126),Z536,Z536⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z6264 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R (R Z7689 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z747,(R Z5013 u103 103),Z747,Z747⟩,⟨(R Z1762 u106 106),Z5542,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2687 49),(R (R Z6624 u40 40) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3873,(R Z7839 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4308 u20 20) u84 84) u126 126),Z88,Z88⟩,⟨Z1194,Z5262,Z1194,Z1194⟩,⟨Z2144,Z5674,Z2144,Z2144⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7180 u40 40) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z320,(R Z4560 u103 103),Z320,Z320⟩,⟨Z1391,(R (R Z5368 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z5812 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R (R Z7445 u40 40) u80 80) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z557,Z4954,Z557,Z557⟩,⟨(R u93 Z1531 93),(R Z5465 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z6333 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3688,(R Z7732 u64 64),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),(R Z5568 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,Z6759,Z2764,Z2764⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4364 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z5286 u103 103),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R Z2210 u44 44),Z5712,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3061 60),(R (R (R Z7265 u40 40) u44 44) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z4623 u103 103) u106 106),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1416,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1416,Z1416⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5956,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3500,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z577,Z4973,Z577,Z577⟩,⟨(R u93 Z1582 93),(R Z5490 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z6396,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3739,Z7794,Z3739,Z3739⟩⟩,⟨⟨Z936,(R (R (R Z5201 u20 20) u84 84) u106 106),Z936,Z936⟩,⟨Z1860,Z5599,Z1860,Z1860⟩,⟨(R u63 Z2807 63),(R (R Z6831 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5226,Z1091,Z1091⟩,⟨(R Z1946 u40 40),(R Z5628 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6932 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z194,Z4447,Z194,Z194⟩,⟨Z1341,(R (R Z5328 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2277,(R Z5741 u126 126),Z2277,Z2277⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7350,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4922,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1468 29),(R Z5429 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2493 49),(R (R Z6072 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3613,(R Z7547 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R Z616 u80 80),Z4997,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2642 60),(R Z6565 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3820,(R Z7819 u44 44),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4273 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1996,Z5657,Z1996,Z1996⟩,⟨(R u60 Z2962 60),(R (R Z7087 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4519,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1369,(R (R Z5353 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R Z5784 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z7397 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z542,(R (R Z4940 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1497 93),Z5448,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z6296 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R (R Z7706 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5019 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1772,Z5547,Z1772,Z1772⟩,⟨(R u113 Z2719 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3877,(R Z7847 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5268,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5681 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3015,(R (R Z7195 u44 44) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z329 72),(R Z4583 u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1396,(R (R (R Z5375 u20 20) u84 84) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2337 45),(R Z5824 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R Z7454 u44 44) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z561,(R Z4959 u106 106),Z561,Z561⟩,⟨(R u29 Z1554 29),(R Z5471 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3710,(R (R Z7742 u40 40) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5045 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R Z2781 u126 126),Z6774,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4395 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R Z5294 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,(R Z5718 u106 106),Z2218,Z2218⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7269 u40 40) u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4631 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1423 60),(R (R (R Z5399 u20 20) u84 84) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,(R (R Z7485 u64 64) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z589 u44 44),Z4979,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1606,(R Z5497 u126 126),Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R (R (R Z7800 u40 40) u44 44) u104 104),Z3759,Z3759⟩⟩,⟨⟨Z979,(R (R (R Z5206 u20 20) u84 84) u126 126),Z979,Z979⟩,⟨(R Z1867 u104 104),Z5603,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6840 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z4190 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4246 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),Z5230,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1960,(R Z5634 u106 106),Z1960,Z1960⟩,⟨(R u49 Z2895 49),(R (R Z6951 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4462 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R (R Z5334 u20 20) u84 84),Z1348,Z1348⟩,⟨(R (R Z2291 u106 106) u124 124),Z5756,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3318,(R (R Z7371 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z517,Z4926,Z517,Z517⟩,⟨(R u29 Z1475 29),Z5434,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),(R Z6112 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R (R (R Z7605 u40 40) u44 44) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5003,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1729,Z5532,Z1729,Z1729⟩,⟨Z2666,Z6584,Z2666,Z2666⟩,⟨Z3830,(R Z7824 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4286 u20 20) u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R Z5251 u106 106),Z1161,Z1161⟩,⟨Z2003,(R Z5664 u103 103),Z2003,Z2003⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7129 u40 40) u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4528 u106 106),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1380,(R (R Z5358 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z5797 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3370,(R (R (R Z7415 u40 40) u80 80) u104 104),Z3370,Z3370⟩⟩,⟨⟨Z546,(R (R (R Z4944 u20 20) u84 84) u103 103),Z546,Z546⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6312 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3671,(R (R Z7710 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z784,Z5024,Z784,Z784⟩,⟨Z1791,Z5553,Z1791,Z1791⟩,⟨Z2742,Z6673,Z2742,Z2742⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4339 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),(R Z5275 u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2161,(R (R Z5691 u106 106) u126 126),Z2161,Z2161⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7207 u40 40) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z340,(R Z4596 u106 106),Z340,Z340⟩,⟨Z1407,(R (R (R Z5380 u20 20) u84 84) u126 126),Z1407,Z1407⟩,⟨Z2382,(R Z5839 u106 106),Z2382,Z2382⟩,⟨Z3471,(R (R (R Z7463 u40 40) u80 80) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z565,(R Z4964 u126 126),Z565,Z565⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6364,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3718,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5193 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1846,Z5589,Z1846,Z1846⟩,⟨(R Z2785 u126 126),(R Z6788 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4080⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4413 u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1304,(R Z5301 u126 126),Z1304,Z1304⟩,⟨Z2223,(R Z5723 u126 126),Z2223,Z2223⟩,⟨(R (R Z3180 u61 61) u64 64),Z7278,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4655 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),(R (R (R Z5406 u20 20) u84 84) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2458 u44 44) u64 64),Z5993,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3547,(R (R Z7514 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z594,(R Z4983 u103 103),Z594,Z594⟩,⟨Z1645,Z5510,Z1645,Z1645⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3764,(R (R Z7805 u40 40) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R Z985 u84 84),Z5212,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1879 45),(R Z5610 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z6856 u40 40) u44 44) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4212,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1050 29),Z5217,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),(R Z5618 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u24 Z2847 24),(R (R Z6861 u40 40) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z172 72),Z4431,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1327,(R (R Z5315 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2237,(R (R Z5730 u103 103) u126 126),Z2237,Z2237⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7312 u40 40) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z475,(R Z4687 u126 126),Z475,Z475⟩,⟨Z1451,Z5419,Z1451,Z1451⟩,⟨Z2473,Z6008,Z2473,Z2473⟩,⟨Z3572,(R (R (R Z7539 u40 40) u44 44) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z605,(R Z4989 u126 126),Z605,Z605⟩,⟨(R (R Z1658 u80 80) u88 88),Z5515,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z6540 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3793,(R (R Z7810 u40 40) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4258 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5237,Z1140,Z1140⟩,⟨(R Z1972 u104 104),Z5643,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z257,Z4491,Z257,Z257⟩,⟨Z1355,(R (R Z5342 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u45 Z2301 45),(R Z5769 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,(R Z7379 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7614 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z724,Z5008,Z724,Z724⟩,⟨(R Z1759 u106 106),Z5537,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6613 u40 40) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3861,(R (R Z7831 u44 44) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4294 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z5259,Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z5670 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3002 60),(R Z7154 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z300,(R Z4548 u126 126),Z300,Z300⟩,⟨Z1385,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1385,Z1385⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5805 u126 126),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3413,(R Z7441 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z554,(R (R (R Z4950 u20 20) u84 84) u126 126),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R (R Z6321 u44 44) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3680,(R Z7716 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5034 u103 103) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z5564 u103 103) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2754,Z6726,Z2754,Z2754⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5281,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2205,(R Z5709 u103 103),Z2205,Z2205⟩,⟨(R Z3051 u127 127),Z7245,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4608,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1412,(R (R (R Z5388 u20 20) u84 84) u126 126),Z1412,Z1412⟩,⟨(R u45 Z2393 45),(R Z5855 u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,(R (R Z7468 u44 44) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z571,Z4970,Z571,Z571⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5486 u103 103) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,Z6384,Z2575,Z2575⟩,⟨Z3735,(R (R Z7773 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5198 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1854,Z5594,Z1854,Z1854⟩,⟨(R u63 Z2801 63),Z6801,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4224 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z5223,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1942,(R Z5623 u126 126),Z1942,Z1942⟩,⟨Z2871,Z6871,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z180 72),(R Z4440 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1335,(R (R Z5322 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2241,(R (R Z5736 u106 106) u126 126),Z2241,Z2241⟩,⟨Z3310,(R (R Z7345 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u78 Z491 78),(R Z4715 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5425,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6024,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3589,(R (R Z7543 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z612 u80 80),(R Z4994 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5522,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3800,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4268 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),Z5242,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z5654,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2952,(R Z7017 u44 44),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z277 72),(R Z4507 u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1359,(R (R Z5347 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z5775,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z7389,Z3351,Z3351⟩⟩,⟨⟨Z538,(R (R Z4937 u20 20) u84 84),Z538,Z538⟩,⟨(R u93 Z1492 93),Z5445,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6276,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R (R Z7697 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z748,(R Z5014 u106 106),Z748,Z748⟩,⟨(R Z1763 u106 106),(R Z5543 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2688 49),(R (R (R Z6625 u40 40) u64 64) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3874,(R Z7841 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4315,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),Z5263,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2145,Z5675,Z2145,Z2145⟩,⟨(R u60 Z3007 60),Z7183,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4564 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1392,(R (R Z5369 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u45 Z2332 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,(R (R Z7446 u44 44) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z558,Z4955,Z558,Z558⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5466 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2532 49),(R Z6336 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3704,(R (R Z7733 u40 40) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5040 u106 106) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,(R (R Z5570 u106 106) u126 126),Z1818,Z1818⟩,⟨Z2772,Z6761,Z2772,Z2772⟩,(R (R Z4058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4371,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5287 u103 103),Z1254,Z1254⟩,⟨(R Z2211 u44 44),Z5713,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3067 60),(R (R Z7266 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z4624 u103 103) u106 106),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2397 45),Z5960,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3501,(R (R Z7478 u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z579,Z4974,Z579,Z579⟩,⟨(R u93 Z1590 93),(R (R Z5492 u106 106) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3741,(R (R (R Z7797 u40 40) u44 44) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5202 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1864,(R Z5600 u103 103),Z1864,Z1864⟩,⟨Z2810,(R Z6832 u44 44),Z2810,Z2810⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5227 u103 103),Z1095,Z1095⟩,⟨(R Z1948 u40 40),(R (R Z5630 u103 103) u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6939 u44 44) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z4448,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R (R Z5329 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2286,(R Z5745 u126 126),Z2286,Z2286⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7354 u40 40) u104 104),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4923,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1469 29),Z5431,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2494 49),Z6080,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3614,Z7552,Z3614,Z3614⟩⟩,⟨⟨(R Z617 u80 80),Z4998,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2645 60),(R (R Z6572 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3821,(R Z7820 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4274 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),Z5248,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1998 u40 40),Z5658,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2965,(R (R Z7099 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),Z4520,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1370,(R (R Z5354 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R Z5790 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R (R (R Z7403 u40 40) u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z543,(R (R Z4941 u20 20) u84 84),Z543,Z543⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5449,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2519 113),(R Z6300 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3652,(R (R Z7707 u40 40) u104 104),Z3652,Z3652⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5021 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1787,(R Z5549 u126 126),Z1787,Z1787⟩,⟨Z2734,Z6656,Z2734,Z2734⟩,⟨Z3878,Z7849,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4332,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R Z5270 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2158 u44 44),(R Z5682 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3018 63),(R Z7197 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4584 u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1401,(R (R Z5376 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u109 Z2357 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,(R (R Z7460 u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z562,Z4960,Z562,Z562⟩,⟨(R u29 Z1555 29),(R Z5473 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3712,(R (R Z7743 u40 40) u104 104),Z3712,Z3712⟩⟩,⟨⟨Z883,Z5047,Z883,Z883⟩,⟨Z1834,(R Z5579 u126 126),Z1834,Z1834⟩,⟨(R Z2782 u126 126),Z6776,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4064⟩⟩,⟨⟨⟨Z139,Z4399,Z139,Z139⟩,⟨(R u93 Z1287 93),(R (R Z5296 u106 106) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,Z5719,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7270 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4643 u103 103) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R (R Z7487 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R Z590 u44 44),Z4980,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u24 Z1623 24),Z5499,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2589 49),Z6496,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3760,(R (R (R Z7801 u40 40) u44 44) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z980,Z5209,Z980,Z980⟩,⟨(R Z1869 u104 104),Z5604,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2835 u127 127),Z6843,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4192 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4247 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z1967,(R (R Z5636 u106 106) u126 126),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z6952 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4463 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R (R Z5335 u20 20) u84 84),Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),Z5757,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3319,(R (R Z7372 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨(R u29 Z1477 29),(R Z5435 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R Z6140 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R (R Z7607 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5004 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1730,Z5533,Z1730,Z1730⟩,⟨(R Z2675 u124 124),Z6588,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3854,(R (R Z7826 u44 44) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4288 u20 20) u84 84) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5252,Z1167,Z1167⟩,⟨Z2083,(R Z5665 u106 106),Z2083,Z2083⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7145 u40 40) u44 44) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4531,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1381,(R (R Z5359 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z5798 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7435 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z547,(R (R (R Z4945 u20 20) u84 84) u106 106),Z547,Z547⟩,⟨(R u29 Z1504 29),(R Z5456 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z6313 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z787,Z5025,Z787,Z787⟩,⟨Z1799,(R Z5557 u126 126),Z1799,Z1799⟩,⟨Z2743,Z6676,Z2743,Z2743⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4343 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1210 24),(R Z5277 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2162 u44 44),Z5693,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7219 u40 40) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z343,Z4599,Z343,Z343⟩,⟨Z1408,(R (R (R Z5383 u20 20) u84 84) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R (R Z5841 u106 106) u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3472,(R (R (R Z7464 u40 40) u80 80) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z566,Z4966,Z566,Z566⟩,⟨(R u29 Z1565 29),(R Z5479 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),Z6368,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3719,(R Z7767 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z926,(R (R Z5194 u20 20) u84 84),Z926,Z926⟩,⟨Z1847,(R Z5590 u103 103),Z1847,Z1847⟩,⟨(R Z2786 u126 126),(R Z6790 u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4084⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4414 u126 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1307,(R Z5305 u126 126),Z1307,Z1307⟩,⟨Z2224,(R (R Z5725 u103 103) u106 106),Z2224,Z2224⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7299 u40 40) u80 80) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4659 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1434 u20 20),(R (R Z5408 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R Z2459 u40 40) u64 64),Z5996,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3550,(R Z7515 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z595,(R Z4984 u106 106),Z595,Z595⟩,⟨(R (R Z1653 u80 80) u88 88),Z5511,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3765,(R (R Z7806 u40 40) u104 104),Z3765,Z3765⟩⟩,⟨⟨(R Z986 u84 84),Z5213,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1880 45),Z5612,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6857 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),Z5218,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨(R u24 Z2853 24),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u72 Z174 72),Z4432,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1330,(R (R Z5316 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2238,(R Z5732 u106 106),Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7317,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4688 u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1460 u84 84),Z5420,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6012,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3575,(R (R Z7540 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z606,Z4991,Z606,Z606⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6541 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3794,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4262 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5238,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5645 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2942,(R (R (R Z7009 u40 40) u44 44) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4492,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1356,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R Z5770 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R Z7380 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z533,Z4932,Z533,Z533⟩,⟨(R u93 Z1488 93),(R Z5441 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z7618,Z3641,Z3641⟩⟩,⟨⟨Z729,(R Z5010 u126 126),Z729,Z729⟩,⟨(R Z1760 u106 106),Z5538,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,(R (R Z6616 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3866,(R (R Z7832 u44 44) u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4296 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,(R Z5260 u103 103),Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R Z5672 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7155 u44 44),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z314,Z4555,Z314,Z314⟩,⟨Z1388,(R (R (R Z5366 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨Z3422,(R (R Z7443 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z555,Z4952,Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z5462 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R Z6328 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3682,(R Z7722 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5566 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,(R (R Z6756 u40 40) u104 104),Z2757,Z2757⟩,(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5283 u126 126),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2207,(R Z5710 u106 106),Z2207,Z2207⟩,⟨(R u60 Z3054 60),(R (R Z7249 u40 40) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4615 u126 126),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1413,(R (R (R (R Z5390 u20 20) u84 84) u103 103) u106 106),Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5858 u126 126),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R Z7470 u44 44) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z573,(R Z4971 u103 103),Z573,Z573⟩,⟨(R u93 Z1580 93),(R Z5488 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3737,(R (R Z7774 u40 40) u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5199 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,(R Z5596 u126 126),Z1858,Z1858⟩,⟨Z2803,(R (R Z6810 u40 40) u104 104),Z2803,Z2803⟩,(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4227 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5626 u103 103),Z1943,Z1943⟩,⟨Z2877,Z6875,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z185 72),(R Z4443 u106 106),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1336,(R (R Z5323 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2273,Z5738,Z2273,Z2273⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7346 u44 44),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4716 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5426,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6048,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3591,(R (R Z7544 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z613 u80 80),(R Z4995 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5523,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,Z6560,Z2626,Z2626⟩,⟨Z3811,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4270 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5243,Z1146,Z1146⟩,⟨Z1989,(R Z5655 u103 103),Z1989,Z1989⟩,⟨(R u60 Z2958 60),Z7022,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4508 u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1360,(R (R (R Z5350 u20 20) u84 84) u126 126),Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),Z5779,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩,⟨⟨Z539,(R (R Z4938 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z5446 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6280,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,(R Z7698 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z750,Z5016,Z750,Z750⟩,⟨Z1765,(R Z5544 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,(R Z7842 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4319,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5264,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2154,Z5676,Z2154,Z2154⟩,⟨(R u60 Z3009 60),Z7185,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z325 u8 8),Z4568,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1394,(R (R (R Z5371 u20 20) u84 84) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R (R Z5818 u103 103) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,(R (R Z7452 u64 64) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z559,Z4957,Z559,Z559⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5468,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2549 113),(R Z6340 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3707,Z7738,Z3707,Z3707⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨Z2773,Z6768,Z2773,Z2773⟩,(R (R Z4059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5288 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R Z5715 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7267 u40 40) u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z406,(R Z4627 u103 103),Z406,Z406⟩,⟨Z1419,(R (R (R (R Z5395 u20 20) u84 84) u103 103) u126 126),Z1419,Z1419⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5968,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3503,(R Z7480 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z582,Z4975,Z582,Z582⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R Z6420 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,(R (R (R Z7798 u40 40) u44 44) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5203 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1865 u104 104),(R Z5601 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2817,Z6834,Z2817,Z2817⟩,(R Z4115 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4235,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),(R Z5228 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1949,(R Z5632 u106 106),Z1949,Z1949⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6941 u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z218,Z4449,Z218,Z218⟩,⟨Z1346,(R (R Z5330 u20 20) u84 84),Z1346,Z1346⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5748 u126 126),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7362 u40 40) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4924,Z512,Z512⟩,⟨(R u29 Z1471 29),Z5432,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2498 49),Z6084,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3615,Z7564,Z3615,Z3615⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5000 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R Z2651 u20 20),(R Z6573 u44 44),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3823,(R Z7821 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4278 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1155 24),Z5249,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1999 u40 40),(R Z5661 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7100 u44 44),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4524 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1374,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R (R Z5794 u103 103) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3363,(R (R Z7404 u44 44) u80 80),Z3363,Z3363⟩⟩,⟨⟨Z544,(R (R Z4942 u20 20) u84 84),Z544,Z544⟩,⟨Z1500,(R Z5452 u126 126),Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z6308 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3654,(R (R Z7708 u40 40) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5022 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1788,(R Z5551 u103 103),Z1788,Z1788⟩,⟨Z2737,Z6660,Z2737,Z2737⟩,⟨Z3879,(R Z7852 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4335,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z5272,Z1200,Z1200⟩,⟨(R Z2159 u44 44),(R (R Z5685 u103 103) u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3041,(R (R Z7201 u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z332 72),(R Z4589 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1404,(R (R Z5377 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5828 u103 103),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3465,(R (R (R (R Z7461 u40 40) u44 44) u80 80) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z563,Z4961,Z563,Z563⟩,⟨(R u29 Z1556 29),(R Z5474 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3713,(R (R Z7745 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z905 u20 20),(R Z5049 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5582 u126 126),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2783,(R (R (R Z6785 u40 40) u80 80) u104 104),Z2783,Z2783⟩,Z4067⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5298,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,Z5720,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4651 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R (R Z5403 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z5989,Z2435,Z2435⟩,⟨Z3545,(R (R Z7488 u64 64) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z591 u44 44),Z4981,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1629 u64 64),(R Z5501 u126 126),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2590 49),Z6500,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3762,(R (R Z7803 u40 40) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z983 u84 84),Z5210,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1870 u104 104),(R Z5606 u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2836 u103 103),Z6845,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4248 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5233 u126 126),Z1127,Z1127⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z6984 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4464 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R (R Z5336 u20 20) u84 84),Z1350,Z1350⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5759 u126 126),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3320,(R (R Z7373 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z519,Z4928,Z519,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5436 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),Z6152,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R (R Z7608 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z5005 u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1735,(R Z5534 u103 103),Z1735,Z1735⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z6604 u40 40) u44 44) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3858,(R Z7828 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4290 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5253,Z1174,Z1174⟩,⟨(R u45 Z2084 45),Z5666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7147 u40 40) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4532,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1382,(R (R (R Z5361 u20 20) u84 84) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R (R Z5800 u106 106) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R (R (R Z7436 u40 40) u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z548,(R (R Z4946 u20 20) u84 84),Z548,Z548⟩,⟨(R u29 Z1505 29),(R Z5457 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6316 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3674,(R Z7712 u44 44),Z3674,Z3674⟩⟩,⟨⟨Z796,(R Z5027 u126 126),Z796,Z796⟩,⟨Z1800,(R (R Z5559 u103 103) u106 106),Z1800,Z1800⟩,⟨Z2748,Z6680,Z2748,Z2748⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4344 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1216 24),(R Z5278 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7240 u40 40) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4600,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,(R (R Z5384 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2384 45),(R Z5843 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,(R (R (R Z7465 u40 40) u80 80) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z567,Z4967,Z567,Z567⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5481 u103 103) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2557 113),(R (R Z6369 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3721,(R (R (R Z7769 u40 40) u44 44) u104 104),Z3721,Z3721⟩⟩,⟨⟨Z927,(R (R Z5195 u20 20) u84 84),Z927,Z927⟩,⟨Z1848,(R Z5591 u106 106),Z1848,Z1848⟩,⟨Z2787,(R (R Z6792 u64 64) u80 80),Z2787,Z2787⟩,Z4087⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4415 u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1321,(R Z5308 u126 126),Z1321,Z1321⟩,⟨Z2225,(R Z5726 u103 103),Z2225,Z2225⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7300 u44 44) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4667 u106 106) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1440,(R (R (R Z5410 u20 20) u84 84) u126 126),Z1440,Z1440⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z6000 u40 40) u104 104),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3563,Z7517,Z3563,Z3563⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨(R Z1655 u80 80),Z5512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),Z6533,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3767,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3767,Z3767⟩⟩,⟨⟨Z988,(R Z5214 u103 103),Z988,Z988⟩,⟨(R u45 Z1886 45),Z5613,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2840,(R (R Z6858 u40 40) u104 104),Z2840,Z2840⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4219,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z5220 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z5620,Z1930,Z1930⟩,⟨Z2867,(R Z6864 u44 44),Z2867,Z2867⟩⟩,⟨⟨Z176,Z4435,Z176,Z176⟩,⟨Z1331,(R (R Z5317 u20 20) u84 84),Z1331,Z1331⟩,⟨Z2239,(R Z5733 u106 106),Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7324 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4693,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5422,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2484 u80 80),Z6016,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3581,(R (R Z7541 u40 40) u104 104),Z3581,Z3581⟩⟩,⟨⟨Z607,Z4992,Z607,Z607⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6544 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3795,(R (R Z7813 u40 40) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4264 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),(R Z5239 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5648 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2946,(R (R Z7011 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4495,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1357,(R (R (R Z5345 u20 20) u84 84) u106 106),Z1357,Z1357⟩,⟨(R u45 Z2303 45),(R (R Z5772 u106 106) u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z7381 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z534,Z4933,Z534,Z534⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6240,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7630,Z3642,Z3642⟩⟩,⟨⟨Z746,Z5012,Z746,Z746⟩,⟨Z1761,(R Z5540 u126 126),Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R (R Z6620 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3868,Z7838,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4306 u20 20) u84 84) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5261 u106 106),Z1193,Z1193⟩,⟨(R Z2133 u106 106),(R Z5673 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7164,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z315,Z4556,Z315,Z315⟩,⟨Z1390,(R (R Z5367 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u45 Z2330 45),(R Z5809 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R Z7444 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z556,Z4953,Z556,Z556⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5464,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2530 49),(R Z6332 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3684,(R Z7731 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,(R Z5567 u106 106),Z1815,Z1815⟩,⟨Z2763,(R Z6757 u44 44),Z2763,Z2763⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4363 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z5285 u103 103) u106 106),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R (R Z7257 u40 40) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z4616 u126 126),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1414,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2395 45),(R Z5864 u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R (R Z7471 u44 44) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z576,(R Z4972 u106 106),Z576,Z576⟩,⟨(R u93 Z1581 93),(R Z5489 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3738,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z934,(R (R (R Z5200 u20 20) u84 84) u103 103),Z934,Z934⟩,⟨Z1859,Z5598,Z1859,Z1859⟩,⟨(R u63 Z2804 63),Z6813,(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4228 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5225,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u40 40),(R Z5627 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6909 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4444 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1337,(R (R (R Z5325 u20 20) u84 84) u126 126),Z1337,Z1337⟩,⟨Z2275,Z5739,Z2275,Z2275⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7348,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4921 u20 20) u84 84),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5427,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2490 49),Z6068,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,(R (R (R Z7545 u40 40) u64 64) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z614 u80 80),Z4996,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩,⟨Z3816,(R Z7818 u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4272 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z5245 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1993,(R Z5656 u106 106),Z1993,Z1993⟩,⟨(R u60 Z2959 60),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 Z282 78),Z4516,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1368,(R (R Z5352 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z5781 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z7396 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z541,(R (R Z4939 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1495 93),(R Z5447 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6284,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R (R (R Z7705 u40 40) u44 44) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5017,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1770,Z5546,Z1770,Z1770⟩,⟨(R u113 Z2713 113),(R Z6645 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3876,(R Z7845 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4327,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R Z5266 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,(R Z5678 u126 126),Z2156,Z2156⟩,⟨(R u63 Z3011 63),(R (R (R Z7194 u40 40) u80 80) u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u72 Z328 72),Z4576,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1395,(R (R Z5373 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2335 45),(R (R (R Z5821 u103 103) u106 106) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,(R (R (R Z7453 u40 40) u80 80) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z560,(R Z4958 u103 103),Z560,Z560⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z6344 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3708,(R (R (R Z7741 u40 40) u44 44) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5043,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z5575 u126 126),Z1822,Z1822⟩,⟨Z2776,(R (R Z6771 u40 40) u104 104),Z2776,Z2776⟩,(R (R Z4060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4387,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z5290 u103 103) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,(R Z5717 u103 103),Z2217,Z2217⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7268 u40 40) u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4628 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),(R (R (R Z5398 u20 20) u84 84) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2409 109),(R Z5972 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,(R (R Z7482 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z588 u44 44),(R Z4977 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1593 93),Z5495,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,(R (R (R Z7799 u40 40) u44 44) u104 104),Z3758,Z3758⟩⟩,⟨⟨Z962,(R (R Z5204 u20 20) u84 84),Z962,Z962⟩,⟨(R Z1866 u104 104),Z5602,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2820,Z6836,Z2820,Z2820⟩,(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4239,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1108 24),Z5229,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1957,(R Z5633 u106 106),Z1957,Z1957⟩,⟨Z2893,Z6948,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),Z4451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R Z5754 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7370 u40 40) u44 44) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z513,Z4925,Z513,Z513⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R Z7565 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5002,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1723,(R Z5530 u126 126),Z1723,Z1723⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,⟨Z3825,(R Z7823 u44 44),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4280 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1158 24),(R Z5250 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2001 u40 40),Z5663,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7120 u40 40) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4527 u106 106),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1376,(R (R Z5357 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R Z5796 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3368,(R Z7406 u80 80),Z3368,Z3368⟩⟩,⟨⟨Z545,(R (R Z4943 u20 20) u84 84),Z545,Z545⟩,⟨(R u29 Z1501 29),Z5454,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z6309 u80 80),Z2522,Z2522⟩,⟨Z3656,(R (R Z7709 u40 40) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z783,Z5023,Z783,Z783⟩,⟨Z1789,(R Z5552 u106 106),Z1789,Z1789⟩,⟨Z2738,Z6664,Z2738,Z2738⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),Z5273,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2160 u44 44),(R Z5688 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3045,Z7204,Z3045,Z3045⟩⟩,⟨⟨(R u72 Z334 72),(R Z4595 u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1406,(R (R Z5378 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5830 u103 103) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3467,(R (R (R Z7462 u40 40) u80 80) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z564,Z4962,Z564,Z564⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5475,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2554 113),Z6360,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,(R (R Z7746 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R Z906 u20 20),(R Z5052 u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1842 u44 44),Z5587,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2784 u126 126),(R (R Z6786 u44 44) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4403,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1293 93),Z5299,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,Z5721,Z2222,Z2222⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7275 u44 44),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4652 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R (R Z5404 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5992,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3546,(R (R Z7493 u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨Z1639,Z5509,Z1639,Z1639⟩,⟨(R u49 Z2591 49),(R (R Z6504 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3763,(R (R Z7804 u40 40) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z984 u84 84),Z5211,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5609 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6848 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4254 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,Z5235,Z1128,Z1128⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z6987,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4487 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1353,(R (R (R Z5338 u20 20) u84 84) u126 126),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z5763 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R (R Z7375 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z4929 u103 103),Z522,Z522⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,(R (R Z7610 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5006,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1736,(R Z5535 u106 106),Z1736,Z1736⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6608 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3859,(R (R Z7829 u44 44) u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4292 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R Z5256 u126 126),Z1186,Z1186⟩,⟨Z2107,Z5667,Z2107,Z2107⟩,⟨Z2999,(R (R Z7148 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z291 78),Z4535,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1383,(R (R Z5363 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z5802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3386,(R (R Z7437 u44 44) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z4947 u20 20) u84 84),Z550,Z550⟩,⟨(R u29 Z1507 29),Z5458,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z6317 u40 40) u80 80) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,(R Z7714 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z5029 u103 103) u106 106),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1811,(R Z5560 u103 103),Z1811,Z1811⟩,⟨Z2749,Z6696,Z2749,Z2749⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4347,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5279,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2203,(R Z5696 u126 126),Z2203,Z2203⟩,⟨(R Z3049 u124 124),(R Z7241 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4603,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1410,(R (R Z5385 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5845 u106 106) u126 126),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R (R (R Z7466 u40 40) u80 80) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z568,Z4968,Z568,Z568⟩,⟨(R u29 Z1567 29),(R Z5482 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z6372 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3722,(R (R Z7770 u40 40) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5196 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1852,Z5592,Z1852,Z1852⟩,⟨(R u63 Z2795 63),Z6795,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4088⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4427,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1322,(R (R Z5313 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2235,(R Z5727 u103 103),Z2235,Z2235⟩,⟨(R Z3183 u61 61),(R Z7302 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z459,(R (R Z4668 u106 106) u126 126),Z459,Z459⟩,⟨Z1442,(R (R (R Z5413 u20 20) u84 84) u126 126),Z1442,Z1442⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6001 u44 44),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3564,(R (R Z7523 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z600,Z4986,Z600,Z600⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5513 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6536,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3773,(R (R Z7808 u40 40) u104 104),Z3773,Z3773⟩⟩,⟨⟨Z1042,(R Z5215 u106 106),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5615 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2841,(R (R Z6859 u40 40) u104 104),Z2841,Z2841⟩,Z4208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30964 ok30964)
