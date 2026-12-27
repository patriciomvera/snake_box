import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s34515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 7379481348182792060968) (lf 128104447385737) (lf 128104447385737)) (node (lf 128656552321162) (lf 698139315498287116) (lf 128656552321162) (lf 128656552321162)) (node (lf 1040495) (lf 114358739402766) (lf 1040495) (lf 1040495))) (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 864785694777147436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254295) (lf 16845668388) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672183) (lf 8560181045397803286550) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3557007381) (lf 963875879145463872) (lf 3557007381) (lf 3557007381)) (node (lf 516157) (lf 9372062977818008420398) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 936857584546742342) (lf 8389402717) (lf 8389402717)) (node (lf 141304358772929) (lf 16509747248) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 352291) (lf 6641611578635998052380) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 8265060184905422045248) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 1153049061244076102) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 7379562412976084877352) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1062934733606715404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944113) (lf 7674521155976508391444) (lf 7449944113) (lf 7449944113))) (node (node (lf 10537246859) (lf 810743601377476654) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 9150593961442522431532) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 1117002666804314179) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 900818889842688052) (lf 1564827) (lf 1564827)) (node (lf 193520556802136) (lf 1130531063778312272) (lf 193520556802136) (lf 193520556802136)) (node (lf 3514795) (lf 1108004263508508720) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 810733703155580956) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 9150548940839411433544) (lf 6912811079) (lf 6912811079)) (node (lf 8121032745) (lf 1153040260990173192) (lf 8121032745) (lf 8121032745)) (node (lf 3162439) (lf 1153049062452035672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 864776894858919964) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 1008898683830009896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 663625) (lf 972862741193359374) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 7969930269934786052116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 918833290969448500) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 7379517380278345973806) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 138001997414448) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 135250937036836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972860937) (lf 1117015863829921888) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 7379562420672666271798) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 130855843250256) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 9371810766343270563868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 1117004866096398412) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 936825693676109836) (lf 1925227) (lf 1925227)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 1144000075715338268) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 85222217875478) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 1062931982679670806) (lf 16712114357) (lf 16712114357))) (node (node (lf 14026907785) (lf 918834384642531382) (lf 14026907785) (lf 14026907785)) (node (lf 11437512780695877238806) (lf 9150485876150976970798) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810643) (lf 13959913552) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 114360350015526) (lf 2089087) (lf 2089087))) (node (node (lf 12684861581) (lf 7527028272577902870556) (lf 12684861581) (lf 12684861581)) (node (lf 516151) (lf 9371864823832450269238) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 82472499068936) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 17181802604) (lf 3457321) (lf 3457321))) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 137997836484616) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389501005) (lf 7674521152677973508110) (lf 8389501005) (lf 8389501005)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 783718702461075496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249052440094493458444) (lf 747682759690207244) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203773485231) (lf 135249460641806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 8265042159511796252716) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788998) (lf 1044925283906158628) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140204310421719) (lf 9076734915458884042774) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537312403) (lf 1116998268757762112) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 7896026217641687826484) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1044943975603830854) (lf 8389369885) (lf 8389369885)) (node (lf 141304291655872) (lf 1044943972181000240) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1400995) (lf 7527055294175667142684) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 8265105220901695832128) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 130851011411976) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8707836094666878156880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7896107275837910876200) (lf 1417261) (lf 1417261)) (node (lf 5033746447) (lf 1107970729880502284) (lf 5033746447) (lf 5033746447)) (node (lf 7315529777) (lf 891794094777827348) (lf 7315529777) (lf 7315529777))) (node (node (lf 112711552835723) (lf 900815593925050414) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 9372062976718496792620) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 1044926383417786406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 972867685371478052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5838921751) (lf 963882476215304259) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 9150503893848021368884) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 1098992668690514000) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 140753326932016) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113757855906) (lf 7527091322972686172188) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 1008916276016054344) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 666609713886167052) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408201) (lf 1153051262549065832) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764803079) (lf 918820090991370268) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 6715398563727063498796) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 1071941932995690510) (lf 6510223433) (lf 6510223433)) (node (lf 66528306159669) (lf 738672805482364950) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 122887) (lf 1008905279020367907) (lf 122887) (lf 122887)) (node (lf 1098981675319574692) (lf 9150404811357684154414) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885015) (lf 138003205521456) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 8707836070477622345764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 153937533648904) (lf 1144037461594194016) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953559221) (lf 9150449851752004452406) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1130534364192292972) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 129756868477016) (lf 3440927) (lf 3440927))) (node (node (lf 100616656707719) (lf 9371846795140289593372) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 1008923972597448790) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 127552744914956) (lf 15906726091) (lf 15906726091)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 819747494782369827) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 9371756731943835041836) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007251) (lf 891797948437413910) (lf 2007251) (lf 2007251)) (node (lf 69827109511271) (lf 140747555078166) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8265060175009817395246) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 15570526312) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 17181229094) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 157234323701774) (lf 9371702679952213475356) (lf 157234323701774) (lf 157234323701774)) (node (lf 1040447) (lf 9150593966940080570422) (lf 1040447) (lf 1040447)) (node (lf 1941733) (lf 90169080578056) (lf 1941733) (lf 1941733)) (node (lf 3391789) (lf 17181884534) (lf 3391789) (lf 3391789))) (node (node (lf 26940786663433) (lf 6420241649148895789096) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 1130512367248523272) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 90169483231246) (lf 68726792233005) (lf 68726792233005)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 8264952085320225423400) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 16845471756) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877742) (lf 8781587005880947834894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 1008900880973791267) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 8265060173910305767468) (lf 4362477615) (lf 4362477615)) (node (lf 12618104419007622332438) (lf 1071946881670430756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310323383) (lf 8781623039076013375510) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147990677) (lf 1144019869408149568) (lf 12147990677) (lf 12147990677)) (node (lf 11585104751533025017898) (lf 7527136372163099492404) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810589) (lf 1071965573368102982) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 972891874627551280) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 783712105391308828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679561) (lf 9150593972437638709312) (lf 1679561) (lf 1679561)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8707908152260916215888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 9371846801737359360040) (lf 33538393350181) (lf 33538393350181)) (node (lf 1504246260973486094) (lf 85221681004558) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657385143260282928) (lf 108861583835156) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11611119757) (lf 1116988376039227438) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 7379508373079091216430) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988130267224) (lf 1098968476816900132) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117657878806662) (lf 112158508154947) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150015983770) (lf 9150548929844295155764) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821465) (lf 1044953871208480856) (lf 17248821465) (lf 17248821465)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 819740902410338332) (lf 1368103) (lf 1368103)) (node (lf 126457260597382) (lf 1144024264971616328) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108474212521) (lf 7674521151578461880332) (lf 128108474212521) (lf 128108474212521)) (lf 3457357))) (node (node (node (lf 2617434119) (lf 1008895937198424092) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 7895990184446622285868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329734856) (lf 10403086356) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 7674593214670058078230) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95667109314694) (lf 98964368424995) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098981675319459988) (lf 7527136368864564609070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950553) (lf 138004547862576) (lf 16711950553) (lf 16711950553)) (node (lf 2089211) (lf 1153052357497307172) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 1144050655733727352) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 8265042165009354391606) (lf 12685058205) (lf 12685058205)) (node (lf 1089999768121016482) (lf 1108016360619688046) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3178789) (lf 129757942218856) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 918820094212669468) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593320968) (lf 1144031961553010774) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9224444023324234301610) (lf 7969885229540465754124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835))) (node (node (node (lf 4899282953) (lf 1008898686447255592) (lf 4899282953) (lf 4899282953)) (node (lf 91277957943850287122137102) (lf 8264961094718503436332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777813) (lf 1130534358420930582) (lf 1777813) (lf 1777813)) (node (lf 69826975031351) (lf 127553416003606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 100063880175670) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 8265105211006091182126) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728715) (lf 15973179502) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 9076897053841562697766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 157234323701774) (lf 7084324429206577840156) (lf 157234323701774) (lf 157234323701774)) (node (lf 12819292335) (lf 1144014369366966326) (lf 12819292335) (lf 12819292335)) (node (lf 1876133) (lf 9127198728) (lf 1876133) (lf 1876133)) (node (lf 3457327) (lf 9076734941847163109446) (lf 3457327) (lf 3457327))) (node (node (lf 57727649128485) (lf 7527046293573482151976) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 1130522262853320712) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307833233580) (lf 7969741115451901263886) (lf 130307833233580) (lf 130307833233580)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 7527091329569755938856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1130517865075179532) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 1153049057485979662) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143932933) (lf 94568939749420) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477609) (lf 8265105209906579554348) (lf 4362477609) (lf 4362477609)) (node (lf 135804116164807) (lf 137999849750566) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363702) (lf 1153049058022850582) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 188435) (lf 1008916274136809507) (lf 188435) (lf 188435)) (node (lf 1548443) (lf 9371810779537410097204) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 140750777180230) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 140751447654448) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 7527082315773431414812) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679493) (lf 9372062987713613070400) (lf 1679493) (lf 1679493)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 1153052360450097232) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 810737553593761820) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 8265105207707556298792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 891797947900542990) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 130851816718356) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479093893) (lf 1144009973803499566) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716799950764785700) (lf 9150395804158429397038) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8120901719) (lf 1269808) (lf 8120901719) (lf 8120901719)) (node (lf 141303956299993) (lf 118758262374436) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 963870385950048390) (lf 1117010363385823267) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 1008905280899776564) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 1130538760896692312) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 17181491270) (lf 3375389) (lf 3375389))) (node (node (lf 56628540203047) (lf 7896071240443822080028) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 9371909871923351961676) (lf 48933703852103) (lf 48933703852103)) (node (lf 1049465172316979368) (lf 7969732107153134878732) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 85770228752412) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1044920335634071572) (lf 1761491) (lf 1761491)) (node (lf 136905641320629) (lf 891795194289455126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171593) (lf 1144013269854871604) (lf 1171593) (lf 1171593)) (node (lf 65425170161703) (lf 864786794288775214) (lf 65425170161703) (lf 65425170161703)) (node (lf 761939) (lf 138005219033136) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 972868784883105830) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279072875734867988) (lf 6420223628153316507676) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362592303) (lf 7896125297933001785398) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 17181769832) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707362447522) (lf 963856090486456348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512009) (lf 1144050653250683000) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 8560262104693537964044) (lf 68726792478797) (lf 68726792478797)) (lf 3318163))) (node (node (node (lf 11342520453) (lf 1144006675268616232) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746023) (lf 7527136367765052981292) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269854691476) (lf 747687708499165220) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905775538391) (lf 135249997512726) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1946329107) (lf 900825483422752832) (lf 1946329107) (lf 1946329107)) (node (lf 1107989974220161174) (lf 9150593962542034059310) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 16510050422) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 15570108464) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843393) (lf 8264916049926136627228) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702576) (lf 9150485886046581620800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 1044909887320358920) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 8781623065464292442182) (lf 3375413) (lf 3375413))) (node (node (lf 10920940892388331929608) (lf 9371720700947792756776) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 630859) (lf 1071941932593037320) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 972855590743572494) (lf 1957999) (lf 1957999)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 92919873962120) (lf 7527055300772736909352) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 118756785979406) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885787659) (lf 864785697394393132) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 9371810775139363586092) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 891802896575283236) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440087) (lf 1153030366324899862) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3556941829) (lf 1008911880586788928) (lf 3556941829) (lf 3556941829)) (node (lf 499763) (lf 1144009971320455214) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (node (lf 141303956119745) (lf 2097200) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 417827) (lf 6715398554930970476572) (lf 417827) (lf 417827)) (node (lf 175926223011888) (lf 9150503900445091135552) (lf 175926223011888) (lf 175926223011888)) (node (lf 7986798631) (lf 118756383326216) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 1153051260267364422) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 7896071247040891846696) (lf 15772016811) (lf 15772016811)) (node (lf 7449747527) (lf 1130533258238197772) (lf 7449747527) (lf 7449747527)) (node (lf 7449747505) (lf 7969669061156398088212) (lf 7449747505) (lf 7449747505))) (node (node (lf 11610988683) (lf 819750800632234030) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 1008900882853265452) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 936839992360697894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 9002758795676143108132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838659603) (lf 109962102538312) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 9371846808334429126708) (lf 2056383) (lf 2056383)) (node (lf 193520556802128) (lf 1062963871671484496) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 140751984590896) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 963880279742267464) (lf 4899528711) (lf 4899528711)) (node (lf 7047028777) (lf 1153049057083326472) (lf 7047028777) (lf 7047028777)) (node (lf 3211591) (lf 1153051261475323992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 900809546141335580) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 9371954888128416448552) (lf 95119232770189) (lf 95119232770189)) (node (lf 794705) (lf 1044920335231418382) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 1153035863748902932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 918833285130903604) (lf 3154239499) (lf 3154239499)) (node (lf 134702859460773) (lf 7527091332868290822190) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691900407449987498056) (lf 114359611818032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956185305) (lf 17181212708) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 153933104447496) (lf 1117015860944044099) (lf 153933104447496) (lf 153933104447496)) (node (lf 4094009373) (lf 7527136373262611120182) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 135253889826896) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 7896107269240841109532) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 972854491231944716) (lf 7449976939) (lf 7449976939)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 774711505823563816) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309182611) (lf 10403102742) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 1071939182068629526) (lf 16443547829) (lf 16443547829))) (node (node (lf 1712269) (lf 963870381587218467) (lf 1712269) (lf 1712269)) (node (lf 11437512784544503480342) (lf 900815591307804718) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 16846028880) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141422) (lf 127554489745446) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14832345229) (lf 7895963154052764991516) (lf 14832345229) (lf 14832345229)) (node (lf 8523341879) (lf 8265105215404137693238) (lf 8523341879) (lf 8523341879)) (node (lf 1908965) (lf 7305586267904576503816) (lf 1908965) (lf 1908965)) (node (lf 3522857) (lf 17181818990) (lf 3522857) (lf 3522857))) (node (node (lf 26940786663461) (lf 1116978477817331740) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 10402988040) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 8781325797102559870990) (lf 8389500973) (lf 8389500973)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 9371729708147047514152) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114947084) (lf 85221546786828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 17181032462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624254603) (lf 963864884028997667) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 900814491796176940) (lf 35737416622125) (lf 35737416622125)) (node (lf 12617969311018801217558) (lf 1130531060825522212) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140204310421687) (lf 1153035863883120662) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925139) (lf 105561438289955) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 8264961099116549947444) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 1130531063107223622) (lf 1843421) (lf 1843421)) (node (lf 141303889002688) (lf 1062958370958917680) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1466531) (lf 7895990175650529263644) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 17180983304) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 8781623070961850581072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 8265042157312772997160) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449698319) (lf 698140415144149006) (lf 7449698319) (lf 7449698319)) (node (lf 7047094321) (lf 1044916484390125588) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537246853) (lf 963865983540813870) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 1144008871808827436) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1130531060959739942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264583272) (lf 1044925280483147812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782145171) (lf 1008918473160097859) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 918833288352202804) (lf 1400987) (lf 1400987)) (node (lf 17248821471) (lf 1130537660848177232) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 1099009158747635760) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 7896026204447548293148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 9371954905720602493000) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 81373255860236) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457353) (lf 1153052362060709992) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 7084333445201925619756) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 1130534357884059662) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 90170020102166) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 385039) (lf 1008905283517022260) (lf 385039) (lf 385039)) (node (lf 1098981675319574676) (lf 819750798014988334) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709622509769) (lf 127553751547952) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 1153040262869221412) (lf 1024123) (lf 1024123))) (node (node (lf 153937533632520) (lf 1144037459110920259) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953559213) (lf 864791192335286326) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1099008061853302892) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 134154915053656) (lf 3473695) (lf 3473695))) (node (node (lf 127005875314855) (lf 7896125283639350624284) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 9371954913417183887446) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 819747502097350696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 7084369473998944649260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728661) (lf 936833944711200790) (lf 1728661) (lf 1728661)) (node (lf 69827109511255) (lf 108861718052886) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1543675923) (lf 1008906378532118582) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 9150503890549486485550) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 16846225512) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 8781587019075087368230) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 19193315342) (lf 6420241642551826022428) (lf 19193315342) (lf 19193315342)) (node (lf 12953575607) (lf 1008906380411404342) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 7969930297422576746566) (lf 3457325) (lf 3457325))) (node (node (lf 57727649128487) (lf 6641602578033813061672) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143177) (lf 936833943771676680) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 8560027918612425900046) (lf 130307900154029) (lf 130307900154029)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 3020251147) (lf 810740300225347624) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 891797947766325260) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 1153035863346249742) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 24740957888523) (lf 1008900885470511148) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416605737) (lf 9150503889449974857772) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 1130534359360454692) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 9076770944255903072278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147925125) (lf 1144019866924638272) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 7896071253637961613364) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 1044949469739221040) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 9371729701549977747484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1876169) (lf 1008911877969543232) (lf 1876169) (lf 1876169)) (node (lf 16040911015) (lf 1153030365385375752) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 8781695128555888640080) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122437) (lf 756694358065217564) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 7896125290236420390952) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504262754050588686) (lf 137998239137806) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657385142991847472) (lf 114359142055956) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 13758603405) (lf 95665833492515) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412501) (lf 7527082325669036064814) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 1130534359494672422) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300021) (lf 140748494602276) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 117659959222418) (lf 1144026466477916236) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548349) (lf 963869284625989684) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 1130531064315183192) (lf 17248821457) (lf 17248821457)) (node (lf 3375385) (lf 118760544075846) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 9371765730346996776988) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789254) (lf 8265105227498765598796) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835670185) (lf 738667307924226060) (lf 136904835670185) (lf 136904835670185)) (lf 3490125))) (node (node (node (lf 4764917767) (lf 1008892084880957468) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 8264925065921484406828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 16845537300) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 8781397859094644441110) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9597722761) (lf 98966986260532) (lf 9597722761) (lf 9597722761)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 130852286480432) (lf 16711885001) (lf 16711885001)) (node (lf 2056435) (lf 9076897052742051069988) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 139648916504700) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9150485880549023481910) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 130857453863016) (lf 3195173) (lf 3195173))) (node (node (lf 127005338427527) (lf 9371864809538799108124) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399367) (lf 1117015861212676192) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 8707754992490189996044) (lf 1941613) (lf 1941613)) (lf 3473755))) (node (node (node (lf 9740205152082650513412) (lf 1008898681950724136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 819749698503360556) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007261) (lf 1107970730551590934) (lf 2007261) (lf 2007261)) (node (lf 113038991888536552793096246) (lf 129752439291926) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161207443) (lf 1144014371850010678) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9150548926545760272430) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 16846274670) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 13288128560) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1581213) (lf 7379472334386467536924) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 7527172407557188288576) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 891787497708060680) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1153035867104346182) (lf 3506479) (lf 3506479))) (node (node (lf 57727112224777) (lf 7895981175048344272936) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 1044920334828765192) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 8781397854696597929998) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 7896026211044618059816) (lf 11745468587) (lf 11745468587)) (node (lf 15906611405) (lf 972862741059141644) (lf 15906611405) (lf 15906611405)) (node (lf 7449976913) (lf 1153052356020912142) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217805837) (lf 94566322036780) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681343016) (lf 9150548925446248644652) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 118211661586583) (lf 11141341222) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1153051257046138902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 188423) (lf 1008916278633300040) (lf 188423) (lf 188423)) (node (lf 2056381) (lf 7896107282434980642868) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 972891879123910736) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 1044953867785797680) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 7896017197248293535772) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358017413252) (lf 1144019866925105216) (lf 125358017413252) (lf 125358017413252)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 8707908156658962727000) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 819744752848519196) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 9150548923247225389096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 1130512367651176462) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 819754099167117364) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950764785684) (lf 810743598760230958) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769417) (lf 1007664) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456473) (lf 127554355527716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675913) (lf 117658683932758) (lf 1543675913) (lf 1543675913)) (node (lf 8389140541) (lf 9371954894725486215220) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 140751985139800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 118761215164496) (lf 3391773) (lf 3391773))) (node (node (lf 56628003266567) (lf 8265006121918684200988) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1153011673955860492) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 89620667662364) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 7084360466799689891884) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 1130537656821645332) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 936831191234248726) (lf 16443662517) (lf 16443662517))) (node (node (lf 14026924169) (lf 864791194952532022) (lf 14026924169) (lf 14026924169)) (node (lf 65424633159703) (lf 9371810776238875213870) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 17181138992) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 1098969576328527910) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1279072875734867980) (lf 6641584557038233780252) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 532543) (lf 8265060179407863906358) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 130857722298476) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 9371909845535072895004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013063) (lf 738675560167014408) (lf 119311039013063) (lf 119311039013063)) (node (lf 8389501029) (lf 8707836057283482812428) (lf 8389501029) (lf 8389501029)) (lf 3375457))) (node (node (node (lf 13490004101) (lf 783720904101576748) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 7896071249239915102252) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 90170355744804) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 17181098006) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941843) (lf 918839888039215168) (lf 3556941843) (lf 3556941843)) (node (lf 1107986125593821334) (lf 1008901982364893230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 15838576688) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15033958556) (lf 9150359765465805717532) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702576) (lf 900825486912454720) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986864231) (lf 1098953083654111240) (lf 7986864231) (lf 7986864231)) (node (lf 3391797) (lf 1153040265150922822) (lf 3391797) (lf 3391797))) (node (node (lf 92919941079177) (lf 6641611585233067819048) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 1130534357481406472) (lf 15772262603) (lf 15772262603)) (node (lf 909419) (lf 1062927584633159694) (lf 909419) (lf 909419)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 127554691580068) (lf 7895990182247599030312) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162573) (lf 738675560435449868) (lf 59928820162573) (lf 59928820162573)) (node (lf 909359) (lf 130851414065166) (lf 909359) (lf 909359))) (node (node (lf 5033271307) (lf 900814488306286627) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 7527172396562072010796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 1130512369127571492) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 7969930271034297679894) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29139004465157) (lf 1008911876090257472) (lf 29139004465157) (lf 29139004465157)) (node (lf 499755) (lf 7084369478396991160372) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 972886381565771846) (lf 8389369933) (lf 8389369933)) (node (lf 141304291852512) (lf 936857579513495600) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 918839885421969472) (lf 17248559295) (lf 17248559295)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 1153052359779008582) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 15771984011) (lf 8265006128515753967656) (lf 15771984011) (lf 15771984011)) (node (lf 5436399631) (lf 1071941932861472780) (lf 5436399631) (lf 5436399631)) (node (lf 7315726417) (lf 738671705970737172) (lf 7315726417) (lf 7315726417))) (node (node (lf 13758472331) (lf 864786796906020910) (lf 13758472331) (lf 13758472331)) (node (lf 16308936883) (lf 9371954890327439704108) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 1130517866820010022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295513) (lf 11006246948) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691175943) (lf 109959484866627) (lf 3691175943) (lf 3691175943)) (node (lf 1466539) (lf 7896125296833490157620) (lf 1466539) (lf 1466539)) (node (lf 193520556769360) (lf 1071971070926241872) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 140753058463792) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 7084369465202851627036) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 9371909869724328706120) (lf 6912925767) (lf 6912925767)) (node (lf 108807751456828358694338600) (lf 1153051256106614792) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 1153052360986968152) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 900805692213452828) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 1144006672785571880) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 1130531059349127182) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1153049057888632852) (lf 2007157) (lf 2007157))) (node (node (lf 122891) (lf 963869287243235380) (lf 122891) (lf 122891)) (node (lf 134702322458773) (lf 7896026214343152943150) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272279) (lf 138002668585008) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284712) (lf 8560181053094384680996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 153937533648916) (lf 123156242071648) (lf 153937533648916) (lf 153937533648916)) (node (lf 8389107757) (lf 7896071254737473241142) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1099005862830047336) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 17181573200) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 8265042150715703230492) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333810761) (lf 1144026463994871884) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 140746883989516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 783718705078321192) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 9150395803058917769260) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777875) (lf 10067337238) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498612) (lf 1098960780235505686) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1712265) (lf 963870381587324982) (lf 1712265) (lf 1712265)) (node (lf 93696104730988573316399126) (lf 9371846805035894243374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 14496784472) (lf 2056413) (lf 2056413)) (node (lf 1720444884832141374) (lf 129753513033766) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 8117414155484147122316) (lf 8264898035527627112476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 963870384137617462) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 135256305746036) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 9372062967922403770396) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335817) (lf 16845438984) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1153003977508569102) (lf 7315497005) (lf 7315497005)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 6715425583125804515368) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724082829) (lf 137998104920076) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 7969885230639977381902) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624270987) (lf 963864889196724268) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 9371846803936382615596) (lf 3288719405) (lf 3288719405)) (node (lf 12618104419557713788950) (lf 1062939682415673380) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135805995245751) (lf 8560262110191096102934) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626117) (lf 105564056027200) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 819754096549871668) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 1062958374113345606) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1107994367903711280) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 963875881695756352) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 9076770976141740277840) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 9150485872852442087464) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449665551) (lf 738675560569667598) (lf 7449665551) (lf 7449665551)) (node (lf 1657385143260479568) (lf 1062930883168043028) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988677) (lf 1008901984982138926) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 6715425586424339398702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1062940781927301158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583256) (lf 1062939679261065252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782145159) (lf 1117004865827602499) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 9371864822732938641460) (lf 2056363) (lf 2056363)) (node (lf 141302345441489) (lf 1107999867945271376) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178765) (lf 140753461166128) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 8264961085922410414108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200129735) (lf 1117002667073142856) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835899593) (lf 82472767504396) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375437) (lf 1153052362329145452) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 7379481350381815316524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 1107970730014720014) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867061) (lf 747680004737122326) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 1008905279020490804) (lf 11745222795) (lf 11745222795)) (node (lf 1098977826827436180) (lf 9371765740242601426990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930391) (lf 138004279394352) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040507) (lf 8781695104366632828964) (lf 1040507) (lf 1040507))) (node (node (lf 1286299) (lf 136350381604984) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 9371810780636921724982) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 135254426697816) (lf 3490079) (lf 3490079))) (node (node (lf 127004935774343) (lf 8265060165114212745244) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098593321030) (lf 1117010363654537302) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943819) (lf 17181016076) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 1122313) (lf 864783498371137576) (lf 1122313) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 7527091331768779194412) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443482329) (lf 1044920335768289302) (lf 16443482329) (lf 16443482329)) (node (lf 69827109511223) (lf 114359276273686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10134659219) (lf 1116992774085738550) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 918829989817319470) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 15838961772) (lf 2056415) (lf 2056415)) (node (lf 141304358953183) (lf 8781623047872106397734) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 19193643030) (lf 6641602571436743295004) (lf 19193643030) (lf 19193643030)) (node (lf 12953575599) (lf 9371954895824997842998) (lf 12953575599) (lf 12953575599)) (node (lf 2007269) (lf 91268592222216) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 8560226107782356140102) (lf 3359023) (lf 3359023))) (node (node (lf 57727112241161) (lf 7084324435803647606824) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 1130517864806744072) (lf 14564270217) (lf 14564270217)) (node (lf 130307497500845) (lf 8781388847497343172622) (lf 130307497500845) (lf 130307497500845)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 7181017131) (lf 9371756729744811786280) (lf 7181017131) (lf 7181017131)) (node (lf 15906513101) (lf 1130512367516958732) (lf 15906513101) (lf 15906513101)) (node (lf 139654017630382) (lf 8560262105793049591822) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 42333143932939) (lf 1008900880973979692) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288703017) (lf 918828890305691692) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 1107975678689460260) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 8781695096670051434518) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 810733704834072708) (lf 918844280247222339) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 8265006135112823734324) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 1062963868517138480) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 6715425576528734748700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646725) (lf 9371954901322555981888) (lf 1646725) (lf 1646725)) (node (lf 16577781959) (lf 7969930263337716285448) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 1153049061915164752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 774708756574732316) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 8265060171711282511912) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504262754050555918) (lf 10403037198) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657384043480219696) (lf 118757188632596) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13758734477) (lf 95668451377198) (lf 13758734477) (lf 13758734477)) (node (lf 64324987297813) (lf 7896017207143898185774) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 1107976778201088038) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 108862657576996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870385950048390) (lf 1144026463994478659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 9371909858729212428340) (lf 4362575925) (lf 4362575925)) (node (lf 9445746397716005191888) (lf 1071975468972752984) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153))) (node (node (lf 30239321546759) (lf 7379562406379015110684) (lf 30239321546759) (lf 30239321546759)) (node (lf 126458200121478) (lf 9150548943038434689100) (lf 126458200121478) (lf 126458200121478)) (node (lf 1117020816129425608) (lf 90169349013516) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 1116982328255512604) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 783720901484331052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7718232147) (lf 891797948303196180) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101522781798452) (lf 1153012774138593302) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171597) (lf 98964368547892) (lf 1171597) (lf 1171597)) (node (lf 65424633258023) (lf 8265006131814288850990) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 138004682096688) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056427) (lf 11140464678) (lf 2056427) (lf 2056427))) (node (node (lf 1279055281468375052) (lf 139646433460291) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564735) (lf 900819989354315830) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 630578717843881992) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 134155988795496) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 8265105201110486532124) (lf 127005875298439) (lf 127005875298439)) (node (lf 14564270279) (lf 9372063005305799114848) (lf 14564270279) (lf 14564270279)) (node (lf 8389501035) (lf 7969930265536739541004) (lf 8389501035) (lf 8389501035)) (lf 3490139))) (node (node (node (lf 11342520455) (lf 1116985077504344104) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971431) (lf 9371765739143089799212) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810581) (lf 140747891458070) (lf 1810581) (lf 1810581)) (node (lf 113039213249465437307715638) (lf 130851950936086) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7748434236364146507923) (lf 1144014369366499382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 963865986091106350) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 16375832692) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 13959299120) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843357) (lf 7527046286976412385308) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 7896107289032050409536) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 936823494652854280) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 8560262136579375169606) (lf 3522863) (lf 3522863))) (node (node (lf 57727649128457) (lf 8264916056523206393896) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 1130531058946473992) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833036972) (lf 1153012773601722382) (lf 130307833036972) (lf 130307833036972)) (lf 3260777)))) (node (node (node (node (lf 729663413244969092) (lf 3441021) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11611234443) (lf 8264961092519480180776) (lf 11611234443) (lf 11611234443)) (node (lf 14832738445) (lf 1044920335097200652) (lf 14832738445) (lf 14832738445)) (node (lf 7449976881) (lf 6051207677487115059220) (lf 7449976881) (lf 7449976881))) (node (node (lf 9887652997285959254020) (lf 1144008874291871788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 963864886579478572) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 16845684774) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 1153052356557783062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 450583) (lf 1008916274136809539) (lf 450583) (lf 450583)) (node (lf 1564851) (lf 8265042163909842763828) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 1130522267685158992) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3449251) (lf 1062968266563715120) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 8264952078723155656732) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 8707836055084459556872) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 8781695132953935151192) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 819740898585133084) (lf 1220741) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 963862687556223016) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663629) (lf 936833944174329870) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 17181081620) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552966797) (lf 864790095440904244) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 9371756733043346669614) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 2056240) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283625) (lf 129753378816036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5972877333) (lf 117656066375747) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 1116991671956865076) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 127557308317776) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952419553314) (lf 9150449837458353291292) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453641) (lf 1008918475039309900) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 747674507178983436) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 85770229014556) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349391) (lf 7379508371979579588652) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 738675561106538518) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 972859988790083606) (lf 16712114405) (lf 16712114405))) (node (node (lf 1712271) (lf 864791188510081078) (lf 1712271) (lf 1712271)) (node (lf 11437260579116744491030) (lf 7896107279136445759534) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558312547454173258) (lf 13288824902) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 14020088513050138345532) (lf 140748628820006) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10537312397) (lf 6715371533333206204444) (lf 10537312397) (lf 10537312397)) (node (lf 8523358271) (lf 9150503894947532996662) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 7305577260705321746440) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 134156257230956) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 9150593952646429409308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 747682759421771784) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 6124994650483552600078) (lf 7315693645) (lf 7315693645)) (lf 3408225))) (node (node (node (lf 13490266249) (lf 810742494416699427) (lf 13490266249) (lf 13490266249)) (node (lf 855780147877691534) (lf 8265006130714777223212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 137999715532836) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672231) (lf 7674737329858134196246) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139004465171) (lf 918839882200670272) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 9371954891426951331886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 2097307) (lf 1810525) (lf 1810525)) (node (lf 141304358969569) (lf 15972810800) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 303139) (lf 774704906136551452) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 9371846814931498893376) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927751) (lf 140746615554056) (lf 7449927751) (lf 7449927751)) (node (lf 3424565) (lf 8707908146763358076998) (lf 3424565) (lf 3424565))) (node (node (lf 128104447402149) (lf 6715398561528040243240) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 140747891343368) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 140747018207246) (lf 909415) (lf 909415)) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 8264925063722461151272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285802504266) (lf 1130493675819008012) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8523735087) (lf 134149948997646) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 900814494413422636) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7896107278036934131756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 972867689868099620) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 8781587010278994346006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99516339626131) (lf 1116998271643877440) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007677) (lf 7527091336166825705524) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1130522267014070342) (lf 6241755165) (lf 6241755165)) (node (lf 141304291852480) (lf 972886377069330480) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 1368227) (lf 7379481341585722294300) (lf 1368227) (lf 1368227)) (node (lf 17248559293) (lf 9371864829330008408128) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 8560262142076933308496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 864783495753891880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747471) (lf 1130534357749841932) (lf 7449747471) (lf 7449747471)) (node (lf 7315726385) (lf 9932505108) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293049483) (lf 900815587817930787) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 1116987273910353964) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 972868789379727398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 891802890870849572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838659591) (lf 1144024267454660680) (lf 5838659591) (lf 5838659591)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 1130534362313244752) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 1071986461069115440) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 7379517370382741323804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9150593976835685220424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 1153052355618258952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 8781713156148537688168) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 918823944650850332) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 6641611587432091074604) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1062934733740933134) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867123) (lf 6125057705276382412822) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 963869282075697204) (lf 3154239495) (lf 3154239495)) (node (lf 846776247694688404) (lf 8264961095818015064110) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384969) (lf 118757658394672) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315284696) (lf 8707755005684329529380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1261056275651919880) (lf 123153624596547) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1108013062084804712) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 127557845188696) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 900805695703154716) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852041) (lf 9150593984532266614870) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 810740302842593320) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 810742499248603180) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449555) (lf 16845553686) (lf 16443449555) (lf 16443449555)) (node (lf 2023543) (lf 1107967979624464406) (lf 2023543) (lf 2023543))) (node (node (lf 114358739894408) (lf 1008906378532012067) (lf 114358739894408) (lf 114358739894408)) (node (lf 100617327796375) (lf 7896125293534955274286) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 16846094424) (lf 1810587) (lf 1810587)) (node (lf 1720444884832075838) (lf 135251071254566) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228046863) (lf 756690507627036700) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 9371909859828724056118) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1153003977105915912) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 17181868148) (lf 3375405) (lf 3375405))) (node (node (lf 57727112241189) (lf 1144000075715805212) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 891797947497889800) (lf 15638077641) (lf 15638077641)) (node (lf 68726792429645) (lf 738668407435853838) (lf 68726792429645) (lf 68726792429645)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7379508369780556333096) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 10403020812) (lf 15906480331) (lf 15906480331)) (node (lf 1144045712696983726) (lf 1153030365788028942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 963864884029186092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 7896125292435443646508) (lf 3288719401) (lf 3288719401)) (node (lf 12618104419557713690646) (lf 1130533259848810532) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204310323415) (lf 8707836062781040951318) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312389) (lf 105561438314560) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 7379562419573154644020) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 1130533262130511942) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 140750776483888) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 9150368772665060474908) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 7969885227341442498568) (lf 16577847527) (lf 16577847527)) (node (lf 3522875) (lf 1153040265822011472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 900812292772921384) (lf 59926403964965) (lf 59926403964965)) (node (lf 1504262754050588742) (lf 747682759824424974) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385143260479536) (lf 140747420860436) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758472325) (lf 1008901980485607470) (lf 13758472325) (lf 13758472325)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130533259983028262) (lf 1777753) (lf 1777753)) (node (lf 1693419988264484952) (lf 1071946878650023972) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100065692762246) (lf 112161125793868) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056347) (lf 8265105214304626065460) (lf 2056347) (lf 2056347)) (node (lf 15101272273) (lf 1130538760359821392) (lf 15101272273) (lf 15101272273)) (node (lf 3195149) (lf 1108019656671526960) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 9150404801462079504412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661167575174) (lf 9372062992111659581512) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835899561) (lf 7305586270103599759372) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391821) (lf 9076897093423981297774) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 1008892084880695324) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 7527055302971760164908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206729) (lf 140747891392526) (lf 15101206729) (lf 15101206729)) (node (lf 66528306044981) (lf 91269531746326) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11745222791) (lf 1116991674574110772) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 7379562416274619760686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 129752774836272) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 1153051257985663012) (lf 1007723) (lf 1007723))) (node (node (lf 1269907) (lf 136347764326467) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7896107283534492270646) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 1130537662861443182) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 17181638744) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 9150503880653881835548) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877768) (lf 9372062999808240975958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 7674737324360576057356) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 4899020807) (lf 1008898681950502947) (lf 4899020807) (lf 4899020807)) (node (lf 91277957943850287122169870) (lf 7896026213243641315372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2007257) (lf 1071941933532561430) (lf 2007257) (lf 2007257)) (node (lf 66528440148023) (lf 118757322850326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12013707411) (lf 100066497888310) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 9371864819434403758126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 141304358887647) (lf 1153052357631524902) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 19193643022) (lf 6715389547731715719196) (lf 19193643022) (lf 19193643022)) (node (lf 17114341567) (lf 1116992771468492854) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 9002758780282980319240) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 8707800060372300988486) (lf 3408175) (lf 3408175))) (node (node (lf 26940786647049) (lf 7379472340983537303592) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 972862740790706184) (lf 15638012041) (lf 15638012041)) (node (lf 130307833233612) (lf 7674593210272011567118) (lf 130307833233612) (lf 130307833233612)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 3154468875) (lf 7379517376979811090472) (lf 3154468875) (lf 3154468875)) (node (lf 14027432077) (lf 936833944040112140) (lf 14027432077) (lf 14027432077)) (node (lf 1144045712696983726) (lf 8781623034677966864398) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 24740957888517) (lf 1116987276527599660) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477613) (lf 9371864818334892130348) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415255) (lf 91269867372582) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957968363734) (lf 9076843001849941131286) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1237015) (lf 963880277192015939) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 864790092823658548) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 1107994370387132486) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 1071971067906097200) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1876173) (lf 1116998269026631744) (lf 1876173) (lf 1876173)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 1153051260938453072) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 918826691282436136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262753647902734) (lf 16845488142) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049477) (lf 95665833664558) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363464594523139899412) (lf 8264952088618760306734) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973401673) (lf 140748629696550) (lf 5973401673) (lf 5973401673)) (node (lf 141303956300009) (lf 114360215797796) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117659959222406) (lf 1008923970718318659) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 9150593965840568942644) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130534362850115672) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537))) (node (node (lf 30239724199943) (lf 7527136358968959959068) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 963882478765523020) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 7305649320498383061004) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 1116978477548462108) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 9371729710346070769708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12470512451469747699730) (lf 936833944576983060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 10066722838) (lf 16712114419) (lf 16712114419))) (node (node (lf 14026924173) (lf 1144013272338382900) (lf 14026924173) (lf 14026924173)) (node (lf 65424633258007) (lf 9150449847353957941294) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570696) (lf 135250333057072) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675347548) (lf 936839987327270950) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654419468) (lf 6346436651858344083484) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592311) (lf 9371846809433940754486) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 7969624018563054534664) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 135255500439656) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 9150548916650155622428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 1144037459111149664) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 8707800028486463782924) (lf 7315742797) (lf 7315742797)) (lf 3539291))) (node (node (node (lf 13490004103) (lf 92369916493864) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 7379562415175108132908) (lf 105015105872015) (lf 105015105872015)) (node (lf 2007189) (lf 140747555692566) (lf 2007189) (lf 2007189)) (node (lf 140204444672243) (lf 134150485868566) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 900825483422728227) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 9371909855430677545006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 16846323828) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 14496235568) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15101075613) (lf 7895981168451274506268) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 972852292208689160) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 8707836089169320017990) (lf 3244337) (lf 3244337))) (node (node (lf 10920940888539839889416) (lf 774711503206318120) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 1130533257969762312) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 936826793187737614) (lf 130307430383788) (lf 130307430383788)) (lf 3359083)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 819747499480105000) (lf 15772000427) (lf 15772000427)) (node (lf 15906480269) (lf 1130531059214909452) (lf 15906480269) (lf 15906480269)) (node (lf 7449944145) (lf 82473304375316) (lf 7449944145) (lf 7449944145))) (node (node (lf 9887797121270128132100) (lf 810743593928343587) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 747687701318516772) (lf 2039929) (lf 2039929))) (node (node (lf 712727) (lf 1117002666804314147) (lf 712727) (lf 712727)) (node (lf 1564843) (lf 9150485879449511854132) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 1044949473161969744) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3482023) (lf 1071975465952673840) (lf 3482023) (lf 3482023))) (node (node (lf 125906229469349) (lf 9150395794262824747036) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839069255) (lf 8265105225299742343240) (lf 5839069255) (lf 5839069255)) (node (lf 8121032777) (lf 8781623031379431981064) (lf 8121032777) (lf 8121032777)) (node (lf 3547567) (lf 9076843038133824847960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 864780749122306076) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 9150593959243499175976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223433) (lf 1130517865209397262) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 1153030366190682132) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980775231620) (lf 900818892459933748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 7084369475098456277038) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 108862053597232) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283609) (lf 134151425392676) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972877321) (lf 1144031961552699459) (lf 5972877321) (lf 5972877321)) (node (lf 4094074909) (lf 1144013269855338548) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 129756331606096) (lf 3473693) (lf 3473693))) (node (node (lf 88859811084653856798556166) (lf 864776898684125212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 9371954907919625748556) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020815994978472) (lf 891789696731316236) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342675))) (node (node (node (lf 10134610055) (lf 1144003926019784732) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060971) (lf 7527082324569524437036) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 1044917583901753366) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1155209) (lf 900819991971561526) (lf 1155209) (lf 1155209)) (node (lf 11437512784544503578646) (lf 8265042160611307880494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 16845946950) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684861589) (lf 7379454319987958022172) (lf 12684861589) (lf 12684861589)) (node (lf 4228309039) (lf 918834387863830582) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 7674512142180183867400) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 135255768875116) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 1008892086760243228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 85221278351368) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693613) (lf 675618012652552206) (lf 7315693613) (lf 7315693613)) (lf 3440993))) (node (node (node (lf 900812293645844612) (lf 810742501865848876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 9150449846254446313516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 11007123492) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204444672215) (lf 7969885235038023893014) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1946329093) (lf 963875884313002048) (lf 1946329093) (lf 1946329093)) (node (lf 9076653868811560468630) (lf 1116988373421981742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 2097403) (lf 6510321741) (lf 6510321741)) (node (lf 141304358969537) (lf 16375513136) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 319523) (lf 9371720694350722990108) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 7896125303430559924288) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 9076843028238220197958) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402121) (lf 7084333443002902364200) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 698136016963354636) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 108861181181966) (lf 7449927727) (lf 7449927727)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p34515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fa899c63b0d2d44c62a58610a25f162c1f183b0a03b061c80e512d8d0e0bea895c34b049944a634384a8a24f00cc03f512589e213ac2515123864a09f2890c31704f9444e1f79112883b00e420e511f8a92007288ec38b05b643cc88190f9a1f21e9288dc55f00720f5c20ec41f0735104620e841109f5443e2b1910e8933126427d51198b1a16da88bc6770aa1445602490fa85d30ba4177833083bb061c0ee51138ac616ea888c5c70be5443e1eb85b4a21b171c308510b893e13ea884c6eb0c25441e39d8746a20b088c19841c182fe160c16d81c0a20705fc2c281c0a203161c30850ff84c206fa87ec25901a143ee1c5858108fa0e9a87cc7d90eb912ae13181be895312a427484aaa07301a481c50f788b2129a87ac63b0ada1542028c2db00a143ce2c08487074d43c63ec872aa1df016403f42fd8b2a01741d942fb85f60c7417e405182fe0142876c2590c2543ae0068009025d43a6004813080a315e402881c0a1cf018c1d842d1833a044c166c2d1062a0b32872c6cd06d21b94871cfc502d94076034901ca1c3158c2da50dfa1ba2c5c1a28a5aa1bb0cec19a833714cd04de27284df06e61bda099c137002604ca86dc68120dd43660c28037034d42061ad90808bef03b408a45f58bee14fc2fa50d7903e1dae400876aa1ab15dc2d250d38ae206ba868c46b09f5433e31d8664a19b18ec2b68664a1970dc417a50c981da04c2863cf3d1e82186479f50c58ad240420c9c17d005208e40c950bf8c7642fa861c1110595428e18890a3102d077e2cb81dea1830db4815478f90620c443cf878e905720ac3c1c80f0f0542fe2c786eb0d3142f634c869705e6129285dc45b0c8520163d18815100942e60c4821d003942de00a85509ecb3d943538f4ca16b0e2c02a83a6a1670a8419850b18d463d1a857c31906560932856c1870b261542855cfd70e4d1d661de8758900f01cc3a9c753102a1ca23bbc8070eed1d663ac90ab00e51e8603987a12157204c39350a987920eec5f450a7843609f231fc5510da618fc27d4759871605fc3ac87a1038219bc1d343eb87d616d2852c5870b6d428e413878690330d641bd471b90321c6c850c7dd0a41427e1ac837c901b0ce41be471d8e3a203284ec33b0db1426e28086d6a133204c3d0509782fa064a36cc6cb0db1425613e8610a1271b2c1a086d8a123161c2da508f8e621d52846c3f909fe1022840d0810a41422e36885190d261bda844c361023a05b2843c365019605ba832c35920c942161a285e90db9420e291908186fe41fe3f187e50f3541f624687138f8a1d22388c0070e261c4283dc5cd080141d60339074a0f3148c37390779f861f6a39bc80f0e6d41d62508595076941ce1ba86faa0e3155c0c9506f86e61bd2234c46908e613ea836c2a9066141ae2878420a0d31984364506785420bda832c33b06fd418e79d8f3d0d4a3d0a830c4950769417e00b81308df71b4437d505d830a00fc00e505b88b213ea82cc3d72095415e10d824ca0ab312c62484faa0a7413c3f950518ae200fc1cd504f902a1d4a826c49507b60eba1eec3dd2097162c1d8501781de0cc2047c151011d1f363fc87cc8e8b405c3a250498b22166413f50478a12140c5515045802e04e2817d02f0e89410e2fc8282886310c4820c71f0e951b5e36586d69fab005c09747b99faa1ee281fc5c70c1940f680f8816a0771b440ef85930b2e1bea81cc599076140de2cb81dca06b061c0ef503381e204ba818c0ed025d1ed63da902f904e1f6a816c10f02120072815c21b050540a680c8522a04f16641da5025830e16640ef50238dfa1bfc5c94731900e1cc2810c6ff1781407e41387b4a03b16640ee47c1904e1f0280dc73b0fb91c7e38f87b88ed3206c3b450199f9e1f7280bc827102d1f263f287c88f8b1c743e2501586963fe237ac6d10de9404e32683410db540462e385f0a01f1df4407881ca01b163c306500b843609fa804c5890b6916fe10d85ed0336093a2dec5bd0a7a16fa803c5470a961832802c53d0a7e1832801c7211041400604888258ba63fe23fdc825104e1fea3ffc71f0ffd3fa61a18fe89fff3f0c40b4ffd8d9a18043714ff3867e3fca7fdc18903160cc23a0c6cd06ba18043a0837c9ff3086c1294fb78d9a3eda3a0c7410dcd3ede3008fb69fef0ff427d4ff58b4218ca7ecc6cb1fb13fce36585090c9a1b6a7edc3571fb53fc67ee837c8ecb1e5439dc81b0e751c3e7ee837a84331c3c3b282189fdf065c7f6c34f04991dee40d877a8ffb1ff431a4feb81ee191423c4fe98a12178c36e4fe785423f8a7f2c33b0672271a7f1c21b069e0cc27f0c50902b13f7e365864d06f61b647eecfcf0f291c9639287c109193f6e14f82de9fb3142436d4fd790261d6230ac7410701184e30985450c291e761bd87238e461e723bac7230ee91fa638787e90a753f56400882c8ee320043b8476d904e1db27e9c0ed00393f4622c84788ffb1ff47e7c81b10313f263668fc89f9b1e4c7e5c8270e893f2630083690dce3f1e0b78fc5905e1d363f2874c9f87209c4124fc18122094a7dfc31505ed3ef6412882d0e4a1c7c40b87b90dba136c2194fbb86a20b227dcc34f049d3ede1ae86e706fe1d0641288270f251c8639087408707110c291438187060c041c04fb58a060ce40ac4fb386b605b27d8c3570701) (ReplayFast.packedGroup 6 0x435e2f187d721ae08ea916c4b30a491ee63dc842ea45704040ac52298dce1ee42195227864a093a912cfff0db5488e1b6828288cf119c27d52218ce21b9290fc3630cda1b9211fc2b1047d0f3e1cf83cea43b40148d5521b8b1a07623bac7750f751aae355871d1039486639a8142a42f1ec439f47c98f9220ba90ac59522791e463c88820a427207438e86b0a423100427d520f903e1ec420547358e761cd2906c24d2417087c2f75209807a41c2903c54b0bdd481601d81a6a407045c33382f8a403070c13e51ff8aca06a28fec067075d204e2b2803103550f8e1f18812a3df15848f74fd380be3f4a8fdc585037d201e40391b6a3f303bc156513985a6096402f9139027147de02f8130902b205488151f58242440a8f9c025100e476a8f8c27b01a147be2c386bd0b6d47b603183e0a3d71cac3ae51e98ae200fc0d651e78ae20f9420b4ec580c23b12898c547226147963ae83b70e55478e0fe81aca34715c401f91a2a3c3076c7f381dca3bf00ec2b782c50359477624f83b4a3b7155c8db51d9811641ea8ebc021008601ca8eac3d3082d474e2b183e7082f00e420b51d188161ec43e751a583fa46928dfc563237d12ae2bf84aaa39f158435e85b4a39b019c82551c78afe00848e351cb87ce16e22e8c3fb0ba1472615082f8a38f09a48e2c073238742ac0df51c180ca46928dfc3d7073546f62cc81daa3771c348dcc72d013d46de0148233212d46d62b781aca3670a841b882f8a36300c403f51af869e3fe28d6c05b00fd46ae2c385b8a35315940d551a781be10828d2c58d0aca468e0ee81db035a3f9c0d551a18ae206b28cfc31f04a546762b881aaa25f0174897519b8062069a8ccc57903da06fa809c6eb20253b1613d8ec4a297014c8a5519786d60e228cac52123271e343ee519185420b1a8c7c59703b53b3615490ba9d6b088c2a84eaf8a8a17ba755c5cf1bd3022411348279bd23adc2128eb7104e3ad41f1805d1d5618ac7664eab80ba3aac30f917d1d5d463628d817aa317401485251898b0e461e2af85b6a30b0dcc1985183a00e1a728c0c5690bdd45fe02c90c8a2fb16441da517b8f7e1ce28bcc63b0d66454a8bbc5c721e93b3621383b50b223b326f3c10b01e9209e6f48eb7084a209c4098eb4904f3adc4138de6a2eb04841d34827a2c63adc2128826a2e7047c514517184c206fa8b7c03322db158c1cd51338b121ad4899516b9d763a840f58ea4a2d30e6c2b68478a2cf0a5c7db516581d6009c0408710a2c701741d7481380ba204a8a4c3fd011d32166418c8509f5447619282fea1ff392c16d8ec0a1f31c5c3ae50f380b204c26f5c55f0b71379e6f5862b1bcd42f67e5816ca16301341308579037d423687c91029f7f3efc1c450858d86135a838c569073540ee2d786bb0d82190c2a840a181420072809d00722a53fa67e787d69f7b161c81f4ded884a108c6f64ec58b26076a413cea70c563b1240dc6c307d520561698132876716641d948138b160eca3acc5830eb1203e3658fbc9013165c85e4801830e40ea3fcc04322911fde02390fe8fdf015488e47ed871643ca3f5c6a121611f960be90708fc71b2c84247d9887642321f5c56307d51b7e36586de832305f40c8419582fa06521d3c38b074d06fe0bf81be837b05fc0de46e98d9a1ba2372c6cd0dc91b8e36686e28faf1b2c7f4479f8d96404a36dc6cb0db51b7636586dc8dcf1b3437347638f3e1d8a3a7c79f0e9d1d0e3cf87428f7b1f943de47b38fca1f8a3c8c7e50f651c663c887188e2f1f6438b47a58fb21e923d8c8010f611eae40087aa8ec320043b0477d901e1df23c6c81b0f191c5640d87148f5f206c3d745c5904e17123dfc8270f7d1dfe413877e8f171fe43c547d58ff22022397c8150e5d1c36409870c8b8b1fdc2e2453b8fde14ea3e9c7ed0a751f463f5853a89bb1f5c26e47cf8fa613723dfc7cf09b91ef63ea84dc8f1b1f4426e44578f7e115a3c5c7bd08ad0c463c683108f131e2c18847158f120c42003c715000d1c3638680068e2f1c5c00347198e32001a8b0c54b0be1457e2c883aca2070154881511587824452869c18521a542ee36990ba8327156c0c9504d80ce413207ac14f01e9190e3698642844f062411346f38da21bca37bc6d10ded1be636886f883b7061c0ed41d9830e07620b2c14d02c906be0c281ae835b06140d641a9830a06a20d5c1850355075e0c381d68ba31b542e842ad83160ab20d3c185034d3f661a38fd8a06f019481b51418b2a4502845c373211540960349024882f105c1cd515d864a0c7c17b425788b2128a128c251062e095a249c3d907610f862c883b085fb0f8424982fca2b7171c2f742f185e204ba20ec56908393f9e1b88fe68ebf1e443af515987fa10828a9c58f22a5455e28c9072a06f061c179903682c3058405f51558eca0de28a5c38b2295434623a90d0a2a71bac34b41df80ca061c17981dea2a30b4c818514f82ba04528a6c50b0a69452e23f83a6895705fc25551498af243fa8a3c063076945162e386eb0c1941862e484faa04f1664830472b8fb21cac039449d80d2409a24cc49d0931450e3af853b0f221fba8a0c06709420eca89fc50f08f144f602e83b0a27707fc03f5139802e034289bc02f00fd1e1e4138787062144d62d78550a21f162c88751138b12444a87fc17f03d2)) (q (ReplayFast.packedGroup 6 0x330c972c56925b14b8e2ba86a50b494b860a7849502614b7e0d0824ca5bb15a41f292d9882a0e6a88fc14f02a2447a96acc31085a334a8e5c42d186140ee65f8423198534ee2af83f10b6932362e385b5207616e204cc09919711b062c685ba8133026467643db87b60f821eec081013d026604c83dd00662f8a1eecc0f191a02641ee86c11a7601248e58627188643f412c827b195207a42c281bf0eb6413c0c9803f1911472e024838b046e007c0408627007e00f46448c5902fa07bc0c987510eaa1c3439880f9013934ee69486271a1134a62c883d307611b0636083dd00da323404c801f02a2039c3148d1f1a0207d48f683b701a209ec65180470af234f240dc3b7079247b468446c189f2139c21083dd046e026418c832b04a6206c36083bd150b0e54542481b880a1b063138d1e87bb08dc6468099003e0c64195825309f205342738327239606340be855b03de46dc3a886c107ba108440d838b0092201c1de8d29007a0b3c62b82b512da297c04a80f90e19206e360858700da007c40d83b701ce47b469d481b83de156c8db875721e21d543988237100e475c002809f080a30f468083d723d90f768e581ef0ab646dc3ab90f1191a026400f815107ba206c40391d70092011c61c91f1193d206e36085871a760f046728587103633f269dcd3b07d61b0c68c4d3b89ce13d496a46c183de156c8db87550e62161c11b801f0ac24b6404f80050102201c1db85b5239e1b0469d83c119ba47b461a52dba5b634041e38d04a5b70ef41e08d1aa5b307bc2ad801f080a4b641db83e707ae201c0248d00a5b3161c8e78cfca5af040462852d5807a11e2969c15123e1472e0a781511a47417463f4ccf81b20a0a646c61d19e130862c681da8133053c0a8905d199e026418c832b04a6053c1908151003a061c13f90fd238a4b446468d23184132361198237191947168e2826504c232c28e2c4f909de139c27a8c2f04c6415287ec15101a1333e04c83190656094c0a7832102a2333c6058cd318f608e400e818704fe325c968826901a230c204cc3190656094c27c814f09ce054404c8ccf1816352c63d8239238a108400e81870a92325c8e581e121fa064c65f87510b0a01547eb81bf04b203440658c30a397061c64b85490a86218c0f391cb1995471663d8239029e05444448405198600740c38543192e0e6c1f483e717be081c0f288629a97053c0a8905c9a4730245ff8c0504c208d49684c47829e05446914099988e053c0a88099046a08dc6918c049a7b054406882592389348e0c2801c995b0d6c1be4889829e0544444801c8133311c18c832b04a64b5427c814f09ce054482e801d0a9232b46918421111234f443190fd00fa0edc0a688350bba10f460b8beb1d6e340404c92d29a7b34341f78bdd9a7a078c0f78bdc9a7b31e40f48bda9a470f9c1f4820710c6343668681f103d631e2686cc8903c632a2656c151029e00742a192d509f2139c1cd842102a2053c00e854d0a920cac190861101ba09f2623c3190656094c96a814f09de0c840a88c21195a00740c285430a921534646823303c6218c87e8d0d1a46221c1cf8c47111a1d6c82791db236e34f42ae85b51a96183433f86bd0ded348e0c283190656094c27c84e71a46222421083e707d2081a691c18500fa081c1f3843d1a4543f61d883d907ae081a623c1510b0a01548b881bf21fa311a96ac14f02a2061c00e52d38092201a968c14f02a221ec00e52cf823e05aa966c59900d2468a965c09b02b54b2621d84ff0136056c90b92b8a58f14047f886dca58b1e0c3cb52c38daa173427d52c18312061c13e52bf8a0648aa95ec6cd0a061e3295dc22105054ae627f840aa56f487c83b8520a56b40bc29240b981720592959c4f109d6129a958c16f048340bc290423d84820c1411e52a58d964a92957cfc324d94ab61468f278c063c9a955c31706264aa60e2924a8fc70dd4142c67f0a321bda140c285063e0a0228ec4ff0a3a1f8a953c1c305f54a9693186dca5470dc40e192a1a2ba09fa94fc565035d4a761ba86f8a4ff19341a285e30db2207440f877d0ed649fa94dc36d04fd4a662cb81d8a52f14043cf529588c203d2137c211019609ba949c60325230da4373528f853e0b72946c5a1052a3c92945c5a10d61203e300880f24911dd61378775086548de07b9236a513141436e52878d9a19b414f878f0dc9410e0609042a50b1e1c3b3823aa5071dcc137528180ca075a807c56b03511e0638a878105b91dce3a687728573403c15c527f852a063c11d830f057149f60e1827ea4f70a7c15c52798a0a1f8a115c30f04560ae2205c3f9081549de0e790caa4eb1c5c3e9527386ba1b92938c7c9091949a60569268a4df086c1ba8282a4db0da4924526b832e0b1a934c0a30039499e0cb8202a4cb0a8416552638f7a2082930c70f0db5497e08b82faa4bb0dec92dcfdd0db9496623c925789e210823c8c791080d20ae41586e4a4ab0fe420352538f061d22928c59303b1493e7e186e6a49b073c925c0cf04f920463918810a493180437352478cd61b92922c0cb02e1490e12692418ad606b291fc7fd0dad48f61a385090ba61b7291dc197059148e622c84a4a46f1914165523587f210ca919c0f7059948c6030801ca40f1504903451d90421ecc28e522fa08210ca8c1c58f2305) (ReplayFast.packedGroup 6 0x31ea983c1ef19712f765ee8c9718f607945ef530398c604fc6724c518ad6092c0d54c35986a01640024c3598a200bc0f0911300fe015c02e80e519c230d42128cdca22701dc0024c51a60e157c0f0831909de0c9c27a930318a20fcc03f805700b6017423782cb035a4c24264911309594c2607288271972078c64d4c5198c6314409e8ce4a60f33a49838cb903d6326a983c05b00094c160698a4ca60700240168a4ca603053c0a8854d0039001607280df00094bfe2c78610a5fb038c52652fb829e05440c38069003945d62c2917522054be60678a4ca1fb018c87e481b877a206a623c03b188d4bde03080d0a5eb330c69284ab19454bce28483470db931ce094867118e54bc619c92efa10e4bb67e6837ca5b3332c1e18cbea5a7032c50052d19bda109c2128d10a37b01a48de51118a121b726f6c4f909de139c27a8c3d20aa108c61c4d23a43e34367e29088991b157c00a832709ea161c6464c9585b62b1263cc59122193166828841504a52ff6253916297f315a401983e925b129365fe80048133280414a8a4c800b001404c81872221026669180988e6313e427784e709ea304c1198c848133316418c832b1a9609340028cb901320c8413e8ded25a247148808d0d18f200a411992d3192a1d54398856900662fe403e839b08060f7461c8033223e124a969cc4304c232a263ccc7904c230b2880c5c722014b4665c8ded06420cac13e8c590632352c126800525a2152443d82330926320a968c0052223053c0a89027806600726f6c321065609f462c8d4b000a32e46098c0917fe30140f18261029e0544019911f003a0ec403e886498b3316469190270656348c18c8d4b049a31640028cb906420cac13e814f02a200cc88f801d0a9a18448e2887b046637b282cc32b06424442813c42517fd348e06c800498b300140a7815118b20614018801c98b3328c60b800519720cac18c8321049a3adc11981e301b209f461e826113d201e49684bf9829e0544431801c97b7036413e400597fa0014670488798ae04ec6354005887a053c0a88887000a41745ed4005910e31645f38005150b108c5fc400586320cac0c6824d197202640028bfd18b2409c444c55f2021221e04c8cb9000a2ff462c90270abe0cac0a7831902a2221c1de905d049a188c8088d10910f32e45fe800518b2409c443814f02a2222482e8c04911302642af8cb906560c640c6824d0c46404461248879a46416418c832b031a09344438a851111221e18c832b031a09340a78151073200741c88886a3e31d4c0c8505999722ff40028c59204e026427c832b063213bc27384f51a960934642855f084640446484d239972053c0a882331a453156634813b18a9409e0a78151183a409c1199058a04f30745f98d1f1a12053c0a8902720b341746445027887a01241de802102a207bc2118073100e350439485370e5e0f746218d3d01a209ec6544c59800a4b4c82c8bf302a2053c0c3801d007a316409d8c6d204e47c2970c14d02f542ae03990ab09554b4e82c839d17fa001465c814f02a230745f98d1f195200840f480470c46350482e8c8901ce206c40385371a7947c60a08d30a3b732c464f842d185d321e83f838297fb05440a7831906562ff4643511184fe43f2829c55f1d5e16e263fc1ef18fd321e04c84150be931d6012802118091e8602487a122292ff682e824c8be719dc30643e58d862ff2002c0990656053c18c815107ca001482e824d07b500161f28005076e17cc5f583bb25c22f9a2f9c00507ca0edc1e483c325c234021f2ccb90c4233c2002c14f02a2417400240458c423442002c045197202641958319049a18840028c2507b715a463a40059972188402285f303ea00142cd802107b644442bb804923e601cc6438727213247c423d83e5029e04c462e820d22e50f6e65c81f509f213bc27384f520a60f6c64891f30086037482a5053a0a6321a022ccb9008a18ac60b4045829e054482e8cb90be607d400292d322224bb48ed862120a61d5c878862b008a3492976ccb90c563ada970d1ed01cd4b4e01081f502a215dc02491f31d6e108c2128c91185a34f4068827b18f144460fa859b09f213bc27384f5190a47cc31080470086344464f8c39041a3b12829c1f523e6188402380431a6a329c9698c40808b00848eb8073008e01149708c5f25a630aa6a8c47b026132560f891da8be732e404c832b029e0c640a885f2800b32e404c832b029e0c640a880050be715a482e824d0c4240445fc4005992a32e40fa80990656053c18c814d02a241741268005180a155c01285f30fe6413c0ca82af027e05046018c011a5300f42fb45f382a2053c82e8c050aae188486a862b184a304c6948c16800b15a40fa8d510be600126a8c151029e41742b486210c56324475b8c75882a44422f9c55723b6414c9714005804207d411991db23e618843aa8757000a0124023873121e2027c20185f318ea171c6884c95997202640a781510d3e1a9c352905d192a4bb467a4c9583ea30a464a91f30c42011c0218d51196a4b4c62652ed88ee18ec0a8814f20ba15a418c8327058e1992975d2eb0b26163c65a52eb9aa2165c6584c7598ea16442ca8d50a3e301241d34c7582a231d465a8d51185247c48eb8c4c98eb41d463a9145027e31ba63ac13f18e94ba62e390aca5cf))) (q (q (ReplayFast.packedGroup 6 0x31823fcc009007229322bcd0592395048e06a8a4c81af0024526803708320fc41019052808b33b40918045076e1072022c123008a035c6654537830a00dc00e41bf884a310a06bcc3519da053c0a681510072107c20e80bf0452092c644802501ae32a40c392fb003a3424020806100ca01cc6218c6d0e521c9c8279099212e10b43f6855d1a82351c975917681af0094036804700e61ca4393904f1fae425c29b855d0fee06fc6a28c4304b211bc06b90fd07e901160918ced029a054402288150af2007c012841f017e280c6004579902a01140918ced0ff22ffc2bc803925f52ffe0918045102a33b45018d250c42330a501c56923a91fe66768c350012010403480632622330c3fc8ca28af3280c65180470af1280e195832118f2035c13e45798af2280a3fccc3d23d61fe2501cc3519da0cac1908c791a7a09f240ac1230072048c40a841f19d9205602292fb102a048c61a814d02a202fc1148a030fca1d5c8788073008e010c06a8c2e940733b40a8814d017e092c3158c7a902b048c676862b03990116091804519da107c67685c7230107360a681511029011609181cd17fe011461a8ced029a054402480730e52413c31080391406107c3f28229017d30061258eb697ff33b400f80250c42280e0a6815107b63242434c14d02a20f6c61641cd839a048a40ac01f1029073665f8cd3085a07346184815804a31ec1edc41f049602fa0e6c0d72075048e526812300c207341ed930f192d0f6e61a8a4d024601840e68ced26260f6c40a886900424c6c6054869949a010461a80730e4e3f5c8cc860519e120565268041199630746548d41004242aa1edca4d00124b641ed8a031a110f6e1e18814839b048c06e8ced0b8e2934091805f00c24c4c61a83db25f207346848ca918da1fbc97f8d46839b4c4c09183db149a017c0208c35039a1d7487887a500e600840118c131806300423885772296306a0e6cc352626048c1ed92f919da171c526805f00c24bfc0e68c9f18d2014468b41cd949a048c02f8061008230d40e6802100e61c9c84c881b0c56328c63587ef1a59206e63087ed19ad0f6e40d8d1f078634020e6cc1d1806302461483c30fdd048e989812307b6342461c8cbf186a304c676881523ae1c9c7eb90b1193e1ca43978021010215ac5268009039a011240ac3c9261634021edc123262629340208c3507b60f0c40a8c0f004201cc39487270e5e42645ff8c3110d21884624486980ca30ac61885f90c5621a25ffca4d00ca33b42b5800901021094216886918de07362e385930c2207140d58229039921a62bb8ced0ad6452c67088691a6a171c4acc4150bdd21a600492dd19d920562bb83c3149a01040048ced06560c8413e88150042302c5ff8c090ff210b4212875d184a305c3d285c725ba0e9c97f8c1b08fa30a240ac06d149a01ac2bb83c3008230d403987271fae42641d3847b10d220546174731989a163c3988c4e90d30f0c2bb8a4d008230d4039872721320e9c23d8fd706420cac13e806d00d600242168869102a325a434cc350786109467690b123b6328c2e3861125d61e8496e8ca687b729340208009186a33b46658c1d1886008450180730e4e3f5c1ed8c6d00ca32a42c287f687b7310c60e8a4d02464c4c036811707b601aa398c5c70dd6183a1edcced0012280c2168d410b26171c020856b07b608a40d58711838a18421edcced0b8e02040108c3500e61ca439781cd813e100c2f74123a62629340208c3519da0cac1908c7525b201cc3948727209e4264398838b039a09f40e7828300ca07141ed8ccb191230746218c6d02fa201c04087110a6e048c1d343db871629340208c3518ea01cc3939099215e15dc1d383db185a301462e8081024604a4434870c87b729340208c3500e61c9c84c8577074e0e2c394817d07b630c46058c610102048c38843db986a33b48f9862b07b6305a398cd09197e1cc43f28c82839b29344ac806d040e07340208c3519da4c4c96c931526324c5c96a91f3263718846125319a21a33b298aca4d00da081c0e68065008230d463a8ced26264b640398727213200546658c89183a310c6368807085a1fb42ae8d411a8e45de8bb8d44a5b342bc526800925b24c541e18a0394060ef468f53159a120f2468083db008925668579313149a00240368c3519da039c98a92d512b2280c3988c39019627a2501c3c307824b746984959986a4c4c98a84f909de01b407390af029a139c27a895926324c5c642495992b227a4500844f08960d0c5015319949a010463a80730e52413c96a8605051a1f946a05317985a10b464852d5a5aa32fa98ac06d01ce42bc1ed8cec9407281c9648a02a6272934036806301ce29340048ced26230f4c972457f8afe12ac0df826918614c3e654862119614c1e1e99306a61b018c073530b876e4c1a814d0290db94c261c190190db94c1e20a9050a60716443084c7f9946098461e4c3599da31fc64d8c3517c5326e67481f5197131fe0f08c3517c6326c2c48c7f0abe16dc35d930299374c1c63fcc3503c231fc6288be3149a019464d5307986a2f8c983858d19354c1e0f0855f18fe31445268009035a30d45f1818506560c8419384f505f24c1c64d806103b20a0c2e385510cb2190a64dcc9b03d232e2983c1e1230d314601b8c5098ff30d45f1930718fe) (ReplayFast.packedGroup 6 0x31ee1ab8ac698f30a941984c4398860b3a63ac3311ff6087c2a84c73a5da4222637c11102c931b6305855098d71a2c2a845d1843e1742634c3571fe13186391837c98bf0d6c0b74c5d8c12174262bc12902d931561a78111017a0592627c5e1251131360cf820c9893154462081d105ed310e1928254988319ec3428550987b065c106480783de201a61cc34721ad30c63669078985f0cec9634c2d86864b223d0c3c10f4108ae19e822a985707f48e0481b8cc2206a0e0c555038106562ae8194985310ec95c4c25867e48aa367c34f2475013602691708b8b1b3c2e2478b871e1e2a22bc38f08ad08660c08218950b0d0c5424c1d86c648822bac3470ae9306e02a91fa982f16448ee4c1383d642c2607c33b1fbd1c3e387909298173d9435086a51e95139e2b584e6981300fc8ce48138402204a602c3ef22dd0ece03483b2980700fc8694bff86d23f2c7e18bfe980349b483b838297ff3ff40b68667022e129a5f3c4ff17bf111c2914a858a0e4b2a501c50706fa1d9496548878a060cfc25f852120364afa434c10f02c9206e15090c2902b0d1c284873b1f9e056491b8fd88ff3070c86547ef8a2e0dcc37b47ed869e05340588fe709ca05923adc11d1f651cc628185208dcb110c372472ba0fa05b2388c11f02d91b9625a85248cef148483b86e48aff0dc4900457d864a0c540cb824e810f09fc1418087246115e61a79227059115d6284815a8a6f19f488b44e7806e092c0d7441b881e106c27d42e38ace4ba2170c2e306120b8220cc43102d50f9618387ce87bf130425f84b9173d0f6e0a781510a6d07062ba86a10b49065615a819481af017c0684045808a2f8c06b80572609035e67680d7000a01740e08d0518822fe42128d1a83830704002805b00ea016402e80e509de13d406b84a506420cac13e8c3507be34041ed8c6b08fe28121efc3b719da0ee41e28c391a120f7c2138d108383035c61a8005065613bc19084f500ba01dc02d805900ea09f42528a0122e6318462f82611855035e0e080d700ba00120dfc0b50bdd035e0228be3000a039406b83e5186a10640df862b1a0106fe61a80d701ca0c8402d832b00ae09f427784f900b233b427384f5037e30f46178c2b0776108c3f7873120a906fe61a83e501ae039420c832100b60cac02b827d00b201040df838b186a33b41dd8ca318d610740bf90b108e2305c3ad916518ad1066190805b0656015c13e8cbf198630c41dd81bf80ea4b4a06bc0d7008a2fcc07280d71a1201145f98d1f037e00121f2d113038106fe02b81be87b731fc66140d7808a035c1f98be281af33b42af804501ae16342dc85b503fe0f9206bcced0abe035c2c383df111216e4526824b039b037c10140d799da011461a832b09de0c8419384f504fe15e406b81c100ae01648e280751bd6162437d82f7095a0f6a0e0c04517c5035e0228ced149a073401680d7038107366768a4d0abe011498085ef083207322bccbdf197e334c2bc8cbf19a6015c8e543db9416281463989fc839b293406f81c197ce2a145f5404599da1fe40e081cd008a0f6c39592da87b733b40e081cd076e01b440a841d08e22934073805f110e0ef462a41cd80da07345268063102a039a0e6c1c1076e107467641c199da01143fc872b07b633740e08045223633b20e0cce1149a01b40e0930d149a0f6c0e6804519da0f7c2be41c1949a01041ed81cd0ff2011461a8ced07ae304c01080730e4e3f5c2be85870afe018402f8c9f18d234648a281c11a2d15f63118d1087b715f40108c0f19da01143fc857d0e5600941ed8eb701aa109443443db99da1fe40a6815107b515f63fc804519da1cac33b857d073a03546f692d1085a349233bc57d19da01142af85c70bde02d42f845f381aa42b413e457d949a33b402287f90afa15fc02f80610b0e171c0248c3500e61c9c84c8fd70c22183412c91fb18be1fb465a86eb196d15fe2c385c706560c8484a8a4d002a157c2c385c70aa20c9c27a857f231217cc321865923c642bc2f845f3802a157c2c385c70be615422bfc5870b8e1c44526457d8cee012461a80730e4e3f5c52681cd008a206c2bf8065140615f46784a03809201cc393909909f213bc27384f5074e280c82a8c6f084a11fc69283f11a69280e211842d187a30ac1f8847f1881206e02480730e4e42647eb8a4d00c2017c40d83a71406108c2558ca318be0fc423f8ca694070124039872721322934030881b074e017c7eb8cb123ea31ba40dc57d0b0a32c233bc049186a01cc3938fd7149a01140368ced07be2054073806100be4bd421190991fae0124658917518dd15fe1ce91db238a47ea1efc0150abe171c2c385510b6a18342778321064e13d433b86f7239e190a0e6c7f9008a30d467683df197e15fc40a8cc3039a30046698bff149a280c40d4c01902a0f7c81d41cd804207346054bff902a330c1ef8cbf01aa1094618481b809201cc3938425213230c402f881a9407161c8a28cda902b33b43fc80450e570f9c972457f876e0ef497343df8ff233b41ef857f198e0f1c9888cc28aff0f7c1db8a0300c630c4022858b19da32346698427198634ec26483ac87bf280c0318c310ff24bec64b8047008a30d46768815198e0f7c6468cd3238e15fc605875d039a1caa40aca0300ce2052501c04519da446c5264815827e)) (q (ReplayFast.packedGroup 6 0x3ad417b47699f9e1b6411dc7690e2a0ac411d53898d0e13243634cb199622ef42f28aa29963178465840bb833202ea9c3c24d0b8e4e162b585eea707023420053818cfe4d829bfc53f0cc94df62e98250999712e4665537b867e04043bec77d1849066e0cd85ed04a102ee05d824ca6f30dbc37f8388a6ef40043ca533386da0d2c999537586d231ca9b9c2a905ed4dc60e1837122254dbe0e18371201520c61ae883088c7118c3214e439b32390c09d8e8aa6db1b4c1558330a6d715242a6860c9a833f2c7e18d40a69b0cd49af4fe19fc23f6407b934ca6d30d046275367a3ba30929b2c185030e08129a3c30f053a4d1a9b1c6010c0a2bf29b0c4c921ed4d7e1ae837ca6bb1e4c7e19246a1f30e2c87c535b823e0512143c5f9050d416631d86988c9f0dcc82c46498c92193c29d53598b1615429abc60508654d560e1857f05024a261929288a1f3015487c8c1aa6a716cc105535186e2070c9a8874d105e3ff494886670bf24a829a8c36925ea05b40608117246f48dc2bf534f86e61a0437f86f6a69b19148fa4cf182d6045c95387f90dd633c27dfc36b0dfe1a047df534b86c24d263bf8fcb05ba05a40d880c104f948de19287f88e7b48dc39e534785ee06c413552c5a58a4cb29a2c35b06f14cde126856b266d4d0e0e7827ca6830b9c13e533f84363fe499ec24f006e4cee2b281aca673195c85d5337806206b299acfcb1f8637b41928d40a667086c80088290e8e3502138c10122ad09b6138830b04d94cc62b28250a65f186c36e52c58e86208c7f94fdba58a3f6a32ec65d0cae31b2996c509184931fe2c68c7ea58b4b141bc532b9fc23b0c15a8fd8a6531e548555001868e142439d8fcf200135061b48d4098af0d8462b53278a7a1992800c57520021b72992c36324914c8e39d81588efb1cf43be82b6a6431df43a4531f831e3b0a98ec5610cc94c6e1b68388a6333f64284931790421c8461253158cba154236fc509068e1b7c2ba531383e207bc6c25311806e00d41635221a4421e4a987c35d24914c3619b823a98db1824636530b859600ec1645305827e3bda97cc36902d94bd61b4816ea5d73f3484452e7896e2e22117c22f0db148ce3229232a5cb15942b082cca5b703dc0b252d98bf2030414052d58ace17c2086c10d034b0694166469b8b2e1a6a969c065050120c641886e6a5131bac94452d18312061c13f5277839e49dc02f8280a5971ffc31752c98a321bea929d25305b93f1e94883691f8d07ce0f98d70a58f0b1c2b781aa9f8b3f1484452b98ad617c232fc2a10cbe196462451058daa441294cc6eb06624a2613a82f6a38b15142f842d79f86471436683611f963f0c0b782d701821e1c1078282a507143c8fa42d786c63ff416b816c98f31b4c63c5275850609f42c981dca0b7143c82d40b98a260d4405c525988c213ea928c33706fd48ee3a492378e6e0512913c6610a22489a7efc6451fbd37b61b48fcb1f8637b22b7c2c70ade0b2a918c067026948ae1088c96a44f04448fa43118e9a0c420a1c7490e6e050a113c227066148867e18ffca43315ac80841b986ba0dfa0dbc1b9036e49d2901c05f025d480608582caa3f7163481a51f589923f426a3c0f71a8d47ce34082f8a3d73f747ec4c978c0a325a8f1c721105d1b7e3a186de847b1cfc3b5823ca2ef161c8bb51dd8eca0df239ac7350295476e02b805b04f9475e6be8edd03ca3aca016c34f034200b28eac5930c1d472e2d08ef89d6b199c08b8eb4a38f07d40f48ee2a38b17e494851c1868e3f82871c45f0cf2196465b4c9b86d2438c9484be399362f8a889c3692225467615082f49c5f35f4717813b1cd134f61a385091a79342668485748dbf208c36f519980b204ba8c4d0a50b6e45de2c486faa2eb0c941264c558a2231528b9c5b7214a162437a51718b121a6281dc5f9207545be2cf8632a2cb0da460e812921c5455e1a392191fc1451615e8330a2370a8434082f6a22f016409a402d805a0932889c21b04fa402c06085f91f8a05ba2bcc1a30af143f692892990de9435e02d918ea1a70a0c13e85932197016c0ee50c38b0e183a7e2cfc52521327e1ba8c9ea163047416f4c6f8a2231ba857c505080a1b7282ac2a11a5a3f9c3699054a1570d5c1be50958a1e496283ec2a301da0b1a83cc33b0db5416634986faa0ab0a847f383710daa3122829c19704a1410e3059072993f182c3048c9ea077199c37d4f6583663d927efc18d05913d9676a921b1df13d2e3688bd6906331844184eb5a1c63ff26f6cffd240605b26a3c18d059935160c58ca29a834a44821816e9a7b1b7480185749a770c741634d358daa087c1984d2d869e068c32f82c89a4b166c1054d198bc6084411d4c91817a324268bc14f05463f8a688c509068e34240ac40b9821a02e2684d0031fb1341603281da9a03041c086801c99e30c9413f4ced86b64bb43884cdb9f9a05ba66bc5c7049d334e1a78325057a0932665c1210289331e19283170656320a661c325062e0b2265fc11f16c532de1528642996b0b24165803b035532c62f18a909953141428489cc994f19fc8ab4ca38546007264fc34f1fc63fec1528550992f421c1b292829923144c0b24c6b8d2231aa646c27f18fe0a0a113c3fb07fa089a644c3750da21a443458c839ff63ad41984c7b86b231ea63fc06103b9) (q (ReplayFast.packedGroup 6 0x3d3c1db855d1b160f0479c914128d915760f0912f040207fc79c8ec31e063ba41dc85851e8a2fe48e98f611b9a064c3a88fd7009a036c705402b8d6a1adc7b386bb0fee362c602912f1e721d7c73d80590f46078410081ff1d863c0c774855d005603b43d38dcd236e1d447eb9099220642d4169847b222d1e9e8978f3923a6034ca348f448057143c7b38e3d227e47d4015845d026a1d441698fd722051e8e02c83ef224d1d7e35b87f71b1644bc79c85630d763d3c35a8f6707de16242dc847f03c208040ff8ec31e063ba42ae8585216a1e8c3d3904f0ebe46dc0268dcd01a6382a3fbc6bb0d6e3d3ca3686b70fee3ce41eb91408fef1adc02488070fee3ba2403c6b50d6e3d9c81b85b303fa3c0c761855d004a201c6e691d3083a3d143148f608fef1adc35d8f4f0fee1c9c7eb9099216a11ec2c286b71e0607a40269103183644e470547f780921fdc3d391511e8a474c6e68f03004251ba8a8d0b508f61094705805f0282432471e47f78b0a1d7c8a88e0b0fee3c0a8a8c05f0ebe45440f48f02a2a3050488191511c7951c6023946f83d201caa36c13f1cf551ae0a08e3ca8d3109470550b58b0a42d2a33c259183508f60c7823ca8cb3f3c979546380ba01faa30c73b23814f2e9e59272a0ef148c83b8ffca8bf063c752545d8a2a48e2a2dce371e9205046c354599b0e3af40f28ee4a8af361c77d81ef1d79515602d81daa8a702d412854518bca27daa27c349283a0e22387c335052e178c387544d823a0d849ec4fd18a1613147e84c43869e065c62150618ad217bc36a9060a20f4704883816ca89730948838710a8930a5c9284c6198c21f9a92dc33b052e178c92d92508c6318c43ff87e0a88f12fc292544586fa4f069e0879aa8870dd437a54418b160eb2a1fd0770a4950f61b49246a8670cd41be536d819648ba968c6cd04221e3e3c79292896712cc2904c978196325a95fc3670ced42fe0d381a9001214f40ee4ca98d6642fa62ec22318b9206e2808ca8832b0d4440d402b80560652231c33f257d0aae1558462982f019c60b4319865601142e9831904a5021e9688086a54b0cec952528786c64a1a927c05f21911d6602a8758a05314048144f1f867250ca776c14f26d915e62b085789db3493c2904df9897e12d454d4df19db237c470b82631bf13b667768f1f1db150ee1a286daa8730d0c0ad543786260be2a1ac011001202faa19d1dd02b550c623782caa85f400c93c542d86b61c42a15c06521913f0640a8575064a3f02a14c2a50cb6190a406c35b101916ee9f385baa84f1f742915425a7b6148aa11c5990aa1508625e8a8ca83f12fc25e8baea803500477b44e389e2138c23c53cba79620ba927d24f0fb5507618e83130591506e292907f070150260c29408a833134c1fa541786ba30c29ead3d51979505628084ff146d504e2808503138d504619282a11919503e00682a302164b1a637c35118dd379e22e8de6a81b117409c53ef854a4fba501c34314054f565f281f519d536166c293d4a8170ce40ad54098312093a0dcc33b0371501e08b84a8a80b174c022540386d24ac26ebc2350466375aa00cd8303ea3d1a415c5610aca0b22172c82b05c93aa61ae8ea89d2719bc74951c786d60db48124d85a38e36140f58d6c9b0b471c6c253ff86a2351416582c9030a34029fec36527b14f9e0c293e6a7f70e6c0078550a7f34c4405f53f798ae23fa057c0af0039379e1518de6a7eb04cc07a4241848205aa9f9c66305914fc6280850309fe27429f7c65b21754fb625f84b5097a2e82236c65b0595119e2368466a403196c9004c75869e31d29f5c3130df54fa65a58c5717194f9e0c38202a7cb3dac7c383c31b294f8e1b986faa7c30dcc3459372a7bf0cec1be53dd86720cdc19d897ca7b740bc0b653d9848205b266dc35b19b54f5e63586faa30b1b441509184a7ab3b546b881ed1df14f4e02f806123394f4628084ff17094f3e7e59088a79b0d440a68ca39ff6328c19853cb8f66148a930cfdd07013bb613282611dd93c7e1348f1e9d530cec9304dc39b8608e475453c986b64f1e291902f02dd4f16976816ea7870d6c95853c18f6614929dfc4bf0d5d4ef677b8d710282389a9ddc4b5097e2e2a98ac19720f9099e1b282668caf195c98a423d8136179411e8a84a75f047c25c8365275d4ee61b28710a5974b2c41653b780ca12929dad2051c4d050e14f81012642494c0f28142a6430a7c19f810121124c8415b525386d204749295111868e1cec7e78575222202449be53b389724ec608f93afa4761c42929d2532111099e7e5877f0f0e05a413382dc84d7180c14f83630d9a0a349c7821110521d1c13553ad88b22ffa8a1cfff0db91ba628493170fad09ae3b786e9228609aa9d5c29f271d4ea62af85670d8932fe08e8cbea74f0d849c953a5838645742bf53a38c4a3c627edc3571fb54e8628c86f8a53b146494e539f831e2892648c35319214d2e08e934a90d314441a980b710d14e760329032a66b0dc499a414386c604740a1816ca7371a1c098538d8bc64e329ccc2691db94e5e19a82ba981f178c607514385b605b20dec17f228606f29cac33b0db9096e12d82dc8c7f165431f53938e921e0c858539186c20da45b6538f84220cf438a538d8c9a1b62858c29f21614e2e7e78c4e9d6b0dc40e183690ff2) (ReplayFast.packedGroup 6 0x479a0f6c0f5007e1c9c0f6863f07da01fc02b8c5925b918fe8a8863f0b1e165466f842319e518fe0f6859b22a203d48f4805109da13cc834863f17c21a9451d8a2d184f0ea425146a5a4561a9469c4be183da1c9c8a88be1100a166406c8c4b19bd2fc61a38ff125e52f860f691510b2620163ac8cbc8c7f07b48a8863f100a2f8431f81ed0ae206145f84be188f6309c5f04bf192b233549718758900b16442c98759100918fe0f68ce70d4a03d48f4859b20d21c9c6858051145a0f641c8863f17e1309e3938bf587b2458a5f8cd0f08fa3d7a5f0c7270846109c9a049599a26354c23e8d36900b330466c847d19911d660f58c9c8ca718dc87d88050ca507b639381ed07de33aa0f6c72703da03d401f8cdf087201fc02b805b12b107b61ec81ec8e4f2f9439391510eb2166466f47a182a605ea3acc7271a1603d46778c5119be45442b980510b22349c65e8cf31a0e3272393d1510ae21b5436987270b1a42b496e84231a851c9e8a885710e4e2f84695862317ea161c5fd47279a16454402880f50e4e18ac3118d151a8635246598d250b1231446138d5300421e843ac844317e234da68ad1510ae6014407a86d11a5d1c9e0248d0b22a203d402886d119a232646288c0d004234fc66692dd1a2a01cc3938fd728ce184a69fc58708463352697c5871a7e32ac6288d2721da3282613c423184d349e0108c109a4334846044c4b884a108c6254d2599aa07a46594d21816a4142685c0f51a1630242e9832d0636094c06a8c589a2b01b49ea4d0b8c52186c66a4d0784c63282681cce70d4e33da650c1e9008e470ca384617a072185a62cc6d5065a0c8c368860d0c26164c13e4bf197e228b42688a2a97e3134c2678a3e97db34fc3158cd08c7f1b549c245538da21c12070c32d06360382028c3b720a22fc431f80f5007615940d5855300a20edc196831b08e231645f4cbed17d2340c1e38d0697e318fc1db80f5194216f25f6cd0b17da0ee45f84d0b877a0f0468e4ca181ea47a418d83290cc20b2a31fcca10aa601445fa8d0b07820ef4893863f1a413286028855318660edc638c0f5065a0c6c604905118b302d462c4c33a1522fb41e18d0281c30384129455381ca154c0288323065a015c02d827d0da2184c4ac8d031982188c689495986460cb413e86d10c262564619842d19a92566368861312b230fc3118c4a92b31b44309842d084a349a31fc0f51a2a30222a9c3b72361105e0bf90f880a30edc028841703db03d49e3405180a24d6407a9115181101461e483cb0aa618fc02881f503da06142b892e3193118fe69284ed030a139436a84f7065e15c431f80f5181234e468a8d2e80a30e7407a86d509ee0cbc27684e5030a15c48f4915125c618fc1578591194225646938d371aa611bc6a786370ca6200c7eb8051209a31c24acc5710c3218844ac4ca1994218646594553873a154c2378ce6882f45442c88bfb076e4d645fa861f17da03d46048571065a0c6c9838416a36303d48d853c780ba46c29acc1850aca3292971c6d50da6508a8f3c471286103d607a81fd23ce33aa4acc6d519a2256466252dd8c56187c66a51e781ea1b543698571215a44e689c8cbc9a9b1b4c36885970d2d34ae36a862b0c4e2fb44ac8bf69a2b00fc196831b23cd154e2a985551a9a34ac9838d14a42b18ac69346178daa0cb419186d10b2247b413e8616a3cf479c96e8252a22b454466685911a86445460f824b0c3a34fa88ad1510b22350c666832d0636024412993070c463482652c6d50da64d6207ac0f522a2329466f858b04151256033849507aa0eba692c6a1245611bc67b4ca5a2a203d45f281e1073a329467585a90b12161c65e8cfb25c61d743d2911519ce070467f4caf8c022b92652c0f51a4932866528ca1260e32ba893cd3307862fc217ec2db18cd070636885310e0903d60e083b7278e03d490a8bfd00620c6c19482fd0ae211bc23882cb035e337c1db832d06360eec8938ce30ba6105a971cc9d19e64b8c25540f5a7ae4f1c0e083b703f603d45fe84ed09e612b4018831b065215c41cd846f08e20b2c0d78c9119f60c6c19482cb06460bd464e8c6719be314c16d8487161204044d54bfda8d2337a07ad3d703820edc27684f317fa4f5c02e8031065a13dc19484f3030a037c06c808f003a11c407a53d783820edc9eb946d092a47f2a36cce703824f1c1e280e519c51a963528cfaa7af4f1c0e0946d01ca4f5c68383c51a0551b623883b700620cb418d83290ae20e6c23782cb035e02d412985d319be0eec8935469877e339a9ebc3bf0776039468e4417882e094a9e3c20119d5070610081c119d54d0606c8c3aa5c7337c02a8c9c838303640fd81c1197a3f5c64e8c13186d48ae3528ce68383070465e51b799aa187c66241c18fe208040f081c119d5454636a86d3030a15c42a841c1a2721b5436981850ae215442c781c119f64b8c2a9862b224d07066738cfb08de070467b51398c4233ca893ccef17f2338a84bc235212d36e611a8db8a22f15b47e85103888e433e2f090288d6b1ad486750b5864a4d0283fc52120fe42aa841c6031861327e1ad90829837032c9154807868a178c81447f78da2327a3d3c501278d1e8e1a590008ebf0dc49eb46bb823a48ec844455d869e3f8c69a86108057158c2c4802b076e16e401586b70d76))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc96a85e3052e33424fcc6d1146228bc2dd8cff06361c0c515850113f20f7484d89ef0ba652024fcc81710423f0c3d986e70c3e148a4afc5bb0b36014404c82090da220145188a2f19fe1a7c9158d030c8a1c1c382817712be3f644accfff1ff91a760288c80813316ec2cd8051065a0c8c40282051a6e1a744f78cbd051a2f6c04c469d80662564028859b040a13b427989f90d3a518c252469d865200cc69b832305ea1b5436986d10d3a14f42c7839b0be22fa45fc8cbc97d313dc27291a693f313cc27684a722c62ff24acc0510b360814a5846978d6643322ddcceb19fe1a5c6558cff0b76158c4ac49e9998a2f924acc6d30daa31144ac85490b71256636986d5188a46ac35b8ca50aa234dc6068cbd1a6e0cb4191858d04fe13cc27684a30da61b5462286d117ee324c5f491d3180e33144fc89e913e6180c4ac4cc580a207bc6404c938b1a0cb4191827f0da61b54622809919be18146494c45a7ce3112629c1790e0916ee2b180510daa1b4c2dd85510b1a080c2de45bb8a9216ea61fc6bd2639307e0288c8119ee0ad46294c0d8abe17c2603c051180e31f4606823919a11a5e675832d064630fc34b858d03fe341406c8c5905051a5e67f8cc50a6630fc6558c1f06520c8c17b86b70d2e04ac02c832d0636014406f824d0daa13dc27280d91a92150c2f884211809352619684f7011e409a662ccff187e32ac60f832906460bdc35b8552983f13b42798c1f239a128c0994cc1803604ba61fccff187e32ae36181c0987f33fc2768323065213cc61f86b7183e1a5c17a9039094930fe191832905f230fc64ac58d03fe432a61fc0d9187d323e0f18c9c987f13b427984a7187d31162d49134987f0c8c19482f518ce0cb4191827d19f630dc6738cbd193a12041308c94983f1adc8b84bf98c42189c5fc8d489833333466283bb1981305660f8c190776305261dc1f103c632aa611cc45187e0eec61d4c0780a2308c6038c8e984708d41198c229a6f0144196831b049a1074a404cd581be0932603c237180d2fee518926514012fde5fd861d17ed324e028832d0636093c27984ed094633545fd8d3712b2324c1e08a86a96718143008af6995f18146574c9380a2324c11a8d48a96300cc87746978da61b442c48696a2e31b4c3689170a7a70dc410d82a11fce345c0a88319262200749e99342a95f0dbc96451a1864a0c5c16340af807e30248d791a08157029405740a181560282a56c56b25d143a600690e8a9574f8463654a99f922782a53c79319595296221852498630d742218601186140be817942ca947140419d8c6198c214829efc35d27bd528628b86f2a6bf0ce49af549f8bde0942172c29f05c952761b591c8a93712fc9eb549986ce420a9cccdfd27323cb2a4bc36d20153ebe7d78ef104c63cbaa4ac0b10499524e08e8d24a9170da4388516b8a0250ea771d16b291607c40f18ee2a5a30d9c968549186de1bd2a47c5031801500e06094029e2b08e41198f14a91b1c6c36e5481865a5202750cea11d4a07a46b4548b9daa079c77c54898692465a6ddc2351b75450e8a19290a90f0d6ca2446a19ece3d643508f68a90b02c40b254838182024407346318c621492a40c051049d51fe07b809102ad51f61a1823702b530b62f28c2ca8f70cec62753d78a064f5aa3bd47728594e162219384a8f31404a265477a05e1b92a3ac6ff28e70dbca38c349071151be1b7868105f20c54a364c9f8a020cec64f546d8dfe465aa34d38b0f294c1e1a99306a8cf0ddc0bd5385896a4e14a165431896a047c9ec5425a84a50be25f8520a84b0cec630542386b631821f3c3e71e794f5e28f93c7a036118a9c2d02f0a3d4d761b2944aa6b312fca265355853e4dea69dcd3b0711483e21e83f9241d4d063368f5ea60f02c47fc414b80e2052a971d42d023e48ea205c43d08154b763918caca59b02cc637526ba5e63ffc9484c3984220a3461c5265a52647ce417874d210d479e7ee8caca387144c0598164a3630cd4676513986ea402a893c33b19d9446e0588c6ea22b19bc73c50f986924992876c2a106e647ca853d35d26bd3a8e33681b31dcd35ae7588ea303d235aa84bc57d0d9d1d963b28158a11f0cec855504d8542400e1b582f48a3b10ec28e4ff1818205aa790c37322353a9e08b8fb29be7145c8a64ddb8196386a6dfc2010359354e6a9842d084637ba6a9ceeb084a37ca6a7c515094515562aa8f069a8714542524d3f9e163a9c11c8dbe9a730db4853455b8ab6425a697c37326a934ae1198dda9a4f146427d4d2586c25092393c72723813456150834f24d5344ea178a849a1f0d2c9bc4d0b897a1492683c29120c933ce7e590868f2314243c892f299b31d0c4118c4e99931d1c1a48cb385422052638c6451a2131461478ff498970d1c8814be1868e313a393d00325e51a9e32280f71a2118fe0488d3c8aab3c842438e5c87d3171c2e5828287bb0d142f185010db900a61198029080a064c84783dc87cf07c477a41ed83da28fc2d18ba683db16842cf8a2a81eb00fc02892fb259901460f6805119c503863ee838280a30f9c07a805123be314c1f480f518122fe407043e982822f921f3c63f19cd014631f915101ea47a4157805118e20fa41f383d317ca33ac6738cf719be1a9c2aa80490ca633ec2c791388c7f03d48f4831b0652) (ReplayFast.packedGroup 6 0xdc410d8283029a0d4c19882a705521fcc05380b7003912b621e923487b71a4c28c90bb18da41ca162c1c320cd0af67a486a31eb9021e0a78151003a048c9604037942a0db41a483890436345c15e803709ea0c9c277814d06324c4416382cb010e06140cb83db27a647bc8ed82c519522f8c0bc80b501aa038c13e8065095a194c2f987f7087a28d23fbc43b1432258408e84b506c2140c9ec4653946628e421d85f2806f00dc221821b142a194c1b683491ff6345c15e80df01aa038c934827d00ca17ce7368e33027636022bec28325d209f201bc65306da28547f18fe706923fec68b821b0712285c7dc857d034600dc04385f90fee28a42f987030d6e1b0c0b980b501aa49a413e82c500ca12a45168bd7177e2784517c5e107f210f43c84a2d997e326a514c21b142e3ee40d18653142a0db468b8037010e1fdc1a48ffb071228a40bc870501be038c93482c5283128a610d8a171f72194c50a836d1fc615f46904a178ca602d415e865304960b342b3836d0bde03541f44653942a3f9c1b68fe304360d247f7824d0342194c6a280cd24e9194e1a4821b06da31e432980cf0fe5194e8608061292d17ce88c90a5292d0af610d8a1506920db415e8cd306320cc215ec0b505790b16031806904f90af61b6821b0be63ee41a48a15057a0cc41ed91db0082065c162940927a6068c1c482af01aa038c13e901d008a11c482883f5076e446434f86b719ba339467a8cf90ab2194a2f9c035142a0db468b821b010e0d242e985c7008a31e42b485f283e7285c77c81f31d49285e9898ebb03ea35a250ac34906520144164836d07121b440bc86610e09283e1028ee310c5283634393a494034bb40b649ff8b22113c1d849fd8676508a33ec67d0c16510a4fdcfcd210d2066145881893df12d429048098d1e1a242a84805896a1cc23fac33b24b91fce10d827d1ff252b4126476586721d949af47f18e763f3c7f047e581ee5182379c5190de51f3619a850926cd1b8e91d816c8d7f1cec7e791c11fd61b6a352d36d210d1a7619a8cac8b77091412483308b4b142c29a84e90aef34a423c45738b1219042a844ab83d212aa2abc5450542151c29e8c488a3f178c3eb881f10421dac390930d1a8e4702272c6810fdd130e03183ae8927300c75b436786760a649a242578a2a095a191d3db0a3d0bf62e4808b08010b961a48d3a85b30ec42a28400850f0a1c70b84251ef10a1e21184271c19082602e8492838300c46df405785fa3272000c00100ae16ec0e080d917ca0f2467141c181ba00060e085bb05ca201400084af0b3633fc028832d06360c8c19486b90d7e0bdc164820504fa082464e8c37197a14c41308a09140e27ec4fe89ff0a020d0483f4209865a0c8c13e80510b36081419482f7100a1c0c1048c9d0da233ec61b8cbd05b209845058a09140e14043108ed884130144194831b0592283450f8a1d197a0d0431380d280af0b942dd859b00a208142dd82e5100a000467f83670da216ec1728805146228bc00084af06460ca428085210fb63f0c02b866705ee285c95b8c1d145a132451440578da216ec1728805146200042578a2f0a0214843ed8fc300ae0cb419192bf0dc60a1c50040578b760b94402859b00a2015c1048a2f000212bc67f832d0636035412689ef180e0d142e980d306cf14c451540d38a02523202bc5bb05ca2014000859b19fe014419686d306360ca402b8205226e0b1c5078c1f0d7e19942b3824f13de034c60342e58b76166c02884c3041a4f541b382e50da22fea261c5bb098603948db86212429130e172855686cf0b942dd800106ce039481c859b00a213dc18d84ed09ca0ca42798c1908de34dc16480df08e2305460f80d9184615cc11984c28ae7032c52345578daa1b448ea436785ca33fc2dd80012072166c02893d5041a30cc854852d03820144194831b0d7e0b241b38471183d0d9e36889fb1426285450883670a02420a0e0ccff03820002261cc8507763ada172c2e509863b1462c44c3800233fc29882e50b7640e42cd832d06461b4414180d927aa03746198a2f146228ac20ac50118010b962dd859b00a20cb4191820d199e1b4c36a8187038e15443689004800300042dd80511012320204cd18f05f2075a000c09920721a742dd855701321a9420a86d30daa061c172856d0aa215cc2d287f50f9a1fc484c87f3209e13cc27685970946191467386d119f6337c87d847d000228a45d28ba309861f940e3850128762b7440b8fc325250b962dd855701321a946738415030e06c42cd80510daa1b4c18d84ed0da20ca427982c90aee15a42a885730b2e169425186c90fe22e845168baf163e42640e58cdf22962d4c23e836305c915de677805106520c6c16485bb0aae02643528ce7082a2f6c66f8c1f0aee435401e87f30fe2413c84c8193229630446338be981da453a5edc05106520c6c164841517b6520452e4bdb882a178c590480983e232f2352c6d309da1b44279869f10121a924afc817212510562dd809920722ff204cc5bb0132105467383cb17c910562dd859b00a20264104880506360ca44af82c9141e307c65e8d3713de014464082350c5633bc6718415241127e619d8c6920f1257e2dd859b00a2026410486d1100a28c4194832319fe257c51686b305ee285c1b18645145e1b544fc8a211a6e)) (q (ReplayFast.packedGroup 6 0x21ec1b5836d114622843668015003604bc08e822b0e8e4be2115c36b06da228c14f833d06aa1dec38a822b1cad1e3e3c786cd00ae0dac1aa88ef11324eac469478f830e015c41483550e8e05bc06083550dce0e14443426b80ae0db41b5836f06aa09ac44c895311a623bc27988b484d7015c1b6836b06de0d54365826b11ae227447988b90682084414f8715069909ae3c7805704d60dac1b688a3002a006c097811d1cf509ae1359292910f17e49cc826504c637d241cc4bd289909ae135805706d620bc3a68839211222ea41cc8290e76015c1b58d0d02e6118c41d478f870a015a3acc3450d9623cc45c829f07ba1cd610890a284d709ac47f805706da0dac1b783551126252447488ad119613ce14f86cd271e0d363a3908884d7015c1b6836b06de28b41a6826b0ba60dbc1b5836d068a1d64279864d11ae487c4148fcf0dba4bcc280883902ee2502279c759068a233c39a895084d7153c1b7836b0a921a641b6826b068a1d642f18f5f09e6233c4a888b1053e4b42135c95311a623bc13588b48eb323b432688ba8e6b22c410886cb06aa0a7c3c744f38c9a235c33688ba869b254c4a688d311de22d419e833384224a1a02bc17900ae0d3419981730e6a13cc4a688d3110e216a279c333069a015c0bc84f28e6b006c00781150a86153c33288cb128221440808c5a89e7006c0078173022a150c2a786650da2307c46788cb11ae140425f83691a464f6445d81171831015e1a688ff06660c6c2a68543071217c402b84f326ca283c43b88710bc62fb440340578a9a150c2f88001030e003c2a7818b187e1adc2d982f70e6a301c65e875910ce21ac60f8cfb17d2015a3acc0df13d11cd60c3818510c632f46478c808ca70444688883289e7061c0c284f3199a31f40f38c9889e7061c0c287591876322a1a6c3330636062c0c282c9066619841a6948902e605e400085490da24164237801b002a04bc2a685430be213b4279800f00320e4425380bf180e20d44499047110237e4a26434d8da2314a199c6530e6a0ccc1a64a298dce186c291434d91320d3441a8509069221fc0c283871452225c47f889318660382514c3490a86153c34f8a290cca319a507c187030a283a633c3871ecd0cce32983330e6b062400a818b000a0cc2199c3870ca60ccc06f87348fef178c4774735830a1cd46dd8dc50e6b061411c82371d65194e19987f7190a4f9c634834927ce194c63381870312329464e80d50e6a09f445082891e05319e2a1854f0cca061c0c28863145a319a329d3e70692194c431873510fd194e1a493e7030e062400a801b18d2329464e80d50e6a09f432988bb114204bc08e81b31c9d32960c3818504723a8264ec187030a327411a8ea0993b061c0c28dbd1aaa07946d94c8587121fde0c4818b070e0cc400a8a4d012206140c38bdd029a4f9c0bc883310ee15d43fb88710a121cec43a87dd285d0cce02283331ff5319e6b58c671db607946bd43f39d7a3bec1198dca8667061c0078015030a0ccc0f08ee307e631c61f7807e87e70d24199838707e61cd61a68349030e061439a8a199d42210e6b881e51da91cd60c381851d42006c0078115030e063c0f181ef143235621f9c185030e21fc0bc88cb052a475c0c281871dc60784007801500fe0fcc39a88cf097e3bda39ac54d0a86005400d8653117604bc2f8811d1ce50cce6388c69069a0d24199806d108632140bc8c9d128a01f428189230202309425e8734993b3214649c509262e4bca642c8d300fa05e428488bf119612f438d92f29087216c03e81791086214463cc449205131c60c38185040631a643b834d106614241a48867184a1ce43a18fcb104642247f9886b0ca621d24a0c941119619344a24c6783de078c6b74c598bde5022329c187002a006c0c5836b0ca63062622d111265130ce7e7873b06824caa60cc1870316400a5fbc36327264222488cd11107523fe47f817502f224445fb8101117a134462c8339118a50b47e58793183222f427290ab11752fde41c883f09a2316419a8bf6922323fc0bc81750dfa30cc41c8911107d30ce08088bd11ae303619c874091ff05d40bc88ff107220fc2688335122231645fbcced1095244619a84d10dfa14ac6568ced10be1e4c9d6884a91ff05d40bc801b001e04546198bf7121a14248e0850b0e723f2c60686fd1a222444322836923ea512c47f4c0d89a2316460688ff09ca1c441b4891097ef0cfc1ad8c450dfa14ac2988cad17f233b43c9850917ee4eb449d4c4586b6005400d8c4509a2316449d8131023e512c7118507096e24bc1c8892298b3142c2a685490a86153c28a8535089a113c9fd4c4586b61f3261bc50b09a214d2619c8bd11a6142c8e087391f9650b44628c7123e9308e3ca8cac98334d7c46b4c158cce19fc7fe885e98230a647db4c0da7ee236a5fec3f923a12fee00d87f7031200540c58bfb066204bc08e83851cf52fee00a801b025e04746334bf9867e4d9a5fbc50912a52f96411872328652f8e28c93808fef005400d87f7025e2f8c08e8c6297c7006c3fb800f029a2f6c08a883b25ae22ea3fbc321030e005400d818b0fed2f6e0c581850cc20b225a9c5e311a528c685e8792945b225c514c87f0c9a226250cc87f020220d250bc6b70b6d285666d83808fef0bd4329d39b05ed13d6635906e8507) (q (ReplayFast.packedGroup 6 0x235c1ad8339030e062c189834f1132097c1be88ef0f260bdc7e186670d263ff44a9425f828e253442a835b0a2a0a2419c8549002a42ac5018797125e1cdc22c83910762248c91c84a30982045c333825f02920f0c799414790aa0a2447f8bdb06260d3c0a383391096223437e887a911b0a1443dcfb712a5212e44c82931119051e144885511fe2f6c189834f10f60ddc47f86fd028e0d6c425487b86ee23fc28a8185050a22740a3887a913b227446fc50d089a14d2329c37d10ce1e54322873b0ca5183e322860e913b24cc689889c91b7215446bc543001e006c2a786658cca04547e848b98a120ce40c2837d10ce2fc478f8795046e4444516484b830a21ec42548b18b3e0e7c7ba48a1869e217a42ac28911422154284833906b633b49b388c491530ce496e485583120614454857501223fb442a48a98e86208c97985d3031206147dc885586b62152452c29724c21f5a42ac33906fa1e547e78ced10a9228e37e8df291430a2449d8897867233b2446c01910ed051e0c38189028e4dac13f487b8a123aa40dc87e58c8a1e543f282cc9097142492d884b10bf062c0c2885b85921a9c16348558fae2232425c34f113920ee1ae83390a12219c9198764906b0ce46118509030a1cec7e791c11fb21e7c07b8645059a235a144c85b067620d442a883b10be0d7414490a710950a2641d885f06ba0a2442d833b0a2a131422c837d17fe1e4a41dc87b10960a2428b885b0676131422c8cad0f263f2c1ad8a012112045c41d88938d26129a43dd12710b521463c98fcb1f862042423c33b195920d642d828911fe20d419d83810f263f0c268835b19da280442581170a2a305487b4835906a0d3c5ed428990b60cec0c2885110f620d41ad9103108e02d4144825090f7216c4288501190e0e0241ac87b106912ce80c84b290f70a4c00c883290f313fca1748758a0241e2435d3ad0f25219e8f5837c90cb4f3c40b4837897219bc3564811a5ea4b64948480b99e6202a3fbc515098a14d23c4c5e3185d1d6625f86998a021482329d1c10c1f03dc7e8451f872216d2279c26904ca3b5a199d0ab0f263f2c3ad42d588c620da15cc84708c62302144c5d3185d09ae7128da9047238b200cc01904d5097e1be88110d5d00a6910935e80334f9c02b8187031200640a380d904fa0a041ba936a80334d942d980290d7a1adc9f380150036039406c8019025e4d9401486b70b661af49f380e5030e062c0c282f7283a23fc77a84410886246a00cc057030e003c0c48015030a006417d82db11b6220446f825f27fe507441d827d11de228c108851e84bf23fc47484491de900a69f381e10a9a150c0c280df01ca036478185f11e8a3d847618e0b00523732118c345220508ae14b8f28828f051c43d82971149051e14682911105015e02b836b028e0c4c5fd825e828f097c115805706da0dac1b783550626152400a801b0a9e1a6415c889d117225440a3812f030e0b6a0a3c211030e062c0c2828910f24f9c03e82c700da0ccc49380f7023a13047278e4b1cf231940a382d504621cdc3c442b98a9e015c1b7836b0a921a6412f818705720ccc16dcf011cae0b6c76a4333802a330215cc18500ae0c4c115818b058e0b242a7836f06d6152434c825f06da061c13583330572225c75188628667061c0c288b110ca19b477381e31d810ae614480f70c8a194c43b426b8a864f9c9b285491151097e115805706d60c4c0c5818505920b1c07b864511de0444488422b80ae0db41b585430a9e0614135875904be199411588811176228c4358289031e3ac2115c75900ae0db41b7822b11ae13cc44e422b8a86153c115825f0cca015c1b7836b0a921a643ac826b06da061415c887b114222c4432818f0cda3b4a15cc5430a9e199415c886310ea219c1a283328573061c0d98edb1de20a24336889684bf08ac365826b00ae0db41b7835511fe1fdc15c889d10fe21ec4498341053e140436d860f102e3f0c3c3825f0dcd0ae63fb875900ae0db41b782b911ae13ce45c88ed10f10ae611583450fee23fc3ac826b00ae0db427988a110ca22b414f818f057245aa279c4f30512183a279c7f70eb213cc433460f8fee08ac135805706da0dbc1aa854d0a92183c50747f78eb209ac02b836d06d6061c0c288811176228c4358289031e3acc75886bd1dc51d6602b836d06d60dbc2a685490a861d6444088f31146183c3fb85f1255922a603e85b48f1f3afc77f82351eb91d663c7822b04d6015c1b6836b06de15342a485430a9e183c3ac86990cca22a444e828d117122a62a685430be222a443d88b10bc64d02454c1871f5e19b414688968eb31e3c115826b00ae0db41b5836f06aa23fc3ac93650b6622a4146887f11260d049498501244922a602b836d10f622b44548941868a178c63c478f845609ac02b836d06d60dbc1aa854d0a92250447f860f26ca166c2d98759141e21ec45688a90a021e3a3acc94911ae1d6444e4a0f8a9a150c2f88a0f17d22d4c7934be9853e2fa2507ca0f0c063cb435e8f2a97d31b2c9c78829252525062a485430a9e1a643328f2f030e3b6c00a801b05b604bc73244f380ae0d54279478f8892178c91f422b84561e3a476c187030a0a240d9818f1d3d1e3e02b836f06da22e444e828d06de0dac479811d003600540978e56845709ac02b836d0f1e) (ReplayFast.packedGroup 6 0x32c1c585350a2e421c3a5871f086e181c60dc391126930663a39086982b0d248594bed8b2a08225edc1bf239128a632d8146926712fca0d492785320e02335c38d071e1e32244c4d90cd61222486c335020247740aa47fb8c661fec94848cf9bae233a483c48108fa39aa47fc221011d22f601d933a8fcb1e6c3d987931f860d742808a290fc922e637f949090ef1bf4a5048719cd639e423e8e6e90db162435b85b483f707ec499400f801e2fb2431c00f17b5217e00789269087003c42f43db801e0f6a27ac00f09e9202600788088507003c1414557801e155a419c00f27a5028600780a08157003c05547f5801e52aa3afc00f1fa5197e007875e8cbb003c6804657801e195a2a8c00f0cbd15360078c6c8a87003c32e4537801e4152144c00f18d507660078536839b003c45c41bf801e31020c4c00f2059061e0079268830b003c87a4147801e154200ec00f003900662dd81aa802b0dd41b981d8801f061c00c81851dc60784007801518e2210a02bc3ef0b71006e09e8e568033006402b817b0036061c0c281cd1829006600d80190312061443a40bd8a2a0ed202bc01b0032051c05e81bf02f2015a0dfc01b00320d3c0df40bd8a9a150c1a980bd18b1051e00d80190312061460a8fef049a0d4c02bc1470512243447f89071179006e3fa817510ee015c436835b10e21c8400d925b10c51fd602b886d028e05ea02bc8770312061402b8c150696024412785d302e634f4419401b86760614114801b0fea0dfc2e98795281244441a98832982b06240c2912b00ad0c16221860501960c149e44c0fa1123f347d8483f8c0a376a144c289107d2fee2f08bf0920f4b1448346f986ea1be2425c459098a129a421c187030a3a84425884297db195c5ed4be986764dd25edc511205a47d25a9c1a11a8928c61058031040928b617682e70661283e153929492a701a43fb49518cc21b1a4a6c67b05520be24a4c50507f213724a2c6451a111036045840d20f524ee123824305d124ce01891ac8a5b14b41f89084925f0d6c5189448924f053c9348318924712d448dc44327ad24462848903a78e0e0a47dc35b140123ce3c9943291df178469e43e787ce3ada476c3710da61b4481586d5043609f480290ac91d3045c64d48db86761d1c7e58fcf0f261f6c9ca837f0c52148a46bc3390f261e547e5873b1f6604f40ac48d39c6a04ec6c148cf9e2a3702465c373251116ee02885ba918b0c7485a48c1851a306a44ec28d113922fe0288c2a8fef01448d245738a161fda255c0470955062e0c5857284af131412b488386964c6a35ac36b20cd17462b086b489cb0c7c44144138dfa139217ec41305f907062b281c086370c6ca40423b8bd617420dbc33d047505fe0bf81b691770c249a348b986e2312232fc3710cbd22d618e9410915b0cf49c648a9866a3f6a450c297181d22761a28d18913345448d1488d854a48022bcc55f0af1221e1b090b091070cb46634881887e342a42fc51910121bda3ecc2a90c851eee1b786ff05091c8628094150a06259c28d80b302e631bc5138a1306b60cd45008ced022e047451e8a1f0e4229143cecbe30eeb1c2c84547218a025054281896702e6289c1ad80b318de284ca198549a55e1e4a182c35909b610cc3ba87bb060a1e7212fccf30fb5006e42f825f00350b564438e1b04c23bba12fc34b037d006e42f82d528120d4c12f818504a20244a048353107e24342ba8743104606247dc80b5003614243cf89070e7e1ec447d88ff0fb2240a16ac54910be22042e98185031221d40df834f00360a440c2818910ea051c14488b5115a4bcc410872105a922062e9885f110202444868d3d016220fa440c5d310be06240c2824d06a60d3c486883f192622f22a4c54910be061c0c4818511020d2c43dc87b1a7122060c2818910ea20fc486888111061d0c47d8823016a4df49794883868e3364440c509031206142ba8c2501223fb445e454990be06240c28875051206140c48875067232b43c987950f363f2c39d91110f6615242818fb31f6a04f4290487f86ea0cc243dc0d5049921d61a9949490bf015c44180190532218a428c851195906fe2a685430312061412681bf281121562838f1e9097061c0c2883b9d42078c0f78d6c8c2b0a4430a9292906b0a7c9cb46f98a2e1be23f2c5010fe91cc619c850702b119963018c9a8a9f4b2c9484549828e251200dc01b117914ee328864b0a750ae6280943084bf051ca33401b828e0a2446588d304be153c00d87db0fba3f2c39d8fcf1f6a21d407b86450cca50b4462401b80360ae4322854910e9006e007801b02290ae62a7850306720ae4398815a8573153c15c87318e723f2c33288051189199622c84c923ea1a1c26f8ea7094d0ae619c854905724bca2a4c8a910450ae62818805118a3f8428785490571153e45d833921561e543cd87b30a9e230428783910fe222fc46284b10e61153e19c81851a26311443f4549880a148a12fc14711960a2446988cf06b6140c19c88b9097e42020a3c855098a2154144814704be15242a781870316061441d885f0cca0c4c17b8693106a2542332c1850cca2294440466586720d5c85587e510cd153e0a388da8a93051c42a8543001e006c2a7866504be2284144425f828e21540c5818511ae097c1648477058d097e1448855028e)))) (q (q (ReplayFast.packedGroup 6 0x101e28086cb071e0e343df8793108e1b2c280866b0f6e1d1c0b98913096a422448088dd0a3224821f2c38f071a101c3d8881f07ca1b72213c5010d960e3c1c684272326148a213c5010d960e3c1c683690f1a20a43a384270dcd1f1e288845912111ea632290f88dcb110c2a4d43f24d90c1e18385490c02110c42b4549860e1f1c0bb8173120a251c218c549108d0c1e3e386e502ee10c43d48307128d215e42b88f8860f1f1c463830708621b943d484ff12aa24c40b9890f02ee226c3ba88f091370d5c975943306fa235419b8c5511350c1e3e38173118e0c1c48985210fb6407c28c944d11ba248632785f911f124262638478918f1b943e3892112020d6c18384ff125202cc6378909118d24860b987c68f5324840bb87a9126d24863d48177129605dc0b9890506760d6c500811d0eea23aa218c6e502ee248421888630f5224dc3dd890490c724f43dd890e8863218c218893c886f10dc820816e88630d6c0bb89470886149421887db116e407c65385f91259218e0bb8863126e306c08b8be298370d6c19d8a0090c7140418346578cae0ff4431492d87160e34217492192aa05dc3d4894a9213110c9e0943291f30e2c1c68443085d1f1e42e88f902ee1f1c42948f982ee214c455c50110b9215e3da85248f9705dc280850512551f1e36587128f530e341c786cb0a021e343ee86988e270e3c1c691948dcb047c3724307871e0e3429087130fb60c1c3df449188861242259c50109661e7a389c38f071a318418691948dcb1c4c1c5838f09161f143ef86e48e2705dc42981770e2613b60b9890482ef1ea442b8179120213b4489817711f212dc61587c70f961eac3a7908911ba104c43589088f5313143d4484186ca10c23d4c17910ae243c3d488fd02ea210449088aa8f5305e442b8c3b10ae05e427689130a1a05dc47c844d0f92243c484860f09821ea4435492182f2215c0bb844111f1245e9488427884e4bd2276c85702ee05e447c838b071a110427648e587f6051a46cd1c10a1245ea430d1770b69215e42b817710c205d4422835b11b20ce41be89170f2a2494307cfcf0e7647043078fd890c3215c34f838b0b3e110443089210a66239426088569243215c34f859f08822184260838b1f42443c7bd48618a5e14c4430486b8716167c22083cc90971454425486187163dcc8878f9490af05dc4308921129e05d442b850906761b2c1c7838d10d64a92430c17509a2218428587c9125921862268860925b05d44968c6712a924b60ba8177184624b460d8844984705dc60d8924925b14244964c1b888212461c5838d09212fe61d683af0a7a00241cd493f8a0e2fe2496c33b071a0e3c3668c48922b1654873471398561c4ca1648f5887a10ba455c38d0f21223e19c9155184910c6065843090c32184447885d11ea22ac366895491eb145c19c8ced127a116441e48e59f0e443c7b548ab8a0e0ce4629488f92622186620817710c21784365833b122a21ae1ad838f07160e3422087bd0f1a1e6c3db837f0c3a10ba430c38f071a4a923e1c43d245110c61c5838d086205ba248c491261d1ee61c5838d087a13b693684918c021ee2244c71f085d05de22787c30912133c0bb850b0a6a145c24885051835124643081770912133c3e1850b0a6a145c49f811f0d9621341ad8c4482ef21840bb811d023e239424484cf0f86142c29a8c23115630cc27784ed0d960e3c1c685090f7e1ce46128391118e24a47f38a85111d05de1b486e10f861b2c97c884d0e9a14244178c5b25f21d243e288610f861b2c1b4884d0a0a23d4248874d105e491c0bb839110d623f247ac391125112461c7838b0ce21242435d1b1125a23d44614861891215ca426c38f071a13743a7816c8f8712243e1893d089e15ca3e1c70312aa145c24484cf089e4532381c11f0e03180464d4489871e0e2c3e1870112aa1b34426893d023e12244a78703121e50b48d8916519361d247e588d511e2180c3e28793054222dc248948706e2199c44d906705f214dc696806521d24ce498081cc909b1f0c4268179121d21363e1870112aa1454267886110d64d7a380c7c30e021bf4487894f11b2213449e48d9a85a12e43a487c5185521363e1884d10c305d442e484d88b21f0c380890f0a2e133c19c883d995a1e4c7e5835b1402422408b889311e1194e1ad86528f8705e441e4489871612e424487c2907b20f446c8c6b02ea218419d84cf0a5633b4426845917fe31b63c9884698d7236461dc175108123d60ca839111c1236636584cf071e0e3428483470f7e1e3439c8793102e1d1c8e08c250db6422407b864511b223d408f8cad1fa2240247ad2f902da0d6c48948d981ee30ec97c88d921f223d261dc13d02760e2c79983d91b0520f6365838f071a20f42848347189230ea3e1c38f071a12e43c687c3185530ee38083470a121b2c1c7838d0f7e205c627839111f920f6370883d02ea30ea41ec517099e05d41ad833b19da28044268117023a43dc349883c98d31a4c87b4c6790c231662848c5898cb174c80a4c5ba4da2182424c3911091316619d86cb18a70e3c1c68c498f7e529a622c179122531062848505109130ee420870110c11e462f087908f93145c37e8534891312243e4943c986705d44264c2b871e0e2c08f848a9847113c1c68c19071e1b2c3c6850509fa) (ReplayFast.packedGroup 6 0x21ae2808523203249e2431c73b1f8121763a2908690b74dd453747d586ba0d5c5b347d18da641b2001c719000519ce31b86730a771f543e84003800614ea0dec00303791926001864882ff000c0bf40078006001a38cc0030e311c36001870c8fa7000c3e947d180061f423f4c0030fd11c5e001871690a7070c2bf80d90415213626a87c8836f3f3c36581b721391c3e19d835906f21e5436585e3042206dc387443387ee10ca424d019288d21161c884d709c51d863b089d690830d0488148218a0627623f2c75b16c91d863cf899a83f31d840fc47cf9356309458447cb838634bc0608cf08f8f045c333949d1569137625f850109b91ef62d086348f735274a1586b48f6b1f5c7ee94488ec7030469c425b8e8e1d2438a878304b51d3e30280cb210e4104256471ba74e4222389c44922dd1a0e1a781970542216a33cc6a7059119ae10d936f0afe17e406084ac826b0b9c07881348a73181c41844dd8e361e7a25dc2910fca341a09ac065026912c62218806860b0a4418240c38096030c075c73b1f9e03aa248c3650886032c3d340eb80060d1c28491c102b6313c07580272375109e1508eb483731f940dc438f8cce52721c5c3131bd905de3a388291ffa4be43338117293904de08b91c88007000c09b85030a720e2c38985210d960c343ed87dd27b23f2c39d811702ee243c08f8c25211224f446a88f1071b1a4ca4e438b826e0e2c365838d084e24f429c81370006140c248438d896a04da1c5c137096a000c1c6838f026e140c26e8723101a000c1c6838f026e140c3de8821071612c43228fd90cd61f7429c8863129e12ec49283910d050e2e00181370a0619ac3ee838d071e13743a1853901ee0e2c7da8805097e218c4a744b1800604dc281838d071e13743a784b106720cfc1a3890f11aa43e484488f0896312bc001838d071e04dc28187bd104219e42e992f30ec624c41c8913f124a1164258893c8ec7000c09b85030cd61f745ef4679800604dc281838d071e13743a1815b012212bc271866b0fba148c21c87bd104241ac33c92f30d072f7c4984679800604dc281838d071e13743a1815b0cd61f7429184050cf223f4341836111c243e423188c28d07000c09b8503071a0e3c26e874302b204f4426467980060e341c781370a06312229cc1370a72000c281838f071a25543658347071613743de866b0e2603dc3a188210fba12bc0ad8fd90dba148c04890af0c8a174c21c9095126905de1bb800302a605dc0bd4539826e000c281838f071a4af407044ed8cc243e2183c6830cf2051a09bc177060e2414001813712964d7c3c98fc302ee04dc420430782ee04dc4a586cd00060e3c1c683071256141c27684dd0e721d3c8438c25150a22bc466803711290e2e001838f071a2362183c177026e252c300853907160e34924882d0e3e0c1a29cc177026e0da44a544ed82ee04dc3da894a826f05dc09b894687cb0dcc34586fa8757117c65b430787222474220842e83ef27ec84f413782ee04dc4828c59000504de00185090d9605dc1c7838b071a07dc4a187bb0dfe24dc3df87cf0f1a1ce438f87470aea315c843809111d622bc9a7868121b604dc44184eb0bf222542178a85087224ac862842084df18141b2826e83ef000c28486cb071e0e349318177060e191432688cd00060eac8e080f721f223ac2ba80910d3e0d1c28486dd0ba60f943b187d7189e22544959453202a414c1c8818d115e21cc48e81ed00e206cc0fb43e58d96000c284838d071e13721d5c17700060d1c284873f0e861eac41186dd0bc224ac1c8891d098221aa183c0030a120d1c36d8817071a0e3c36587be80070f940bb84ed12860c1c001884882231c2c37b400387ca05dc3dc894b0a32214c0a685110da2116427d8307095e000c34992b3022e2114482835b14020cec4a34003908a0f940bb84ed128623ac18384c1123a214c48280030f8e0e4432287cb128d000e0bb83e5120a13b44a188eb023a0c1c260891d0f72252c28c8853029a1444368845909f612bc00185390716043c08888cd10ba06241d584a32472199c02c80650ebe22a46bf8edf1bfe0984650485d8a3200441ff903121ee0e4c40447cb8f9627e2424c4b9126d1ee61f2817709da250c18387b9098221223dcc3e502ee1ee4495484582ee0f940b988528f6b0e3c1c686cd0f7d195e1a9948489db0f940bb8947071e1b2c276892b12921c8c3a78853211223ac0b98195120a1a7446644ed89da0f940bb8853060e12bc0b991c3120a0c4c18b8351119a1ed406588af108a252c32b8937096e21261c8891c908b0d6ca198d410f251ed60bb83e510a613b48e18351119a05cc482835b02de3f2c47944ed82ee0f9442984ed06b60f940bb87b51256214c08888cd060e12bca1991b10f2624dc7e58fc3210e22bc32b8841a4da252a32bc4590a220534368867f17c6146465384a300ce13ec304860b0cad1ed60bb83e5128e17843da483d843e087490847b587ca05dc4a3850510a60444466840797ca4e521f2c407060e12f44228849087621743da85e107c91ed620388aa8923110c3da88410bf2329c45b4407880e0c1c44d849112aa12bc25a893d10c61164913851911aa0cd441e4491880e05cc248890e91370c1c2038427897e253a203c427080e0c1a3dac3830f6a24b242bc64d13f1)) (q (ReplayFast.packedGroup 6 0x2acc25f8aeb0fb61f747e78b5717c22f0a5abcfcf252e0d2c8008b5695672acc65bcc4b046225ea5e1c4bf09fe1d64a2687db0fba3f3c93c897f266a25ba5abc21b06da350401b89a295d7111c2924ab386960db45f3821b0fb61f748008d4113c91dae0c792848dbf0474371423f868a17a43658a8501361ce439f86df0f0e1dac11f4a4f897a2d5a495cc2514bd16fe5e1902121162d722bdc5bf0af624ac6778aef08861eec57594470fb61f747e58fcf149e42245614a4f8f762bac1b786930c9e2bb494b84b11566293c1a48cb719cd33be49484db08861814352492ba4ca24ac6004ce3a88e4abc3ed4cd3956630944c44c49989214822dfc4470b7d32ae25f897a94af406c5f345bf8b7e15ec65584ff0a461f747e787db1f96295c0b9908919de2b2a52bc57b0f763f3c1b5817314ae334c27f8c0119ee2c0a52bc36b062a0d2c6f68a5699a70a846f68b0314ae218c4c945bf995613fc29187db1f96338c2df84af09fe148c3ed8cd30a32193c3498cfb8bf233e680f8fcb07f210bc1ce84a30952114c08b87bf061a05b2669c4bf19a5338e65584ff0a461f747e787db1f9615ec671817319e313fc678908919df2f844c14ce38af632ac67784ff0a461f747e78cf902e61a4c327857b19b6338c6734cf98d2652740b98cda99df146c3828173291233ba2dfc4bf0b7d33be27f85230fba3f3c67b8cef132133de5f088411301312625e8c4899eb40e4a034cf1a89a2b2a677d3d71575336629287dd0e763362675c065025d333e1f084a289e7333c2798df704c637ba673c36f18824724672c5931a09069633181130349338e1a4836f196e04b462082a1039618442e7918519bf05449fc8a4c99bb17842f28a7299b713fc5cc93d717c22aea66cd3d7150a291a66bc11300392c2658484a294af295c616899299a713fc29187db1f86334c3a792911601334e3028c011601333e78b8eeb04c238424a4cbc519522f0a2b5c33706762a5200cc56b003124ee028893a91af140c46b48d98c52252215dc33f05750b0616088d8982b0dac60a4ccd866e459a173c2e72739331e10d857e92a74bec4a942c586e20b122abc3710aad1fc61a387f090cf0ce443340878642021a419c34f106532a62809424920b24148434ca1897e0d6ca514675897e3182339c3391061179e281833918c1176608091068af7110c23d86751952331c4958ccd06b6148c3ed87dd0fce3f2c7e78723211250cc6679417279615ec650869f244e2aec44f8ab3272a41e42ec85e70ce5328633a8ca9198e24ac6668ccf06b6148c3f38723286632849ef8aba9943148c3f3872306b6446c9ef8aff19422952668c5e12729333e49585230fce1c8c4238b02999b24ac29187e70e4620344238990998f32a433a8ad115b6331627f8c0099530c1433a8ca909fe49945c3475b9402028233ac67506b6331449585230fb61f9c7e5872302da045c3ad9433198e211c56590ed1575331e423851b0eea2b2a662c3050ce92afe10e821f080119d69e8867515a2148c3ed8fcb21122afc8458ad90a361c2c881884106022abc0b6811721d933068448b428ceb4f4465445dd812231ba2ebc5e524a914ee31b85dd0bae14ec33a4cb7832e419c0e58c54995713fc654c25f0a45329654189c11a262e1a650c337193132761a78862993312fca224933852e24ca647c525068e4e2c3ee4819866e2062645c5e1155532161ee8bc499034b942db4c7d898e43da431cfcf10c500be2c584a2805b00c401791a1005931e67818ee903d2362a431d23d10c5315662a861098e3189c7cb48af915e39ea16ac2d5273131ae25e84bf15c1319e85c824c98b7171c8614c598ace0b3a62ac21f19ad16fe8448ac88177086c05d821b0b7e07142a68eed118d0a0e69c81cf0505314e25f8bc0989342245ab4c4580be40ca620c6930d6930ee3688d269867157c9984c2b87fe023a47cd10d11f1193e28c864e98470fd42b190a4983751345b04be59dea3cf40f58ee097bf065c8d08fee97332e644c748f991f2184202ec05900ba48e25ccc9910f3e2602584c1df0949283e12989350bdd28060958a0e9213082c4848202900314644009025276d27ee99e825293f3362ca358f4e93374734251495584360d2c9219014929f14f4757494b86da086c1a59015126a0fa42f749498c3a189c7c94947829e405a4a1d20d04a124f60cb8cc31fdd24de7208d9502763a1249ac2530ad60932498c7d10bd924b60e7812d225924ae28084ff15d90aee14f8101057524a612f8382924b00cc1fa4921825a04ac46345958b2a16241fa46f390121bca489c6eb1225247622c84a300ce43da489c23b1011243e34982fa921315942da49059f9631b2480c03320e123f60a79258918f231c054801c91f3087c129487f8da2086c43f48f39b023b840f48ef491e3032c9e148eb8b9a4e0a470c12d0256007246eccc3049917b62f685eb028d231e463801c8d1b1a5434690b691b301448a248d596322e6494b8b9a8b4f169c2d6814685b30b6427d48cda58608ea463d0b92291117e22f8642816f005c2309210814f029c05b48c3849a09442af920a916f118c59848af827638f205bc0b7003922ae153801c915303cc918489b8c0a12b234dc37124f9190617486410d3522562a09160842f0f744bb417f842e05fa439c7170fa5) (q (ReplayFast.packedGroup 6 0x329c28c84590a2213242a184790946043c8df86c8821b25242bd8b290b7e2f0c169810d0f122a5c19b85508f130b4c5948bc30b7e25243c4922712651e261698b29178615ec4a485bf021a0d6c1be87931f9633346aa410d86b604345e28789152d04360868a5f19824d322a8c35b18e62d82086c68706e205341a885570542438c8d9892d220a051c09585510ade043400e82c904420b0252fcb2b0eb631b24a4c57b165216fc4a48ca70c1233ea4a4c57b16522f0c169821b01620d4c12985d31ada0d6c6178b5f12920cd46078b2b05323fbc51b494996be4dd45e24933866e0cd452f45bf85a62f0c62985bf0af6146c6b789491a1a15ac549893306662d726b7c35d1ade0cec6548c7316b935be5e08d2316bd24ce2218932965b0d6c5964c5397862ca41698d6f0ad6110c1698c53178535be2bd8d6d829a32dc0288fe7188133063ad879298a7508c6294bc38af60b4c2df8d6d16522f0c6608fcb0fb64f441c14bc39a8e05345e14d6d8b7e0b4c5c18d6d14f21e8c5c24d6d965202c41a985bf05a62e0c25f8d6d168604741b0944d09fa4b6c3714d6d8b7e0b4c2bd851b0eea23549e89403170d35ae9e8944d16853186643908e91af0ce4281835b11ae31826acc337067225d2549ca93152a29b41ab8ca89a8f2e142588a7899c73f3c1ee4b2d888632624a4cb8706b62522594d18d0b7f0b4c2df88cb02e61eec4e993f107061f6c3ee8fcb0e7642242318b61165a0d2415088151789232e0b993f118011e8e3ac901907b916fe0b9844319c60b4c2bd93f10a461f6c3ee8fcb211216fc4d48b5d29362c1c1a487a314da12c45af47a3a0022d7a2dfcfcf0e7616fc3d18037119625d425889d091974fc401b948906921cec28d87051a8e193c1c69439119604b40488a4d23091e8e7e793f10f4626643cf89d08f473f3ca4d8b2b0fae1e8c52f45bfa7e216fc59483dd006e2a4a671c44305a605cc671948f139d35568448a6c9a932c1c23189a89653273c6128b28925724ac4ba4d479f9e2a544ba8a93252e32cc52f4c538a4614942808c52985b351c4358c2d1361351e8678a7296af21ac5ab89e29a83265c5f08b169a772d2c4208b049a6f4c9453548eb833a08323f6c8eb0fda1002693c73b01c1348603e80e69a3317e43274d0d8e164a743048cfb02f534260e192a705ee045c7f888c49a070dc48594cfb86a602c47fc85ef19ef0d4c10d80b1126932de10d8874978714dc6204aa986e205341a9821b016221d47fc88d5196e16ea3f6c22304fd042608781090fcf0334067801c85a72f9c5e187ed0fb63f2c84487e70e461f747e784ff05a63344a438cf714e50b4e3f682d30fb63f2c8448cfb14d6111c2f287dd0f5e2aa2680c0cf038a0a0267dcbc319ef1f743d7857b01620d4c7fc85d319df111c554c4ff24a91fb65f387ed06b62f0c2bd87db0fce3f2c3918fb302de50cc08b80c111aa2aa434392a72366512449389ea955315ec5e187ed05a62aa2673c1c3223a15fa554c35b0fb63f2c0b780c111aa1f747e784ff0a361c2c845875b1551337e0e1807d26a532de43488ab819a033c45547ed97860b4c2bd87ed198a2f9c3ed868709fe1324913844318822f645cd851919f6329a620c353043602c443488751ff224d492085ef0b8e4dba5ecc86b1082296a3f6cbc305a615ec28d870b21162f9c3ee8fcf198a1fb2554caa90cea32a419b8aaa95532f6493c8aa891ab0dc40a68353043602c498387d1126a15f23f6c371029a2e6c46a92791506086c3f682c110e91d6e1b885111f963f0c6a08811062e08840e781890eb605925e1c2d323192bae42389b091af0ce446b8cac85a705cc169414b81ee052a559c29528bd21e63ed87dd1f961cec8448c25150a2962318cc25150a299a169c2d310f215ec3dd863113ce13fc6168be715561f7401b873b184a2cfa318c36d0c622bac1928be70fb63f2c6f69089136118c61b68ab31f9635048448325043637b45e1423d852a08f229dc6671ff90b4e43c857b09fe0b4c662853b0c6231023dec2950f7918c61b689e712fa278c845864f0bca12fc2238be70bf218c43ed82951f961f2c4b3453b89fe15ec29d8c40991f111ca494c4193624d644f1453b8696279c3278be70bf21f6c80f84ad018234e44a581cf10be061c43f80ef14010b4e43c857b198a0b4c29d84ff16ae12fca268bc3985a29ca29dc4ff0a762d5c25f85210fba1cec5428aab14ce1b44327838d18820d24150806504ea337c5164b57985a2a9a169c57b05a613fc29d80370b032cf49ac8b0c85a700dc16984bf167a14ee9e38be685a70b4c27f847b0a421f6c3ee87e10fbe407c39d87ff0e3a309459e8b3f11a20fe421d866b0c9e284c2fc85a1085e4efc358862d0b0214ea43cc8790af6312c3dd8b5715663f2c8448bc3266a08c44bf4bc3846225ba5abc7bb06da086c01b8aeb1082268a575cd4115671f6c5f3495b823a0d842ec48798af62acc575887912b612fc368836d09fe1d64a2687dd1f9e49e494b896f12da1784845864f05420d24022929892b712fc2238c8e90f321e41a587dd200200dc27f84bf289a21e43ee8fcf252e1f843ff87db1f960db44ca843b07121f2c2f0864f12b617e42d0862c95d732dc36884ff0696086c22185230fb61f747e590010bc221048448045133e30544d74ab38af6) (ReplayFast.packedGroup 6 0x177660e8121185d175e0b98b7e8a6f2744259899889ff0c5c2bf44df866a0de2223c1010e79097e1a59196846319740b24217991e043410b823109fe4e1427f8be70fba3f3c6689487153908c62238231042e1e3408684ff270a02c41a984ff17ce1f6c3ee8fcb1f9e097c29b8cfb1ff218242e993950fca1b441b9868111aa033c26f453799a22bd2118c217021a14dc27f9385066e13fc118857b86b619d2118c231179914de29b8217021a37e427f8d6d153a328454d45378a6e085c27f938489bf41cc26f821b06a602c465b80cd02ca00ec4a3801c8a6f111c10b878d021a13fc6478353029a0ddc368851b0e1614dc2bd821b19f621fc30491390c82510a29bcd070a6e2f322bdcaf506b632a45794537897e23c2241c92713ed111e10b8377231910ee97f86110b261ad2169cc5714d5085e21d821705a646340868447096a13fc29087dd0f5e14dc2418301286114de2f285dd1851120e8818a808877085c169848302e610ea296c36f0f964c6a21dc78d06de10ec28ec6ff28e110ee27f84b50a421f6c7e5943118ae0c0428e852d087630b2296c4ff096a14843f087ff0fba1cec3ed8fcb06de52243e5852d150a10ec2f2886b16ae1ef44b3452d89fe50c418084b50a421f7c38e87dd0e76440c4be8aa713ee05642d080f70f521ac228ec4ff28620c0419784b50a421f7439d852d22062a1452a448385a604340b98be70fba1cec7e78483150a49e44ec448392ee312c54e421789060b4c10b817309fe12d429087dd0f5e110c5ec85d71501120e08682d3042e05cc223ca7b0bca2f9c3ee87af19dd085e28d817b05a6085a186c1ef1d95085e086878d042e13fca188301096a14843ed830d289a407c22383f908761efc61686ff0d02436c2fc842f09063da2223c10d0f1a085c27f9431060217d425a85210fc21ffc3ee873b0fb63f2c1b785370af610ec223851d220625f42f287bd12ce1f2c7b0444789fe312c318421789fe2f9c3ee873b1f9e111c5f082168af713fc2908879087651342bd453789fe12d429087dd1f9e10ec1978cd91731111e31889d885a7111c88d82d3088e46340b985368ec345dc6404537806e1d840868932888f0b4c08684470a6e13fc25a944d1a7514de27f843b14bd111e169844702e614dc27f84b50a421f7439d87db1f9650c4a2692cf060203044a5809102b6440c4d84537821a05cc27f8be70fb61f747e5873b21121f3a223c17305a613fc0868447096a14843ef87370a6d1d8627f84b50a421f747e787db1f960cbc6784537896a0cbca268a9313060404556444797ce1f6c7e590870f8d0b4e3c686d10a361d84169803725c23f9a169c761223646340b9876105a61e3459484ff096a14843ef871d0fba50c41978301088e14b68818990888f1cec150834f10c6056457f80f721f20b1c322819725162822169c7610f1a2ca40b9948917ce13fc08687dd1f9e1f5416984bf27fa04343ee82d3097e1e341b981172392199c22342d385a6275a223c7dd1f9e1f543ef871d0e760a841a784ff0a6e218c16986ad088e14b43228949147914de27f85370d5a111c29686450d9e258a3eac98b17c22bd23b0c841188204343b087d509fe12d429087dd1f9e1cec59a47d589fe295c45b476190821e3408687610f1a13fc25a85210fb63f2c10d834b06e64b3c060827d1296073c0c3885f054e21fa3b0c34b28da13fc5f387dd0e763f3c3ea843b0ec22c4ca4d8b328ec30d2ca36876113b12106086892d02e62d9c27f8841065e2aba420c4ff065e210456c4bcf81ee2a4a5b3cad304bf097c5f3492d8f1a04344964b359a82118c9b489be925b13fc4968b6716522cd25b3c4b50a421f7c39b832f15262abc0808984966b10ec27f84b50a420cbc3ee8fcf19b524b64968be696530d2ca36492d89fe1f6c3ee8fcb0e7622dc1a5946d08761f5425f908712592c4e27f8c4b0ec122de4dc8c2516251f5645b89d68f1b1e346608b2909fe043459a8d57270a2a7c19b87d518e62d9a59ac78d19822ca427f810d1aae2cd49c284ff153e0cdc1ad8675032a2f3a59ac10d1652330427f9385166a0d6c6864d5789fe4e146ab4d6da05e14826abc0b106b634346378b349aab02c40cb8fef2342087432e80750392499a686cc8f2865331619283170595330659484ff1861323e3cd87b317cd31b608f814898a710146ab4c2f8ce249c25e1d49d0d6a43a403290c9258d2d860e89496965304343c68cc502e62e3c27f94310602440c5cd4a93896a4d6a52fd49316891f1e8448ac48f1b146c3c687c702f525260cb893d28fe0b323e3c4ff021a1f1c4a494310602440c4f3494989fe1f1c25a85210fba3f3c5f0873b184a2a144a484ff065d14b614785a11dea3bdc2968ef88f8f276c5f387dd1f9e2f845e8478d821a146c0bd87c709fe12d429087dd0fb6407c7e184470f191f1e27f87c7088e2f9ca4c87db13163f2c844933513551f1e49987c717ce4cd43ed47c789fe111c5f394990fb61f747e5873b20ee4be461287c68f1b1b341fc86011ffa10bc241878c92932cfc5818037155524ce27f8c8f16ca312c4d5492d956a4f5c4c54789a2fe0bea2dfc07701cd14764bd851d13c515ee4d8886b12dd15461b494308a6f263c4eb832f86ca50c2169c73b116e32745e6410f8a6e0cbc419410d8b7e2ca42bd810d0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170687c864505420d242b7919111660dbc5838af5023e4b3c06080c90e2e170435a91c9093a019487492c715ea352c3fb894915c6135c45845c18cce0a24247848d0d5217041d284550b3b16743e94b078a1e1b441c6864f140204b427b8b0725fa24b2628c8150f4625aa2ebc11f097e175a625d2b52111310627b864e985f2b2c3d18a48985b02648264547832a4b348c6426d8a8e4c9a0ddc1bb04d930a6771919b1b092116287873b1f9e47042ba8fd925e603dc04886450ba621142104121824219bc2464c1d833e4fca27bc43b0b9e3052113c4f7044d306e308859109452f9e1ee896a97b312d425e839115b92f062818d26976b08748a44b99897a0e445d84b678a02140c4d04b5d81ee3242560c66125051e061c88ac084bb143c3f8425b823a096c0b4826104ba1e02518d3a9202116be0e183710d024f849d292a725460bdc2a680cd019e03c42d78a3100392d5e1148f29201e4c7a59ac5190992329c33f860b123a003a447c509111d2cae1b29244845f0a7c19e8795045e1dec93d4b1389ca09fa117c6cb0f261e543c38fcf045d2c1e886853d20211da61a086cb0ed12bbe1ad90650f261e547e5816f018605b20b8c605019609b40b881b124bd2486434892117c5012e0b6816f018a012c0754aeda0d623961cb88e4836f06dc3ca4139801a002409c4ae780be417c06b4ac39b2e4f941df8d8c954f00f41cd472580161c92499c07b00ee00721efc93307be2f1a536d2e716ed29ae18f821f108518be3178ad5051e28920c1c28f0305297e004811494af49945ca4a33819a4aea504c0ab1259085e0808217028927de2258eb6939f0a8441585b72232162435a473388b230ea15ccafd16da06cc52142178572085c39946bb8fca051a15dc10121121c6c35d87470d460aea4ccc0d91313300c10142bb8ef60aea4a5c1331cf5122e26c848a9293112c690493d84464032499c4b709722e9a496c42107320ff400e492ba5d60de231ac59f088218d2481c37119cd0bfe89182fe91e30c74465c325054a15f245bc18f1439226e30182911e591ede302843d0bc2141425687b70f5e495243cc89b207a4da2324c0cb113517f61b990672392339437d45fb8bfa17ec3244679834619e42b743ab90120eaa317c2990522281a0c1c5a10c5d06060c081830f0d21de30091428f870fe430087c290d7180c8a14841826639a23f2c371038606fc9b947e38a1611e23ead377108d1afe1a386be8d4f065c7f7893d0d4e468239ec73d07591f3e28385e501362a1490b840a8f970a2437d42cf85420b3a3e3c507281518be317840518a11e362998f3c8643217c004821b0642217c97d924a8e7b130c2c8903905011c9600480d0848b09148d0463192860c9462c45e7822e1a4c42545dd829a0d4c43f456b8dfa1f8a27ec67f10ed111e08b884a86af0bac644431b823e0ae62238c24842f136439241958a6e065410b810d06360d5c1a885dd096a35ac1ad82b9289a31cc97184fd0ad603dca4242b985722d7a2eecbb716b22dfc2bdc35b067631ca1abc35727e20c6c0ca821713de1f6c7e584b5285a35aa1abd3f10636065410b810d176e2d646308b7e86370c6c29b947503710c6e0ca8217021a0d5c2bd85dd024212d418d84d90a0218c45e045dd96be140418d457b976e2d645da850126b10d5e0b98217032a4fc439e810d06ae0c6e4f787db1f9612d42ee831b1ad60cec2bd435796b2272c5da8b7f097e0d5c2f3473da7e2043410b81950e7a12d4a2693f113de1f747e7873b16be26a45ae92f3065e15d42e98ac3012240543d18a6c8e7b2d649ac8bb48baf18c426c944c8a6f14dc0ca810d042e175c25a873d02e646c46b5473d960e51e459545d7976e2d645928341023a23ec2eb4537832a085c08693f10a6e12d44f787dd0e7651346a44537976e2d644e5895b16490a0e2809394832b14dc14181950e7a085c086878d096a1f1c6a3867528591f1e29b911b05051e365db8b7f19422ed233acfcb0fb6529229bc283042e04340b987c70f1a043410b82830f8e05cc4f787db1f9617744f787dd1f9e1f6c7e58283042e50b429b8c410ce91f1e0b98bb716fe2c943d4c50106b6321ca19478d8a024f448d88b2a8e7b05cc141467587ba29e2141c28323191776a168b848a6f50b41978ad0863750b45c14283a7e2043410b81b9050627bc3ee8fcf063614dc4e883dd065e25d401b89888a6f0a841a489ef0fba1cec3ed8fcb0372085c0868815023e50c4197830115da056401b852d01ee2a5451b92c7052a43a472b431ba7e2043410b81b9050627bc3ee8fcf0e7650c4197830119a60c6c612815b165602441ee86dd18ca24aa18dc1b9042e274429b83dd139e2ca44ba4283a7e22edc4e58903164a0d2415088150fba1d642908bb5095e1bfc3408950837306e410b810d17720a0c5c384b5178a40bc34c4283821a085c0dc8bb9050612d45e2850118350a0e086821703722ee45e2850113de1f747e78c85152e0d2c28089ef0fba3f3c3ed8fcb096a047c388832f04820c0457780c10dba174c800831b0506274a25dc4b506c619c42ee84d90ced06e610b810d037214043818bb68373154410b810d176e0da44658b7f067612ec0dc925b18e62b9c14c8a8f16b24dc4519465d8e721cec3a18fc30fba208c948932f0a4518c61b0866f0e55) (ReplayFast.packedGroup 6 0x1afca1090a0871b0abc086819f069216fc150838d26a2147a2dfc19f07222b0407b85bf0a0219744b7883912e5197628083470cb916fe4be8a731516140c41c4557833e438c157810d0b7e155c1c88ac10f4603dc2818a290e721cec7e587dd189116fe0cf90e3055e04342df85578aae1a1c1c681470daa2f9a2dfc391096230042819413136212f42248c4a8a3f198465a438d8d0e0a841a4882b099241a20cfc19f03290d5e0998de6833f0abc086819f0a364b3446d817a834b112c2df419fa59a146c2a982af021a05ec0cf838d0a3e0a841b68349034a070c162919d1a5e30741ab8123819e048a0d2c2a106da0d24052940f17861bac345869124ee02ac526801d034a320a28fc51b0e090e361508349014a1c14327838d1836182450088e0833f146c966817b055e04340cf851f0ac30e449f6451f8aa61c141cb85610a3e2232052c221019a0ff4052808e83a7033c465419fa59a0abc086851b02f60db444f81331bce1c140e988b5130206940cf81c504f62ad245aca331a020e6400e48b1819e2c0a0e9c39703a51c864ec8c571361074e28d92cd02f60abc086834906da227c382898114660e4426b85bd0e4232d41cc8987116a074c6a247218266379c157810d0a364b340bd836d0a1e191432d87212802036406f80e516062334496472192421c8429087db0fba3f2c7e78fd9147a315c50f489f8a364b340bd82af021a0db41a4850f0aa611643828c1b1162223428f8541034a30740cf8a49064e071465183fd1875147e60d851e911b306c1b6834911d630bc06c807501be021c44f8ca3003a223452448b1855e043428d92cd02f61c141cb856198362ae49f78b06833f067c10282030ac203644584bc385420d245e14c41a1d24b1a617c34906ea23ac626820b038a021c61782a51a8a15345194c2f98360dd464183310d1209d4a574ab986ea1bac3448ab89837182c34794ae97cf0a841b683490d6a52740e881cf0256320c0558a4c97b335840fa8e70960f1534a574b03a4460a040e984e495ff0a84681805105912b3603a81c500d52b2e99187dc956b2ad400e4ac9877a3dd255ec4e124ad2ae62728c8c861b0c347914ab58156227a475c07911d52ac6140827d0b0e1392457c8af1b152abe4158cb49163325410088b0861b0c346d04aad9d0a121c7b54a49864a30742724a4781724f32514c3430a060562500d30b034a28a24c0c54d08b626024c3c325054a153413f4981a02650a42a6492192ce12c44ab48db86924c6a466c3e925a922ce10d834f25bd22c6661827c913f08848a4412982523a4a086c10d037a21ae25a83cc90c7446c0bd482186a2470a33bc793124d151e2248b7a871f4f6408b8bd1289a19dc1c78b64821b06f42a3810d02e6170449447b78a0624a23d1c9e712fe25044e4410d8a8e06f43d184910219197632e8158821b0f348f9810d25262e623d1c10d02e61e8c05a8319021a14641b284590a1e233441084af01961eda410c4590a320e5c4048c1b295d1ede33a816e8f4704343dd836508b2143c3d187b7019614040b792b10e8e12bc35f8caa8f6f1e8c065836502de338c3a347a39252140c460897c8eb3409458445c18a0220822a7c6030a9d14de2f1834510d513de06587b687a34b942da43cd8cea421a092c3610a0214849ec92b10fba049439d80eb010215d2180c0b501cd06f60de84f706020f3455a84b5157614044f78551289a1f7455e8aad1f9e0f745948a46879b06f418084f70f762af420a8aba837b0c0455c84bf0a6e100c27b889f037a2ad408f8abb0a021d643d182410fba1cec0b98981238215d406483a1818a22c20dec301157212fc29b84f7157614043ac87a3289a1f743f08a47155a1cec7e787ab069602d40b98981238244449798fd901ee174c2ed85d50c8e0e44500825315620e648f490b90892167c1e683d103c204b40e483a1027606f472744f786022abc1ad84f7156a50c42808aba89ef0c0427b8aaf0b822af455d87818a0230c22e0c3010a6e235c4c0835b1576140419d925b11b631cc523816f155a030449044f786022abc1ad8ab919522aea180c3010a8e0654a3a817309ee2f6425e819502e6261c1a48a4911661704431874702ee42243c048b3897a06541a488b30f020a840bb8fcf102a2f9a524c39115c922ce25e90890e8e143c3f885c089ef261c280852109ee1f743ed834906d60a846598ded132513de28085210fba51341a488b309ed261e581948f132113de280944d0a4213dc5248fe90fb917061c8898689ef2644a3c89828603151c180819509ee0e4463544f782e6263c2818349289a148456487dd19662bfa180c51b06021c14a448173097e13dc281944d18022b3227bc9831a46264a180c195097e05cc1a486d109ee14043ac944d0fba170405a83191596218c1808c4113150c063ac87df0e6e1f747e7850128620c0436d8645179e43e2565c173069222ce43189828b831d643ee84bf0a0251341a48c2f0542314227bc19502e612fc20189910a0651342908acb0fb61f747e5873b0b8208a405a83190a0622cc36884f70c9e2bd4a1892cf06020324062815902b622c607c80ff0fef1c348dc45c1897e06540b9851b1322140c29087df0e3a1f7439d87db0f823f2ca268acb14aa0d0ca1c81590122025c04980f701f217023e9c59f1f0d)) (q (ReplayFast.packedGroup 6 0x76632b810911a9051619a8b2c822312fc0a285190046146c1e68ad906ea1dd438d8667022105160118b8d121612fc09281950bae0514221922d0fb61f843ef8fcb0ffe1cdc38e92cf1526030406280c901ee03ec08188d50e32470c54085fb062e15fc51341458046047c25f8125032a2b641b286e301ee324444f8a80824f1dd45b74125a31a008e259819502e6008c1a580b503a60494687812716ce16040709001133e4d644ca4127804612cc0ca80b504360d2c12985d3024e14041a09308824f12cc0ca8173004621ac05a812506320d2c1b786d104360cc414e84431362278ca23934b0fb504961b789290c162d82011c19f02e6008c3dd812716ce05140e689ef024a1f74671896c839b067c2588a60824b12cc0ca8023024e05cc0cf8145068e2d9c37f867d096a27bc3ee8fcf07ba1b7436d887d0ba619140928c5d072e29640ec8ecd028d0516259812702e6067c5b380230f761bfc2218b33023e3494586946d21b61a0418a86090a860512093c023024e14041a089110706140401186ff032a05cc25987db0fba3f2c7e783dd0dba1b6c2e98645211231744b7946d0d020c540a2cecd0d8a158c0e641278f7605cc259886b06462762011c443032a008c0cf817316ce100c0a283a1288e1f747e783dd12da049c1c643a1833e12c4532438d868e067c2598195097e511c3ee8fcf0fae1b7436d887d14c2174c3228125183631741cb8a59028e0aa41ed4127868e067c25a89ef100e1f6c3ee887d1f961cec4c08127259e0e842ba4145832a008c0cf817316ce268459e8a67097e511ca2687dd0fc22c3439d87ff028a2ccc32783910bf22c842cf85bf0e2505160b989a116ce511c3ee873b2872024c3ef871d0fc21ffc3ed8fcb097e12cca268b0d0686260407c80ff11a24b3c09380c10e1a200c0a28a1309fe14b20a2c4bf0f7a16842ef93bf0d6218dc32a4023888605cc01185010a464f1c424402380461464259817306de21ac4be89e3097e511c3ed87e10fbe3f2c3ff871d211226c4349882b1a122482011c1730046170429187dd0e76118c58389d8804712cc0b9843f062e12d449185250fb61f843ef88491f961ffc39b871d10b225f44f1838d023e4b3c06080c501922bbc0a2857f004603ec49087190bf70a5494585a10bf618ca21fc4b3032a067c0b984b5124614943ed87df1f961cdc424838d0a5a2bbc4908071087d2126424880712f510fe21f89c7180627da415c5a1105524a610d834b202a0c6449844b3821a12cc0de817316ce24a2259c17309662ad4581898f0f7612444c5498f96062ad40b9898e960f13744eb498f8a02110c4248929131d2c0e4888ab5896605cc43589d9132205cc3dd89e3097e0f32435cbc108c512ce435850113de05cc491886b0a0212cc37f84b50fba3f3c1ee832f12d6513412f8982896721ac0b984b290d7248c0b9886b132110ce30284329093212494b44b38a02248c2598ab495df12d46364acd8b1a0bea352c3f70d491c6e38d8b4a904f03644134acb8bf222ea191c2af06462ca42d7897d12421c866018ab28647047c0ca84b508f626c439083610e921f141918ab98722271a55bc45d2585192618a9436891719248208b2a887f25f44d0818f12cd0c8e21f839f09160c8a55ac32f131d0926491855123622702057c50f014a02d480091110d7e092422e80af25564172421d29d0c12210a31cc92915b5121637584a688af0a44577442b8856032406287bf0e32121431c8456952f136c3524a758a0227f41c1498786ea261a25dc5650975048625c812094df07846144a098a1e2822524c3712541273e1a489ce8c8335343204541819e2b321d5c54107551f962a087e4916702b44594a29837a2ada086c2af021902a60548bb4943f0d4c2888164817709ec05d4641864a190205bc14f016d28064678eb681b7036c86949eb93d6370c11b8db893d73b246958f1c93032b2c290492d867a063c93d4917a66a205a466c5e31789232e39c873b1196509a188c29f0622315a465cfcb1f86245a45ac11711f5227e4608ad8824f03240938240911b24a40de486398022c6241cc297053227aa415c2950c6640ec35748119d123e3423f8f70847f084411f480587ba2e323e1cd3715050f468bb83d0827304e4a1a9045017d0e2e1c58cb289f30a248e4422789f2089a1b1c3630f85175e5c68b970bae2d2a3d1c5d3008a106a32ecc8b152d169e2d386c885a70b4c53d45bfa8fa18b228fcffd25f220443338cf489db017c96944bb83fa2ac20e9c6d106ea345c1a780b503a60c6443f41d3869e086c05a80a51166094c49a81d30039067e28d82af021a067c1c7c03710c50e364f189b10bae27620cfc195259a146c0bd82af021a067c1c6836d0a390e361a4819f071a0e3c25d8a9f155625fc25a88050a0251343ee8cb314e912ee1b484bb0a0215444bb865d01ee13b41c88a6f10722a1a25dca9d12fa140ca18438f871a067c1c784b113ce2f445cc850313de51343ee8b710e76147c276438f871a067c157810d071e4d440bb84ed17861cec7e780f70cce0f7451490e5023e27621c7c369055e04341b6838f0a020f744a083452862205c16b8391169d0e3e1c785030b8212ec4d8438f86d250c41c78557897a0e445d1451f81ee28a21c6c19f0aae0e34555897f0a02143c1c884590992) (q (ReplayFast.packedGroup 6 0x47484487470e921cec3c182e103620f343028ad907b744e45408a8507050f36743843d07050e865cd87070c021a1c64d811d16950e360478932865f008c5c984cf00462e4c5c6832f089e142c4268b9709720e445c2843d1e750e0e1c88b84865f1c0c5cd42b38abe456a10cc6d30daa051a0ddce4f1cae07a46b0410589aa113c45140fd921216f2063c313233d027e1f98235046e36d2041c50906761b2c4068f1f10ce2fc43c987950c9619442ea85e10eda060439d91c101fa041415987870106027c396870d04321fa406382910bfe06ea191c79306cd0c160118a710ce22a62169c023165e459458542839daa407477942498b0e2922120c35b25e107660ec8c0b1ea9076632287eb18163d5a0cfc02314fa4e7c58a41958a3212120a5c02314522be45748ac715f6141442b410d8046295c56a40d38046034a070c5e30bc229e2069c8b714e1008e0cf8023291e034a011c19501a6140c0ec80e101a6052c08680230e763f3c2ba83dd25e602446328a6883b3008c0a58b3e832b034c281814b0046235c43140d381a6052c5b380231802268a0a5c86b029612f40ec83410a020654069810d04920a0c22184b1186240a44b9824113690a0e1c8819484930654069802307222722120c5d3037107660ca80d3097a2ae20a5c6e50296246c0698023136619d484441cd9f863f2c366836925ea4be49488ffd030210aa0dcc0b52029052e372891b032a034c086802313ce143c28083410372276c26e852113ca1f6c3ee87df0d0e3f2c7e78737060a1b6c4b48645072247d40a589c883730d04280802301a6065408689ef0fba3f3c36e83dd0ba625fc05a90150491034e01181b9033e034c0ec84bd039a0904191850106ba0b4c92d828286470e4459042d3821a008c0dc819f01a607340ec84bd048202cc05285130cae04240c481a50f022c82141c39114b909061c88b2283b307341208ccd03b209040e680d3033e1e0453341d98482008c0dc80b3021a02940698513033e195c65b81d910d20c8c08481892482174c0e28283050214042fc8fc5161909060e6835b04810a0e0e680d3033e14843ee8fcf050651345864241839a034c0cf802329462cfa0e6c17301a6067c01181b9039a12f41c88b0e839b067c0b980d3004606e458c8391161e11242a440d381a60cd465687931f864c3c0698335195a1e6c3d9835b278a030447d8117066646c401181b9021a0734120839105a6293ca5242d389920e441b88687225240e417f4241804606e42218525097a0e445d241cd804606e40698335195a1e6c3d98391283e5292069c17305a60d0401181b901a612f40e68391096229da0e6c023037202cc08683230ba6110c81440d385a613741a082410a02008c0dc810d0a42034c3ed87dd0ba63f0c7e786db0c8a02cc22181cd065e0c8c40387c2865f146c01187090a2607649c4880514f5073616985010aa20732120c02303720434059824101a6174c2f18a7f06470d4c7fc42d3839a008c0dc839116f6151c1694241804606e425f8240839b05cc0e6802306462d34221850129250c8e01181cd0372144c08681d9150625041c88b7c860b0dc468441cd804605cc5cd41bd89a6169a086c1cd082a073408681bd060a140c4658462860b0c140868990860b04340e681bd032a0e4418283350d3a1e6c41887b3004622046574305832a05cc1c88acf08860b4e25e8548839b043401181bd039a21ac4c941cd821a008c0de819502e62b6c34e879b0f660e442218d0b15c904466798738821b12443db9265021a008c4f3410da4ca05cc18280230c0a18e42218a96815f23842534023833e044401180af14ea235c4d040238222008c08681950176437c057835b066651dc2218c9905a60c8c64f84b10f4e073441c8a59018219fc9d24323822206540078b3285a70e8459e40af8222008c086851b162e14040ca84b10706296c3ed87dd1f963f3c8448b050176265c7ec90012222191418a80af072e47a41c883db0b5e135a0afc11b019205aa086c10d02220c140de410d8222008c0868b170a022232092d05b09920fec9819124822304440924127914a115a088c1270f52044205dc3750a2602cc1a9865710d232dc10d8ff90212490413e80bb24dd04460ca8127066a0444007815f195a110c3cd87b30aae14920afd1b1024d05160af8330824f04440ca8127001f19fc28c814d0da2116482d84c909460fec1fe891d001e06242c893eb2385049e0938023028a0b4c2588a7a85a7008c28089ef0fb61f743ef8fcb1f9e1cdc19183dd032a044401182d30b5e27b45778071072229da191c50113de1f747e783dd065e292a0a2c12706820654059802306a60514248844315a6209481441458a0206544f787df0e6e144c5e78656824f04440ca82af00462e3425a83cd08862b6429287db0fbe3f2c39b93e9259e16bc0608a2711aa2a04577818f00e2124c2258b7a8223049c0888125028a0c8c1ad819501660d04280851306fa101c3cd85d30f66528c29184af08721084278851911f6045c253868f0d122bb2191c501032a008c28d877516925134120c4bd07222de20a2c127022204940a289fd032a158434c41458a02008c5c593bb023e0cbca26824115ae2d2406088d5096229fa093c4dd0223008c0888b97066a146c8d88333024e2f32088c1450221) (ReplayFast.packedGroup 6 0x1542431d1e324d9159e2b382c8839b13542f184bc812f14243eb8d3d0e4e205c04b80f903991ff63fe92f290b314f48e248579ce638dc09d8d86909f358473781411c3d012602180491c1d197632e85e511990ca64ba85e313a10b1e1948051058d213690986d686c7118c224836309a521260658a289073032c369482b86ea086c05d80b106a606546464825897e0a5c26a40ad869e0cc46518b53015a1fa2403c5e10e4d201646c90c70c4618ac7d34803851e10623f5c5e10885111e183828f088d06b60d6949e8fd30c548ba47e18bc614823efd26509611f7631b8c570d1902ee0e980ba8fb70dcc2a6927c87bf28a48d8842a8047008c1ef47d3804629b23e1c02326c518be011862e8573008c15c47bd804652a20f6c02303d91ede0118cbe8f67008c9c847a9804632c23d3c02318f51e6e0118f4a8f03008c811471b80462d8a38cc02311cd1c4e01188908e07008c52946f980462bea372c02317a51b8e0118bbc8db7008c4ef46d580462eea369c023158d1b3601189ac8d8b008c585469980462d6a347c02316a11a360118b468d13008c5b4467580462daa338c02316d919560118a988ca3008c5cf464b8046275231cc023176518de0118b888c6b008c5e3463380462f222ffc023179517ee0118b928bbf008c5c045d780462dda2e0c023172116fe01188c88b4f008c531458180462c9a2b0c023165d155e0118b148aa3008c59b454980462ce22a3c023167514b60118a708a4b008c551452380462a42290c02314f9146e0118aa08a07008c4374501804628e227fc023142113760118a0689ab008c4fa44d38046287225fc023144912f60118a40896b008c4bc44b3804626ea258c02313c112be01189c4895b008c427449380462732248c0231339121601189dc88c7008c521445780462592224c0231469111e0118a2a888b008c51f444380462ba221fc023131910be0118af08857008c56a441980462be220ac0231751101e0118b9487fb008c5df43f380462f5a1eec02317a90f6e0118afc879b008c55243a980462eaa1d0c02312310e0e0118b9c865f008c5d3432180462c72183c02315bd0c060118a8885070da430788290e8e3ff40b68667088d05be011816f050626920b7c30102de26ca180c023136211644d684c500460d7419d89ad0a2a2ffc29c8793102e260c1b39487286651ec4ae896f132a26a40cb834f016a415a141c179135905be0b789b1120a260a0b7c37702f60dd4180821b13620cec0b7895d124e0a646768a150f3226ac06087ff0ad649bc13e89af0bf206c47fa842505050c061bb817b06b625bc14b94490f261e543cc8fcb1f9e1ffca1689ab0ad626bc4d885e324f226a41c88635134d05be1bb837502f60d6c10d89b115d61e4c3ca8fcb1f9e50b40b7947b135603044d4856b04fa113405a89af1292039c4d381ff0b3e110479e42559dda1f9a0cac21b270e3fe204dc0231726026c0ca84c5171906560118b93013614bc08f847b032a2dec1cf8441060247f41d6859104aa3a1a180c023032a2dec220809b06422e4a04dc023032a2dec5c9809b171a0e7c2208307023e0cbc22680dd01ca0e0c1808d8f00e2289a1c1d1fd075a253c2c8858b1d1e3a4430c8e8c865f3dac8fe8e84860f06545bd84af096e026c5c6430180462e4c1838ad9113e1d3c5408b85089a0c02183c023172605d44df819516f611041838b8d0e7a0e7c25b811f065e3dac73f844d02662e1466387cf15010cbe0118b93171a06545bd839f08820c8629785311ee50c1e0118b93098a026a12ac0231726181456c8531064102be34980ae8137008c5c98175137e14540ca850b08b2026c22680e3170a41443e78a810632055e83082508137008c5c9850b032a2dec04d84c1172e116428a85730f922e6c1d0860111d2129a04dc02308b22e4c0ba89bf0a2a06545bd809b012200e4071800102ae0e0c208415780462e4c22c850b0a2a2dec5c2839b0a0e158c2b68fd101ee055c39c8bff17361f245cb84450fa5026e01184591726142c28a819501361134828832f0ba60114830409b804611645c98515032a2dec2b98001013600f412a839b07520c1c1e684a704ae03b41d88a09223e106a1e6c80907410c1e0118b930a2a0c1c48e43a980462e4c28a83fb20b60e0e2208d1a860f2024183868d17362e5c6918b4a84ab15a42b8832e8137008c5c98fd102ea26fc1c18101162e15b40ca80010a2a2dec2208d1b1baa11a41d48b8520a20e6c04d800b1502100455f834f0b9209521d4c023032a2dec5c985731fa205d44df838302022c5c3308b970882346c32d800108b2145420d8aed0e0e167c3478f870b16095a1c1c19516f61104720432f93d60944540432180462e4c2fc86010df22e6a170c68f208506560118b9302ea065408b82e10e022e6a170c38300460cbc5c982e116961a4c12b83a9073a193c2fc83730da2132c0ca81170a2a26fc283843d07f21f3c3a78cf908322a0456c873901820c8461288c50aba2c5a170c02317260cbc2278573137e42243a5871f05c20e445c2843d07f21f3c3a784ad085e2a0456c80c1073a49bc375825685c3008c5c9832f0a2a42243a487830e8e1cec0ca8117137e17e43028ad920e6199c17081b107b506560118b93065e132c227851508b215cc4df8c7d0cce0e8434981951696)))) (q (q (ReplayFast.packedGroup 6 0x1762171c117110612f426a845709fe4cb408087390e863f2c41192f908c6422c86485e31fe611145188e36858b0dc40438389062a0bdc13d888302260b12163c45f055604c2162c389062a0be417b817902e6300c08b8d29058a422c24e82c7263e149425a86550a12040418d8e3b08fa38c2163c5a705520a5416388951462222417186a10aa10b1ea2b8ead1bf63c2c07280df084a233a162c5f9056a4c7c16342b599360f32154c5e30a91021e135809f070e021a0dec1bd28a228da0dec5e30bc227c204fc3712499021e0bc826b02e6044c043800d013e06f42fa82c503860aa415a87a900633bec7a881f103ea3af40188d86856b0aa42fa859723de47fc3d48ebd1eba063c15a85250e4e12d2162c17902260dc40b9826b04fa03644c485f5055236148ff87a928b10aa625e84d508ae344c224426b84ea45720dec087001a02ac04f8113037a300c2bf8173022600cc0bc80e70896093c0f985bd0dfe4872127c4bd09aa115c37484fe837b021c006809f01ba4314504409f82f217e41b881730226086c42f81870fa23fe412689350fe6174ca5687f501823f1c3de896507e5021e1b881730226021c19282a9054e045400e87e7014a09f4462857f049e027c0c38954813f05e40d385970bea09ac06f807f013e023c1ff81bc84d717d43d48856813f037c04f41bd8a4a12d496281bd0a35027e4b684570202027c135424f82f230fc8da82e3049e0b1406f807f011e13ac2b745978a92169c4ab84908adf05e48da82c501be03943d48f511df631f441381f10c56233c26a42c583e6215c25e84d50bd21122043c08702f217e41b8817302260bdc17c81c304f609d408b85f706621f44368805111da0b1c60f8645187e0b1406f81f308ae04044ba42c79936151a162c64505c6301c29284b52632169a089c37106920a840b9948902f20b1c07b856f0d6a0b140e7811304ea165c32291df23de25d40f980df149a44143e886632159044e2b786b503a2044ca4e456f8ade0bcc4b9856f058e05e4a4483490dd609d42cb86b30e09165e0e782a10592311c57f456f858e05e4a4482a106920dc48ce80ed0ade1bac2cb917923ee0b2413e85cf0e0a15c40df45978dd61a1c382456f85420b1c089858f0d2a49dc86442c7869200dc1b8896f058e163c2cb828101b216244bb42c786920a844b782cb0c7615bc1638371190613944b88123268525de15086950b2e46741058c4092df0d248c882c70d6a52740e781d11a96305413a8113854249dc1a4837112de0a8493b83711466432408988e092eb12f4688845692e70a8493b834906e228cc82681d112e2379c66b497185420dc44b7c2c723220b2c2b78d4b0cb6320a4b6c0df013e517a17fc37105fd1e762fd829906b60e0460787930cea3f2c7e1942d02da49b431981170f3a0fca00dcef70036389a4b5c96b027a38ac1df8e2892d739641df8e5e90333ae4725813f1ad11c8e7998e6b027e35fa1acc11726c106de2f18723087e12441ac8211036e206233bc7090f86184c33b4631869e0944318824c86ff184c1bf47238a120cec36e8727104604043918d0714512596649854692bb02d42258aec92af344c2c049418ba6514a498c5c102ea26f2493d42d1395030e301929319363f1c06188289247141c2f0834710ed248674c8da30276391248dd0c712363d6c3128f529237431c48d861f1ea1246e30d90c6923339b46c0813f1e7524460658601141519661a782a50cb20b22485c5cd0841242648383bb1b35241e46b88e9078a0ee46c848e987920f1c56448e785120bda451c33b1145236621586f90af61b4a46bcac327ca0f2c1e08f6c859f0d3c16748d1920e3cda3e5c3730f95233623e847f1d2d232e08f89b8919317849078be0916f180458048a3a8d20d9a44fc4bf09ba090422b48918c02181456d448b96e6122c567483d819648bc595432b865620f2446c6e30e9e1be2445c21d0146023c1ff8a0e89fb142c28b84fd0cfe1f2448e89ff04ad220607b872690fb1e4c22c84c517fd19863308fd0904b209414c82950a41185630a852105221c0a435c5fb05221be242dc5e30e4d19de79686150e060f3444d85208c2b0a3414b842a8ad73ca49d18f248a7307fc55844838c0212c21bfc70906fd0e2e147828d09a90dfe3178f2c864706844a14305860a2a741919165291629cc7e584270f26120a191ca9d14aa4a4c417874d27710c1619184b5067614e4182836706fe05d4381842709a90dfe0ba865522ca14b2182c33b0a720d743c98fcb1f8605b493981170cce0dfc8d9817506090dfe0ba8702864715ac191833b06ba0e2c30a837e87170a843c9838b0f290c8e150888b024e29441b884271bda0c8c4f9456b8676216c2b58615823e50b464d87470c3a51922b5c33b1f6d12d625a856b02f225c22b5c56b12f621ac4bf887d12da348c4b786150cee25aa435c86f10d625da437d3dd19d921ae25a835b12fa211c3c98fcb211205b42f3896e8ad712d4435897710de25fc37e856a90df21bc43e896c8ad712d426885150ae6116422689750e9e25f49ee896b189e15ac40b8bff12fd21f619a835b096a46c4a1988fb12ee1e4c08b8fc31ffa199c425486fa7ba14e4199896b12de19de1b884270542255c6f6867690d750b47e58793108e25f2434c48524fe1242433c51b031e) (ReplayFast.packedGroup 6 0x2b722bfc57f16822d5419d868f02ea269c2c18653169d160e2bf8b41224e2d522bfc1790d1d14de3158fa88a0f445c1cd44ad87260c3a205c56d030a11a41fd839a87bf3c0c7a2862b1eb108be1ad814b08320d048d8842f195a1e4c7e58fc302da045c5f183db0f861b9a0a5c2af0d3e102c22983df085e1dd4229842b0f4e1b4c962843f0c9a1a7c1a082af2156052c3ca877b045e20d45ae87028817102c0b983db068210ac3e1883088a705cc205d2c5087d1026150836b18590cf63f586f8861f1bac9f7854c86070d248c842b7832e19620dac5090a6e030a081c34f0da222cc1ba81d30436345c3f3902b04fa222c3048195015a33ec0e2809f00ca040c0bc81b5056e026c4d8896713a20a6421e811d01c6396a15bc1d306ea22cc3688d170fce40ac3048cfb043609f41a7888b015a071404f810302f206d415b8961136e26a414c8c0e856f1b2c0e9837511661b4468b87e720560d3c0818517032a02448ec85050bc210f40228bfd08a6085628584fa836b22cc36883751a2e1f9c0e9834f2056065404881b50a1223240e9810302f2086c3688375069e22cc68b87e7111602b404f902b032a02440da8213168615d49e7873884270d3c3ea41b5820605e445986d106ea345c3f3821b04fa074c1a7888b015a027c0e2809b06b60ce40da8a3716be0a6449541b5820605e404d837511661b4468b87e703a60d3c81581950122141c3e3873f0f620fe41ba88b30da2345c3f381d3069e40ac0ca8091087a1022081c8b30da20dd468b87e7043609f40e9834f111602b404f902b032a02440d88103036a1a644778674836b0d8408e90890e8e1d2439d87830aea0b7437183030a0e056a081c8b30da20dd468b87e7043609f40e9834f111602b404f81c520560654048860919f6124c36d84570d9a14142f08361186a102c43f87ad053a04749a440ad90be02b207dc13d11f5000e0bd8211087e0db4366811d04260854187830b041e12b40c7833d0db64d243bc892d056e000c3c2874d2111000e07d8103053e047444382dd0b0606d400141b38d9a06cc21f456f86760d14290453b8a76155c19c84908a770cd419f84b281a7034c362445f8d9a121433684b0862f151c691855085d30fcc33a8d230dc90b8e1b08787041e4d2a154c3750a9a2c4a135c1870d4d085e28785de83e7235c48388e91212363a0f8c11d023e2d620e7c1790061069e13e893d0501048e10c8c8282270d2c69a40878b4e49e42c0403182e6048c0d380310226021c258854702021c9c2e985e103720ff2043c1cf105214ec04341cf834e0d2c10d836d013e217c3e88031010e044c7e781cf09220d049b484930372174c2f686d90d0a193424241cf8696400401841a78246069c01880870cce073c22b84d508c60d1c28485e312b21b720e7c113034e085c043802b039e3c0c7ac81f503e2362c8cd8ec2839f044c04381a7042e00ac53781cf024600c41c38c0903e6037c0728a4d07ce09ac65e8ef905d2187c13a8efc84d70a5431484b508be0f3210bc1a70062044c17180310a120d1c091811304d6169c2a382a910ed048e0d38031010e199c0898681024605cc441824f042e3c0a171c24f10d212d210bc295096a169c28d8ff30c9a16843554123810e1bb437586930d021b440d3803102260db40b98387042e0b8c10d900b24de048c17442e3980605cc12781f301ca209c1f388670b420b1677c86231ea5085e2e891890aca157c99f824f042e3bec7ad945701ca188c79f42178352085c11ec2a90b4d085e32692c50f1e12d20d4c5e30a35069e10b81a9034d085e0e1811306da0e244418317133215fa0d3c1c3010e044c0d387050d6e300c10241a98386021c1b693e11f7e1a440d491971a5e1bac06c827f0416080c2b284e48353070c9f083170afe1f6c42980d90b6203f2018c031097a070c0b986db02261524043866726a20fcc7df86930dca18cc25c811f042d00c60b986db0226152404381e102020b1401881a70a4a06a41cb823d0dc5069e043836d0696086c69c900b01aa163c80a89351252456a018c051039e352c01885250696086c174403183c208a480791ff240a43640d380311b5608dc71342c5822615240b986db0202078416282e3010e073c1a5821b049a217c17480df13d232f2162c2c50a4a0d2c1ffc21b10f50b16089854902e61b6c08081e104520b8a135c101258a074642d851a810f021c52481d1039e4a8c1b88173022605e41358491058a169c860821b0696217c06e80d901aa24a44aa824d0b02014401d843d145a17ca162c549254613fc52482a9052a117c2a3864f117212742a88ef31dfa168421187fc84d705e40438a492546044c13582c507fd117e48b92f287ff040495182e3265a1ce43a188231fe61f5c28d933511720f32171c4bd0a4a0a549da945e858b05e40e881cf02260dc4860821b0696217c06e80d901aa24a44aa8ff9049a174c028803b020228b42f98727087a1b8a135c179010e29240e892a306e205cc08986db08ae09ac25886d12922193c37d88b9070e192c2778869090a047c25a85a10c9a086c51687d11ce230fc73b426b86e205cc0bc84570db6044c99a881726d2124c13580b5125109ae39084b4810f044c1b88173010e05e41c4831505f209ac04f82f703860b14171431b8a4a12d42d383cd06d2)) (q (ReplayFast.packedGroup 6 0xc2477a432f8c5618847a04321998a328a185c2010b790c2630f8efc860f012c1b34301893a451c13e425d848214920f3c307096907961cf8028836713fc4ad84d2800751cc001825c81a7073c18040038f7605cc00184910ac2047c0698fbf02661b141b09089220e1d2c07b87ab1a1e158408f81e10b4e0a542f188c10f9e39347308a290b02216480783911c9200a439e8deb03ca079c220896b079d034e00187bb0ac2047c0b98491093a343c2d3829511821f3c5148581039e04cc72c839f072200a2001c7bb03c205cc0d981cf0cfa1edc099800303ba004c00481151a1e078485f830901a6063c4ad84b4861338747248101052a12d2001c7bb0366073c3db81731a1e0d040f086cb06121b341b0829f096a0a542f180030ed50c26284932d12b6176439c83091f964dec0b5876301a506ce3dd81e106de05cc18087b7026643f40d986d312b610fa0d9c28f1c9a06cc183c3650bb10c0686d8fbf19ca51ba12ed47302e61544242850904ba073c845841926ba18d212ed4730aa205cc242895b0d11090646086f88463256c2a341f388a61be20e9cd3f03a636dc11a8dd283a708cc11b8ec682bf14b4689869880e301c4014415b87ea07cc0144159883641c2033c06722f904b63a2816c824f180c94992d1051a20b43b888ba81930d441184031870a0e1c19840298052090425780310bae03245be8b7b02b22dd4093908b0afe183c1a64127805200c42eb80c916fa05645ba84c509fa049c5bd8517048212bc962860f161e1d1c0968397210e4224567857f061e1a4c839412d805200c45bd85d701922df40ac8b75098a13f40938241095e4b145878b73025a41446898d3d0e4e29dc04880f70c610566014803102b2100c08f848b005200c40648b7d0bae056c209812702b22dec12084af0f9e4b1453b8103161d056e2bf80310052315c3a3815916f6090425785e10f5e142421e925482b300a40188b730bae03245be851702be1d1c3a4871d02b2049c37e844d186d05660188029048212bc5bd83470e7614240ad809102b203dc7e792f30ba63f6432284b9265a2c3c2eb850d01922df43eb8a77188628842d086af0cce19bc2bf87ef0a662af429886be82bf047c014803116e60c04018802916e6097409384b916f6175c0648b7d0a2e23dc12084af258a4ee438892cf02be2c3c567830b06aa03140e98a770fae178c40b881f1a7a1c9c3ff802701f21c5c2e887c1091e123421683a5084a10a422a862d0b8a1672180c0290062097409385d70a1a2dec0648b7d0a2e090425792c5161e113429a93b90e224b3c62b8acf06aa03042bf81d314ee178c69e8091072e0c3c37d83e50cbe1a441f48aec84bb00a4018847b04ba175a064c03100522dec12084af0a120d1c018802911ee49b47e48601105203240628c9b2286178c075428582024eca12ecc57291615fc2098558806305e4018857f069a105412084af04ba049c96283210e763f3c2ba87d725e6024418085d320a640540f685bd088e3be212ec285006215fc20a8241095e1bfc1d48923211245941c1874704ba1942142c0310afe0d8408e8415074209042578285075206d418385d906da0cba142c0310afe0d8412084af082a14241b784a5050a1944a25832e894b0dbc20a8241095e049c962832fa8e20c82018c241095e105428483a100620c1c1b281b507520cbc845865128961c446648320865f090425783a1082a00c418381b507521bfc09392c506420d241508815183109060ba802902e6175a109c45920c104b60148b730bc22dea014c12d095e0904014812d095e2b8c453884700970d6c3da804a805300a41098175095e2294252832f04260cdc67684a7066615fa253d08b17451296014832f0a2e084c19b853119da2e8c22c833311f615fc1aec11711250cbe1ad832f00521564109829724a21e4c7e58515066e131422c816d0666285408b857f0182129425383712072069a109c32f06ba2a345d8802902ea12bc1ad832f04261f345914213805205d410984ae86bb00a40ba835d0f2a2034257435d895e0ce4014835d1516040c5908333236215fc47d85e717450d761ae835b01050d762d88103067200a430785c2865f30342e78028825b05d4014c41506760cbc22c802907520d7434985190c9e422c1bb870b17c613240968cce86bb15fc2bd84148053105419d8029065f33b4328402980521054932830706760d741be87931f963f0c264851e8053105419d93750afe0d741d0812700520df425787930eb649941834127865e049c0bc8b78824f247c1ad8653095e160c5d78bad024e16c43e68ae102062c7a329c175065d160e5d6832f05062e848b285828b8733b458d4559974a156425785c3112e2df22e1c179075115660ba83a880530cec1ae837d0f263f0c9488fcb18be23ec3ca8fcf0e7647049798fd90aea156432380270052046c08c80810cd2170c43945e9823e047450d45cf82ea12be4e384af0b9e05e44da45d18cce14c437b45cf8ba2173a2c1c5830afd174625785150ba227247f2887d19591746257857b0afe145c2e786930c9e131412b891d07c1173e89389c28b63211c452888500970d6c3c987951f96012a2c1c583108e1e4c7e5942d02ea270a2c1c5830f2a211a2c1c35b0f9a1ed4000833b0e7615d40488ced150e2c6c18c8fe7120a) (q (ReplayFast.packedGroup 6 0x116489f8c0480e70edc03943a7876e0e9a014c5a300510efe2208028877b1304014406f80de00a21ddc3c700510ee625b8028876b0f0c01443ab878200a21d1c3bf00510d7e1de802886b30eec0144357877200a2198c3a300510cb61e5802886570f240144327878a00a218bc59f00510c461b0831082270cfc3be40b7822602da184c309079d0c061a788dc85fb412418040d38dfe034a177c5ed12b90bb6196832a85c30dcc47340af8a3202ba145c00f0ee909be146826e84f70c9c32042798a960eaa13bc54b0fc9096e28c82e082e30d940b8422186be096a10bc2af16ad076604687ec835f086463a412590c64cb207dc50901f61d92066c563154d004e0098a5e810f0a3414b8ad2801f06bc0ec85190f7619fc0078ca7010e0334092855709660404264854321ee116439385770bc2085a092c35b03b2003c04380cd024a16bc110867f0a3250cc3c98fcb06b60d640b642218b7e124418384fe824b1eec0ec80cd0a76021c0078375024a0d6c1be87931f9605140a6d0890d8905161ad837d028a1f343664145853e1e4c36582e2824b155c346895b0965033600780cd194e182428c867f099243dc48e8fd51669033600780cd09920534653860906ea146433f86d10a8643dc22c8b350a222314110814508f103360078ca70c12033459a4087801e1eec04387bb0bf607642a48335066619d2043c5af0485003e00787bb0bf607642a4835b0df217ec19a92ee801f003c0ec822f120a003e04381d90a321eec33f86d10856155c007864f0856132448e885f024a032c43c85de801f07643dd868d0aae032c4ad8879001d021e3dd808708561484108836503b2155c2fd86150bc606de3b4876f04dd021e3dd80870a4a18540db408784ee076486e835b0516021c108828b0cfe303c9a286750f261e541b9864f0eda17e465d88bb0e2909de37c81d9045d003e259800f0bbd06de0ec822f010f0d6c3dd856f06f61e547e781d904ee169c043800f036d09de3dd856f06f61e547e7947b0e1e223c25a800f0a4508be1178a2884eb1dcc59541d9a44e0762139cfcb048f422429641d98f7607640bd42438f3a12f210ac3470d961cd43eb41dfa1ee11644cd41d98cfe1bf42668950835f133427e4161a2ba419c17b831513f505760ae816102c71a2496286c482c3256c18b415d8d9a124422f8bf7096104e62aa847f08fa399a089c8cd1d1a121c7cf40f58b12285a077ce590aaa120478640bd84360d2c1b68330816f3a047ba84811efd029e076812f0d0e4322045c60108c5022601f805100d2166497d903904120f4c05b8089204a039c0458243127602c41238187145a0a9c17c91c702f6212c1da408b81de029c028803f25f640e41e980b70b3208240738089204a300c0458173182a089405f408b8112300c01f80b700a240e41e992fb0b320824073902500d2127422c80f5003a028404580bd042a05ea07ac12b1bcd03be028803f25f640e41e980b70b3208240738089204a01a44a980b3016a02ac20f8c0312363aac60a80ef08c20ed2077c0bd0821029e01f92fb20720f4c05b85710b3208240738089204a0f540a380a718064fbc6f481df05de044c1d040a788b60144121893b048e1f6451684770741022605b803f25f640e41e983d501ea166410480690386029c0b0808904ea09e40ae40898ae200fc028903907a602dc053816101ea070c2cc820900d2039c273824b11e2058c0448357014102261e992fb0b32082407381c307aa01a409c80bf1bce022407792230179058e1e980e725f601a417e8163017e02245199223062602f48688469059502f605e817a82c702840b18de7093e23f20b0c5990412107c073415d81ce044c01f81610741044e01f857100a20b040ae81af022a091c4a340a7a07202dc1e985990412039c0ec80510ae200fc4a992fb2072044c13c827507aa1664104806907420b040d78247128e029c08a41d980a200fc4a992fb207203d40e18113182e07641398411093622a2139d039016e0f4c2cc820901cd076601f895325f640e407a80b70386044c13c827507a61664104806902c301440739033025e0cc400b824702c1044e1e9891a81df0074097808b21a20e82068c49b093e106a05bc0b7007e4bec81c83d30ae2254c068827b04ee09cc16081af0fce03bc2dd891a81a301a4028803f25f6044c05b846b08ee40e41c883d512a603442cc8069076a03041ce808d187613ec24c80bd0d92076436a83dd08320fe43038369086d02de81c83d50b3208241d08051007e1664104903907aa0e4408983d312a64ef417680b706a90bb697d8069003a47dc0468459221502de97d859900d21f9c13d83b501e6127c05b84fb0b922012089c051007e4bec81c83d50b320824285851108ea044c3f3827704e60e84078817b06620d2c1a48c0282271664104903907aa11d428584730a2213841d09025007e4bec2cc857105ce0bb40ef817b0c8643e40a38113035d0bb613b82ed204902f62cc806901790fd675b8d8103de3bd21f2c07900ea00721e7cf531e7a188c77c43a9830e319a1d2cabf08cd0c2e1f7830a8743213c1cfc8d3027a04fc6ad434d926e0d3409e81411ac90e0e6c48e75027638e21b3c11f29650d5600b801301a10d367208e21027e357a197ce5d1d0a188c74842c586120b143c64309865e) (ReplayFast.packedGroup 6 0x52c51443419a5a06ba108c1e51ee904e61d9821081df04e40774335866a0d042fd44c1879a118c0c78546896311c40ad44ab8a1a4562023c1e9008e479425541ef804a07bc03944a383521b92249c4a7263512463e18f2c84eb09d453c43b1823a2d12182c305153d0dfe29e837f00220ec2242c86525e5120e25186b702b5115e3e78bc48473346c1958d30812b05f411c84b5012a03e438644558a0a14244db443f9b3e3e2c195835f1f3a443c7bc44019b3a0d7c7bb43f7877e3e64a59860503ca22dc7b9831728823e521e8cf991b4e3eac1af94411f090e8e7c48f9107463dba1bfc53f072e1002194c4b50bca0ca2070c0e1013509e66ec8f9b080a3e1a135cd9518a6367207dc33901f5099e72f8e5b064e3972108d04d22821ad2107d48902f5034e3e180b11aaa034a0dbd26507e5066e1a7867882431ea42fa86151e51046e893865482330a2c37c93b90c65034e22a837e818b17d43d48f28812705ec04986cd0db6031425a83d501a610fc08c84910236121408e8137102e178c0228120826f0d8485e41219a4612c436892790db21b74249864509b242243a487c50242192c12d851904f2239482d411b81a610fc04986cd0232124408e836d28e21bfc25884831935046608c80930d9a0a7c069843f06da1b6c06283d5096a1b2c24282e3102e22b208cc0930d9a0a7c069843f06c20db436d80c507aa1b2c08e90890e8e1d243a687150f0620bc10782dd036209fc2fc9291096203ae37f800f1295034e06288c10969031604986cd018a12141a586db1a4612c41b780d3087e086c0818491053e193408d934b12bd034e04984cd0d9a031424286db0d96034c248829f068219341338779102e49ec3cf86d9031a250440d40d3818a024c12c84850d9a0d2c2608457210e1d243028485099a1cdc069806d00fa0522069c197099a30f493384c90b1a315473a40c58696024c26680c5006e10fc33293790961031604986cd018a10fc68784b121121d344179292818b031468784b0818b024c3668361099a0db4248829f21121d243c182dd0362444a049c093039e10fa049c6db06d603ac22b828f01a612d41ea80c509220d24a4482a10232024c37f8ded0961031606980c50969034e36d80d309ee124a069c34b01d6115c147836b016a0c640698491054234d408c8b291a5a12c40df8603026e326a08cc457090a273c8e540d381d6115c36d87df01a61214326811910164a2a08cc48507220ef2075c7df0db6046424880eb096a0d2c8cb82590dfe12143268cf3102e4da48498493023602d40cd8325043e087417092f70396032c30288f91c09046e2e985e104a602d4249411986d603ac25a834b232e0a8436781970232046c1079185280a3ee208dc0eb096a0d2c8cb836b0db60a8436781190dfe12143228365192e046c33386930c96047c9dc84b90e8e1d243958fcf0e3a136435486270dad046e36882a11a2a0dac8e486b50f7201940e5864f10be157208cc4b10e0a180c64d86b3026d03ae1b286db0d960dac1a2828d0422031424883490542024c7e5876d1bda1e1c38884b10c961a4c565864e818b084414686db0bc60d940db40938bc61d9c40b889d1fbe1b62003c4cd09c20d1c28487b7023a046c38c84fd01ee040436280070ce2248c34c839115821a2493683bf1f92180418b8829018a450c3fd873b28fa03aa003c11d099a13f408086c501fe04f438c811b0232138428486cb0f6e11ec368800f0a321a2413586d3020614b468985e30fae1a640228d3d102e20741c8905b01261c7418b83f7000e1ac43df86470f1509ae08e87b7022e133427e81010d8a379c07b817b07a21384147828d09a614b426f807504d50f461b7800f0d12146400d84c7062e0f4477c44fd823a133427087b709fa1b149628689024a003c33844fd8e4e178c29685d30bc21a6405a91c10e723f2c8d784e7a10e1b4a270c11d0ce9137e01b8117187a499c2c691fb00820abc3538091016a34f42f0811d0d31136e31f86a6899b047436642af987a15e401b819703c208a415786750df204742668d0f0cca0fca266c5b51c96358401291f100e5132683e8cea898307842d0828f1ec912be2a591f91a69123e0ad8533091e12bc1d583b51f4112de31485368967079474144af9b263dcc7c0852f065a3dea253c313224112960148f2486f3137c1bc833b0a91127e09f8f2289370a7c1a08220893303cc8cc448190222ab4240847d1cf9123e6d08da30746364a246ce090d46381a245cfd1281a1f8a243c3dd0a8e19341f9414b8296106223ac1e5086907ce20c81f3145111ce2398d7507563c12239c357077635ca237d08d074d11a628a905a88cf039475b42758a4605d46ac84b504ea1e542918ced151e183c54a4275901a12d2137c27504dd09a63db826584d2119c13282611ca5119e6ee82631bc509a67268e6304d2377a22fc87108be3ccc2438f4c88bf11fc468445585420d3c18c821b116646bc1b88019049905261de814888a731e4223c44508c6348c269444189b64d5a21bd29308c510a6237815a882b33b432a440381ea45ca1eac347068a12d21e9cc390e26030c1e643cf8bfe4ee41ed43cb8ac64242063c31f266e031a1e4c0330a0d0f1e6e78dd508fe36c21e2c50b22d1074e50089eb06ae074a1e1c34f04a50f063f388fe876f))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc001813328e208ec0d9411382e6024c02381cd1f7e0aec35b82fb022e058c12a86b505ba03f417b81010e4e174c089816123fd044e101818d053a044c04942dd8a8e199451441138202142408942bb9f7e06ea0e6c04701fa073400786ff0b621edc0998c7728e239546b381e9047613fc26e84d3093612f211dc6ff1a1e160c45741cd82e6024c0cc823b04aa06341e981cc84ab080c2e781a884770664049800704aa08ec0c682030b9e06ca12ac199193a1d1c12a92f907b509560cc8c9d183108ee0498509000e08ec33285a3145108ee33893550a8d06a628181a909b906ee30987c31ec503f60b9809306da0dbc1b5838518f2066407e81bb039b1b4c38190890e8a1f5a0ddc09307a606340be8203035306d4231419989c2058e1f986650df103f663c809301fa0634101911102c6137207ecc79012603f426e86d324ce4c845144163905210da07ec7c30c260b541aa9203000e3a72023c173008e0db41b7836b070a0ba42298203031a03f4933815c81fb024c1e984fc808f011c0b981bb039a058c8ce81170406065c0e7809301fa03dc12e91070e4e0d942f187028317174c2e58045230903f6023817302c61ad4107856310da0a841a482cb0c8a0e44023816302e606ec0e6820301fa065c0e7818d0126166c3d485f5111a1c9c28482df0351058e02381730376073410180fd27c2073c0b1834b0332062c11d864f11c2161c05188f88477052c0498ae70e9e18140658e050b0e0f2c17782408317058c1a58389008e073c0a581730376073410180fd27c2158c04982f505f6243c0c5915304761d3c120c5990b01058e0b981bb1312073207ec1cf0e0a0e24a44834b02964a7c3098725107d011e0b981bb039a080c023870507120d2c1a4929f0b0643ac457404782e6001c0b9809301fa06740b180fd02e6024c0ce850903760734101818d0ac60d849aa855104820d2c0cc838904aa052c16e82bb0ac204cc9d98e571ac2393c26c8e7501fe011a15dd2c912260aea16ec14b07960e4415dc74f0b0109561a59139043634e412a854c8483063411e929f0b4e43ac61c8e730bce052a0cec2bb0dc903f60b981bb039a080c2b18197033a03f40b980930a4a0d241c48241057b1f3c37142418a4a0af4120830f05010af615e81331cae379c3f385fe857b14641c8853c81fb05cc0dd81cd0406065c0c6809301fa06a61a485630a3606a461c80450e4e106407b89870bce16ac236812281fb0d240b981bb039a080c0cb856301fa178c2ed85d50a5a05fe1b08093068e1b2c84491070e8e1d2407f80f91f9e20543c18fd9053a261c323871505ba05fc38140fd82e606ec0e68203032e0af42fa8859072203f215ec17301264bcc40b877f1f961c9c07b8d3d012214241a485630b36215c09985190a7a0af432282df9b0e050442642bd90ae0b2c14e8987188a039c27383f106c20af416f41cd812612f422292c509fe273c2238007080615e497281cd1101100e22284d3214a100c9648501026644520ddc1e118f2173c1c287050aca462420185190c061edc09981ba8c07273c17d90e926750ae627e81e1051e3b7479686030571181e2fd87b6857719d415d85488bff149414686f88bf70dd442145ab839e16ac60d84d70f6e008c0998e8e8bcf216444a82a88bcb3ef49b745d790b2486495c88950b960aa434d857a84c73d8c78182631dd114ee25e85e10bc61124a2984d4828b14ec25e84bf113e051427f45d18a5a0a3436945cf907628622e4c94f230d168e2ec895b06ca1b4a26dc67b26e513063db83cfa5f20f3a243c7f9115648da086c10d0b9200ea193ce6d1ce20c9c73743dda12e174c26d423f8b324b1411f851a86fb193490990928213144481581090cad0a4e1ad837d0f263f2c6768c5f019610ba01dc5cf07b6109c19d835b0af60df43c98fcb18be030401d88d502f500ee1ad842706760f74231837d0f2a3f3c1e685a3052605ec96684c100750f762bd85cf07b60dc4213833b03860f7445a919c87bb0cec2e8835b06fa23ec67687930f2a1e5c08b85ff1f963f3c38e8c5f0b4603041c88a0d12060f742438667077a1ab22e8c35b198e03049e245cf920a109a2e4c431084d0bae9d2923705d63ad22e2c4731aee0d7c783432d9aea3c44196847328823c4a2e1cf191afa0cac1af8f2528823c3a248c709092115ee2bd84070c0215ec2dd8c9b080d041e052851301662084064810700ea15fa199c3330a5915ee213833b0e82109c203857b0ce116ee08e868c8b631edc42045a3879a49e41fe459f801245b22cecda51f2e0d7c7c1442787e6109c2708700884f0fcc2ce92650df2109c121459d8a920cd41f98741013515fe10588eb0afd0e9606f8aec815b0d3c05683a5064100ee6018ea4806b251c08a803b006a1fa22ccc6e3258a1b522c1c203041600ec94f457f838a00722bbc4611a8512463178613092115766bc8f1307763c6a062c709104a03122acc2910219155629f8acd0b69150e7a383591e6514fe2b19008847308e429f8d1f065a2faa29fc3bb064e2fca11cc23917dd14f62b1886085c70b8c39c4221853e088229bc11d1079147e0b980928a0f4c1c0bd44fd8da6106469183da828713743698a2902860f6a27bc21f037e457226fc4590eb1136626b80231cdd133607b865684d309a446c414b8df2) (ReplayFast.packedGroup 6 0x335203cc047040201f42b180570b6a14fc2c380790e0a06ec050915d10ea083c0a580d905a901e62b1804700fa16d42c385450a7e067c26b802300f2031405c82e080f31edc09980e5065d015e023805700f204842b1807d0b6a14fc2a285870b1621640c781bb033e1edc09984d700463a3c30e8e9083771c142bd80d909260b5427e418f831e067c3828f2901ca3cb430d8f18833f1bcca57870a831f04cc26b819e80f3011c02b8079018a022a095c5010caa2acc2b040c58ac601f42aa4079808e015c03c87050e160dcc090856300fa424429f94af0189048602b808b008d01e6023805700f2022c050c0470ac601f42da853f0491022e1f785bc80f3045c17181cf291205cc0a5809304ba0d9413785d90b4d015e04580a100ae465c1b5831500560bda02bc04700ae02840b080790242121c33b4121808e015c050816100f2048409586870cee1f9c9d241218142022c023917f031e0c4c1b88121238605ea0c7c04700ae02840b0856309b619dc06c853882c31a041b9800f018a0bea050c08b02c202842bd41618116011c06c849303760286007818c8117022c0b9804700ae1adc04581610d8616a42b18709001e0f8c099819f0c2a0aa41ba80a1031d067e16d80ef0e35063e35b93388143011c02b86b701160584384800f02661edc36180750b52158c0c780a1033e22541188e72833f31bc156418f864a0c5410c89471dda006c154861482c30bec0b9870906e6003c062c2f701730a9c879408b8d6e015c2d480470ac6022c8ae817b06d60bdc26d82a7028e0f9406c80df1855022e00380470d861adc04986bd01a6022c05c8525052e1e0438083f28173011c40986b70d861af40698093011602e400380c50226058439380f702020b342d34161808e1adc36186bd01a6024c04580070c3a0ad437f817a8227178c1198d3c818b43fc72340b9812619d429688a50d1a001c37f87010ce1022e16d86750a5a178c440801a80af015c05c802b0116031436186bd0dfe32f465c8047012601b408981cf22ba0bec60a811702c604b613882dc8227011c06980071cad034e02c813320620eda062cf03011702e402b869f008e204c1c580c50116174c30e853b052a14943818003039e001c15a408b80ae031401580b901163efc00788b90f6e04cc4448e9a81170e2c049808b052a0f3438181cf000e1c02062c38b0172024c02b804710261bfc06980c51d7a022c2af88890be20a542e5929b0e05034e023881301a6174c314853b03c6039477040d38716022c14a81e30e063b941b6855f0455022e25e8463011649aa062c62908cd02e60b98057904a015c2bd800f04a9015e0bd804701721a142b180568173011c0628813104a3bec29d80b9001e109c2b785e3079a304429040b9808e204c05c83510f12464205cc047018a204c4128ea50172067a062c55f10b2015a05cc04710263a9486e8efb047a14ec0c78414808f011c08980d302f604b40b0820323fe46a479080b90189080e1018047025a058441280d30226173c29d84d5097e3ca449786b724bd080e09681610abe17d442c83910b710586096804702f6034c08980b11866080c31782771e42058417a86c309ee4ef445e887485eb440486d416181a609dc08983730d0204b40b04277825a011c101849084c718bc2cd85d318b6098c88d827684c710ac2a784068407011c0bd811306e207a42838fbd201504b6023817b01a6044c2b1812d06a602c427b8253040607a42f24203825a011c0bd80b106a6044c069856309ee094c93385a90b66080c3848c5b04ee098c2154277884e1c24117889b0075080e145868127c20bec2f68ae708a2039a096c11301a6080c023812d0cee0a2c3408f2105f643a494f412d8226034c10185a90b66158c023837104ee1aec2eb84bb09ca037406a869b0b9a41ac82840d3808e034c09682e38c2a09f208dc52502361482096c047022604b438585630fea0dc413f822309e904b6089837101a6011c2cd856305de04b4115c85911122254589412d884e178c38582e31b4a08ac21385e30aae1704203837d115a0da409f812c85df109c2b783cd10a21482171d19d1ec23c0c08b861d0bc60ad215dc8251e05034e023817b022602c461980d306e207a4283900b0bca4292069c04702f6044c171828b01a6011c08982e30516052c2ac82ba85c7011c0bd911b02960aec14886370b820d9428884cd27650aee023827d8e163c0a089c04704fa1c2c0c6804704fa05ec38581130af60aec30a8f0285770d4c0588c3314d621d412982bb0bd6440437942bb8b92456c0cb8263029509f6023857b001e044c3db813304aa18bc2d9827d053b39ec3618e6e84fb1f4c1dc8291085d095609981b38f6e395a089c0470af6044c04981e9036608ec2af85e6847715ec00781330f6e39cc3d480b3046339ec72b8dad0d86209411b8e6f0b660ee432a41e98a0e02ec89c8cf722b506ce385857b0366158c2fd41b38e1606363db894a8227011c3d040fd8fae205c7e588a50fb9011e0b9804701fa044c0e780070e0206341f9800f0dfe16c409994711caa359c11d81e90979063602380fd0226073c0b98093000e1c040c6867103661b0c35e8387039a151c01b83cd0bc61c9c07b8cc505960e84622827c839b0d1c365829f05c64cb20d9d471046106360e7869f001e)) (q (ReplayFast.packedGroup 6 0x158c10c81ff06de131c22c8801038a00dc173812f2062053c1c880bd0f5217d4a2d4037808e163487084c70a32443c91c40358026011c2b1858d0af600d4870803700ae146426384de806f00d43858013031900d6009857b008e000c0ff85b3001e0ecc3db8133011639aa00ac013008e16340018563043200542bd803502f600dc00782550c2a07141ba823b0bea17c40528223148d00de023800303fa004c00a817b06a2132401a857b0ac61c2c7818e7b0c0e185201ac0470b1a004c00a857b020640d4030834f000607f42b192e102f602c443a87e91186069418f81af056e16d200ac013008e000c0fe81ff0b1a0d242648173002a024c01b903500820abc35383dd0122251200ac173008e000c0fe8013069213240038e57002a00d407b801302e6024c03c87272382178c139873880f3011c00181fd069201e416482a3054a513ca0e8cc3002a00d407b80130992158c29285ff01721c142a6922305a21f9a05cc17301260d0c0098675008e000c0fe81ff26f21b0c1f9881905ae08cc39c815480f3005401a80f7002605cc0038093008e000c0fe834909921914688807911b617fc734407982e6024c00a803501ee19146888013057e001c023800303fa0d2426485630b1a0e1472b8c630bfe196c0914035808e000c0fe8013069213240ff858d05ca0b341d084c7239d0056023800303fa004c1a484c903fe16343db801505ca0b341d091cf07e217cc72b8047000607fc311862910ae22241c1401582e6024c023800303fa004c1a484c901ee005401a86451a2219d42ff863318ae236c3a486bd0e6e332c03c4035808e000c0fe80130692132407b87b702e6024c0ff82c9289e00d42d986c307661c8c045cd6107560a7201ac0130f6e011c13d8e77006a01e473786a31cf101e60e886e4806b011c2c683ea802b06cc009c013002a000c0b98093008e07f418180f705420d2416486451a22070c12e8003008e004c00a81fd05420d24164858d06d607242b1885f0cb606ba00ac0130006011c0e18015041e3c0c6aa8614802b004c1508047000607f438586bd1f7605ea009c003008e070c00980150c2a3c0c00180470386004c00a8615039207fc38586c30e1216cc14583b3277a43243918d7107563bda00ac003008e07240fe801506a602c443a88c3043a06248e1401582f6004e0018047038607f40b980930026052c00a8079002a000c02381c3002605cc0a580470b1a43841b28093072208fc2cb40158006011c0e18013029605cc04985490dca0d94142863304ba011c2c68003038607f41a591970e0a31543274013800605cc049836b008e070c2c68563043207fc00986c30d6e1bfc00a854907e6058c37c833f024e045c1cf85250c920be41928034802b000c0b9809300261bfc35e8047038600541ed8125145100560498003008e07f400a8079a222306200ac36501260f4c0be81b5079a151c146821505623bfa009cf030026045c001817304be024c02381c303fa17fc00a82f500f21c0c0f385a680f3178c0898ece802b17fc0498047000607f430987c30636044c7684013a32e00ac3244003808e163400a80790006073ca2a81db1a0a05cc0458013115e163468294550141022ea4486b72939000e03c8015008e163464a921b18fe40740ee836d0012019404591a902e602e400194710d861adc37f84a90f6e095440c8e730c3a08d415a40b98abe0fa42f84003808e16340ee808b00ca325403c869f002a004c12780a11c5e0a54003852500060c6a050c6c30741022e023858d03ba002463f921b002a0d2c01b90c112aa4cfc05a82b2802b011c2c680a1002a16dc3858f0302f633dc41240158142011c2c6802b01723c0c412817b06a602c404580bb032a005437a408b81160284781882502f632dc45e81c106a6086c67f8cfd008e15ec51688ae817300ac05080470d861c24007849d01722094062845f026a17740bd40c58c6e0a6428040b9808e00ac384800f093a1b0c12181b10b363c0477b8ef308fa18dc280833b06b60dec3cc88fb027e07e2050c0470b1a5154682862f1ae2395c781870b0d864c12045c0470b1a0284045921b1a0a43b424840a1808e16342db870b1e0615e4412408b8116209405086bd0e12003c12a82a102f60d4455740a18576022e08781030af501e6023858d0ac616da02bc00f0e1617ea023c08b00f2015c050804702f615ec00781e90f6e04cc3178e56808f05cc0498057008e036469c834b0142022c06f807901720944126831f07121bfc36186bd18b60c040698143000e099205cc1730126015c02380d91a720d2c050808b00da070405c8325063e51c437f86bd03320b2c07b800722ad02e602381c102e6024c02b80d91a720d2c05080df04a602e41c4831d06de066462d881505aa20a493683da8173015c02380df225e070402881730126036469c80a101160c6437f86c30d6e00c40cc82a3193a46643a384a909810286045804701be015c050834b232e0dac35b915d20ce070412640a18142022c02b804701be30cc06c807902f60d4c46a826309ee094a050c08b02c2011a045c047011601e6023807901420584007813300ae343c2d480d901be05ec0f4835311f209a2050c079008e08042b1805700da02842bd834b02e6024c06f83ff0332001c353812c814313dc43a817b0696) (q (ReplayFast.packedGroup 6 0x11e0b98013016a0c6401a834f0006093402881a1182a00dc1b78ca30582001c1c486ff1cae39c40f6862b00ee112c2f94041800618847384037802a184c3e180071ce900d600a8013069e000c0058011002e054410e80a307523fbc0288037182a05cc0eb812f012600d430987c30332001c0d48e631ca607ac74a4035806a00dc008801700260d3c00583a900a2054410e8c15025e00a41b782c101b203742f9803b87220efa01bc013043a0d3c0518fef02a2005c00880150c5e12448c2812f04fa003c0d94035802608741a780a3126a094c7f78151002e004400a915b006a18bc248918511b204bc13e800f0f6e18147314035802a004c10e80a31fde00441a78253129e076c014800b002e0ea402881510006305409780350582036406e8d850be610f422440358022005c009834f00160ea40288151043a305400a80a31fde094c4a781db00520304001836f06c603646c24029802602a44454015871e004e00a8085039e022c368836d002600a40498035008a000c01b8041014a011c292819d00ae0d2425e88eb007601e408583e50afd01e61908cc5255100ee00a8085039e011c33a90890e921c7401b852500ae12f400180290126004c0ce88eb06920104052803b01160db401a80450c8a196c3318837061e22c431994af1a8a44144044047810a00dc00a81cf0052024c01a92f3102e3f2c1238057103e1ffc39380f71a7a02449628041000e000c844816b09a61b140608949062e0efc31685f9085a488c1408223198a40e496a8f7c808301040148093057a1492020c029002a02140e78007012600d4979815f026e205a01dc015010a073c0098029012600ec46d819c807700dc00a8085039e00a4049803525e64b1440b8fcb2112236c3624037802a02140e780130052024c01a86e5090a1a22009c0290126004c0238037012e026c290803b008201e42034097808e00d400a8003039e022c37f800f0f6e04cc74d8e990c42431474e4047802a02140e78047011700a40038093006a1ecc0b687470e9a3f3c41792f324da0fca042c02902f501e600780fc808f1bfc00785b0806f00a40498035002a20940e7803725e6205c7e58247052a422426940378a4a0a5425e4029802600a40b9809a805305cc01a80130ade00a42ef8c4f0a0a10f440f87b124a900a6059856f002614843658015000600dc0238709001e18dc08f83910e7a079401484bf020e01042ab868d02660c4472c822d1b5d00a600986370a420a5400a800300521cf40f28f08808f02cc2898015014a004c29080350006011c25f8825042e155c06480cf034a1292023c03700260054020857b0b7619f40078391026618dc1d684b2808315bc0098035002a16bc66f8407077e0da440780c105d500de0598513002a0294009852100061c2c2e0928d097e00dc18b89490182033c7e480c9080e155c45688171f964224967868d051618da01bc70b00063d6201ac013006a05cc3f0809a806b1ea400a8013000600d404d8525039e001c38083f30f3600dc251804119d239c477c81330c52187411b851920b63cf47a9840d1b9101063138625062e112c77a40378006003c3c081330b62189c74c40358126005400985e30a42073c1b680070a5a1c040e683cd0b4e14742f18093002a004c29081cf0a5a1ea484487471f9e3f64322800706c2441c07b8399072e0e443a4873706da07342d383490e020f3436885db0baa029400184a302920c5c03884d519d20c840e2817e802b00dc01a8419002a1be42f180470126344c221804107220c5c03083bd0fae207c3ff88171f9600ec1ed81f3000642241df85d10c5a17e432784d7085e04e4108406180063be202bc003052a472a023c17300830b8c01bc015002600dc2158677001e18dc08f826e806f005401a86f90bc600dc1ed851f00770d142f18096806f1be41b786ff02e651c40498c93145100d646080158e061c4c00985210a4a1d3c84380cb0c0a148c3a3874b02e61cec7e7871f01264cb42ba8fd92382169c32280f701f203fc87c852d07220efc29b8435010a0cc43fb4013806a004c29289050e05004e01a835b06ee51243c98fcb066e00540098293142a42241458838806b004c1bb80350516046c19b801306ee00d4145817b06b651244978795023e3f3c3198c4f0c7202cc6378561114218d42d78c03025500d601a80370f6e24ba01bc013002a0ddc007827c806b0054607852c802b0ddc14b85250ade0ccc14b837700260a2c08d401386ee15ec00988250c2a0a5c0e182ee80270ddc213856f1f6e00ea001c03502e6000c01b85b3006a00540098047000e010402b86ff001e127409984b30ac1015e00a80130082015c2878549012600dc2a3814d05a61fc43a34057802a15240498037006a16042cb89231a1e151a020c013000e024c01b80350202015c99687270e721d0c41185e11f96010497c87a91a1e0ff202bc013000e00dc01a8047036219d414f925301d60fca020c0930202004c0038047000607f40d8932d0e4e1f5c39c85d30efe514c2968361251d00de023800303fa004c02b803702661edc00a80351c9607fc6b080251cae05cc049858d21c20ddc0f0819d022601843aa87570eee43c414d807304b2010481a40618ab6324c0c84057806a0054009817302ba0ba201bc0470b1a438401a80130006) (ReplayFast.packedGroup 6 0x43646f800282170f240014109a8ba000a083cd43000504161e2800281ff11a400140fd8916000a07cc2c5000503c6330800281d71f8c00140dd820a000a06dc2830005034ea508002819f183c00140cb8f92000a064c84b000503162b980028187104c00140c184ae000a05ec5a5000502ee7e880028173145400140b3898a000a058c4d1000502b626780028153132c00140a38a16000a04ec5170005025e227800281271134001408b8dfa000a042c535000501e6299800280e714ac00140698a52000a030c50d0005015e2b584b718e23e52023c5270005010e00185930a1a4ba4485814680831644104403b800614542b986b703bd00de7d28f9906ae3e1201acda70c463662014c1790005008e6a78002804305d400140198a62000a00ac52f0005004e0018531000f000c0ad8439091d000e00381730126001c00c81cf06da000c00a8013004215241f9867522260a7c0d892528043001c00c81cf06da000c00a80132666151c0e686708033000c00a802107b61be45148019024a024a010c021000606da010c00702e6024c0018015002608a4010800702e6024c088932c804316fc0618546803305cc003c0030af6004c0bd8aa9021a000e00c8007001e004c0018b29002a026c2a491b10c6500660098003000e2ca40bd80b106a6003c00c833500420d940118637277214443a381651f9e03dc62785df27620e441dc40238026000c0038b2900320cd40fb40218026000c0038b2902f602c41a98373002a008c010822e8047004c0018007165205ec058835306e610ac010c1090176065200cc007001e004c0018b29002a155c8938560800f000c00a8007012605ec0e781f300320d9401080230ac24ee43a3874b1f9e1c7c5f08035108a10e422588490c0a11d2011c0210a124b14a258634804300542a486e5050a18ca00cc007000605ec0e7801503e6024c00c908701961d1c3a5873b0e3e30943a78441007600d200cc007000605ec0e7801503e6024c2a4803710ba4bca003c17300060a2c00980b106a6054c00a8511155205940a580f7000e0d6c14883790f263f2c08c833b0525001e49893af0c6d000e009822900060064003870b02f63c0c7ac851102a60d4c058862b02ca37347a280e501ba362c0148e0b03ea0084021818901020274396872f1fae1ca460980731dd20ed40348f38800f005400c800702e6024c0ce8023006f005404980130ba6178401a80b503720e44287831903e61ccc30283bf0d4900d600a824080474bcc393881702023f2c0a6400782661edc009834b000639c472b817300c213643108007089639d40718195129e23e200cc0131a1e003c09987b7002a004c001801904360dd40118e711cae18843158e751cda182c06d882b17b20512011c0130032086c007837505fa04cc2a0885f02f60dd4009801506a602c405d8cfb095e287a00cc00f04aa006414888d8803321ac365801508561a342ab833504410056009911b02f6008c00c80150026000c01a948905420dac8e4904d0e0a1ae4359867b0d0a1b3c1a090d7237a0c64071815a806b00640b980790125008e00c80150026045c0b98163012632743a383cf00f2008c01a8013069e0a84470819b26220c8a00cc041022e00dc1b7801300460054001817301260064940804700ae0c2437580851b0a137425e844906ca32742f087471a7a520c0b4408580060c24099851921d61b440118035002a004c1a780df233201648778499063203c40768d350c2202b46134057808e010400c81330a320dbc00a8013069e000c9d086f70b1e125c250815b01be23e2023c041003200dc00a928101ca008c00a80031b0a13743a78448803305cc0498041022e00dca3a836f0026008c00a834f0006522415080570c9e43a400c891b01c6039418c80471a6a068c14487b921f22234322881b102a34443a3816d06ca137420c833d0b420b7a00cc2a10046004c1a785d3031601142f780190acd015e37786eb0bf9010601b836f0026005400180410162038c06f80072912472482686eb237a246c21484b104960b3a003c0071cda395c3158056808305cc0098319006e0dbc011804703460684042801922b60a840038e57008239d2042c013008e068c1b7834f04a6087c27c806182e6000c0038e571ce2189c73940478046004c1a782510fd2159c4a14037806a004c1a78003006d008e01a8013069e000c0118037832e30f41f28031a0fa379a011c02302f6446c0094023802602d418c8035002a0d3c001803701ae011c030948905420dac2a98705006234d421d864f010a07b4011813909ae3dd47ce842d1c29021600980b50006112c0d2891b21920912030c047006a005401b80d7022e04cc94080850da21464045809700c20a3c40186d321121d241c8873700e2052204bc39103d9022e00980b50632137406590870e960e4482d871f077e10ca042c6130e0a0ae416a84dc808f00dc08b81730126004c05a8319008e04cc0078079802a004c0cc8c9d0e8e42242734047802a004c1a7946d05420dac6968d3502c606fc64e81a90e8e1dbc0bb83db051e05c201bc1730026011c192831f043e01e4a388d2d0dfe2f6c01b40798026011c10f831f002a01e4a448409209a472438281d50d160a242f681a328a501e60b9800700ae07b42258e6d0c56395a02bc0031ce1)))) (q (q (ReplayFast.packedGroup 6 0x36412c80070022301403080cb001200348bf802e801b001c602800d09d6018400891a7000e301400684e9227e006c016809d00120f8c008841f00720364005809280770ee41de8af280731af48e785bd10b22f7c136402d800e00cc03480d90501006e2c38007180a003404e84eb00c2004481f91a6801b158c0038c050022037c016845b157a0034880854d1f7900360038011005a002422e90f3006603641f18069050200346f884f304ca0d5c09e8e30801b001c602810d01be00b42b1886d00121174879845b09e200cc06c802907c6006c01c807507ca231c0478225028e16a4006845f010d00e622f8ad305322812017c00700120f8c0198069002237c4279826506ae0d9c79a402d800e301400087a3000e301489f810d0d7a0c2c00380df002200241f181d304a2001c602913f021a1af4006c007002200cc06c806907960a0400483e3001a004e1df84f2801b002c5284009800e02e40048c0500ba1164002800101fe00340ef84e307f6004a004c009000e00cc05c805d00fe081422c802f021604340008005083604641cb811311c240cc03084fb07f602ec0148011007200b4560865b05861c1c0a3825b044e1bc448d4039800e02e402e8459005e042c0868001000a106c05d80110d2e008c020891a805f002405c80070066116402e807f000200348288204801b02e402e80330232044c470903080131164003803300b601fc00481c3001a40c40e3913d020d0036003803300b601fc00481c3038e02e40858061014a0074000846111fa0fec89e8023020e061407e4009800e00cc02d807f017211643ac8b09039644f2003c011001a039c20e8007005e0024008800728820efc08240098022003407380090146032c0038091004200a401c8b8f013626e443185748073001c008800d01ce028c00480cb06b6008401c803b22da02d4a20806301220a5c25a8305121a2982031c0110b8a0cb201dc011001a039c003841d005d00260038011001a039c20e8009005f056c8af891a8013001c0089441001201c47c78da106be3dea004c0072882004400680e7007245b42b180730796000400480ab005e04843608280805f001c017803b07960044006807301ce00e48b680b50ac6008401490e1087e15143e594b310de224201dc011001a039c01c916d016a5104014847307720ef40438a9a805f004400680e7007245b40398001001202ac0039441026601ac2c690e08013053c22e8410800f004400680e701721164003803b005d001e000800704721044004400d8022035400691ed00c62934004904b098602e4000905b081e246a009c5890309003600880d502b6004c046800d01a20324050856302662b9c524858d038616e2064c0a301aa00440ad8013011a003406885890192017c09990c902622b9c1b882f308ba09fc23c8223030903260088013014324641ab8722812752cc01b407180e20eec1d58f7280e3364c1ab8d98801b056c2b1839b019a0034874807107760d5c6ae813d1ac50236008815b0ac6035405c80a30182042422c858900be086452684fb011a035c049800d073243ac17882f303b1024e05c80a308b213ec046805f11c2102c3af80fc8027004c00880c902b6158c060886d0189004e00880c902b6024c0668563073643a405080131b410286050801e81270044064815b002635dc6ca80d5012603462c380610ac6004487080e5019610841fd860c8193004c6bb80111b2a47b4049c6231b3d004e04980130656032426180d500c647b452680110012412c2ae8f9d1a6618740688f9a8193024c26189150191004e06a809300c629348f680111a3a3c447c5861d1f1215a4009834d154e103c07f84c2802700447c48d1d01aa018c52684c3018a034400940938022024c1af8f3a812f0304864409380223dac04984011e0e056c2b180e3012e03962c385c71f7a051c04e808b021a481a071c3cb012f188c7bc40939e0e00443148f6a80d3016c89d4011812e004404980e5002a01e406689f88023048c07280690146038c0498097207204948af861707c21164008907b09f64144022831917ba081c0de412580f2024c04b8125024e01144a781110759049e0958125024d04ae0928fa8824f3eb43108f28824b049430c86271e5904967d5861d1e49048e04b801501ca001a090c4ed0a81034e870858d0b0e0a0406983f6818f01b4721832b1241025606283ae80df0c4c063401380de004c2af886d018201bc009812300de02548389209002643a4050409580de3014009402d869e00b403f9315003901be03c801900de0022038d1f7069901be4a7913c80272404009401f80f2006401480210242056c828916d019a048c00f803913d6094413a826b00de01c40928dd51d6e39047c48193012a1d42092c40106be10146e84121805201e400c80df02420494828803320e227ac128827504f20d646e884051eed049609080d900320f2c143412180f2006460281208247253c87041219e223e1c01990710c4e0e8a005c3b9050e0412004c0090b3e412a004cbf90002116405c80a3047213ec1bf839b154e00240054105877207947b5400b8146041411c800b05b1046e2468e02823301840a88ff6822302e4088402f8172438429f802e822704245f680c88113082c044820c8223028c10940038aee000a087c4ab0005) (ReplayFast.packedGroup 6 0x3cec0a08e330bee11dc235802b00e6418479f909701c2004c194402b800202b40088034804b004400e8e6d00da000401280b101ba056c79d81411c660e440058f410056030404b924f09da2444700402580223bd40368001015a0e441c9815b184600947a0861d1e7d007608b806d0022018c48c4015815a0002003c0111e6100161f78001800a000400a4005800e12540024001800e02c4023910f0796000423290e1003a02cc2cd801100f200241e8859d0c3a170a00ec7a3129d001600c80048013002400383ef00223d1400e803d007201d201ec009000e00741ec807e803b036401e801d1c3100f600483ef000d007600880d90106384a004c3ed000a00740048014803b02c400880d9003a015a004c059001100d6030803d006901860ad85631f1e3c8c3118fa500c218a47d1403d9e8a04fc73d815b0ac6008400389f91e0603b401e8623018a0e4423b8131022a3d8c099924f00160a8407390a50d9e50d201ac15b0ac635f46cc80350c523694030c08500c2456a042c085013a3ef2041c62b1bf901fe212862b1e1d01d62128f808013004404a4005802203140048039000e02c400880d9000a015e29f80d2807300745fa4015800a001a004c007002a00e402b859b001203141d640578072166c00380570b3600242c88d990c3e369a01cc0391b32368c03a85870b16369c2118d9280eb00e46d18075000d00e6003803908e2390a03ac0b107d500e603a835f1cf6001c23880b1027600e471f4075800e015e23880c6803f02c4003807d0b66007a019c9231631007e008808902b500160008465003e00540238019001200cc03a800502b2015a03cc019000d01c6067879480d70bb41e14069813a4f8a031c0191e89017608f83b080930e440f0801f000d00ee77a80791e0500e62c590e08047152c9bf401d8022031200dd0e902624c0455b400d88b2008a005c0b100160374014800d0bf2006c010801d0cba19cc194401d803a00e44f38457155500e69ee803b23ce1b7200dc5f901c2026c01083d5194a11548a1400d8162002c1f7805d01620044031800d0172120c062400d8162002c2c3805d072a028c2d6821901ba003435b86bd00364fbc0a380110c2620cc099891900e601a463192c2803703ac0518021022a053c155814700e64b0a006c0b113f202c4005858701ba028c008808509de184c15980630b5a086423b800d1fce460c363400d8162004400583950b6600e406a8021017a47a4035800d093e35f2006c011001a006c6d2400d827e01247d1830d001a3b2a035c0111d0637942128e8a80c702c41eb800a80bb02c40058587056603742d685b308ba116c0a3821f00c601740c34069887a07c202ec4f10162117402e845908d6184c1d0809f0265018e12883c323d1017606f80d90719016e1e08932808702fca1a905e8083108c2168e008077142428289d2807309448d7933a806f028c0568084805b116c31d80ea804b253c2db4009805a0024012835f1b4500b67ca8f73076a3662012c3590011007e008801f00320f7a00fc0b1015a16f200dc6291b310036012855b0ea607ba004cf810656364a003c011000e00cc005800d073624040518009010a027480281268013001c008800d0012458c01680a3120200cc1cd801f0196401400d402d8012001c00683b900420044051890120a2458c01480df03a6094425a8a7b0082032c54f80fb1539003600680730022002c1ef401da7ba20c2006c0110016003407c810c8037002c008891a801b043400880070012458c01980d901be008401480610bf2003403f800500b62af408792c3003a00ec01b80cb200a401c309860d0086163c25393a51ff204cc00d93dd1bce300c01640378022001c06f8abd006e00248098397007101061dc83bd153500e600380df01b2002c0048011040a010c8039131055618f4697847727e900de00490130022001c0059163004200a42b881fb0e0e1bc40208c0300ba08a4099801b06b60c9c01c8037077a2f340418b3080bb0a9c17040419bce419c099403b8022001c014800922c6002c01d80410071016e003800d000a00cc00080d90836117446390c480830ee41de8b8a8077001c0068005006601fc008800901b200a403080cb0c26029400e845d258618342c793a50266006c1d88701171d00e62a18f3a805b074c0164037823a26aa016ca7b10622a7a006c00700b617e408680d900c20024008800d0196184c016802fa3060dc40d3402d800e016c02c80d905fe00b400dc0070012458c005801a805b001c02c8075004200a4004802d005e0ec408e89ab11c60c1c5b2402f8052002c004801104ce326c14c8b8e805b288c2f4896300270ce447d400d8012404c003805900ea0084014916300160044009800d0a86418a006c0210052003400dc011016e120431580ee80270ef41dc800d9272275c5c58bcd060e28ea005c0070016161c602801100c20f2c065903f200e0e92005c00701b2001c005853f001200348bf83e308be001c01980690502002c29f8009001a45fc17d847701ee0044009800900222bcc01d8ac502360cbc0b386de8017001c6028009001a45fc03083e3006601a400880cb003600b4140800b296600a401780368017001c004802d07c60044005402f8d6e0bec22f8af5158a2bdc5f48ad2805b0364003401b800e)) (q (ReplayFast.packedGroup 6 0x32000c001015a002c0108007000a00a4006c019137a26e425c8029000a00f40038021119626dc21e8024801700840038005005200f44db809b0e9e10f44c2800302060e7425a9279102e3f2c80f9089004e34640b74007800a00f401080070016003c006801313a6228c00f8968802710c40064007800e002e009800c800f00a4003800a801b00140108007007a274400489e6800f0014010800d002e2764676942d27ba3f2c3c98006802f0034009c005007a008442387930f2a3f2c7e7947b124d004668c8026801b0014010800d290e12d44238006801b1e4c7e58001015202741ad8005004242240b6816f022e31a2002c005007a007408f80130052008c3808b86800b004c014809b007a000400880a3015a032c5178b83003a0274009802908f6026c517800d000202b401e811f002212e4002813316860cbc3758128800b007423d803d023e000405684b9002600a404d809d001a4b145178b1106e6001437591c9013a004400080ad0146032c0098029003a11ec04d86d1007a00ac016807701be43cc00d8a4d002e1174908402d803a11ec03390e9007a008400080111846039c3418042805702740068001095a2b9a002c025013a004437d832f20ea0a1c06c8004804b00440018e85026641d40338068803b008c00e809d002600f4014800116fe003c5c1809b258a2c4400680cf0e8e421c8448ad100562d0a011c013087a0fe40148791013500760098023004a0072004c60124da3f241fc843d105a0024244402787f223d2012c013007a00a404d870701b62e1c40380f7020203c4019402380260044062801d807a00a45bf8b8f1246026a00cc029001e030c045805d1295004e00980190026009419c8cad0f263f2c00e8459000202a405c835b007a42240b6835d16bd007619c8cad0f2a1cec3c9901f1f960d6c01e80010026009400e8a0310aa24fc398809101ee116405d856d072a00b40138a6700461d3c84481ad157619ac586402d800202a40a88045063202bc8448cdc804f000400880c5007a0444013874f21122954539802b895a193a013c459014602e401e806a804b0074009802900170044005401d8026003c0128299003e0072012c01306724d143ca80cf0026003c19c8025007a1d045e2402586724d143ca873b06b6003c606893f0e622cfc07b80f0803b00646068a4480330ce40388cac8027004c19c8ced181a0d6c01e8bb917f62f42009c35b067232b43c980130d9606040254013867232b43cc87ff0f2a1cec01e8ced00260dcc061809d06b62f345db8a0310aa24fc3988a9d01222ccc07b834f1a2a040c18c82a10c6234d451e8af503461f2c2fc818280270ce46768cad0f263f2c009908916c9004e19c8cad0f2a00f4676835b0f6a1f345fd8a8f193a2c92006c001002200da005c707018900261ce84250005001e01083810d3a0a444d081031321001602f801102b6158c0008595026604c486482f3014603cc016847922660aa4573400380320024008891900060014003800101b2002c029800d08fe3b8408e8038801b004479d400b8032002401d8003000a004c0128007000200446f08e51009e10b42c2804d1d0e1d743d283a708f61204375802f2211002600180050026009400c800700020044004807700163bd47708e330b0a015406c80df1c02371c02682610102009c3ae84170f4a03a46a883a6801703b40008077233243240068029014e1a4c3834009802600d2001c0030026000400883ef1b01000e00c800b00760024000801102b601dc03e8925000a008401480df0056463c018801d020e000c278805a8063006401d80110002056c03e8c091d6e00141e38233096a225c4f6402b8952120400ec9f3052e288a005c011003200040ad807d0012302475b8005000e40dc06f800b1e7600447a18ef51b8e11f411989f280170004008801902b601f481b80c080130004008801902b601f4004800b206e0e44008801902b6004c012801d0146030487980f300e6037c0ab400b8032002400580010022056c49283910726000403b807d01b2037c3f4825100de06b41f4809880170004008815b00ee24941a780310751002600c80110002056c03e8013003a01dc44c85930a8a0004008891b07224602002c01300320074000801103c20024002815b07ce47a403b80510ae2002c8f085450b2601242f7891a801700445f240058012002c002805103c20064009801d0022246447991e900ca16348f0400b801207840098025000e00040088eb7006a01dc06c80df0fd2094461980f50016086c1268313094e15f48159275223225348f782c6801707840088c2122023bd40f18d52801300a40098007002200243708d8100160364020400b83c200040088d811e8201ec80281ab00920f9c005918a801307840098025002200fc004811700760a541478a8314960274045837500422a0453f84b5258a168452d91571e7a03dc3b0402580220092004c03f003200ec0088919001200ac14a8a8314f6022c53f84b91e7500fe00882991de900f61c8800080731614237403580223602015c1090033004c0088019004b00246cc401d800200440a8814f12662faa009c01d00da004400988f3004a338477a83f503ea00fc45f8f3c804b00447364013803a01b400080111cda338401480250042028c05683950722) (q (ReplayFast.packedGroup 1 0x1c4db800100122702000c005007a00840148007136e00044cb809b26d2205c7e5901f001610f48448003134a0e74008400b800a00840148007002a) (ReplayFast.packedGroup 0 0x1401e80210052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34515 : (runProg 6 (evenMask 217) (s34515,get4 s34515 0) p34515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z5330,Z1031,Z1031⟩,⟨(R (R Z1920 u97 97) u103 103),Z6034,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7120 u28 28) u92 92),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z5462 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2199,(R (R Z6360 u28 28) u92 92),Z2199,Z2199⟩,⟨Z3032,Z7364,Z3032,Z3032⟩⟩,⟨⟨(R u12 Z471 12),Z4531,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),Z5585,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3300,(R (R (R Z7641 u28 28) u88 88) u92 92),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5102,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5720,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z6831 u28 28) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3574,(R Z7786 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5363,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u56 Z2847 56),Z7180,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4370,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1281 93),Z5500,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3054,(R (R Z7490 u28 28) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z522 12),Z4579,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),(R Z5615 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6608,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3337,(R Z7671 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z926,(R Z5125 u126 126),Z926,Z926⟩,⟨(R u39 Z1771 39),Z5776,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u56 Z2646 56),(R Z6868 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3642,(R Z7822 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,⟨Z1121,(R Z5410 u126 126),Z1121,Z1121⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6142,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2934 113),Z7265,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4434,Z300,Z300⟩,⟨Z1350,Z5522,Z1350,Z1350⟩,⟨(R u12 Z2262 12),(R Z6460 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3092,(R (R Z7520 u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z580 12),Z4698,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),Z5653,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R Z7708 u28 28) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z960,Z5147,Z960,Z960⟩,⟨Z1827,(R Z5814 u126 126),Z1827,Z1827⟩,⟨Z2681,(R Z6974 u88 88),Z2681,Z2681⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4187,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5437,Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z6246 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2988 106),(R Z7338 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z392 72),Z4479,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1384 u28 28),Z5548,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2314 109),(R (R Z6502 u28 28) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R (R Z7580 u28 28) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z711 80),Z5079,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5679,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2550 113),(R (R Z6768 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3512,Z3512⟩⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨Z1853,(R Z5984 u88 88),Z1853,Z1853⟩,⟨(R u56 Z2748 56),Z7060,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),(R Z5338 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1946 u34 34),Z6050,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2828,(R (R Z7126 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z226 65),Z4334,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1202,Z5468,Z1202,Z1202⟩,⟨(R Z2210 u47 47),Z6378,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3037,Z7375,Z3037,Z3037⟩⟩,⟨⟨(R u106 Z492 106),Z4543,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1473 29),Z5592,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6578,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7654 u88 88),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5106,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5738,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2603 113),(R (R Z6835 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z7798,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5376,Z1095,Z1095⟩,⟨(R u39 Z1990 39),Z6094,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2856 56),(R Z7229 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z283,Z4382,Z283,Z283⟩,⟨(R u93 Z1293 93),Z5507,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨(R Z3073 u64 64),(R Z7505 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z531 15),Z4599,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1495 93),Z5622,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),Z6618,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,(R (R Z7681 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z931,Z5129,Z931,Z931⟩,⟨Z1799,(R Z5781 u126 126),Z1799,Z1799⟩,⟨Z2663,(R Z6905 u88 88),Z2663,Z2663⟩,⟨Z3653,(R Z7836 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4155,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,Z5419,Z1139,Z1139⟩,⟨(R u56 Z2047 56),Z6154,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2950,(R Z7308 u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4449,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z1355 u92 92),Z5529,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u106 Z2271 106),(R Z6468 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3102 u92 92),Z7547,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4706,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1527 93),Z5660,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R (R Z7713 u28 28) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z970,Z5156,Z970,Z970⟩,⟨Z1837,(R Z5855 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z6986 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4265,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5442,Z1167,Z1167⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6258,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3004,(R (R Z7342 u64 64) u88 88),Z3004,Z3004⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨Z1401,Z5554,Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R (R Z6510 u28 28) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u47 47),(R (R (R Z7587 u28 28) u64 64) u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5087,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5699,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z6795 u28 28) u92 92),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3528,(R (R (R Z7732 u28 28) u64 64) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z995,Z5313,Z995,Z995⟩,⟨(R u98 Z1857 98),Z5996,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2754,(R (R Z7084 u28 28) u92 92),Z2754,Z2754⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5347,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1957 98),(R (R Z6060 u28 28) u92 92),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7148,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z4349,Z247,Z247⟩,⟨(R u56 Z1210 56),Z5476,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2215 u47 47),Z6386,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3043,Z7379,Z3043,Z3043⟩⟩,⟨⟨(R u106 Z504 106),Z4550,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5599,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6586,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3319,(R Z7660 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z904,(R Z5113 u126 126),Z904,Z904⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5744,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,Z5381,Z1106,Z1106⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6122 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7239 u28 28) u92 92),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4410,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,Z5511,Z1316,Z1316⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7509 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4615 u126 126),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5640,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2480 80),Z6630,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3375,(R (R Z7697 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z936,(R Z5136 u126 126),Z936,Z936⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5788 u126 126),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2670,Z6924,Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4170,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z5425,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6190 u28 28) u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2964,Z7324,Z2964,Z2964⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4461 u126 126),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1359 u92 92),Z5533,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u106 Z2280 106),(R Z6476 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7563 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4726,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5667,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6694,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3488,(R (R Z7718 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z980,(R Z5163 u126 126),Z980,Z980⟩,⟨(R Z1844 u34 34),(R Z5862 u126 126),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2731,Z7002,Z2731,Z2731⟩,Z3735⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4294,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1173,Z5449,Z1173,Z1173⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6280,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3018,(R (R Z7347 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4507 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,Z5572,Z1405,Z1405⟩,⟨(R u109 Z2322 109),(R (R Z6518 u28 28) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,Z7630,Z3246,Z3246⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5091,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1590 93),(R Z5707 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R (R Z6818 u28 28) u88 88) u92 92),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3540,Z7774,Z3540,Z3540⟩⟩,⟨⟨Z1002,Z5318,Z1002,Z1002⟩,⟨Z1861,Z6004,Z1861,Z1861⟩,⟨(R (R Z2782 u120 120) u126 126),Z7100,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,Z5354,Z1065,Z1065⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R Z7162 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z265,(R Z4362 u126 126),Z265,Z265⟩,⟨(R u56 Z1219 56),Z5494,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2229,(R Z6404 u88 88),Z2229,Z2229⟩,⟨Z3047,(R Z7387 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4569,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1487 93),Z5607,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6598 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3327,(R (R Z7666 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z921,Z5118,Z921,Z921⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5751,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,(R Z7814 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4138,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R u49 Z2907 49),(R (R Z7244 u28 28) u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z291,Z4418,Z291,Z291⟩,⟨(R Z1329 u28 28),Z5518,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u12 Z2252 12),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3084,(R (R Z7515 u28 28) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R Z564 u79 79),Z4681,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1503 29),(R Z5645 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z6648,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,(R (R (R Z7704 u28 28) u64 64) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z954,Z5142,Z954,Z954⟩,⟨Z1823,Z5806,Z1823,Z1823⟩,⟨(R Z2677 u120 120),Z6952,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4181 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6210,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2976,(R Z7334 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4467,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1378,(R Z5540 u126 126),Z1378,Z1378⟩,⟨(R u45 Z2298 45),(R Z6488 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),(R Z7571 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5074,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5674,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z6751,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R (R (R Z7722 u28 28) u64 64) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z984,(R Z5181 u126 126),Z984,Z984⟩,⟨(R u98 Z1848 98),(R Z5872 u126 126),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2742,Z7016,Z2742,Z2742⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4310,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1192,Z5455,Z1192,Z1192⟩,⟨(R u106 Z2185 106),Z6350,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3028,(R (R Z7351 u28 28) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z460 12),Z4515,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1409 u92 92),Z5578,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6526 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R (R (R Z7637 u28 28) u88 88) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5097,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5714,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2579 49),(R Z6823 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3563,Z7778,Z3563,Z3563⟩⟩,⟨⟨(R Z1014 u28 28),Z5326,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6014,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R Z7111 u88 88),Z2787,Z2787⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5331,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u56 Z2796 56),(R (R Z7121 u28 28) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z5463,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2203,Z6366,Z2203,Z2203⟩,⟨Z3033,(R Z7369 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z473 12),Z4534,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1469 29),(R Z5586 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3309,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z3309,Z3309⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5103,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5722,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z6832 u28 28) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R Z7790 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z5367,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1983 39),Z6084,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2850 56),Z7181,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4374,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1286 93),(R Z5501 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩,⟨Z3055,Z7498,Z3055,Z3055⟩⟩,⟨⟨(R u15 Z525 15),(R Z4582 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1492 93),Z5616,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6610,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3339,(R (R Z7672 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z927,Z5126,Z927,Z927⟩,⟨(R u39 Z1772 39),(R Z5777 u126 126),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u56 Z2647 56),(R Z6873 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3644,(R Z7826 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4150,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,Z5411,Z1127,Z1127⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6146,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,(R Z7271 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z314 15),Z4435,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1351,Z5523,Z1351,Z1351⟩,⟨(R Z2263 u42 42),(R Z6462 u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3095,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4699,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1508 29),Z5654,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R (R Z7710 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z967,Z5151,Z967,Z967⟩,⟨Z1828,Z5815,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6975 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4254,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z5438,Z1155,Z1155⟩,⟨(R u109 Z2128 109),(R (R Z6250 u28 28) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2992 106),(R Z7339 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4489,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1385 u28 28),(R Z5549 u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),(R (R Z6504 u28 28) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7582 u28 28) u92 92),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z5082,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1566 29),Z5693,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6770,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3515,(R (R (R Z7729 u28 28) u64 64) u92 92),Z3515,Z3515⟩⟩,⟨⟨Z990,(R Z5190 u126 126),Z990,Z990⟩,⟨Z1854,(R (R Z5986 u28 28) u92 92),Z1854,Z1854⟩,⟨(R u56 Z2749 56),Z7064,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5339,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1948,(R Z6054 u88 88),Z1948,Z1948⟩,⟨Z2831,(R (R (R Z7127 u28 28) u64 64) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z227 65),Z4345,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,(R Z5471 u126 126),Z1203,Z1203⟩,⟨(R Z2211 u47 47),Z6380,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3038,(R Z7376 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u106 Z495 106),(R Z4545 u126 126),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1474 29),Z5593,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6580,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7655 u88 88),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5109,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3593,Z7799,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,Z5377,Z1096,Z1096⟩,⟨(R u39 Z1993 39),Z6106,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2859 56),(R Z7232 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4399,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),(R Z5508 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7506 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z554,Z4603,Z554,Z554⟩,⟨(R u93 Z1496 93),(R Z5623 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2471 80),Z6620,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3357,(R Z7682 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z932,Z5132,Z932,Z932⟩,⟨Z1800,Z5782,Z1800,Z1800⟩,⟨Z2664,(R (R Z6906 u28 28) u92 92),Z2664,Z2664⟩,⟨Z3656,(R Z7839 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5420,Z1140,Z1140⟩,⟨(R u72 Z2069 72),Z6156,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2953,(R (R Z7309 u28 28) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4450,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z1356 u92 92),(R Z5530 u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2273,(R Z6470 u88 88),Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7551 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4707,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1528 93),(R Z5661 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R (R Z7715 u28 28) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z971,Z5159,Z971,Z971⟩,⟨Z1838,Z5856,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R (R Z6987 u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩⟩,⟨⟨⟨Z139,Z4266,Z139,Z139⟩,⟨Z1170,Z5443,Z1170,Z1170⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6262,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3005,(R (R Z7344 u28 28) u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z408 1),Z4495,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5556,Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R (R Z6512 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,Z7608,Z3242,Z3242⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5088,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),(R Z5700 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6803,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩,⟨⟨Z996,Z5314,Z996,Z996⟩,⟨(R u98 Z1858 98),Z5998,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2770,Z7089,Z2770,Z2770⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),(R Z5350 u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,Z6066,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7151 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z255,Z4350,Z255,Z255⟩,⟨Z1212,Z5478,Z1212,Z1212⟩,⟨Z2223,Z6388,Z2223,Z2223⟩,⟨Z3044,Z7381,Z3044,Z3044⟩⟩,⟨⟨(R u106 Z505 106),Z4551,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),Z5602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,(R Z7661 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z906,Z5114,Z906,Z906⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5745 u126 126),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,Z7804,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4126,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1107,Z5384,Z1107,Z1107⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6124 u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7240 u28 28) u92 92),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4413 u126 126),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1317,Z5512,Z1317,Z1317⟩,⟨Z2248,Z6436,Z2248,Z2248⟩,⟨Z3079,(R (R Z7511 u64 64) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4618,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1500,(R Z5641 u126 126),Z1500,Z1500⟩,⟨(R u80 Z2481 80),Z6632,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3432,(R (R Z7698 u28 28) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R Z1815 u97 97),Z5802,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2674,(R Z6947 u88 88),Z2674,Z2674⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4171,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z5426,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,(R (R Z6192 u28 28) u92 92),Z2083,Z2083⟩,⟨(R Z2970 u42 42),Z7328,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4462 u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1360,Z5536,Z1360,Z1360⟩,⟨(R u106 Z2282 106),(R Z6478 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7564,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,(R Z4730 u126 126),Z671,Z671⟩,⟨(R u93 Z1534 93),Z5669,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R (R Z7719 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z981,Z5164,Z981,Z981⟩,⟨(R u98 Z1845 98),(R Z5866 u126 126),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2734,Z7004,Z2734,Z2734⟩,Z3738⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4295,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1186,(R Z5452 u126 126),Z1186,Z1186⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6286,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3023,(R (R Z7348 u28 28) u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5574,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R (R Z6520 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R (R (R Z7634 u28 28) u88 88) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5092,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),Z5708,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R Z6820 u88 88),Z2575,Z2575⟩,⟨Z3542,(R Z7775 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z1005,Z5321,Z1005,Z1005⟩,⟨Z1864,Z6006,Z1864,Z1864⟩,⟨(R Z2783 u120 120),Z7103,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z5357,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1967 98),Z6074,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 Z2843 56),(R Z7169 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z267,(R Z4363 u126 126),Z267,Z267⟩,⟨(R Z1222 u8 8),Z5496,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2230,(R (R Z6406 u28 28) u92 92),Z2230,Z2230⟩,⟨Z3049,(R Z7391 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4570,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1488 93),Z5611,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6602,Z2435,Z2435⟩,⟨Z3331,(R Z7667 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z922,Z5121,Z922,Z922⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5752 u126 126),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2628,Z6863,Z2628,Z2628⟩,⟨Z3618,Z7818,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,Z5405,Z1117,Z1117⟩,⟨(R u39 Z2032 39),Z6136,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),(R (R Z7246 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,Z4422,Z292,Z292⟩,⟨(R Z1330 u28 28),(R Z5519 u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2259,(R (R (R Z6451 u28 28) u88 88) u92 92),Z2259,Z2259⟩,⟨Z3086,(R (R Z7516 u28 28) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u12 Z567 12),(R Z4686 u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),Z5646,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z6650 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R (R Z7705 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z955,Z5143,Z955,Z955⟩,⟨Z1824,Z5808,Z1824,Z1824⟩,⟨Z2678,(R Z6958 u64 64),Z2678,Z2678⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,Z5432,Z1149,Z1149⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6224,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),(R Z7335 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z386 72),Z4470,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1380,Z5541,Z1380,Z1380⟩,⟨(R u45 Z2299 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),(R Z7575 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5075,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5675,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2529 49),(R (R Z6753 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,(R (R Z7723 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z985,Z5182,Z985,Z985⟩,⟨Z1849,Z5974,Z1849,Z1849⟩,⟨(R u56 Z2745 56),Z7017,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4314,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1193,Z5458,Z1193,Z1193⟩,⟨Z2189,(R Z6354 u88 88),Z2189,Z2189⟩,⟨Z3029,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z462 12),Z4518,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1410 u92 92),(R Z5579 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6528 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R (R (R Z7638 u28 28) u88 88) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5099,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5715 u126 126),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2586 49),(R Z6826 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3564,(R Z7781 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1018,Z5327,Z1018,Z1018⟩,⟨(R u109 Z1905 109),Z6016,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7113 u88 88),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5334,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1940,Z6046,Z1940,Z1940⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7124 u28 28) u92 92),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4329,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),Z5464,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2205,Z6368,Z2205,Z2205⟩,⟨Z3034,Z7370,Z3034,Z3034⟩⟩,⟨⟨Z476,Z4535,Z476,Z476⟩,⟨(R u29 Z1470 29),Z5587,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6574,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u120 120) u126 126),(R Z7652 u88 88),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),(R Z5723 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2591 49),(R (R Z6833 u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3578,(R Z7793 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),Z5368,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1984 39),Z6086,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2852 56),(R Z7203 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4378,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1287 93),Z5502,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z6420,Z2237,Z2237⟩,⟨Z3060,(R (R (R Z7501 u28 28) u88 88) u92 92),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z529 15),(R Z4583 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1493 93),Z5619,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6614,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3341,(R (R Z7677 u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z929,Z5127,Z929,Z929⟩,⟨(R u39 Z1782 39),Z5778,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2652,(R Z6877 u64 64),Z2652,Z2652⟩,⟨Z3649,(R Z7829 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4151,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,(R Z5417 u126 126),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6148,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4446,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1353,Z5526,Z1353,Z1353⟩,⟨(R u106 Z2269 106),(R Z6464 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3100 u92 92),Z7533,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4702 u126 126),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5657,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6662,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R (R (R Z7711 u28 28) u64 64) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z968,Z5152,Z968,Z968⟩,⟨Z1835,(R Z5816 u126 126),Z1835,Z1835⟩,⟨Z2705,(R (R Z6981 u64 64) u88 88),Z2705,Z2705⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4258,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z5440,Z1158,Z1158⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R Z6251 u28 28) u92 92),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R Z2994 u126 126),(R Z7340 u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4491,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1386,Z5550,Z1386,Z1386⟩,⟨(R u109 Z2316 109),(R (R Z6506 u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7583 u28 28) u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z722,Z5083,Z722,Z722⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5696 u126 126),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,(R (R Z7730 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z992,Z5191,Z992,Z992⟩,⟨(R u98 Z1855 98),(R (R Z5988 u28 28) u92 92),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u56 Z2750 56),(R Z7067 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5340,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1954,(R Z6056 u88 88),Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),Z7138,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4346,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1205 56),Z5472,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2212 u47 47),Z6382,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3041,Z7377,Z3041,Z3041⟩⟩,⟨⟨Z502,(R Z4546 u126 126),Z502,Z502⟩,⟨(R u29 Z1476 29),(R Z5596 u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),Z6582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7658 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z883,Z5110,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5741 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,Z7801,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5379,Z1098,Z1098⟩,⟨(R u39 Z1996 39),Z6114,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7233 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4402,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1304,Z5509,Z1304,Z1304⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7507 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z558,Z4611,Z558,Z558⟩,⟨(R u93 Z1497 93),Z5624,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2478,Z6622,Z2478,Z2478⟩,⟨Z3372,(R (R Z7684 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z933,Z5133,Z933,Z933⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5786 u126 126),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2668,(R (R Z6921 u28 28) u92 92),Z2668,Z2668⟩,⟨Z3671,(R Z7845 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5421,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2071 72),Z6162,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2959,(R Z7320 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z329 72),Z4451,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1357 u92 92),Z5531,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2274,(R Z6472 u88 88),Z2274,Z2274⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7553,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4722 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5662,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R (R Z7716 u28 28) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z972,Z5160,Z972,Z972⟩,⟨(R Z1839 u34 34),(R Z5860 u126 126),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2719 113),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4270,Z141,Z141⟩,⟨Z1171,Z5445,Z1171,Z1171⟩,⟨(R u106 Z2174 106),Z6270,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3006,(R (R Z7345 u28 28) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R Z5557 u126 126),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R Z6514 u28 28) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3243,Z7614,Z3243,Z3243⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5089,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5701,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6807 u28 28) u92 92),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3536,Z7770,Z3536,Z3536⟩⟩,⟨⟨Z999,Z5316,Z999,Z999⟩,⟨(R u98 Z1859 98),Z6000,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2779,Z7091,Z2779,Z2779⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),Z5351,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u98 Z1962 98),Z6068,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7152,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z256,Z4351,Z256,Z256⟩,⟨(R u56 Z1214 56),(R Z5479 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,⟨Z3045,Z7384,Z3045,Z3045⟩⟩,⟨⟨(R Z506 u76 76),Z4555,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z5603,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R Z7662 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z907,Z5115,Z907,Z907⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5746,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2615 113),Z6856,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,(R Z7807 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5385,Z1108,Z1108⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6126 u28 28) u92 92),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7241 u28 28) u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4414 u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1327,Z5515,Z1327,Z1327⟩,⟨(R u12 Z2249 12),Z6442,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3080,(R (R Z7513 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),Z4619,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5642,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2482,Z6638,Z2482,Z2482⟩,⟨Z3433,(R (R Z7701 u28 28) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z944,Z5138,Z944,Z944⟩,⟨(R (R Z1817 u97 97) u103 103),Z5804,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2675 u120 120),(R (R Z6948 u28 28) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4178,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R Z5429 u126 126),Z1146,Z1146⟩,⟨(R u45 Z2095 45),Z6198,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2971 u42 42),(R Z7331 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4463 u126 126),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨Z2285,(R Z6480 u88 88),Z2285,Z2285⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7567 u28 28) u88 88) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4731 u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1553,(R Z5670 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6719 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7720 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z982,Z5178,Z982,Z982⟩,⟨(R u98 Z1846 98),Z5867,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u56 Z2736 56),Z7009,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4302,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1187,Z5453,Z1187,Z1187⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6290 u64 64),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3025,(R (R Z7349 u28 28) u92 92),Z3025,Z3025⟩⟩,⟨⟨Z455,Z4511,Z455,Z455⟩,⟨(R Z1407 u92 92),(R Z5575 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z6522 u28 28) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,(R (R (R Z7635 u28 28) u88 88) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5093,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1594 93),Z5711,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z6821 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3543,Z7776,Z3543,Z3543⟩⟩,⟨⟨Z1008,Z5322,Z1008,Z1008⟩,⟨Z1869,Z6008,Z1869,Z1869⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7106 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3876,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1076 93),Z5358,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1968 98),Z6078,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2844 56),Z7174,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4366,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1254,(R Z5497 u126 126),Z1254,Z1254⟩,⟨Z2232,(R (R Z6408 u28 28) u92 92),Z2232,Z2232⟩,⟨Z3051,(R Z7394 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4571,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),Z5612,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6604,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3333,(R Z7668 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z923,Z5122,Z923,Z923⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u56 Z2639 56),Z6864,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4143,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1118,(R Z5406 u126 126),Z1118,Z1118⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6138,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7247 u28 28) u64 64) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z293,Z4426,Z293,Z293⟩,⟨Z1341,Z5520,Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3089,(R (R Z7517 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u12 Z569 12),(R Z4687 u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R Z5650 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R Z7706 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z958,Z5145,Z958,Z958⟩,⟨Z1825,(R Z5809 u126 126),Z1825,Z1825⟩,⟨(R Z2679 u120 120),(R Z6959 u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4183 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1151,Z5433,Z1151,Z1151⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6238,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2986 106),(R Z7336 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4471,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1381 u28 28),Z5545,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6498 u28 28) u92 92),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R Z3182 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z5076,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1557 29),Z5677,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6755,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,(R (R Z7724 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z986,Z5184,Z986,Z986⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨(R u56 Z2746 56),Z7055,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4317,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1195 u88 88),Z5459,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2197,(R Z6356 u88 88),Z2197,Z2197⟩,⟨Z3030,Z7362,Z3030,Z3030⟩⟩,⟨⟨Z465,Z4519,Z465,Z465⟩,⟨(R Z1411 u92 92),Z5580,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,(R (R (R Z6530 u28 28) u64 64) u92 92),Z2329,Z2329⟩,⟨Z3296,(R (R (R Z7639 u28 28) u88 88) u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5100 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5716,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3566,Z7782,Z3566,Z3566⟩⟩,⟨⟨Z1019,Z5328,Z1019,Z1019⟩,⟨(R u109 Z1906 109),(R Z6026 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7117 u64 64) u88 88),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5335,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1945 u34 34),Z6048,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u39 Z2807 39),(R (R Z7125 u28 28) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z221 65),Z4330,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5467,Z1200,Z1200⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨Z3035,Z7373,Z3035,Z3035⟩⟩,⟨⟨Z491,Z4542,Z491,Z491⟩,⟨(R u29 Z1472 29),Z5589,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6576,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u120 120) u126 126),(R Z7653 u88 88),(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5105,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1648 80),Z5724,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),(R (R Z6834 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,Z7797,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R Z5371 u126 126),Z1091,Z1091⟩,⟨(R u39 Z1987 39),Z6088,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2853 56),(R (R (R Z7227 u28 28) u88 88) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z281,Z4381,Z281,Z281⟩,⟨(R u93 Z1292 93),(R Z5506 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨Z3066,(R Z7503 u88 88),Z3066,Z3066⟩⟩,⟨⟨(R u15 Z530 15),Z4586,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2468 80),Z6616,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3351,(R Z7678 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z930,Z5128,Z930,Z930⟩,⟨Z1789,Z5780,Z1789,Z1789⟩,⟨Z2662,(R Z6880 u64 64),Z2662,Z2662⟩,⟨Z3651,Z7833,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,Z5418,Z1138,Z1138⟩,⟨(R u56 Z2044 56),Z6150,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2947,Z7307,Z2947,Z2947⟩⟩,⟨⟨(R u15 Z317 15),Z4447,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1354 u92 92),Z5527,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u106 Z2270 106),(R Z6466 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3101 u92 92),Z7534,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4703 u126 126),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u29 Z1510 29),Z5658,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R (R Z7712 u28 28) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z969,(R Z5155 u126 126),Z969,Z969⟩,⟨Z1836,Z5854,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R (R Z6984 u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4262,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z5441 u126 126),Z1160,Z1160⟩,⟨(R u106 Z2165 106),(R (R Z6252 u28 28) u92 92),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2999,(R Z7341 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4493,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1400,Z5553,Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R (R Z6508 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7586 u28 28) u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5086 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 Z1568 29),Z5697,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R Z6778 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z993,(R Z5192 u126 126),Z993,Z993⟩,⟨(R u98 Z1856 98),Z5994,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2751,(R Z7083 u88 88),Z2751,Z2751⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5342,Z1042,Z1042⟩,⟨(R u98 Z1956 98),(R (R Z6058 u28 28) u92 92),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2835 u120 120),(R Z7144 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z244,Z4347,Z244,Z244⟩,⟨(R u56 Z1208 56),Z5475,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2214 u47 47),Z6384,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3042,Z7378,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z503 106),(R Z4547 u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1477 29),Z5598,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6584,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3318,(R (R Z7659 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z894,Z5112,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6849,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3596,(R Z7802 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z5380 u126 126),Z1102,Z1102⟩,⟨(R (R u39 Z1998 39) u47 47),Z6118,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7237 u64 64) u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4403,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2242,Z6432,Z2242,Z2242⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7508 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4614 u126 126),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),Z5638,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2479 80),Z6624,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3373,(R Z7685 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z934,Z5135,Z934,Z934⟩,⟨(R (R Z1813 u97 97) u103 103),Z5787,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2669,Z6923,Z2669,Z2669⟩,⟨Z3672,Z7849,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4169,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z5422,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2074 72),(R Z6166 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2961,(R (R Z7321 u28 28) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z332 72),Z4458,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1358,Z5532,Z1358,Z1358⟩,⟨(R u106 Z2279 106),(R Z6474 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7560 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4723 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5666,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R (R (R Z7717 u28 28) u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z979,Z5162,Z979,Z979⟩,⟨Z1843,Z5861,Z1843,Z1843⟩,⟨(R u113 Z2720 113),Z7001,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4293,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1172,Z5448,Z1172,Z1172⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6278,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3009,(R (R Z7346 u28 28) u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),(R Z4506 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5558,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R (R Z6516 u28 28) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3245,(R Z7629 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5090,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),(R Z5705 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6815,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,Z7771,Z3538,Z3538⟩⟩,⟨⟨Z1001,Z5317,Z1001,Z1001⟩,⟨(R u98 Z1860 98),Z6002,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7099,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),Z5353,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1963 98),Z6070,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2839 u103 103),Z7154,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z264,Z4358,Z264,Z264⟩,⟨(R u56 Z1216 56),Z5480,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2225,(R Z6402 u88 88),Z2225,Z2225⟩,⟨Z3046,Z7386,Z3046,Z3046⟩⟩,⟨⟨Z512,Z4567,Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z5606 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6594,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R Z7663 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5750 u126 126),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3616,(R Z7811 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R Z5388 u126 126),Z1111,Z1111⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6128 u28 28) u92 92),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2895 49),(R (R Z7243 u28 28) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z290,(R Z4415 u126 126),Z290,Z290⟩,⟨(R Z1328 u28 28),Z5516,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2251 12),(R Z6446 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3083,(R (R Z7514 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4675,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5644,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6640,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R (R Z7703 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z953,Z5139,Z953,Z953⟩,⟨Z1818,(R Z5805 u126 126),Z1818,Z1818⟩,⟨(R Z2676 u120 120),Z6950,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4179,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z5430,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2107 u42 42),Z6202,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2975 106),(R (R (R Z7332 u28 28) u88 88) u92 92),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z383 72),Z4466,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1376,Z5539,Z1376,Z1376⟩,⟨(R Z2293 u76 76),(R Z6486 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3179 u64 64),(R Z7570 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5073,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5671,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),Z6724,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R (R Z7721 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z983,Z5180,Z983,Z983⟩,⟨(R u98 Z1847 98),(R Z5868 u126 126),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2737 56),Z7011,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4306 u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1191,Z5454,Z1191,Z1191⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6291 u64 64),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3026,(R (R Z7350 u28 28) u92 92),Z3026,Z3026⟩⟩,⟨⟨Z459,Z4513,Z459,Z459⟩,⟨(R Z1408 u92 92),Z5576,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z6524 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R (R (R Z7636 u28 28) u88 88) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z819 80),Z5096,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6822 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩,⟨⟨(R Z1013 u28 28),(R Z5325 u126 126),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7110 u88 88),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u93 Z1077 93),(R Z5361 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1969 98),Z6080,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2846 56),(R (R Z7177 u28 28) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4369,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨Z3052,(R Z7489 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4577,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),Z5614,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6606,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3335,(R Z7669 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z924,Z5124,Z924,Z924⟩,⟨(R u39 Z1770 39),Z5774,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2645 56),Z6865,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3620,Z7821,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4146,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1120,Z5409,Z1120,Z1120⟩,⟨(R u39 Z2035 39),Z6140,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),(R Z7264 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z298,Z4430,Z298,Z298⟩,⟨Z1343,Z5521,Z1343,Z1343⟩,⟨(R u12 Z2261 12),(R Z6458 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3090,(R (R Z7519 u28 28) u92 92),Z3090,Z3090⟩⟩,⟨⟨(R u12 Z574 12),Z4691,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1506 29),(R Z5652 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R (R Z7707 u28 28) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z959,(R Z5146 u126 126),Z959,Z959⟩,⟨Z1826,Z5810,Z1826,Z1826⟩,⟨(R Z2680 u120 120),(R Z6973 u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1152,Z5434,Z1152,Z1152⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,(R Z7337 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4474,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1383 u28 28),Z5546,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z6500 u28 28) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R (R Z7579 u28 28) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z709 80),Z5078,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1564 29),(R Z5678 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6756,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7725 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z988,(R Z5185 u126 126),Z988,Z988⟩,⟨Z1852,(R Z5982 u88 88),Z1852,Z1852⟩,⟨(R u56 Z2747 56),(R Z7056 u88 88),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3760⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4318,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1196 u88 88),Z5461,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2198,(R (R Z6358 u28 28) u92 92),Z2198,Z2198⟩,⟨Z3031,Z7363,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z470 12),Z4530,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1412,(R Z5584 u126 126),Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3297,(R (R (R Z7640 u28 28) u88 88) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5101,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5719,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z6830 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,Z7785,Z3572,Z3572⟩⟩,⟨⟨Z1025,Z5329,Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z6030,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2794 56),(R (R Z7119 u28 28) u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34515 ok34515)
