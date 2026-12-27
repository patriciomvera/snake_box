import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 9003056057440805912656) (lf 57349)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 1130517865746268182) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1098959680723877908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1188989885655097350) (lf 112163273637964) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 16308936883) (lf 92369580621854) (lf 16308936883) (lf 16308936883)) (node (lf 14430036119) (lf 1130534361507938372) (lf 14430036119) (lf 14430036119)) (node (lf 7986913385) (lf 1107975676205760544) (lf 7986913385) (lf 7986913385))) (node (node (lf 10268876933) (lf 112163272949836) (lf 10268876933) (lf 10268876933)) (node (lf 417835) (lf 8855337969871575646252) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 936823494652723208) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 891820489365291044) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550798350) (lf 117659287601196) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 8322187342) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 8707908114877520871436) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 1108015258624950320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 1597518) (lf 9076897092324469669996) (lf 1597579)) (node (lf 1417261) (lf 810740302104395800) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 138005084799008) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 9076861015148939018260) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 864777995108745246) (lf 134702859493557) (lf 134702859493557)) (node (lf 761939) (lf 140754334384208) (lf 761939) (lf 761939)) (node (lf 210014640652382) (lf 140749836845088) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279848181766) (lf 11275534360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389140541) (lf 8265042160611307880494) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1098953083654111240) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 8707908128071660404772) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 105565196386356) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1130534357481406472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 936826793187606542) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309929) (lf 8707800052675719594040) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 92369916723224) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 774702707113295896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132505178579145) (lf 1130511269750145062) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662547) (lf 1107967979624464406) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794827) (lf 864790095440904244) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 95668786348078) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1098992666072973344) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301653) (lf 95668115193886) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 8265042163909842763828) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1098987169857306632) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 140750777270310) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 16107044918) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512009) (lf 1130537656284774412) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 8707610878401625505806) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424633) (lf 140750777516100) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10134560903) (lf 918841536971112478) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 1080947480969265176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 138005084799024) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416615604) (lf 9076734915458884042774) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1204243) (lf 10939760694) (lf 1204243) (lf 1204243)) (node (lf 106115288703145) (lf 109962437705800) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054815) (lf 8707529810309797806088) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 891803996690628644) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 13423149128) (lf 10268876937) (lf 10268876937)) (node (lf 11806208975238511067168) (lf 112158508154934) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892455) (lf 1153055654153191432) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 1107986671322202160) (lf 3211601) (lf 3211601))) (node (node (lf 96218610196615) (lf 13422788680) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1153055654555844622) (lf 7584211047) (lf 7584211047)) (node (lf 3408255) (lf 1071971073811923024) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080144436) (lf 9003074071839315427408) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 15033401440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510062301325) (lf 1130537656955863062) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946225) (lf 7674728321559367811092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 110512261111941) (lf 11275624572) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638579237) (lf 7527046288075924013086) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 138002669551696) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105818216) (lf 1062940778772611104) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 810731505810817156) (lf 112163273277516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548459) (lf 7379508373079091216430) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 140746615422984) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 1044943976207810596) (lf 3211559) (lf 3211559))) (node (node (lf 122056462221454) (lf 98967723868206) (lf 122056462221454) (lf 122056462221454)) (node (lf 97926681115943859833552900) (lf 1130480481410842632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040712) (lf 6051207674188580175886) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490145) (lf 1108019656671526960) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1153056760509939822) (lf 1089541)) (node (lf 59926672416805) (lf 92369177968664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 137999715532836) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 1107967979624333334) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1155085) (lf 107213927448620) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 900806792127774750) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765570287955020955674) (lf 1130538761970434152) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720439936224313406) (lf 1062957271447273504) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118208171548823) (lf 10200989720) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 1008901980485746734) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 7674674271766769500168) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 1153052357497307172) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 12080283700) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1130484879725854732) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 140747018076174) (lf 15906726091) (lf 15906726091)) (node (lf 3244397) (lf 1153035866164822072) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 783709903683698712) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329734856) (lf 1130533259983028262) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679253) (lf 9076626829067826954262) (lf 7852679253) (lf 7852679253))) (node (node (lf 9961593097067773902854) (lf 98966985883700) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407757334) (lf 98967321231412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 5460875831733246869512) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1099005860212703264) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 109961766567966) (lf 18143619751945) (lf 18143619751945)) (node (lf 516127) (lf 1008905279020630068) (lf 516127) (lf 516127)) (node (lf 107598678076773038304034852) (lf 8781587002582412951560) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 9076734924254977064998) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 12885540928) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 1130493675953225742) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 140747018207246) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539321) (lf 9076734940747651481668) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11208351879) (lf 107212987596830) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 900803496679899160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 138001998348344) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974951) (lf 1153049058022850582) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 105564055699520) (lf 12013707411) (lf 12013707411)) (node (lf 864792845361676440) (lf 109962438082632) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101321431) (lf 6789077433839769534472) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 828752495148138532) (lf 3277079) (lf 3277079))) (node (node (lf 253979) (lf 14362673238) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 918839885421969472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1107962482066194444) (lf 7986864231) (lf 7986864231)) (node (lf 3391829) (lf 1098986069003108400) (lf 3391829) (lf 3391829))) (node (node (lf 783718705347707014) (lf 123158993305676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960527) (lf 8707538824106122330132) (lf 7449960527) (lf 7449960527)) (node (lf 3539327) (lf 1062977068696698984) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1153052360450097232) (lf 1335429)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 137999849668640) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 1062958373643583508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900812293645844612) (lf 810742501865848876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430052505) (lf 138005085470836) (lf 14430052505) (lf 14430052505)) (node (lf 206715971502136) (lf 101158828245024) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836387863) (lf 10939760724) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 95662746550318) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 8707601867903835865096) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 1107994370991112228) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749209) (lf 112161863598126) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412634141899923931268) (lf 1130494775062216712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 8781325797102559870990) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195235) (lf 8560172056890246201400) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 6420241640352802766872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412361) (lf 1130531060825522212) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 7674584207470803320854) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11610988683) (lf 864786796906020910) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 86869740781598) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (node (lf 17248813248) (lf 140750642249760) (lf 17248813248) (lf 17248813248))) (node (node (lf 711652314142883974) (lf 10201186328) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548469) (lf 864790088797044788) (lf 1548469) (lf 1548469)) (node (lf 1990819) (lf 891820487486242824) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 1098969576328527910) (lf 3522869) (lf 3522869))) (node (node (lf 10773132750418740527108) (lf 12080611380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614661) (lf 137998104920076) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 7231862345302922264590) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 9076897063737167347768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 783715955963707422) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 810731499434704920) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 140754334040102) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 9076680872263355498518) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938911371) (lf 107214464319540) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 98967321804852) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 9002650693891923230728) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 1108015258624950304) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598996) (lf 117658348077086) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581121) (lf 105558753935414) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 9003074048749571244070) (lf 3227973) (lf 3227973))) (node (node (lf 8412526037914533249156) (lf 131954281152576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 138001998004238) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152652) (lf 140750777073678) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3391869) (lf 1153049061109858372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 94569275613228) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 83571205849112) (lf 62126769446957) (lf 62126769446957)) (node (lf 1540295949585891350) (lf 1130534360702631992) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986896983) (lf 9076870023447705403414) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 107215269625920) (lf 1220629) (lf 1220629)) (node (lf 105565532782744) (lf 8264925065921484406828) (lf 105565532782744) (lf 105565532782744)) (node (lf 1843297) (lf 9002686722688942260232) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 1044925280483147812) (lf 3473695) (lf 3473695))) (node (node (lf 14765162636) (lf 95669054717996) (lf 14765162636) (lf 14765162636)) (node (lf 565315) (lf 918844280784126024) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 891802895568371724) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 1062963868517138480) (lf 3359063) (lf 3359063))) (node (node (lf 1035923583015338118) (lf 14362001486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 140754333892628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110620845065368920025317422) (lf 1107966880112705556) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 10940039198) (lf 1108015263993741420) (lf 10940039198) (lf 10940039198))))) (node (node (node (node (lf 1335431) (lf 13690830915) (lf 1153051262549065832) (lf 1335431)) (node (lf 11611234443) (lf 7895918115857467949080) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 138002668584992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 9076734914359372414996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 900814494413422636) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 86866653528094) (lf 101716973740181) (lf 101716973740181)) (node (lf 14362935448) (lf 1130533262801600592) (lf 14362935448) (lf 14362935448)) (node (lf 1711436585663037500) (lf 17180262432) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447049751) (lf 117660831416406) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065187498) (lf 1080959575597170734) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925349) (lf 1153012773199069192) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 8781587017975575740452) (lf 3457325) (lf 3457325))) (node (node (lf 1297071879269629976) (lf 123156980039726) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 127008023044231) (lf 138001997955080) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461608) (lf 747675606019473422) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424613) (lf 1044943977549987896) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 1335420) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 7379472332187444281368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 1130538757407031332) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731804368) (lf 8707610882799672016918) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13758734477) (lf 1080959579020197934) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 94569274720300) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 135253218738208) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 131951596797976) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592303) (lf 864790090139303988) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 1153029267886997542) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414894044026257412) (lf 639030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 1130517865075179532) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 8781388847497343172622) (lf 68727060930637) (lf 68727060930637)) (node (lf 3482023) (lf 1044943978355294276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 107212987351070) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 8855247886883911794712) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 138002668585008) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 140750777139222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 10939433014) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953542169) (lf 11275305014) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338127) (lf 666607514862911496) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 1108019656671526944) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 11544100908) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953509409) (lf 109956397858870) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 1153055656166457382) (lf 3391821) (lf 3391821))) (node (node (lf 10847144912193109418018) (lf 13422461000) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7181279307) (lf 1130534357884059662) (lf 7181279307) (lf 7181279307)) (node (lf 1067481769849749676) (lf 1153049057485979662) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3506557) (lf 1153055658179723332) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1188963496369373188) (lf 11275624502) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369155863667154988) (lf 963853891463200792) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14430134423) (lf 138001998446660) (lf 14430134423) (lf 14430134423)) (node (lf 16577872086) (lf 90163174998048) (lf 16577872086) (lf 16577872086))) (node (node (lf 10182981059645083369476) (lf 963880284506996808) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 94563637575724) (lf 499755) (lf 499755)) (node (lf 1585320401457250336) (lf 747672307484590088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 140748494602276) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 109959484964936) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1098955282677366796) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 140751447654448) (lf 3359067) (lf 3359067))) (node (node (lf 101716168335497) (lf 14362001492) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323595) (lf 137998776008726) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317913796782) (lf 7674584206371291693076) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1597608) (lf 1108019662040252532) (lf 1597608) (lf 1597608)))))) (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 9076843033735778336848) (lf 90119)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 1130531059885998102) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 140747420860436) (lf 1974385) (lf 1974385))) (node (node (lf 1188989885655097348) (lf 11275624526) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16308920467) (lf 92369580949534) (lf 16308920467) (lf 16308920467)) (node (lf 16577650839) (lf 1130537660042870852) (lf 16577650839) (lf 16577650839)) (node (lf 7986913337) (lf 140748494503968) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147957909) (lf 1080976071694614604) (lf 12147957909) (lf 12147957909)) (node (lf 11584834534455200006170) (lf 900814491796176940) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 1044909887320227848) (lf 17248821469) (lf 17248821469)) (node (lf 3309861) (lf 7674728330355460833316) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572064459407374) (lf 123156845821996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042021381) (lf 1080987063388209230) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266164902) (lf 1153049057351761932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 140753326932016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 1335380) (lf 1153055660864077932) (lf 1335443)) (node (lf 26941055131685) (lf 864783497632940056) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556239) (lf 138005219033120) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107217) (lf 1153052356423565332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 1080958479508570156) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 864777995511398430) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 1130533264412213352) (lf 778323) (lf 778323)) (node (lf 210014640652350) (lf 108864805044256) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 900815591307804718) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 140746615554056) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 8781695104366632828964) (lf 3309873) (lf 3309873))) (node (node (lf 417827) (lf 109963242962996) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 1130537656016338952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1062927584633028622) (lf 7449976939) (lf 7449976939)) (node (lf 3342697) (lf 8781587028970692018232) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 783715955561054232) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 783709901670432792) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 138001998200870) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880275) (lf 140747555078166) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789794823) (lf 900818892459933748) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855654) (lf 900815594260594734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 140754334679156) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1107999865461932064) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 98966650126366) (lf 18143619768329) (lf 18143619768329)) (node (lf 516151) (lf 8855337974269622157364) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1107994369112064008) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 8707800042780114944038) (lf 3375425) (lf 3375425))) (node (node (lf 125906229469349) (lf 1015862) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 1130538755796418572) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824881924623630630988) (lf 1153012773601722382) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3449251) (lf 8707800059272789360708) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 89620801503262) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 83571205652504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200348022960848916) (lf 138005219033136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443539636) (lf 1153035863883120662) (lf 16443539636) (lf 16443539636))) (node (node (lf 1543675923) (lf 13087244342) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 109962437754952) (lf 106115288703129) (lf 106115288703129)) (node (lf 778319) (lf 9002677715489687502856) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 7674593222366639472676) (lf 3277077) (lf 3277077))) (node (node (lf 12416393365) (lf 13691584588) (lf 12416393365) (lf 12416393365)) (node (lf 11806208974138999439392) (lf 5637783606) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7449944167) (lf 1153056753664835592) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 140749836845104) (lf 3244369) (lf 3244369))) (node (node (lf 127005338443943) (lf 13690847308) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 137998641790996) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 675621310113693716) (lf 7584211023) (lf 7584211023)) (node (lf 3441023) (lf 1098992671576195152) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 1335350) (lf 9076861048134287851600) (lf 1106053)) (node (lf 1044928033423917192) (lf 16107143280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 1130538756467507222) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 9002893894868871446548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110512261243017) (lf 13087604860) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638464533) (lf 774706002561171486) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 138004280164456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825528) (lf 1071947978161569824) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237015) (lf 117660831105102) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 864786790262161454) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 738665108900970504) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 1062958374717325348) (lf 3227943) (lf 3227943))) (node (node (lf 122058542669974) (lf 11677384750) (lf 122058542669974) (lf 122058542669974)) (node (lf 112713432342661) (lf 1130481580922486792) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 6124994650483552600078) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 140753863868464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 14362001475) (lf 1153056760912593012) (lf 872488965)) (node (lf 59926672416781) (lf 1008898685709058072) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 1130504672546062372) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347177) (lf 140747554947094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1206988890263601156) (lf 810743601377476654) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 140754334580840) (lf 1827037) (lf 1827037)) (node (lf 141303419248833) (lf 1071964470836232224) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118207768879239) (lf 105563317338136) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559213) (lf 95665833803822) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1153055656032239652) (lf 3375413) (lf 3375413))) (node (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 137998104789004) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819)) (node (lf 3309933) (lf 9003074058645175894072) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11074183301) (lf 89620399226904) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 8264925054926368129048) (lf 61026184060943) (lf 61026184060943)) (node (lf 131955422757064) (lf 1130534359494672422) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852679221) (lf 891820488425766934) (lf 7852679221) (lf 7852679221))) (node (node (lf 9961593105863866925062) (lf 107214463991860) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515577) (lf 864790095776448564) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 6051171642093026263048) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1108013059601661984) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188949) (lf 112160789856286) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953575599) (lf 1008905280899776564) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 9002947931467330224136) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 12885590080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 1130494775464869902) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 7674674275065304383502) (lf 132507057823949) (lf 132507057823949)) (node (lf 3187075) (lf 1153035866970128452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 963877533244899358) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 8265060162915189489688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 9003074039953478221846) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 105558753960000) (lf 14161191059) (lf 14161191059)) (node (lf 105565532881064) (lf 1080976072030158924) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321375) (lf 891795198718427144) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 882795691481890852) (lf 3424537) (lf 3424537))) (node (node (lf 12684796045) (lf 15033761888) (lf 12684796045) (lf 12684796045)) (node (lf 140750441922748) (lf 105558754050112) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 140746883858444) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 140750642249776) (lf 3424597) (lf 3424597))) (node (node (lf 1035923583082487970) (lf 131955086458956) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388872717) (lf 1130533258775068692) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 1153003977911222292) (lf 7449960495) (lf 7449960495)) (node (lf 10939990040) (lf 1099005865715728488) (lf 10939990040) (lf 10939990040))))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1153055658985029712) (lf 1597573)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 16844718112) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722695729) (lf 140750777122836) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7379454317793297612932) (lf 94568939175980) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593337380) (lf 8855220868584682405918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101141145) (lf 138005219688566) (lf 15101141145) (lf 15101141145)) (node (lf 2056435) (lf 130849266073632) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 13087244372) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 95663149203502) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1153011673687425032) (lf 843843) (lf 843843)) (node (lf 3309867) (lf 140750777253924) (lf 3309867) (lf 3309867))) (node (node (lf 53328528793625) (lf 11677581358) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026930679425286276) (lf 137997836484616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 9002686725987477143566) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260771) (lf 9002893914660080746552) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 6641602569237720039448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 1130533259848810532) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837160) (lf 1153011674626949142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758472331) (lf 918829992434565166) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 963857189998084126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 1108015258624950299) (lf 1827027) (lf 1827027)) (node (lf 141303352131776) (lf 114362497499168) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7895918115861830975622) (lf 10201235480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548461) (lf 900818886352879668) (lf 1548461) (lf 1548461)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 1107976775717486630) (lf 3359031) (lf 3359031))) (node (node (lf 10773348927599370608674) (lf 12885426230) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512069) (lf 1130504670935449612) (lf 13490512069) (lf 13490512069)) (node (lf 62129722712109) (lf 891802895702589454) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375473) (lf 1153055657374416952) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718215763) (lf 138001057775664) (lf 7718215763) (lf 7718215763)) (node (lf 8389566517) (lf 1153029266813255702) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938911367) (lf 105564055535670) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558553) (lf 105564391079990) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810637) (lf 1152999579059339272) (lf 1810637) (lf 1810637)) (node (lf 3326217) (lf 140753326932000) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 123155906297886) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356228145) (lf 1008911876090232886) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 9076842994153359736840) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 9076861025044543668262) (lf 3293509) (lf 3293509))) (node (node (lf 8412526040113556504708) (lf 12885917760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012041) (lf 1130517865209397262) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152620) (lf 8707800029585975410702) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3416479) (lf 9076861041537218084932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 107213927809068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474381430828) (lf 1080947480969510936) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1540295950055694358) (lf 1130537659237564472) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 7986667575) (lf 1153052356557783062) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 918844286085726280) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845361676440) (lf 864785690750533676) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348688) (lf 9076473698983914684424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 1071946878650023972) (lf 3490079) (lf 3490079))) (node (node (lf 14765490324) (lf 98967589650476) (lf 14765490324) (lf 14765490324)) (node (lf 614467) (lf 8855355999663247949896) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9002749775282748817420) (lf 15638257863) (lf 15638257863)) (node (lf 3408215) (lf 1071971067906097200) (lf 3408215) (lf 3408215))) (node (node (lf 101716168335525) (lf 15033172046) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 137998775877654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 140747420729364) (lf 132507192090799) (lf 132507192090799)) (node (lf 10603749406) (lf 140753327669356) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 1597575) (lf 13691805772) (lf 1153055660595642472) (lf 1597575)) (node (lf 15772000427) (lf 8855148807692109463576) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 138004279394336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 1153035863748902932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885804043) (lf 900814488306475052) (lf 2885804043) (lf 2885804043)) (node (lf 99517816152213) (lf 86867056181278) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159665246360) (lf 1130534362313244752) (lf 123159665246360) (lf 123159665246360)) (node (lf 1711436585662906428) (lf 1071957873766367264) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84022336846697872777953286) (lf 131952335093872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 828737101985349640) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 9002947946860493013028) (lf 3457327) (lf 3457327))) (node (node (lf 1297089471455674392) (lf 131953073193006) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1035945575462789314) (lf 1130517864806744072) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8855486620552901755048) (lf 78068547059726) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178857) (lf 1107994372333289528) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 1015875) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 774702704428941336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 140754334023716) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011597586640) (lf 9076545764274534137878) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 918828891447050372) (lf 95668451377198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 900814494748966956) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 17181491232) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 10201563160) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 936857583271673864) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 936857585284939814) (lf 3359035) (lf 3359035))) (node (node (lf 99517413531813) (lf 688182) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 1130531059214909452) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 9002749776382260445198) (lf 68727060930605) (lf 68727060930605)) (node (lf 3252619) (lf 1062958376864809028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 864780749256523806) (lf 2617368583) (lf 2617368583)) (node (lf 105015105872015) (lf 864774695634255896) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 138004279394352) (lf 16309182611) (lf 16309182611)) (node (lf 16443654372) (lf 8707800033984021921814) (lf 16443654372) (lf 16443654372))) (node (node (lf 95668115988618) (lf 5637693494) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362543157) (lf 900825489865244736) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 140753863868448) (lf 3260685) (lf 3260685))) (node (node (lf 10268893321) (lf 11678318638) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238779568176) (lf 1008916274136809526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 9076861008551869251592) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 882806686598234160) (lf 3457357) (lf 3457357))) (node (node (lf 10847144907794593103878) (lf 117661166649416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 140754333843470) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 9076861011850404134926) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3539325) (lf 1153056757691367492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143286557491204) (lf 13087604790) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421747) (lf 8855446045267516456984) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 1130517868833275972) (lf 14967038151) (lf 14967038151)) (node (lf 135805928259798) (lf 108862657298464) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10268876947) (lf 1080973872671359048) (lf 10268876947) (lf 10268876947)) (node (lf 499739) (lf 94566321930284) (lf 499739) (lf 499739)) (node (lf 1585320401323032608) (lf 828737101985218568) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178789) (lf 891813892295426084) (lf 3178789) (lf 3178789))) (node (node (lf 18144022421519) (lf 112161729380396) (lf 18144022421519) (lf 18144022421519)) (node (lf 1663171) (lf 1080976068271784012) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1099005860212703280) (lf 3391835) (lf 3391835))) (node (node (lf 128105521160359) (lf 15033172052) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 1130504671606538262) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913796782) (lf 7674593213570546450452) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 11544059948) (lf 140753864540276) (lf 11544059948) (lf 11544059948)))))) (node (node (node (node (node (lf 155659) (lf 13087653934) (lf 1153049061915164752) (lf 155659)) (node (lf 128105521160329) (lf 14362312790) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 1130533258909286422) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 110512261111943) (lf 11275624532) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089970077883973778) (lf 6420241643651337650206) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815033) (lf 91262686642208) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 1080976073842098252) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 8855355984270085161004) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 1062924286098145288) (lf 17248821457) (lf 17248821457)) (node (lf 3326245) (lf 1153029267752779812) (lf 3326245) (lf 3326245))) (node (node (lf 105014031999119) (lf 131952938975276) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 123153624596564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 9076861010750892507148) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1108016358136594480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 688195) (lf 1153056760375722092) (lf 1597587)) (node (lf 59926672416811) (lf 900812294651969560) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879407095882) (lf 17181925408) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 141303419363561) (lf 828744798566613014) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624270987) (lf 1080971124496269356) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 864777998195752990) (lf 134702591025317) (lf 134702591025317)) (node (lf 778267) (lf 1130534363923857512) (lf 778267) (lf 778267)) (node (lf 210014640521278) (lf 936856480001851424) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118207768879251) (lf 95667712540696) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107765) (lf 918829989817319470) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (node (lf 3326257) (lf 1153049058962374692) (lf 3326257) (lf 3326257))) (node (node (lf 1351843) (lf 112162266251316) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1130538755527983112) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535279146) (lf 1071934784021987342) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391851) (lf 9002947957855609290808) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 864780748853870616) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 7084333434206809341976) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 1130517866820010022) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056519836713138) (lf 7674674279463350894614) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863667727) (lf 900827139937992756) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 918829992770109486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 140754334695542) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 140751447654432) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 10603642910) (lf 31338296188951) (lf 31338296188951)) (node (lf 4228243487) (lf 900818889842688052) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 140750777024520) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 8781587019075087368230) (lf 3408193) (lf 3408193))) (node (node (lf 125905424130181) (lf 109964048269376) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027399365) (lf 140754333827084) (lf 14027399365) (lf 14027399365)) (node (lf 110016382146554406048989228) (lf 936826793187737614) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473785) (lf 8781587035567761784900) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355786375) (lf 107212987547678) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 864774699660869656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509879316) (lf 17181925424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 8707908120375079010326) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 900827140743299136) (lf 3422740499) (lf 3422740499)) (node (lf 101716973658265) (lf 963880282695057480) (lf 101716973658265) (lf 101716973658265)) (node (lf 6375989279) (lf 1153002877594271752) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 8707610890496253411364) (lf 3162391) (lf 3162391))) (node (node (lf 12416393353) (lf 1376334) (lf 12416393353) (lf 12416393353)) (node (lf 141300197744825) (lf 117653516173366) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 6051171644292049518604) (lf 7986815079) (lf 7986815079)) (node (lf 3342673) (lf 108864805044272) (lf 3342673) (lf 3342673))) (node (node (lf 127004935774343) (lf 13690896460) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162635) (lf 1130504671472320532) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 6789077440436839301140) (lf 7584210991) (lf 7584210991)) (node (lf 3473791) (lf 1107999870830952528) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 1597494) (lf 1153051260938453072) (lf 1138821)) (node (lf 1044936279962468488) (lf 756691609017630744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 140754333909014) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913457) (lf 1153029266679037972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 756688309476966532) (lf 783720904101576748) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 64325255864357) (lf 774706005648179230) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255881) (lf 138004548599916) (lf 15101255881) (lf 15101255881)) (node (lf 206716105818168) (lf 1107976775717404704) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 17044108140563) (lf 10939760718) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564851) (lf 900815587817996334) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 891802895299936264) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 1071965573972082724) (lf 3260711) (lf 3260711))) (node (node (lf 122058542669966) (lf 105564793733166) (lf 122058542669966) (lf 122058542669966)) (node (lf 1026932878649893058) (lf 1130485978969063432) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789404841) (lf 7674521152677973508110) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539297) (lf 891820490707468344) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1080956279747117080) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1130511269615927332) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 738672805482364950) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1207006482449645572) (lf 95668450803758) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9002857885867424759972) (lf 918821193724297246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1071986461069115419) (lf 1810643) (lf 1810643)) (node (lf 17248944352) (lf 1098986069003108384) (lf 17248944352) (lf 17248944352))) (node (node (lf 118208171532435) (lf 109961363914776) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581245) (lf 8855446057362144362542) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 9002839845076273135624) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 828753594659766310) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1130493675819008012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 738668407435853838) (lf 15772246187) (lf 15772246187)) (node (lf 3162479) (lf 9076861034940148318264) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221666949) (lf 92369916772382) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 8855220865286147522584) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430988) (lf 1130537658029604902) (lf 131956429430988) (lf 131956429430988)) (node (lf 64329148440629) (lf 7674728322658879438870) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9961593105864873598986) (lf 1080962877555081268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737953558581) (lf 900818892795478068) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 6124958618387998687240) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 140753058463776) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 10603839518) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 900825483422728246) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9076734907762302648328) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 8707908129171172032550) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113757855906) (lf 117660629778496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 137998239137806) (lf 15638077641) (lf 15638077641)) (node (lf 132507057823917) (lf 8707745986390446866446) (lf 132507057823917) (lf 132507057823917)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 89620801880094) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 963853888912998424) (lf 62125695688749) (lf 62125695688749)) (node (lf 1540295950055694418) (lf 1130531062167699512) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 974903) (lf 9076861016248450646038) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 963877535526600768) (lf 14161207443) (lf 14161207443)) (node (lf 105565532881048) (lf 11275305044) (lf 105565532881048) (lf 105565532881048)) (node (lf 14967038111) (lf 7674521149379438624776) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 108862657396772) (lf 3359007) (lf 3359007))) (node (node (lf 14832279693) (lf 16107503728) (lf 14832279693) (lf 14832279693)) (node (lf 140750441922744) (lf 105561438453824) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 738667307924226060) (lf 7986798631) (lf 7986798631)) (node (lf 3490133) (lf 114362497499184) (lf 3490133) (lf 3490133))) (node (node (lf 8486285992611741450374) (lf 13691224140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 1130534358286712852) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927759) (lf 828743699054985236) (lf 7449927759) (lf 7449927759)) (node (lf 10201096216) (lf 140753059233896) (lf 10201096216) (lf 10201096216))))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1153056758496673872) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 711652309242986520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 138001863180320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722499121) (lf 8707800032884510294036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 900812294652502150) (lf 107213926875180) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337364) (lf 783713204902936606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034138824) (lf 17181925574) (lf 15034138824) (lf 15034138824)) (node (lf 2056427) (lf 134148203610144) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 1080981571400237142) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 963865983540707374) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 891803994811580424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 8560226089090658467876) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293663) (lf 11677630510) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026932878448541828) (lf 1130504670667014152) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789159081) (lf 9076473702282449567758) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309923) (lf 1153029269094957112) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630618117) (lf 16107462768) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 774702702415675416) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1130534359360454692) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 891803995751104534) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11610988677) (lf 107214061289518) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 783720904437121068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 1130538762238869612) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 127556637229088) (lf 3162371) (lf 3162371))) (node (node (lf 963857191877664914) (lf 117657945423896) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 1008905279020384308) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 140748628820006) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 13422362678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 1130511268005314572) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 7674584203072756809742) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408241) (lf 1153056756886061112) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1543577607) (lf 878300893987373086) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 810731501045317656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933395) (lf 138001863180336) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 936857584211197974) (lf 7852564533) (lf 7852564533))) (node (node (lf 783713206178758790) (lf 109964249595958) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543159) (lf 109962437656630) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1108016358136594464) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 131951999451166) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356162593) (lf 105561438289974) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 1153049057083326472) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 1153052357631524902) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 1130531059349127182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855504637150434525356) (lf 8781587005880947834894) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3441021) (lf 1153051260133146692) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 95668787241006) (lf 1122313) (lf 1122313)) (node (lf 1369155862660497452) (lf 83571205898264) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134471) (lf 1130538758749208632) (lf 14430134471) (lf 14430134471)) (node (lf 135805928259798) (lf 1153055655092715542) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182836929063844724740) (lf 918844288233209928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516157) (lf 900814488306368556) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 1153003977105915912) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 1098968476816900132) (lf 3211553) (lf 3211553))) (node (node (lf 14765490316) (lf 11543167020) (lf 14765490316) (lf 14765490316)) (node (lf 680003) (lf 109959484915784) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 828739301008605196) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 1098992666072973360) (lf 3424599) (lf 3424599))) (node (node (lf 92919941079177) (lf 16107044942) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 1130493676490096662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058031) (lf 738671705970737172) (lf 132507192058031) (lf 132507192058031)) (node (lf 13087522846) (lf 1099009164250611822) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 1204363) (lf 639011) (lf 1153056760107286632) (lf 1204363)) (node (lf 11745452171) (lf 711652312329994264) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 138004547862560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488242360368) (lf 8707908119275567382548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597722763) (lf 918828892922937388) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 1008893184392478750) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034024088) (lf 1130537660848177232) (lf 15034024088) (lf 15034024088)) (node (lf 1711436585126035516) (lf 1098979471933243424) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84023517438318590189256710) (lf 131954482577520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575925) (lf 7527172397661583638574) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 108860778348552) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 9076734923155465437220) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 11677958190) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 1130531058946473992) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 828740400520101902) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211625) (lf 140750777417784) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9463472261) (lf 1597564) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7895981166252251250712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078755400) (lf 137999849750566) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986913395) (lf 1153012774138593302) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 98966985687092) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 918828893258481708) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 140754334629998) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1044949469739221024) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 11275583518) (lf 18143619768341) (lf 18143619768341)) (node (lf 532543) (lf 864790092823658548) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1044943974328762376) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 1062958374851543078) (lf 3391803) (lf 3391803))) (node (node (lf 95119098552453) (lf 14362001462) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 1130533258238197772) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 9076536752677232869390) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375481) (lf 1098987173883838532) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617434119) (lf 878307491057238046) (lf 2617434119) (lf 2617434119)) (node (lf 131404458746023) (lf 900803493190090776) (lf 131404458746023) (lf 131404458746023)) (node (lf 1089988771729391762) (lf 138004547862576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 8781587010278994346006) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 95668115988614) (lf 13086916662) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825639449) (lf 918839888374759488) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 891794099206782984) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 140753998102560) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 1376310) (lf 12416393367) (lf 12416393367)) (node (lf 11806208975238779568160) (lf 1080973869248479286) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 936849882931986480) (lf 3408207) (lf 3408207))) (node (node (lf 10847144912192639614982) (lf 123158724870216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 1130485979774369812) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9076870019049658892302) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 1044949476047650896) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1188989884648439812) (lf 109962437656611) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 92487031301390908245950482) (lf 1008889887736987672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14967038103) (lf 1130531062973005892) (lf 14967038103) (lf 14967038103)) (node (lf 16577773782) (lf 936838887815544864) (lf 16577773782) (lf 16577773782))) (node (node (lf 99516071190675) (lf 1080973874818842696) (lf 99516071190675) (lf 99516071190675)) (node (lf 516147) (lf 864785692092792876) (lf 516147) (lf 516147)) (node (lf 15101321425) (lf 882780298318970888) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 7674674287159932289060) (lf 3195173) (lf 3195173))) (node (node (lf 52229017165839) (lf 11543363628) (lf 52229017165839) (lf 52229017165839)) (node (lf 1728707) (lf 1008918473160163404) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 140750777057292) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 140753058463792) (lf 3440987) (lf 3440987))) (node (node (lf 128104447402121) (lf 16107044948) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 1130511268676403222) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436268718) (lf 8707610881700160389140) (lf 131957436268718) (lf 131957436268718)) (node (lf 11543273516) (lf 140753998758006) (lf 11543273516) (lf 11543273516)))))) (node (node (node (node (node (lf 286731) (lf 12080930868) (lf 8781713142954398154832) (lf 286731)) (node (lf 828755251310133384) (lf 131956428636256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 1130534358420930582) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 1153022669609173012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 92919001325701) (lf 13087604820) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 140754334285892) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852597305) (lf 828753594659684384) (lf 7852597305) (lf 7852597305))) (node (node (lf 12147925125) (lf 112161125793868) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 94566322176044) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 1107960283042938888) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 936857585150722084) (lf 3162407) (lf 3162407))) (node (node (lf 104464276177038) (lf 11543740460) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115941660810297348) (lf 131949717749844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161865) (lf 1153055654421626892) (lf 7584161865) (lf 7584161865)) (node (lf 3440993) (lf 140753461166128) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 1597524) (lf 9076897093423981297774) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 92369177919512) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1130494776941264932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 1062931982679539734) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 909820592747806859) (lf 94568939749420) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (node (lf 210014103650366) (lf 1044942872669356064) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87421443301511) (lf 98966247473176) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107757) (lf 1008901980485697582) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 891813890416377864) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 9076861023945032040484) (lf 3195187) (lf 3195187))) (node (node (lf 1368227) (lf 12080234548) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 140754333794312) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1107963581577822222) (lf 16040960235) (lf 16040960235)) (node (lf 3195245) (lf 9076734934150581715000) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 783709903281045528) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653896) (lf 1130531060959739942) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 9002839852772854530070) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879698046982) (lf 918833290969448500) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 1080959579355742254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389402717) (lf 8707493781512778776584) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 1071984262045827104) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301641) (lf 105563719991326) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 918833285667848244) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 9002947947960004640806) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 112163071557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012101) (lf 1130485979371716622) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873101) (lf 1107963581577953294) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506553) (lf 9002947964452679057476) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10134610055) (lf 89620801552414) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 7527172385566955733016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 1130511270958104632) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974963) (lf 9076843001849941131286) (lf 974963) (lf 974963))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 10134659219) (lf 10134659219)) (node (lf 106115288604825) (lf 1080973873006903368) (lf 106115288604825) (lf 106115288604825)) (node (lf 778271) (lf 675614713043927048) (lf 778271) (lf 778271)) (node (lf 3211543) (lf 1153012775078117412) (lf 3211543) (lf 3211543))) (node (node (lf 828746454143238280) (lf 1376340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 1008923970718318646) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1153003977374351372) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 936856480001851440) (lf 3375445) (lf 3375445))) (node (node (lf 127005338427527) (lf 117661435084876) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551710789) (lf 138001998053396) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856700463) (lf 7674521155976508391444) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506559) (lf 140751448621136) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 9076870055333542608976) (lf 1204357)) (node (lf 1044936279962452104) (lf 6346391613663047041048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793800333) (lf 137999715434528) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 936857584076980244) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 900803497552822404) (lf 783720897659125804) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864341) (lf 783713200205316126) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255833) (lf 138004682817646) (lf 15101255833) (lf 15101255833)) (node (lf 206716105719864) (lf 140748628738080) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 30238650343447) (lf 117660831105108) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 918829986595913774) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 7674584199774221926408) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 1098987171736354852) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552427150) (lf 109962840309806) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 918844288368394372) (lf 1130493675550572552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388489) (lf 8707538820807587446798) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162467) (lf 7674728341350577111096) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 92369178296344) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434573) (lf 138001998184484) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 891802896239460374) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887797121270128132100) (lf 95662008352814) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 86869740732446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (node (lf 17248944320) (lf 1107993268392067104) (lf 17248944320) (lf 17248944320))) (node (node (lf 118208171532423) (lf 112160387203096) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 1080959576402952238) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1153022668803866632) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 936839987327270950) (lf 3424565) (lf 3424565))) (node (node (lf 55528357404677) (lf 131953475846196) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477237857751474184) (lf 1130494775330652172) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 9224444023324234301610) (lf 6789140487533087719438) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244399) (lf 1153052358839484472) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 783709906368053272) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429430984) (lf 1130538757541249062) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389566565) (lf 8707745990788493377558) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593105864873598982) (lf 98966986260532) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772813337) (lf 98967321477172) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 8707502788712033533960) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 1099008059235991584) (lf 3260681) (lf 3260681))) (node (node (lf 31338296188937) (lf 10603888670) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819226783) (lf 918839882200645686) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1153035862943596552) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 1153049059096592422) (lf 3195205) (lf 3195205))) (node (node (lf 8412490009117514285188) (lf 123158187999296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 1130511268139532302) (lf 14027399305) (lf 14027399305)) (node (lf 132507057627309) (lf 1153029266276384782) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375485) (lf 9076843027138708570180) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 107212987924510) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 1080947480969461784) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 1130533261190987832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 1153051257046138902) (lf 7986667575) (lf 7986667575))) (node (node (lf 945853788350218387) (lf 105564056027200) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716906541208) (lf 7379481350381815316524) (lf 101716906541208) (lf 101716906541208)) (node (lf 123160269340830) (lf 8707538817509052563464) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440927) (lf 936838887815643172) (lf 3440927) (lf 3440927))) (node (node (lf 12617678988) (lf 1376380) (lf 12617678988) (lf 12617678988)) (node (lf 140750441906360) (lf 918844280381472840) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 6789140486433576091660) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 17181491248) (lf 3539285) (lf 3539285))) (node (node (lf 1035920284480454790) (lf 688206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 1130537656821645332) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 1062930883167911956) (lf 7449731119) (lf 7449731119)) (node (lf 13087473688) (lf 1099008064738984044) (lf 13087473688) (lf 13087473688))))) (node (node (node (node (lf 1204359) (lf 13691543628) (lf 9076861061328427384936) (lf 1204359)) (node (lf 11745468587) (lf 711652309645639704) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 16845946912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 9002947938064399990804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 900812294652502148) (lf 878307491996762156) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716973740197) (lf 918821190502891550) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034138776) (lf 1130531063778312272) (lf 15034138776) (lf 15034138776)) (node (lf 1711436585663037532) (lf 135247849455648) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 30238650327047) (lf 117658683932758) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056363) (lf 1008901980485500974) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 8707610875103090622472) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 8707800041680603316260) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 117659421818926) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 1130511267736879112) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 738668406630514702) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342691) (lf 936857586492899384) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1130537657895387172) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837136) (lf 7674593214670058078230) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13758472325) (lf 1008901984982138926) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796951) (lf 810742502201393196) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 140754334613612) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 130855172161568) (lf 3187075) (lf 3187075))) (node (node (lf 963853893275631750) (lf 123155503644696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592311) (lf 7379562419573154644020) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 9076680864566774104072) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 7674674288259443916838) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927598900822020) (lf 13690830902) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 138001997987852) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 8560027918612425900046) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457393) (lf 936857587298205764) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617319431) (lf 89620801306654) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 810731501447970840) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309215443) (lf 16845946928) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 1107994370051588118) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871016292486) (lf 112163272884278) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825655833) (lf 117659019165750) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 666607513789169672) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 140753461166112) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 10604216350) (lf 10268893333) (lf 10268893333)) (node (lf 35738221944865) (lf 918844280247222326) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676901) (lf 8781713103371979554824) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 9076897053841562697766) (lf 3457353) (lf 3457353))) (node (node (lf 10846928735012479320070) (lf 13422411848) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302231115) (lf 1130533258372415502) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218401956012) (lf 9002947934765865107470) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473789) (lf 1153052359644790852) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40133852209159) (lf 98967322124340) (lf 40133852209159) (lf 40133852209159)) (node (lf 1369155863667154990) (lf 8855401009271242670104) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16577650899) (lf 140754334187576) (lf 16577650899) (lf 16577650899)) (node (lf 16577872102) (lf 1153056754604359702) (lf 16577872102) (lf 16577872102))) (node (node (lf 83418980840614172431630340) (lf 109964249694280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499763) (lf 918828887084285996) (lf 499763) (lf 499763)) (node (lf 12986944728738600452128) (lf 738665108095631368) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 1107975676205858852) (lf 3244321) (lf 3244321))) (node (node (lf 120958896734348) (lf 105564659515436) (lf 120958896734348) (lf 120958896734348)) (node (lf 1614019) (lf 1008916274136907848) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 936825693676109836) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 1107999865461932080) (lf 3490135) (lf 3490135))) (node (node (lf 128104447402149) (lf 1015886) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436268774) (lf 891802896105242644) (lf 131957436268774) (lf 131957436268774)) (node (lf 1376419) (lf 140753461887086) (lf 1376419) (lf 1376419))))) (node (node (node (node (lf 1335435) (lf 639043) (lf 9076870070726705397868) (lf 1335435)) (node (lf 15772016811) (lf 783718704340123672) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 138004682096672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 1153049057888632852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 918841537910636588) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 86869740535838) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 1130538760359821392) (lf 778333) (lf 778333)) (node (lf 7986864191) (lf 1107986671322202144) (lf 7986864191) (lf 7986864191))) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 900815588623450158) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 936823494652854280) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 1153035864822644772) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 12080037940) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 1130533257969762312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110232232) (lf 108861180870670) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3228009) (lf 8560226100085774745656) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000343173) (lf 734173610880778264) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 8855211858086892765208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 1130504672680280102) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 936831191234248726) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750411) (lf 107214463746100) (lf 25840603750411) (lf 25840603750411)) (node (lf 30239992635415) (lf 1080958479844114476) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967398977738) (lf 1108019656671526939) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3416479) (lf 1062963868517138464) (lf 3416479) (lf 3416479))) (node (node (lf 13745439023113) (lf 94568603549726) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 900818887158333492) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1062958372838277128) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 1071965574106300454) (lf 3522875) (lf 3522875))) (node (node (lf 125905692598437) (lf 15033172022) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 1130534357749841932) (lf 15638012103) (lf 15638012103)) (node (lf 68726792429613) (lf 7674593210272011567118) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408249) (lf 1107994373138595908) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9597689991) (lf 918823944785068062) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 83568521297944) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 138004682096688) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654324) (lf 9002947939163911618582) (lf 16443654324) (lf 16443654324))) (node (node (lf 783713206178758790) (lf 117660831105078) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543129) (lf 918844286421270600) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 7674512142180183867400) (lf 778327) (lf 778327)) (node (lf 3293455) (lf 747687701318516772) (lf 3293455) (lf 3293455))) (node (node (lf 101715094446217) (lf 12886278208) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779502624) (lf 109959484866614) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9003074085041038983332) (lf 1153052355618258952) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 1062950674377408560) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120685952352403462) (lf 131954818023496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 1130493676355878932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211051) (lf 1153052356020912142) (lf 7584211051) (lf 7584211051)) (node (lf 3383707) (lf 1062963874557165648) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 109962438402120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 1080947481775046680) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 1130533261996294212) (lf 16577650887) (lf 16577650887)) (node (lf 135805928259798) (lf 1098968476816801824) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147925139) (lf 112163272900684) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 7527172396562072010796) (lf 516123) (lf 516123)) (node (lf 17248821471) (lf 108860778217480) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 8707691955289546227748) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798358) (lf 11543412780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 112158508220492) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8707800028486463782924) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 1099008059235991600) (lf 3490139) (lf 3490139))) (node (node (lf 101716168319113) (lf 1015892) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 138001998069782) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 828743699055116308) (lf 131957436235950) (lf 131957436235950)) (node (lf 13087637548) (lf 8707908152260916215888) (lf 13087637548) (lf 13087637548)))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453e0cf81470572453c04051cd848e076a8e5c16501294166005801b20b147260058017238f0a9c08451c5833e051415c811b231a07728e1c4b5082947060188384a37f15dc33f91bd8a52180223ec47d237711e425f51b98492076a8dbc5d3236b14a432d51b380e243428d8c0531b6946be2ac912ea35b0ddc82c51ab828639f28d4c2c12321469e3c086d0a34b056c8d1c061012546862be80650741467e01e867ca33b01640bd811ca33715342ce5111833a44428ccc0650af211ec1d051978cb60a0432f5191833e46428cac4810741464e007800b026146462b3805d03b90e6e1bc839aa31f067c07181410572077408f918d8e1a462e3d886e8a31308141e98094856b01ac1cf42b1856a0c1c15850b780e242da09cc47f073504d609c80170269198e0d280470395197e331851b0cbd176e00e80b320b9175e2ed85190bad461e11887d70e331ee438c51858ca6195c5b6518382e2039c82e51818aba074a8bfc0ef004d45f62ac865ca2f70c148bcc4eb031907c61a781f0a2ef039c09951758a2e14642fc475d8bde109c3ac87d30eb945ce3a087a2a2e3159c79d41b5833a00cc11681b4a2df0d3481e818b22db039c084516b813a036233ec09d017519e633c85230cf941ce83984bea1870d2c86151698fd21cfe181874b0e7d459e16287e30e6f1f0c39b51658a2e17e28b1c3770aba0e528b0c09d01ad457e0d48219004d45762b785f6a2b70aec0ee515986960d9a8abc377072200341ef51558af217da8a9c1a70af614ca8a8c19f02860b0403c914f83ba45362fe86c8a29703b423c845ca25b15ec8965149a29226c432889a8a293194c32b89fea28f01f437ec6fd228b1f3436547218f761c828a1c58903b645062fe879aa27f1f2c38e47dd8fba1f7c3b3513d802e007406b513b98c244e63408c62a26f1a0464f5135875a2e62899c21704c12fbe639828b17dd44c623087d50ed71f0c3b5512f86ee0f240218392a25b18842fb46438a661a4c32184bea2570f1c2cb4a2b8ade16620dcc19d215606e2513ca2b086a289a3e8c33906b51afe3e886bf0f0a13d23e0c7d50d1a1b0636087c0a253131c34b512786e20e12892c2bb15a9448e0ce81b4a243248488fc2df12bd37960a48143029e379288ec2610bf5446e49a89290232247a88cc48b0931445e2b78596a22b0dc429d83a70709444e36c86fea2230a2c29e8037036d443e0b48341021e05fa886c169068a03140c0510b864e170434e51098f121e2c3a3436f898613ca1b6c1a50082156c15281ff03a1025e1b7830506d9025604b800b01291aee026838e8d73002435d86b8a20f16ac1ef510581420fec05d50fd80de43f2881c4f722031a9c87fd03f0f051bae3e186eaa1fb0de4244857d074543ee2a7838c8b3715440fb859aa1f3069c0fd81eea1ef14f40da50e186f2438287ac47f074143ce0268108a1e3039c09b50e786f2439a877c3b521c543b610b82388dc31f3437047ad8f961eb25eccbd9097d43ae2ae804f07211d4e3c08752a1d31f3437e50e789020ee41ce50e58776438e2b990d6a1c312041dc83a081d303a418c50df81ce437602582a902111c1623f867a8d7b1af438250db814a035a86cc3790739435e1bc839ea1ab15e42c08262a1a30de486850c7837a009a376d0c70dd9414e2ee82668de31b0c378475fa0a61d7a869c5a70bed43462c0839ea19f15fc0f750cd834e07c2865c0e702614326268902ea18f1f7c3c150c58a521972861c21704cd43061bc83a2a17f0de42c083a2a17b0cb41b550bb8ea21b663dd86d88dc71ec437147a98f761ea2398c63f0cb51b163628730a1731f343a750b78b0207ba3b8c7df0ee11b0e361875e8e2f1f4c38b50b5a08e1e12859c7710fbe1f3a3bbc78b0eed42c63608774a15f134c856c32d02e942ae3a987810e05420e1959082a063134c81850a9842e41da853c74f0f9a1e72852c653064a1a6a851c32d06cd42862d385d2a13f0b2c1b3461ba11e186a320c6930c8212fa84ec6a5052a1f743ef872aa137085c13145a18a2e19da2cfc59f0a2e168284cc5230a5217da84bc5170a3217da84ac4e32095424e2bb8676a1231874847c7dd0fbe1eca3dbc6c30f6d423681f87cea1170cac1b3508985ce0d9a81dc2e32075421e05b8174a10b06a40d58318a10342041ae5083842e08fa840d0330d4d40de2f19036a0ff019c06b46c78d8e1ccc162507d866e416a83dd06506b941e6832835aa0ef06ec1978238a0eb034c0c6507381da062a396c7d30e5941c61bd837d097d41be2288464a0db1144237506b80de0e7a834c217065e0c62833c2db0ca60d6c34c9065a08e1d12831c33120c3040c0b9505f93ae03144a4505d82ea05c41988108a0b709ec16250598ab20e4a2ffc6fb0bfb1f2c38340dd8bfa14842ff40db81b6005406e50578fd20d6c3a4c6c50e9141562f2866d0d451e3e2f184e30cda1a8235bc6b70f1e1452829c7b90fc9414612a87e50e371ee438d504f8bca413627386a6a097178c353504981ce009a823c7d30fa141163a190438fbe1bb2820c7e70de71e2c379503f8fbe1f7281ec2e120770ca41b35039865e08ea81bc33d09c61a9c81ac35f20671f743ef8742a06302e4817c33302e90d8e21a84d909ed0d861b182f506c140b60b484dd067605fa27dc3db082913e627d849f09f1) (ReplayFast.packedGroup 6 0x15ec0f751b1850e042273ec06303f239f2506c17b14191c463a08710a28715dc8de9092a20715dc33a50f1833e09243069142a19f45042c450b780860f248d24f1b814a036278bc4db22053c0e00680d89ddf069c0f881868bb7134c2ed4e7d834e433a09cc57d027136d63c287698fa61da2687c06f217d21fe03890be8f4703ac25f474f833e094c0ed438786e20e1a0eec19f03b91b460cf856723f50e161c28eee8727067c8dc43859e0e0e14687839f0e9e0e941d58f030da211fc2408f1d1c623c5c1bc83931bf200b473e839f0aca45449104393873e01341c9855923811b463d18d0f0e9e0e948e48df923ce343c3a783a50f4647246fc802d070a3c1c78b83791cfa1b44718806f07391b461bc80790da21e04387887f074215842be85811e3a4544771487f873e01c40358ee3248236d23d1c39f1e0e3bf49218d0f073e1d3c1d58f03074a3c1c77e8379073e1e8c1d0857d24551e8e1cf90590d0e3c6a3a7cf07070a343c1cf90f11bf200b478b87a308fe120478e8e31027e01fc368874f0f0221fc38791a9216d1e8e68783851e0e43c46fc91b11dfa00b48f387a29e2f015c92381a71dc51d3e365874f0da51e8e78383851a1e49144208a25248e01fc91d86cb0da63c743a7c7cd0e821d3c3d18f16a47748ec03f52459e0e0e14687815d1c62015404086cb0da61f343a0874f0f4648ec78e8f1712c146c61cf9243029a02049228f1d0afa48ec91f91b0a48b1a141cf523b8afa48ec910d2151dc51dd625487750f861df2878cf0724423bf4878839f08fe3c743408f1b23570a9c32f50f1a4423bf40b18f071a1e49148d58e3100de43c28e0c6811e353c5e1cf83b31e2e3c0c1f083710a76470291dc39f0ace1b443c0870f247e48ea923c057216f42dc7715245a4423bf40b18385124149062b391cca44348841c28d0f1cfa053c49052219e0e0e14687839f02ae38c49109241247e490e23f922aa48301542b08581229e3b8a91fc06b218148f629d85630c1a162291dd1cd1b6948e6018807ca4571a1478e52258c7e0e8e2bf8674870b0e7c2c2820b070a38c40368f0706f2160424083a2a3af028423e43859a1e46ac1c24f1980621e84383c7810da201f21c2cd0f00aa0e7c2c2820b0e0e0e94783837900e216041d98f0306e214ec018807f0d961b4c3e687410e9e1e8c1c283e11e2e3c7423f83a29e2f0e7c1d98f030a760e942b285890d02180c309860d1e363c5c78c855323a7169c2e851738da645cc2c44707873e1614383820aa3a345cc36951c982c6126278ac6130b111c1e8d98f06873f3c54783857306f2474c1d28707073e343a78fc15f24551c1e78a8f070ae60de48e983a50e0e3c7a8cad14d00f11c1e3839225058248e478e50f58e2214543a08796a0d70e9486b47079e0e3c543838e310f2301bc8ca47079e2a3bbc3c8854f1e0600c49128057033e3c1c835806b1b6a091c0eb87070f961b248d58078a0d73c549128057033e3c1c87a8f1d0ada48ec0ee4f1fa0d638c23c8d225033e015c91c8f1d0ada077438387cb0d921c243e6879123a60e9478a8f070ae6165c8eb91d1247a01bc7188079027604fc6fc91c9239e3c6c781863d0a860dc478f523da44a067c02b92391e3a15b40ee8f151e0e4654718923ba3563c548e887070f961b24912805700f112261bc806f09120e82912cf151e0e15cc1bc91d3074a4894771518f80ba463a91bc573246b0de41cf51d79e0e3c542b991d3074a0de48eb839f80ca0e7a8ebd2351dc6343c02b8f071e2a475c0378e31246e153c781803124723c742b691511cf948e68e98f151e0e15cc1bc83a5027148de78392351e2a15cc8e983a5040e167291acf151e0e15cc1bc91d3074a4896038839e9e3f145478f86250c564892919c01b00160e4a3d3c7cd0f4d1b763e586dc8f5f1eec3d75231845614fc1f791f6a45f44fc13a51f982ba47e2902c19f240948b60b0922b807e024a8e7c54f239d48a690d8df88e771f7c39d83028d9f1ba43d886cea3a73c548eb8f0700d636d40328d0f00e23b8c028801b1dde0efc2b991d30da21e0438791cd0ada04e478e51e58ae64792913c19f048e02048a681d6a44b3c642d18f16a39b067c8e652238a96169c30f85d4a44338c46da8e7d02f63bbc1ac893d12be487e1a68186a43b117c567419982f60d640cc521b82c2486601f808ea42f0de42b983c3073d48560d390b6a427054c0495211827a39f2907c4ed069a0632906c3770725482e2358498a4130cb40b75207807a0242902c1db04ee44fe89f8706a4070c241305201857226d28ffc57503fa0f2c8f546e58f961b928fec50f0a1247ee15c81dca3e70ddc02491f2a3f3120c09a4299853e0a6418c4083833e020a8fbc5a30b8947d6071811ea32b15cc1bc83bf232947ce2088390881f103c1ff84bea3cb153c8f250f586f215c41df90f4a3e31f343c88514a3df069c0f751ed8ae60ed48f5c54f0b3947a61538660a3cf052473e515b833e015c041c56d22b502060408001010547961da8596a3c70dc40188386a3c3055487851df8c3e15bc2fd51cf86ee473a8eed1b50ba1475e78a91d71e0d476e10f8318a28b45143a751d9833e15b416081dca3af15cc1bc83bf073d473e02691cea1f315d487c51d5890619e28e9c07d23a300a40188f0306ee153c8e7c3c70725)) (q (ReplayFast.packedGroup 6 0x495e87492558f3a1622912c60d2449494e2168930a4a3101c8054d718ade35c2927c55d03a149364ed892d02222522925c26b1245490e2ae81cea44b46f480f5211a46e3fc28d8d0e9036d463e0329216a31311ac8c78e6ca1771b8c3804f1582060cc426981729e2300ec29e85890f3a42e4874912722460f84110919e9e1f00ec8d881b69b7b159c6de441f874a0ecc1dc8fd32016182c8db4419883212bc20f4f0984be15ec8664e3184be38c277dd2111b6d36ce0718141023503260648db29cf713d438987849c5f185c3058ef2819f087c29940cd819e000c0664df99dd21a1477b4df7849617c23ddc5210ba103263dd806301923c2485d8efb03f247bc0648f0921761eec1c28efb1cfa3c443408f0f03f2059473d80630a46145c2bd91e9248637dc6fc8e2f1e2a05ec09e8a149bf307e40b2806303d204d41788df9069646340c64efb9df61a143438f11244a3c3a8a0c05924953c261e083d31e1142ee3dd8063217d1eee3dd8db381920f046d94ee1869a0daa3efc53f013200d411580af2176449a3ddc0c91dc203241e980c9074a0e148c483c11e123bb43ef87bb236e45048e2524b82f6033a923c4f1092d47f61f491149dc30f047705189878246228fdc05d0da10da61a58368a38f15e4860518987923c026ded1c50c2e47f26ddc4cf082936de01a91889b5f150c1c34d898a9e0e426b2c54f225d032606484988f77159c784450f8ae21672064c1650f7636bc8e3850f019200f46c48d651b6e1a146de857f0cea1a1c31f8dba9b1305946d78d89240236aa3ddd2410a1e032401e91c70f7605946b28e2f1df648047704f15830e0d3c0f447bb870a05840b287ba9ddf0cb40b947bb9c5e3c246fb8e7b1df60164071817b0f763b8403189491dde15ec78a4db184fe03ba287d1c7070a143c92091fb1b6207f4914c063233315d48f74db1a48238bc6d98e7b02f605940b0813b1b61463625581729b6301646fb8efb1dc2038c15c8eed0236091c8c681d69ae318942cb4d6583fa018c048450f819200f491d91af248205942878efa8df3269c16d89c88a1f48a478440c98276471c1c2924702c203242878d651b620fac4ea86d589a605c2287d2411ae20e148e3924702c204ec06492411e020dc47178059013200d41f58df701c602b436a86d900121d4428791268db7117c5b840c9819246649188db28193490471780591e0235c473d803507d602640bd80ad0daa1b6c36e86f9019210c40cd52498ec61d42923c04302c205c4269838ea06f09c481b524589d60622921c4211e19490603290d8a477153c906523180ca1f321eec3dd014d48ae61784bea4531a1c787522187d6449a908d0a7236d47f68a091b6a3f73c241d38f00a38f056c24c51c580b649028e0c56703b546de29d8588a33336dc1d38db09e47185c3078f22a323018488b518987d644528b1c55507214546312859ea2570d2c851511782b6023a881d097222d43de84c9102a1e31aac04b50878a2e44ba83ec56f21a541d626881709e2b36cc786842113ad38c62bd81ec8fbf3bb430b8f088fa716041d047cd8ae60e8205fc0bf0d711f2e02a91508f87017c86b47bb8ace47123dcc56721e11ec629b8f148f4b013c8b1479986ee38c23cbc05324811e5630492308f27015c8e6478b86f246623c4c05d23f91e060ce90f68eff153c895418182d206023bec4d3210d06ce0ce81b2836306740d841b7833a06da1c4c37107111dee166907c830705a40c1417f82d205fa0efc19f03bd075e0cf81d683b7067c0ed41d9833e07623a5c34f20e91ce63a587388e4f1e2c393476d8f161e223a0c78b0ed91c963a087248da71d0436946df8f021b7a3adc7b90eb51d5e3dc87568a931f0c2a4472f8f861cba2d2c7d30b491c4e3e9871286071f4c18147598fa61d62394c7df0e511cce3ef87328d6b1ec435a46f98f621be23b1c7bb0ec51bde3dd86f684fb1f3413e46d78f9a1b5a004c7cb001116963d285a48a931e642a445158f2e14523bcc7950a291cf63c9851489531df425447298ef212a2393c77f09511c4e3bd84a886071cf4181427d8e4e09f235ac72904f90856389821480131ad400451818aa646da8a5c5290ba544362bc839aa20f05948c442b586f20ad20f8c1a703e143ee0d29180836b15040da50f986fa452a875c37b220d439e272910c8d770ddc35d508b8696422a870c06f21cd40b61bb90fa9e3b01bc870459b8aea166a322c6930c8907b60d381ec83d7069c0f543df86f60f7a783c1952059074e0d281d283a306940e841cd834a07320e7c1a5039d07a60d381e8871f0ddc1c7439586ee0e522d7c6950b5d0e861bc83a0850b06ac142445d86fa11720e5c1a503950e461bb8390871b0ddc1c644898afa122277ec06d21f13b8e1bb90ea9c63101c1c84df985de0ca41784385870a3c1a374c00f026d0e7e0918026870b0e141cf824180c20de41e08240873b180c2fb424189020e7211ec23d061209021cfc385073e018c78385810782435a1cfce311dc63bf41c28f0700ca0f041cf921124510e7e1c2805d1e0e468478e82c102ca0e7c8c8870d0f621ba48fd811f01c2038c6fc803f238e47028fdc385078201941bc846b07393bf677e839f1e0e0e148d0922aa3e70f048f3c065237b15e486b51a187820de423f91a0a37315548f941ef834e) (ReplayFast.packedGroup 6 0xe9408e8d85005632d436586c921d217f40db9199243a499c6fb83f721ae145c2909156a4cf100c1c686bb0ab238841489020a333001c80b901f00e201ac8cc521d9fe20e9486c51999ea649fc6ed4df788f611d425f411d800e405c8688d5b023a0e941d683ab20163f4c024921c81ef03dc0db411d800e405c08e8f270a7a407c2b192671bee469c3d09198a4cf3fc48688d5b00aa015c7368f53217f12046874df7a4ce142e868807d1ab5047693390d11ab604746ed805300fa04746ed8ff1203e001c80b85630d92469c3d687a11f0218348db85891fa6142c29a8df724e21084805411da516388402381a524ce3fc41bc8007202e43446ad809d00d6009c070916102f249e485f807f0d9217f4372926d08d604b408e8e6ca17f43446ad805500ae39b47a9812d217d49e686892791ab54a2e8688d5b008e3fc41bc81a52516376c035809d004e039c736805524ce01f436486e50bfa0384003901722c203649368179048611ac08e91c1028e3d4c7d6928d83e64852936c06b01b24304121858124d94a2e02392671f0243446ad8053203e001c80b85630c1a092c03e86cd234e1c843d08275236e16241108fd30a7243ec1549020a4ff094c8e052679fe2001c80b901f21a2356c01780311e4e3f4c2ae92712016182c93f855d24e2499a93fcff121a2356c0188fd3005e3c9c2ae92712016407c2108ddb013a01ac06c824324fe43446ad802d1c4200c47e9802f1e4e3fc42ae92712016407c00390170c16158c2c4853925074084154865ea4ff43446ad80311fa6000400390170f3617f48e08f530b0249ce1d990d6a4e30ec4119526da3823d4a933c63513e9488620387a4a33316248a0c60d1f01001e0038ff0a1df01f40158d848f3301348d6423380921e62003d0d11ab6001c02a9270800f407c7c090d11ab608cc710802d24e601e436485fd07263d4c36590e9000e01ac8778fd3228243446ad802d0ae6151c0db926705223eb481083bf03f6466a877c06b21dd08ce0039277201601ac8688d5b233208cc01890ef1fa546668688d5b07524a0a119cf81203e001c93b900b00d643446ad807d0d961b2436690b90bfa1c841c98f53233208cc6c25199a1c60ed47e9922122833c9c872c1f7233108ce80f8f8107263d4c003806b0ae608cc86643938ad60e4a119cf81203e001c93b900b0c1e32d4121827706a23b441ac8fad0466096c93f423382d6011404e806b06f2421401380fb01fe0bb2003cf81203e43446ad8ddb0496001c7d6926d0bfa1b741198f531dfa39b48a0842120163fc403890e4a4db001c7d6926f21a2356c02986c924da01e2944d2731fe14a0e8e78fd2a4db3fc48688d5b0f2249b2937d0d11ab600a4017802d1e4e388485dc2010aa2178615181d0800f43446ad8007006200b47e9850da39e3882003c0071fe108ce2b58792819b0a3494140079f02407c659824b21a2356c85d805323121b2c36486cd0e424a2436e80cd0196001c002809b04660efc2fe85e1239a49bc7a94233a1d209d413b831f06b20d4c27386a50fc21f9c38b83030de608cc144817f036e0adc286827ca513407c21092890776402a85dd0d11ab63e0480f824b00a600ac04c91890d921b740658421251242ec8055189a1a2356c03c814723114a268688d5b1f02014c80f92891fe239b4871814700e201e47a986c90ad617f43c952899fe24a1e03790e2a50b151c89352778ae649da941c545036d48862a39220a5030e942cf50bb87763fc207bd0bb01ed49fe7a9856b03b549f60a78ed0a4f745340ed527982923b4293bc3bb056949d62b983bf0b3949ce8688d5b027e49c63c88e6ca4df01c4871526da3e639b2914d0d11ab6051c09f8fad054638820f6c58103d947ce0a18ed0a1a347cc01e90d11f5a05947f880650782023a90ec407071d47ce91491f321a23eb40fc8f531f024874736805d040a405c2b381ff1e4e361401982270f021bec2fe91cd1bb6017c0ed824302ca3c0e781808ea3e743447d6816523e6402c1e78094a3e743447d6816523e649b49148092a4db36147c0804300823f4c793823d044e49b290ed2291b0a487486891cb1f5949b621483eb08322af290ed0d11f5a3e040ff820503f23c9c80b8f530a7a089c2b3926b0dfe43a4390879d2422402c30b858904ea0e941248ff1203e12048865211a1c23fc28c4ce6d0f223fc2868d0d107a64842868cff123123d4c0319017243a402c1e790d0a4c7449c8538588a31346248f9c0651fe1462680b921d20160f3c90d8e211fe2487480583cf23e643848c49240a43b4874914c3c11fe148767c08687204246bc7e991f3074e185c77d8d85007a46dc3cf8721243a3c9c2ad92291ea607d40e78ed104420d6413c52299f021a1c81091af1fa647cc1d386171df6361401e91b70f3617f46de92651bb639b488bc05f222d48768f98f810d0e40848d78fd3074e185c8db879d21d2498c01d91ff836e0a1c32f51f3a3fe405c2b1901f23e63fc28ffc3d323fe3d4c2b58ff123ce407a8ffc3d30ac20b2c03191ff03fa48a47e9922d23363c9c71082b120420a2c90e5141a2823b42935c033044e448a934cd712049499e01c828b036d499602e82b903b9498e29d85391fa646bc81052618ab6074292fc51721ad497609280eea453080c914525b8aa2073a92cc34b2079))) (q (q (ReplayFast.packedGroup 6 0x3eb400290d11ab6376c029807b1ea63b440a781211cda0ae40cc41219fe2048405f80e700de120409b4199a44e3e02090cfad000a43446ad8ddb00a602b47e9803100fa1b2437285fd00f63d4c0cc8e6d0572453c3688ff10ac2405c768813b02f604841df846b073506660ab80be800b001c8688d5b015a3f4c1d590170ade3fc41d2839b08d61e44736807b1ea6376c02981990d921b743728ed1028605ec8ce8005018e091c7c04199815a3f4c8688d5b1fe20eac80b87911cda00c46ed8053233102b605f807b1ea643446ad8ddb00a632cc0568d85239e405c0cc8f27005e093403e83a5075a494435d424d8a7a00bc2b380530d961b2487485fd0f0206dc3cb91c103ba09ec191824d04a21cec38a8230833302fc026855d24f23fc2056c199202e02fc026879300f63d4c2b390d11ab6376c04c838f07c202b43848706815b43446ad802b01591e4e03d8f5321a2356c0cc90170ace376c1d292110d9217f4383c7931f0106668e780be815b1b5c05640bf80f63d4c8688d5b1bb6014c710802d03323eb40a68079017e39b438385671fe21e4480b47079bb643446ad805300f63d4c710802d03323eb40a68706941b011c0e740bf8d921b942fe86cb033e499415c80e30a26075c05f8db28e0f01e436485fd0def47347c041b1851606c20ccce210332405c7c0807b1ea643446ad802d1bb6014c00391c50e1e469c03c807d027e0eb4736900b1fe215e478e4199a51243446ad81991e4e00b46ed80530a1a40847f8854d000e0efc934441f874a1c1a0ccc2010aa249d47f8407ba1a2356c6ed8053000e107c939901703323eb49378efd03f64a7c736902100f6388409f850d25323c9a286c545052201e437e81b680f749cc80b81991f5a097403d8f2684bb012c85d407ba4e6405c0cc8fad03f649bc20f90d11ab6376c029807b0e06469c940807c80f7001c20f9273202e06647d6929f2042151477e8e6d24de43446ad912323e649cc80b81991f5a07ec03d841f1f02001c516826d143e0974939901703323eb477e8e6d03f601ec6ed8ed1030e28320ccd273202e43446ad8ddb1f02014c2868f27005e462436686f71e1e39b40a381989e1f43446ad927d00da49cc80b90d11ab63e042868f27005e376c02991890d9643a406690210a9a01ec20f80070af6069c94a828b1c42039c7878d85047a089c4914f0fa52e01147e9859b8a8e3c3a286d273202e107c948800680f749cc80b841f1bb6001c2bd813b00f63f4c9478fad0a1a3c9c1e3859a8a1b4a54145850ca51f153c94e800680f704ec9399017083e43446ad8ddb00a6001c018807b2042150c9498fad25363c9c03c86cb21d206dc148928ea53707ec94cc55114554a4e8688d5b0062001c8c486cb21d2033494c407ba1a2356c0188ddb00a63e0409d80070af6107c9399017253601ec949929f1f5a1b3437b8e6d03330664768529f8a9a4a760fd8a2aa53715341d28596a52f01141bb802701660e5294ad0d11ab600bc02980790d9643a406690210a9a4a540db5293a4e6405c09d841f1bb6001c2bd9293252e4a6679392918aa24a4294bd0d11ab6014c01780790d9643a40db8535252b151c7e98597076a3fc2949d273202e3bf47d6841f000e055c710828f05164084793854d252307dc515528f82c63882154c04b0ab60aa40e85273800e15ec7f8807124e60ee486b5273a1a2356c9398fd30062001c2bd8ff100e241ac29d8ddb00a63e0403e86cb2172449c1f0841f196a402c30b83eb1b0a430486b9271092237dc24684811cda4a3c09f816d1c414a3e537842d14f549ce003857b24e63fc2945c049071d489691286170762402a93cc3b32419455e282844e883f43446ad8ddb00a6107c8ab8ff124f2001c2bd927380e249ca243c487218149fe29e926aa4f3001c8688d5b1fa60eac018853b00fa1b2c85c86e121d20e1c89383e11fe24094314900b01ea36dc6c240f5800e15ec0388fd30a7643446ad803124f23c9c0f98fad0d0e408400390d11ab632d486084811cda051c9388df70cbe05b41438e2101c603d293cd0d11ab63f4c01881b7050e195c32f9020a4e302848755157800e405c3129024a03f1204860441fa42a3fc208ec03100fd001e80f8007202e04746c29157083e3c9c7c0926d8a7a158c306925724d54846015914180a601f220fd01f000e405c8a0841ea1df039c1518108883f43bc8d387a122ae407c00390170ac646dc20f8588a1df48447369157023a361480f8007202e158c8688d5b21de014402b8f531fe249b4805860b1df63f4c24083b30fa549b62c08f1ca1df455c8688d5b023a43ba90ec02b00f948468ab90d11ab604746c2802b00aa49c49088f2721a2356c02a9157023a361480f8007202e158c36591a721721e8490e900b24da36dc20fcff10a6a3f4c027841f241948768d387a124223c9c0039017203e45048ab901f000e405c2b18589236e14d47e983c5243949c68f9807ea4db00ac2b1860b22e601f2908c007202e14f48688d5b00aa455c08e8d85005601f436590e924d63e028abc007202e4844736926d1e4e14f48ab526da1a2356c1d28007202e0eac7e992678aba4876027920ca423001c80b90d11ab60eb4908900aa2af04746c290d11ab600ac02a9157233347cc03c5157a1a2356c003901707563f4c7f883ad2016) (ReplayFast.packedGroup 6 0x4a9e3b6846907d213ca111c30104460a4a1f9c3d707e54a96328868ca54713a4283461b867a178c271861aa5431dac23245c98b9a1724299529f867a484626f9210a53b19ac94dc33d0d4948c632992308d8b1b144a4446f8eee11ba94cc27b05a246fa94bd03f252b136c65a46f18cda1a32362c6f10d8a27123eec4510cd611943ee86a4a527138481f929186924842947d03f209713941a4904aa51306ec15552838bca1a9a1f1c7290ed60f8c23052698aaa4832362c33320624a04268901713aa05cc93480f113b213244da827b0d891dbe83c869a8d8b0c7424789db08a2195c16d8465052a1b143b75281832a277293ec27b0cb246fa939c7cf207e49c62738cb48f2f132c34687970d3549be1ad8743207e32ca934c33309a205cc08189a2a4a31344830523989a248e2926c4e1023219bc8365239a19205cc02280b101f6009a918c27b237d48a60ea82c2a37f0c948df522789a205ca912c66d0d4a38d434552118cd61a928f9c7cf214946fe14a872f23331f5434d512982060aba513c4e70692289a5bbc32b1b65289e33686a50fc61b0434746f1944e1bc45bb82e309ce26d44f089d92252268a5bbc4e7069246645bb8b5f168a19b416886a50fc62de4360919d8cae1a325bbd19909ce0d248458b0916ee1f3c81f86a7196a2d662f78b5896ef46745bb8d951681467626390a5134546664da89e109ce32d43f0904713b20cac1b3830f0ca2132c34b85b1047606ec4b051898cae2de258fc069004d2c265918b09163e2c34894ce311b29289e89490310dc202a427383490d56289a8b9c16302e5453e28d86f6a2531bc4268832b02e6058c04b50d18ca2194c59f46f18de224b285dc7d90eda13ca835c66d1cda32d2824ccb50ca21f848239128a04b0b5c3368cb50ca239b23c9c1ff0f25365626590a48c37186c35346f183262774864813b06661344054903113aa06444e28d950692139c3788a26a0432e8c0a18c08944f277c4ea89d707ae178c21786a713c21f8426685b90eb20fca378c4e706921aac283836b13ae10a41a583d7131e26d482f85ef021e289a213c6f1084d3656274924d13b6275c4da81350ce64084355836b0696036c4c7905f0bde36448df8d94a043276c4da867313ae27544ef844b0bc610bc73090f71cb9405e4a481911259376e339827b1bb5402e1a486a5208206027f8c4e307ae1d7a7e9c5ef0d4d289e51384269f5b14842cb4f818fc23d4e82390a48ebf1a9c3af84269e4f0c4c11d4f0f8996194434d4ed1a11a1a6a736c68d1c6b1b043f14e31a11a32d2393c7270fcd38863b584609bb745a43544db386960daa6d7c0f11b0b13447774d5b8ce61a9268ac4e3196b0d0c659c66d0d4928b61738096944f1bc40c14a1f8aea07aa3cbc6c10fa91e4e02080928eef1ddc3f3472387be12fa38ac04d22c51c1e2a9865d0def14a42e846e58096072a0e6c55103991b8626890ac8da313440ba459b80de4362285c50b1a2a0174675450b80aa015c71a42a98a8e49aa128c931124a031448f424d8082073a0ccc3c3246102b60298078800f01140844005800e0014056819881eb019c82440ad815a3fc205fd14724d502b61df800721a2356c056805100aa015c7368f531fe215ec80f40ad9f023fc480b80bf1c42093480580070af20014035906b21a2356c016850b234e1e8436590e90dc242e40b680ad0c2e0ecc7e9853b224e0e1c6db91b707c236142b380f51ea509360038005077205b205fc24d1e4e405c05f8fad0d0e4a0a05fc251049a3c9c02590171fe2001c2bc800500d641ac05690d11ab607cc1518f531f02166c3cd879f0f4217f439091a72382090c1768351017e142c01882a88b37405c056824d1e4e07cc7a985671f023fc40038579000a01ac83590d11ab6166c8d386d1244a48e47e946d1a02e001c2bc800500d641ac0b691b707663f4a2cdd017015a093479381f31ea6159c7c082a304a2012c7f880070af20014035906b0e1e1c8c8e0824305da0d4405f91b705533f4c87d822104f102fe05f800684a33fc40038579000a01ac860849102d909367f88007000a01ac86881ad015a3c2410540ad9f0209348688d5b000e001403d8f5300ae02b4793802f00fa1b2c8748ff102da09446c2926b24fe151c80b83b51fa5094612880051fe201ac8b54251849a43446ad8007000a01ec7a98057015a3c9c017807d0d9217f47f8816d048647041df9016849b001400383a503333fc40b6c06b237902b600380ad02da0e948de8ff082db02b48688d5b000e001403d8f5300ae3fc42bc91bd2182066471082a920420efc80b853907660ee424084911fa6402c736803102da1d343aa85fd0da61b4403f8fad24520bba0b6d0d11ab600c40038cb51b6e449c6c283e124e205b46fb4199815a3fc40038579218246f40cc8fd3049a405c81286250aa21662126d0d11ab600b4003800500f63d4c02b85670a760ee42408491091a402c736813f00fe289c8b94199815a3fc400383b32379048622f8dae817f180c06e40ad800a01ac7f8407b80d238c2002c121017e058c00290d11ab6376c02980ad1fa600c403e86c90bfa01ec7a986f7024200148688d5b1bb6014c0568fd3006201f436590e9217202fc03d8f530a12159c893901707c20974793912304423e049358d85008a166c00e80ba8243)) (q (ReplayFast.packedGroup 6 0x86c2d7534d823213840bf52bf8b724afa9a5c1c3041d4d269a18632a68f0cc40b941c9865e07249a2c21704754d0e2f985f50a6548961a192248a1b00dc286528f80ae4a3a97fc56725fd088e1918222a093136c8244f0980da3c226dec3a71b79176e00685daa31315648c45283868e4a0a9a0c4d720d907c603881f0a643151499052df805a4b7a805c4e7201544a61989128836300dc0d851cd80b6473235ac1a30d6909f60d1827c842b068410a533989ce4ce26adc3431ab54ca60329328a50b00ec942412180720482243c579090d49e6026927882730de409c478b87821e2a99fc34d22f1419e190906685fb155c17e5243809e490a3e9c0710fa543ee02790faa67b0d348ce533b9dc646e411c533986921a926adc4df1ab546261c684d323114cde2739043207e05fc15e86a4a66b136c27a5239866648e2999c30f060a08ea998c4e1022205fa997c26f0fa14cb627586ab0a0d4cae27a90ff0d493c9e0c686c4963f098c133809d163d10361978f2705590ff61908f0e85fb011c11b81d285930ff420684be858f0b2417e82c683e3160486084ed03e2062a8e0c05723814ca61de920687970f2c91b532780c2039c0a98136a64b11fc33c51dd8aa64772991c5050d594c8614881b6a63f117c1488acea63b416486b50cfa19e076a855c54721554c6e047809102ca082282fd05f131d42ae01d90aaa63300ec2a39122a157449c8559122a30318ac8c043bb8ae6152c31683bb0b2d49d60fd9274a62f015c3dc52eb8af64baa98ac3e1262714ec893530f87624c3a988c5a70af2188c2fd530f880a3b8a984c04726114bce2a592f2a61b10840bd894ca617054c04653098aae08dc0e7530784864c1a07bc545052203da983c5fd03b51f2e2b687caa60b080493a528f848e051c15c80ad229a075a8a3c559251d3bee2ff91228dbb151c01d91472245144e0a38080822b15ac30580c7874e3bea004c19f0dba17f40ed81d7018e144c08a8008a607124c247839aa603139c0c052ff8a6e162297ed04506b907b603881eca5f7139c9389041221d4be693f92d504e94bde1238ab4a45f09249178392a5eb00ec2a392f505510f461e8859ea5eb42ac89352f38c5616628efc5a723bd4bc61468ab6a5df08e42eb519580ae46541c9528f878a0e32889d113251e25dc13689d0a51f09ac1378984a22725c4889899a86c70d8c9478782a22709c44c64fad8a963eb42ea40afa22602ba976c5ff03b54bae31185f684e7090c3908272a5d3169c8a952e78aaa0f142028390a5cb14842ec46bd8d7a1452971c54b0c5a0f342cb4ac985762b22970c6fd00f146f61dc91bca5bf015409f8078a5bb026405752db8a0a111a96cd12725af451403e47df87de1f7a3d5c7ab0ea6449a96ad0e90e3d427e26e909ea3eb015409f91f4a5a7092c13a513f849215ac02b8275227e076a5ecc24917b14b468a6807ca59f0cec1ae5257a4ae1e02966c5c70b9614ca965c1e30b054b2634a85ab097d4b0e0d481a704c14ace1858174a55f04b40978026a54f0ddc1bd8414a523136c94a90ff09e94a0629185170cc149462768129031146762768129031546262ac8799241a442e05b8176a13f0604376c6ed09e942761d48d26a02f0ea41d38d54967f3f2c69c83ad1fa11b1659f86c5202d38d62d483de96bb0d2495946c58d8a25245ae928113891d0608182b084d313143a092a684cb09a418782649c630cc49614cb3898a42ec8854b5f89c24a425aec6c516ba2712599c2db05aa2cca5aec9d912920cec2738b5d16b619ac24789da96b71a9471a8b5a8c3710bc30d4b5d9686268a5adc2db23392d66335906c968713448314b3f8d8a2712516c7330e5524b62f790510d511b1649686c512922cfc5168960968302a40b74b21898e4292584c653231128b64bc8a2d16120cb45908b41168a2ccc26e8327098e32d48688ed09643040c0b984d313ba27644f089d5136a13742e0904896130b9c8789251168528b60b48b21145a1aac1a484e706460a1c196908916b62c22590cb21065a2d625adc213257a2d725acd08905ce0d2426e832302d22d6465992bd0fc21f8c109872d0e6e1b049578b2296b32d7c58684c7214a1f3c81f8b5920992c860b4834909ce0cb4191908916422d6c10992bc967f25243628b3f1c622782844c34b211138c64ee897913b2137426383271e1e1f643b684f3086a275a59fcb3f13692de61a5909e967f2de4362894912f216ec71883271292139c4968cb50fc2411c78786990ca60cb40b98103167d38c619384e7098238c434e4b7989a21b144a4892d12f2139c1a4832d02e62de40788103168a0c8c13d866d05a2195c84e52b789ce0d2433992b6a4a30ca4928512b85ce44aa963c06903d14a8695087d4a09b0d24826504f868a413a962c4dd09e54b0e081816ea583155c0e752b1869640ea496c6c5129224b44bc89e1064e4ac43e7903f2096275a95fc4cd0d394af6336827b22d21a9295dc66b25731a3471a86a4a56f046495ac6a9256741040c1492d8d8a2524496832d13be25e43558db313ae263c272834513c20c9c2f786a70fc2411c958cf0f13b124b64ee81931259414e05e9052a55f09ec1a1865305a219b4149868b058606b42c281d504114ab617180969967136c6594231842609b411852ab88524a8a954c4cd2215) (q (ReplayFast.packedGroup 6 0x9ac4bd534da69a26ca9ced39d12bd2da626384c516d14dd6198908526ea0c62a31c48109293a2e12582471d155186291945f8a2e196a9ecc1a527a706ac83d53b186424f4c9cc507b8a62147c9d8486f87fa0c8483d486192be065449e484f90c2213c954886ea70b131c26284c316fd18fe31f8193032e251a31fc91f032a24aa157c2af0c7e4f649c2539da73a256aa2ec2d51251516e18f8321130d51661908796a89b0b5c4d95357802a4d5a9cec26b12b1415e19e905724211986297851d0cc128b60c8939c852b28b414a4b4ba11a1a725a4c55b0cb92cee5a48b3b16952d263298b48a7af0b8414253a980be4ea404753a3a89a4f5a0dec1bd2745515e3088f78a8ab02d4080816ea7cf00349f35453801a002c06b545183a2005c28d8284a89f0104046544d803a005c06a51f38412081c0458596894b12948f9538f83764e3a87ac4d3020243d2a25c321059a365483287d0969319445a4544984a63cd2a23c31d0529419e2dd9066a88b012c11c50f5816e05c2351c19f21ea0762127d03f0d46093aa12c3210d391296192903f284a129465a544388ae12faa20d4032759190e2be8642a87f03cc837543d84260c8c181543b8b9e4d429d0c27b059e4e82a1cc3cf243550de006801d021150d685085a722c93b861968ee0a7e7007c00c93f2a75f16449d754338aae1742a18c01f003203525c2c66f0d192d4e00e801701b12cee32b8b84966b2d4c59a8b3a96a70b6c1688b52a73b0d249ce5081867a4202a17c3bd011d4fb622d8644a2cf0d0c9f686730226459aa16c69305060c62829d043207e414aa15c659099603cc8df5429863a0a229f6c4df27d9509613d942497070c9495f4087810e083a596c1a5034e0822593cb83165a178c5934b838bca2e0aa13c32b06d55096336824e85130cf4144542385824ce2a10c743245340fc90846558cda0d0c168827b02d2139c99c900b257a1f8c05e82110e6e48a4130464b8c96195428a541f8ae614ca59ac2d516691dee39b877aa83b075405e8260860315b40ed428985b60d72117c301051208baa0dc55103a150668469210a82f15342cc85230cb94d9e2ba9366a82b0cdc1ae50538692414a9a6c3412699493e027924ea827153432e541180be0362a07c00f002e0232a06c23f04764986023926096cf19b45b346a18bc6138c335903f0d41502e19e90948dd3500c37480baa81319b47365407a2c201ac02f83d4a80b099c131806922c1500e00a800b01753ed633c8fb4a803139c1a4817ea6030d2498053ff874a4a12506c103141a38c29fed0cb02e54e761ae904527394fee194915887bb087405983dca7f315442a682b0a7ef102c2eb53f58bba02f413247c98aa6174a39cc7390f913ba60d481a704c535d67af8ee9045a35d29f9c0d725854fc62ab85d2a7df078c13253ed8ce61aa28edc69523b54fae29085d2a6bf1a4c9af53e9808a011c15841ef84ce07bc13053e780160362885c4d30662442a9f2c63f0b42196a9cbc77708d91bbe22c84be8dd70cc4083939682a31bbc3758150a6df0cc42698f150efa176c9b79346a7c7137c237c6731ab61144089846ea7c342349d34a0da7b2283415553df8f9e1a729eec7cf1e1d4f6e3368796a7b30aac2ad82ae925b138c49653cf864e3c3a866c209041e018c8665395a79e1a72082c10527294f5e0338130a7ab1f841ca424f867e40fc399824f0e754f4e832835ea7a30fa49424255868e179412a53cf893e1a9a9e6c57d0ced4f2e2bf8676a7930d3481d53c789461da423250558b1618d23afc4e30ebd0e5619f9054865f0e543d280490471071e19781c727454f16292852b0bed4f0e25a80b1014d4f06335900aa77f08243158096a77b12c49a34b678cd62d9a834c34920d14eee0c5806703194ee61978107016a05ba9dbc08d276600fc0b74e938f9e40fc6ad4e859d0a366c1298e92a76b45ac0c353b3807a02329d8c65b05594ebe2c68532a75b00f404753ab8ae219da9d4c00d01a94e9e1a39210970717bc5c15069842e098484d80bd0bba41a498053a580c647ba834d041209917361a79068839317340e453a3816a08e29d0c10f05894e7e085818aa73b139c887539b866e0b4c1ae539986421a6a351c4a50d49093e12786a2847b06ec11e539783820aaa9cac1c105613f4e2718fd2a7271ac474c52ed80ba4bb29c8c15d031544a61869128a66f0cf499b5061865e0d3c7189061016202d425584b10e964e240135053a09a414c980538f861a0aaa260c4c120c54cde3e787db073f4cdc9a94127824e0e7a9c6c05f012110360dd85b10c8e1032127c301049e0b0a9c5d0470d394e2613f9068a6fb034c9be47978ca21e5a885c10722154e1e0c6809d26b94e1632d82aea70703fc0838026a703169c11d537f86260c24067537d81a2009a9bdc18b20e604da9bcc2810c894dde15682af0096073a9bac27f004d4dce8218180a6e3134c198877d02e61d2c2ed936f81fe009a9b6c26326ce099a9b5c17326ca05d2067d085019e0c6254ec33b066e2a729b4c04724b54d9e03491eea6cb011405d536382ea05cc022867ca6c306ec105535f85020c6233dc51b0a2e19ea9aac32f26a94d760c5818d26b7019c06c535980920e529abc01d026d07a603181e8a6ab08ec14bc29706314d4e3a4835ca6a30ccc05c823ea69f) (ReplayFast.packedGroup 6 0x1a4c0d285330ab653e438291d4a9f31a4c3828ca8a9eb0eac63c53ab811612dc25d820d04064eac2c6856f0ae6122ca7a9327198953d663483170622098c62b8c43191e0aec1248b158cd62c52a2fd32719294eae0d2808b041a154410186950d2614cc25b84bb06f2122c6218c9311be0aec1608bfa91bf19ac46f532786160c441b386ae84071a4c9d5408b83fe080c04591a1264d432e8658c68a64f1a4c63486870cee517c648408b840607fc045950aa1fb43f463a91d58d0e330287ec68529f1432e3438c909817327c5e3c68518d52c6e3428c668117022c032830b09620e9490d8172961b31dc3428cc4961712042cd4a4599120e9c63c47318ab6196a0eccc5b188e0c5c1888263194a09240ec42038406322c1018c5b03ea311c04583a503fe09043988249048e32940b68bd48e63311c6368c0305720c441d283170e6205b413181d88e63311c6368c0305720c4418b826103b3316c636830b06220d9c60d83591615022e0ff81f504061cc42fe808b18da311c62d81d91806322c8d083c119522c341d041d98d2a017493282b9072615840eb94f71949022e39885fd03fe07d48ea808b148a47142b38b1b17f62f1c8658c0b057607645ff8249078205b460350cba3422ffa58dc5670d2a017493291a903b60e4c6388c750486543a522c1f51886022c0fa84b706220f04a6e8c108117545487e951503ea07fc39891d50d2a022c58d8a450492543c6474a4598d20c2c1888367182e0d64522814b17ce120c9934b1b862e1a4c18882630aee0e76241867e811707d40ff8c692a2a1cc48ea94f50f3e1c840208695062e0c44045824304c615dc60b8359073a09da045cc6906160c441b38c1706b2432c495808b1389291658d808b148954560ff82412a1753fc63450cb80c204ec0a58be1219612dc18884b1270e460a8fdc5790c0147562fe8c3d18a647ec5fc868523aa318a398c1ff0406542c62d8c530d0e31842ad86850e62318aa89cc5f0c163162a88c60b18ae15e462f550b8f3607fc0fa820329ea542c645550f8aee1802a86c6950d2606941bb855d0a65542e101950b234232a2a85c20303ea07fc1bc8c6d0d2a1a4c0d28b0d0a66156c3418ca6a9ef090c3004b0d988e0aec18b83110af2098c652824907822c32a7ac695097a12dc25881a529ea0de4a82855d0c8653daa82c6952a0a30fc6338567247a46dc638860322a954161bc8695097a1a4c25b84b1034a541432185330af2542c3428c84aa1748f4a84c6851975541e657923d18fd54162ab855b2a06159c3438c4caa071ec4a7ec687196153d6a7a94fd2a021ec46468c79236e185c64a94b1191154062b38c42a9ff1a1464954fd8d2a1a4c0d283770aba14cc2bb94f6a9f71a1462754f7a9ee31d48d794f98d0231caa7bc687235e1a1466054f598d2323c91e868718f246bc64854f397a217f48e28c42a9e314ec29c8c82a9df018c0fc8090a9db08a489154eb802a0f7aa74c05b048e433aa73d12325ab4b5413c54e58a0237daa71d4e3141617044f554e38b7a16ec4f654e18ade15ec10550cf8ace433aa61c33d098e530aa6fc5e51e2d53760c586c4a82b0b54a0a54db89d60d340c554d9821e443c1678150a9af00c429f83868373151c0dc486190c225aaa6ac3cf240d28be5108659145d49861529260a427018401f9212a9a7183c91754d180be023aa67c02f00f9533602b807c8f570fbc01a87ab0f29532e3a98388837306e41c454c9870a404c1468fa8a98f043c1a086eca98b13440bb54c386424cd499587850f1a411c3a493990d060d721f3c7c127310bee32884cd08a2135c1b787830f0a1da482384610d361a5c17d83e70e515306138835aa97f0d7488484f8a97b15cc1cd54bb89f2442414454b985b6415aa5bc0c5084d45a6109916925054a866ca86592541060e1a48182a96b19ac23954b3868e4caaa58c62f26454cc60c89330820b0b940824fd3868e3f4a990c03726414fb614193ec890f01bc24353bd805e0e1258fcee9163d002602c80088fbb137c3ee4ddb8686376a95ec34325792d6e19e8b5a852f0a8c9de8296a203136c88084f4874312041d0548d86f2069ca4654af855a1e64155538b864e1a6a92ec321271503f607e925ca6630cec99843a180de0e82a56c5810a6552aea018174a6b310449ac54a98902126a94dc4db2535529e18683050559529600e800f0175524e0d29492a9471fbc0cb8812a9430cf478b549f81460c62a4ed2911289526e1d6926ca913522494889b4a933206c21b8814a92f4e0c0b954838492520aa4ac37d0a5e149433b848aa92706a411d5491898e130c489548f8aae17629f4d3e90cf9497622c925ca91b1604966548b8692427a6bfc229044e35faa44c437252226da8dac553236a1762a43d3770a46196aa42c54d0aa20ab2a41c56b24095206a3c838ea8ff0b843584b6d898e130c5b6547da16a1a6a480c4c509862402995c4db265551ee4908193127951e61988107009205baa3bc4d3082951c60d29470a8eb200413587faa8e7147c29685d8849b155c126525d84fe4972972c51725c951c60d38206a8df15541c653598aaa4d62a36c2cb06b945fe0af815922fd4e36032804101211bb626e86ed02fd0a76020938c852f0a7414b546b89ae13d2a34c5590cb5519e2b185888a1f154428754659322))))) (q (q (q (ReplayFast.packedGroup 6 0xc41f4805525b128e65348a670b8228e25a6c1c30b620e74a78824503e607dc6348c8b18ae0714a8145c3806247f20e1c24503e606942e181c30aba407a0e2c7a1234e02040a78c168387170c1ce94f1048a07cc8658557038a070c6378c7f18ba32c4a81879d0f4242e48d381210a2602045f58b4d1809432e2e1824503e6069480fd0cb11fb1a5434983792959170e12281f70d2a1a4c0d28c8b19460de42c088fc873b53c412281f303ee022c34a8693034a1584a86839d0b86322c651837911fb155c29945c3848a07dc0f994f10ac2543404581a5073a170c21486950d26158c5a385570a660de41ea8c8f11fa188464a4b47a9fa31ba2e1c695097a12dc25881a50b86185c2b28c5718c631741bc85570c85170e12281f70d26316c6458ca30c1e0de42ab92e919490e761ce86150c22316a1cec4bd085212c42d884150ac21a5434985c307d20e749a5853306f20f5447a45c398ce31f4284c68719050e7625e8429096216c420a85610a12144401883e9224e1d443aa87a90da6170c80f8565168e3244660847f07392d1e3288653168d407e6368c8b00e202040a3901f180553c612281f303ee022c34a8693034a2e745ca8b9906f21604299855b2a31517e1e29266a4430c2c188921d8a0a2c461b386b08e6318a4655460b8c2e182c62f43a38d261cc21cec693074509161ce8b11048a478c62150ef809643ba8f1d2e7189a2d243408c4ea27312dc1bb81a50aba12c434a84bd0c86313c97390fb8d0231325a4c69327990916045824516222d245d186930d022e949e68b9896934b9c1ce45a58a760eac8f14245848a17f43cd870f234e2c442b3839d061612c40d292e721f60ddc2ae950d0b4a44dc5a49221054605da2d2c0570a6e14e42d28c9119620eb490e83b323722f0289bd137075a162430b9510a26f1a5425e84b70962322464e8643226d43ee1ce92e7048a1c3c8d38057162243ec01883ab00f943ee63c8c8317db1a049928c84848b015c588839d048a0e941d683ab25ce43ec0e1913918aa31e41c98beca61f31648e283930c9144e61bb80570d26069489c8393261e543c84993d599221a04649530f8d2a12f425b84b11972323c3218681197544e634a84bd096e12c462b8c610c8644e287dd0fb18aa2d2462c50fba38a0e4c3248b4918f22fb6a878c809693013c87d4649993632240b68bd2809f013c18b830b28bd169629b8539196232749878c90848b0e743498b49073a2c445f6935b048a1e848d3952700ae0e745888bed26b60e4c8e08243190231e41ecc69523f50916a7880570726159c8e082432a46162430185a50d02192401883712382091402b83930ace07740cf94cd0d96469c85c931307b2478a324c693190a424c64045a581ba32e21ecc6490ef20f642d293d4a6b74b9c630868118c64c9462b52e78d262d225f6cb11073a1a5425e8693096e12c40d283770aba2fb462b864318c61a045a48c6097db015c5888567073a0e4c973935b1936185ca9082a5054632e45f68539005a47462c491d12999548602b83930aba0ddc34a84bd096e12c40d295211976190c647552180ae0e4c34986812a494d6e588839d2a1a15dc2bc869319261a046488b49854a2d22973c05707262c448e2950d2382090c97387a1234e4874a9085790aee2f446498bb7235202749ad8bfeaa4348845df52e780ae0e4ca86804f16220e7410095232a4215dc9738caeaa4b2d2465c5521aa46015c1c9950d2a4a15e4a905525aa1a160c9878caeaa47184c97f5521aa1a4704121858301ba180c314862325fe32da588c39d0402548c588951f2a192c461ce820101162e7463e80312a462c4462395210e1e469ca66552180ae1a54a928ca90ada076c1219520aa4b1a4c8495523aa462c441ce820101162e74623805718b632941c9870f234e549463e952780625332a92cc4700ae316c65283930e1e469c90e92211775548e588839d0402022c5ce8c4700ae316c64b9523194a0e4c307870f245e469c110807d006200b463e8be9054643eaa91c39d0402022c5ce8c472a46549403585792182543423f8c7d090232a40188c030f96306aa92c2011915548e34a831706220984a90c6012a3f15e46454b11873a08040458b9d188e316c18b8311074a542c63e8c8b0752325ca878263194a0924623856b06e2438409c8c0319520b0458886670bd2178c65586a3163214fc3178ca2aa1f1a5418b83110af205b41308600aa170e94933545fa4424b9c11f52d18442543402b8c5b0af232949688bbb046e328c9d5c609245d4b46a868579194a088402b8c5b062e0c2c054823f245e4c3c3078c96969b04ec8b6439d873a022c106439d873a16349684b378cd63312599cb33169a0b4459b52d1834a1544a0f945e873b06942a8941f2a16543c9d5950d18f200c41ce83a5075232242cb863119290e76349839d25a12d762738b5ca5a3310c02b8c9325a2456aa85d50b011606945ce85511732507e34a869306f2507aa8ec695097a12dc2588c8518f20de43214c159e4e30525d4c02b005a2ea2a8dc687193954663438ba2aa2f54342ae83770d2a12f425b84b1034a190c2bc86851976181400255158ae60832639c68128c231caa87cc690d2a1a4c0d283792a1631b42a8941eaa17022c2c2820ca9f31a548aa411d875604728eac3790d2a) (ReplayFast.packedGroup 6 0x17c03194f28007072c63c80031919093673e836d27a902ae3408c908007022c9848bb7006a0f446458c570006323c027923d0f3a42e498983e1286618bc64a40038116000c5cc824d04424c245db803507a2322c027862328660f8498987510db24b745e8829d087e1ab464a400381164c245db803507a2322c62b804f0d2a000c91e8c8f0c4650cc97583e118864c4c014d1452999000e0459309176e00d4027879d0f4242e436b91a7005201f4110800301550f4662b8557009e1a5434981a50c5a0f445cc938d188615d429993c5104220dc2f18c8ea71b1a5402b94cd0d9217f41c9915d191d0f4604583d08397013c04586950d2606941bc8509039631f465193090aae2eec47e853318b600d462385610af23294124927b0a262e7293dc05724f653320e5c3790d2a1a4c0d281cb0af214cc2fb85570c5232da98ad1b32a1d4b066588681214f2d240024b4d9e4e304a289c3bd2719072ea838b4d03963174a9390a70051072e027808b0d2a072c65793f1291e11044b041cb809e48f43ce87a12172469c014804f01164b040e781cb0a2e156c658812117d60a8c1dc8f1d18de144c08e8c04a5830c2c258804b008e05da014c04f01164b04a4780292629541e0d2932998fe155c604cc092a392d361bc804f0d2a12f425b84b1034a4ca4a939507247a155c47e86432a0a32ec9738b4caa4f013c62f8563236e180c9918c64a653013c045879d21724ca462e9309176200d498983e1286618bc63253298f3617f41bc8695097a12dc25881a5265232bc2ab88fd0c86312c65d91a921c2301a994c04f0116183499483b915cd4ca63cd85fd265254961dc91b2a653022c18b830b0622098ca92862f047e3124994824923822e7aa92c04f0116314412491c115860ef45d34c0b9912142464b95251912142464b83790d2a12f425b84b1034a156c32192e71815523e34a948eaa4b3274a91c6812a432d2464f55198d2a187c2e855118d2a0c5c18885f701ba15ec130544f8af618025bdc05f011612c45bd54338d2a50ca5bdd063289d23fe5bd8b6f11fe162c299550b8cb6320aa81c65115d12c461858311162153fea6e8c24a9fb537460954f58d264f2aa07d40f021153c60ec808b0546058c17754ad80820f3c8d245e180961782968ccab0d02330a48ac9150bc6242a865c83d0b72206a533c08b12c2013e53383a525a23b8c02790cb173231e41d48c8925b3437c64a52d1874a499c865804f06160c4489a92d106d6437e28290dea5a3325431886aea5672e646478c57191a46f602b93aaa26b022c25e84b1082e4c2420a50df8c621ab2865d0cb009e322a865ca67009e0e9493390bfa9ea2e62569d1351911299e02783a50116299c04a806300c22ffc5698c42a03f12c49594f198582262a569cad302ca31a2569c2b912b9299e02083a5011602423d8c2b906b22b4a0ecc30b096205ca027c3a5009e299c3d8404f83b214240278c7d18e714240d2855d11fa311c04592d12485013e0ec83ad01163c64921950d203e1a143408c7325ce013c64e501f896e0de40d284b10d2a12f42ae86430116490c0278c9e9e331a4c60493cd19093026342868118ce4b9c6414bfba4ce32025a6c681197129a62d186050b891ec60ec950b172d07660ec83ab034a1ec447e83a5074e299c5c886930d2a0de42998579096e12c425e8643174a2e6c04590e1171a0b040e1cba117220c5c188826303862e4a533c08b27191ec60ec83ab074a144e2ad85570a2e14ec1b882b524be0144037807100ca2e345c88b9f17462e2c2b3950f1742168c12981df048b2d245d241df833e18f416085150e22077a0ecc509074a09145ce806524be022c2848245173a0e94032804101260de434a84bd0d2612dc25881a511fa190c2998ca90af246940b28c0318da0af40ec4509834a1544a0f424587520e9404583170622325c5a48ca921c2300c90a8c470582543c6528c5b038b098c0e1c2491581022e12281c3074a46cc0e1824503ee022c5cc8c8b075a0eac644945f18f1070e284824503ee144c64581c31912315c0f98c6929e21ec464781c524791ec634a857b0bee1d8e3148c94823b01540a3811c8a27069412288fd0ab607cc0fb851318b6314c3438c608a27069412288fd0ab6160428481c329e207cc0fb87b10ec6144c12281f703e6070c0d288fd0ab616043d88763096e0c441dc88f5a9ba306a289c0710a262fec02a8f19247a46f463845138d0e302428991a70f4248f48de8cb88f633c743b1cc972a3631aa284c763048a07cc0fb81a518f2319c63e88fd0ab614223b1c24503e607dc0d2855d2a1a23f41cec57f18d253fc64541c3848a07cc0fb81a50386156c47e8c6919160e7463c950d0afe53fa1cec1a5048a070c2ad88fd073a32340fb8c8b18ae185ca78842901161a541bf83d50ec60f841f585d9046e2eda3b1c53b0062449c3a887550ec61b4c21e808109e204ec24e439d848a07dc0d281c30ab623f46458c570c2e10a40458695097a1a4c25885b1073a10541ea8c7907d223d45b991530c690e76a788245034a070c2ad88fd18ae07dc64581f318d254342b087b10f42469c289808117fe04ec0a690df17cd070ea78824503e607dc0d2839d03862d342c088fd2a1a14d485f8a670c2216243ce87a12172469c2e18c670a262ff2533cc7d1806)) (q (ReplayFast.packedGroup 6 0x4bfc61e91e32a09093663e8c47006214fc1f480298052449a03dc0350a120004001804f049a31fc65180310a7601ec6248c5d039b159c30b91d080f709340d286930d2a00d41bc81cd195e15e4299855b1962000463f80310a12328c001804f011607b403d824318ba2f5c30b805300fa1b2c36690b90e42048413b8beb06a22d1c0b182f0839b093401a8509194606942b881cd189115c61268c7f006a1424651853b0002013c02b87b918b9093612680350a120de40008003085244d4027808b0d26069498485572866523c2e488fd0af215c41f58bbb177e2ec45d7853b262d15c60d280350aae14246048c7c849b00d40018429226a022c18b8311034a093463f87310aae177447e8c5504c631041248ac4849b00d428483790002000c2149135009e1a4c0d28031049a328c2ab9433291e172447e8c5b0ac215e46238ca5057b092493d424d800200c401a8003085244d4027853b222a1d3485c85fd0f3a0934a1987630c06519a126c03500020934624856700ae077433690a6849b00d40d281cd91fa156c96041cba366312201ac00100ea000c2149135009e022c63c803507aa072c6469309176e0fac56f41cb98f200d40018429000201d41ea9135009e022c046c3e915bd00d60008c790062000c2149135009e022c0d28551011a323429f83e9224e1d443d480350442073464781cb0c0628aa0e6c60723ed00d663c8003011a32341f480010062013c29f91270e9a17f42a8837101161a5434981a5039a496c00985330ae215d415e8c93188632448ad82a518d100060018429226a013c04586950d26069400085510a1231e45cc8041283600d40468c8d07d2072c64788ff16f618120e5c6950d2615bc29989050c4a3252046c509000610a489a94330c56325201ac0010a12315c0018429226a180c30a9433191900060008b99000631e46458035191a0fa40208429226a013c045830b0962069462b81cb176e09346218dbd11022f4402f808c8c0b10845e8424d8116000c63c8c8b006a323462b83e9085244d41858311049a31a43028c168397184429d87ab0fbe072c647807b17a100d663c8003085244d4027808b261250cca478bb718ae180c110803507d636dc3a890b90db21e7496e8bd1039601ec91e8c8e839754040634001800610a489a808b0002072c36d8b9f172e4c24a1987631712180c2b180c68ec70de40018429226a022c34a8693034a4c242ab94330a66180c2b08579018e2efa398c3790d2a1a4c0d28c7f1902155c2bc85328db706949948041000610a489a804f011612dc18883c123421b6c8d294dd242a0fac5f98b5718220b0461146db8082013c04584b706220f048d294dd183a4c245d541cb80020de40018429226a013c0458695062e1a4c18881a5194631f45ce93090aae2eec47e853318b60fac6238579194a098c12483c11639000602781cb0e62000465284b706220f040b68f271835000602784b70622000464083c102da3052000c08b242a0002302c36706b22b72000c00307d218442d88379085244d4027808b0d2a1a4c0d286050af214cc2ad8001189a01941e0922d0db62f82000c5670af2184429b86950b121e7485c91fd000253dc867473183960de434a8693034a2e745d085790a66156c338cba3048b1a0412241cb8006072c5cb83e90c0e17742d88429226a022c302c63515d5072e00186070bba16c42149135009e022c0d280410c0a19c431a81cb0a6e019430385dd06f20c5c185831109621cc40468267179e07b4a748c40811b0274046802701f605ca398c5b1062e0c2c11f8bb507da08ac5824671809e000c21491350c0e17742d8842918aa18d40e5c3e90395181600186070b6231f41f485dd000610a489a804f0c6a072e1e08b728007000c60581cb25b2322a15ec5610ade15c42ba8c8f1926310c2d1863d033e1ada0e5cc0b0006142462d81cb194a013c045831706225494623826304920ee456141cb8006142460586950af21cc42fb40039816072c0018c79190253e43148c868007072c605800305790f46030930a857b1a5415e83d1174215e42fb8629174d0af65cc804f011612dc18894ad079e537460b40038396302c0018c8f0ec64c8c64a40038396302c0018537009e022c15e92e70c0a32e43388603264632f2338d21518964bfc3ce90b90772540ca6b46058d2a15e430085f70486180ca92804f23c6144e02b90ce857b072c60583b9262a0ee42c2804f011631c42898f1d180e2b5415e91d48a2715f4a8441cb9816000c29b804f0116168c30285630396144c62b935b18aa2e4c62983710f5a16243d091a7023a2fe41dc848110fa122457291f10ce2318a3d6c5630c0a14dc02792548a27315c1e8c08b0a25072e605808b0396144c60581cb0ac6000c3028537009e0f445cb85890f3617f436b952518811b5e12491c087a3013c91e879b0f5a302c0e58563000618142d1808b062e0c441e88ae10be20ee436b4ae1848609240f68b9087a3022c0278c0b0006181491e879f0e421e7485c803107a24c4a517cae10daf17742f791b304c62b0a1e8c96f0b8225942f782748397000c29b804f18f21eac5db923d0f3a1e6c85c81cb1732535c1e8804f01164984648812117ce058c15190ef145e2ffc0a18c1687a3022c185831118d2305c1b3836d86b2257a0e5c08b29aa) (ReplayFast.packedGroup 6 0x8a462c46118a5614741bc87310d56140c27f8505116a174c30887ad191a41c245ac32b0e6213fc28186ab0a56147445a90310ba122d68388881862e31ba398c4d10e6121761d68d30903700941bc8eb31b3e108475b47f999122e641d48c788e6314ac28e87310ff21f7e3ef85d08ff31b8400980210ff21cc441b801b0042036499f881b10422174423c847100921760128dde908f03143fa481b8bca178c45a47f996ee02ec5a586108e63220483884eb09fa13a4012852506f214bc1bb8639012e441c33a87f90b2a237c7df8eb91fca350c1d486c4804b14ac29293c5103620cc01286ab123914e684692a8804b206c41984d1004a41c4482881b10661344185817500020c5c9e28013004218a4310823b0c2202ea012c5390fde206c419853909fe13ac2748025003604cc39885250a5e19d442388c50b89211e42e8847022219ac73b48c5903620cc27581910fe91cc640d883309d613a429c87310b8914e640d8833091e2d0c29c88f11226246446588d08a7314e440d88331686124c24788e511ee231447c88cb8cd6137c5ad45398a72232a5a5c4fd120914e640d883309a24f141bc83770c4a14e41858c15121305840b948cb903620cc5a1866106f2232c7fd488186220c2c1b5481b9102177473e8b4b09b6206c40984c512112d2e78b8b4b065a42243fc4f178a56149430093c51e2e0d344408025002600841968ee12146188480b80bb26d6482425584b1031a042412c8298a02f0d3428e8025002614bc604821704760c649aa93d703a13c5e73e88810bba2f0c4808f1706920d0c42c4e7d910232e640d842d104131ce186903a98e312ac2454b4b8a561494300491d848a1802440c881278a0de41bd8377123a51dc3108fe6923b4f1444085dd0a5614943148601048a20f44108813098e1364484c33d10921a9a045c229011522a629d803b24c522061bd8377085251dc44093c50b9e16c441e88a90fc2411c263869d064e1ffa454c5dd209a1fd244bc32711172d2c8264881a78a16c42e786211dc2222c41e84c711021a72445d3c50c423b843e7903f0bba136c353833d102522061908327112d1b3646586cc8f5b1eb448e88a90b7a2422439c873110232cc44548df8cda237a637c001047530fe80b8b3e982b42fc6454c0ba08e1a5a604c001062e0c2c11d4b7b96f6204a5fdc321257d2fae9989045259d2f5e41b843510412f0e3fa81930fdd2ea67db85711fb92dee0ca87f496af44241ae4b47885a13da59bcf530f09219626c84dd10c92bae07994d895c342ec8524adf89a641c256ec51d0a5e196a56ac66d00092b161bc84ed0252525220ec37b06ee173c20e43f3885e0fca144c33d063a5084144476f86421dba533c32520f23652465c6511195243e190939a921710b4659490591da41c2465c653119523fe292852f121e19d459b48ed86f2325220ec4d301721072452c785113f411c6ca487d8d4a212687f84f28fbf40c42e947ad8f5a24142e088a48f5b16e42dd889e8f570d2c899476384524c623a8c34f23391cc642488ed032221aa36dc56b24c906e601d81b88d9b244c32b88d08c8720dc41e85bb0ffd184626792a68c0b194461045c58b8a0de460b45c58a720de475d4571875634ea2b7c1a103460c0a2aed03f1fa5156e3db86188a8b0d3c0c545398a0613fc838451389b2135c485451188be0e22284c3ad0a7600c48939145070d0f2628b85210ba90e8e8e685110b890e760318f1e870f014c1d6807c857b14f42c4424d8a8243a40d982870cb909161968db283870fac97a408b8a8a0a341ac92d5036501ee2a094ec809f169c8b285d0806b00ec1c340018002517c03d8035009e325a03dc001078e499a027d4f1006a31ac1d1951a806b00d400083c914cd00d6000855d011601ec2f081c3006a31cc000950d0ac2013c6458be70ade15d40168c57191e0af462140358386022c000855d00f6178492782a5085254342b0924304420ddc02786950d26069401a8c9117ce14e40168c570c2e073489b8c430f3e454c3908c8f04ea4b4c12192c717a100d60d280010aba23f403d9139000254342bc860b0116493c0e181a50aba12dc1bb84b10d2a12f4321807b054a00d42b0924304420dfc0278057049a01f48d387a10b120ecc29c8bfb245e31820e1c08b0002493c03d82a517322e8c2848245173901ee000950d0aba0ddc0458695097a12dc25881a500f62e645ca88fd0c8615e45c88ba50576070a03dc0012a1a01ec2ba8581073901ee045800124860884a86807b18e6322c62b8c430ade015ca698c8e80f700d4000950d0ac2013c0458513261201ec5db8c5718d2310c015927b0d0a09246498577191d01ee2c280012a1a15840459243044215741bb804f0d2a12f425b84b1034a190c2bc860b00f6156c6298c71057a30fa2add4fb00ae1a14631922f1975144e045800124860884a868c8d18ba31bc62485792a2e015c9178cae87b313c4356424d8b0a00042ae808b005a01ec984800517d61a142f08c6e80f700042ae808b00562ea42f08bbb17861a145d9403580021e940459243097a12c42d884290172106a001c1972985000601a800101164852000c07b006a14240008003009e093430885370ab6315462080570a261ee412183d91901156e001807b009e000401a8509049a18442e190b90f3a))) (q (q (ReplayFast.packedGroup 6 0x318c62a8bf918c2067c2b585a307d200ec1b882c10c7a2d843bc86512995201611491bc8feb1fd410147f9800230d41148cae8feb310c34a90df19121fbc1028b9918ae015c3fa854b0c5635c42e98c8f0442534a3facc57000230bc34a8c8d04524acc312915c8fdf310c0008c2f062e0c2c188859f18ae18943158263191e08ec64687ad849208a455a46d98cda2b5a366c03b217243a401a8659036d080e1018c94880b19b457a420380261a5434987ad040632ac2b9854f0a66004490642038f5a2d2466285850406101465083ad174e46bc96844058f5a000461d853d0d9a2fc43f786ff0f522d246629315197a1b64203840517891b662c2914725a110160008c3b0a7a0f842028cb7045a29a2366c00118761eb493c85170aaa1aec65b83e10d9a2f14019822d036a0ad437f8bdb0db24b72366c7ad0d7649e428b8203080e32841d686cc840712dc188820329fd1fbe0008c3b006e1a4c0db9321050e45f466142038406120424c4203840612dc188815d29fd1eb63f787ad0fea438460647f5896e0c4408594fe8f5b1eb45d387ef000230ec6438547007631943fa8cab0f22303402a807d0dba1b2c11490b9196e449c1f082030ae61a542a5859724ea54642ec860318a232f4110922e8feb1eb45d38ca118ca1fbc0008c3b190e151c01d8b49198a15940e68617236e31443d087d3234e120403e805518191eb63f7820302ca1eb46558065000230ec8f393ad197a2f149368c648fdf321c101800118761fbc65583ab174e01940b291e7197a4eb45e292350b023144632860d06fb09241be47ef800230ec643803b0ae61e4460687ad174e0ea4650927725c62f6c65b8c650ec61c0c8d380ad028630923d6c573190e080c0008c3b06160c540328205245a466c5f882b3263e330a366d235174d080e63b86cd04063314341866119851b3663b8cab0d0e2c349f28cc28cc31a4c2a6865a82a700fc0308153011d171632f8c21161243445a2452b81d641cc292c30502e5147626891bb031513be009823f04760274863437d844e4be21bcc3791c4a33ec09f8dec86f3379466d813d19d100960108a2305b62882010c2dd05be2b2a00dc1032511004e01084ef0a3a0cf42e288330a5619b4009810b0dda130c46e40138026008400d837d06f219940128c7120c5006e00d866d11aa149445f452f9fa6410487345258b8a20cc28e852b063a1eb4a5d44ef8a3a0cf42e288330a4a14ac43484c30d9a4caa012c8df00431714419851d067a14aca48932a80370094292852b0036008406b881b1041009601285c510661494432852b002610a422087ef09ee1e0c81f84910cc220b2012c52f0fde171441984c3004a1acc2928013092223fc2778ade8fdf171448088328d9b149433688588cc314742e288330a4a219494e452f8a3a0cf42e288330a56004c248933522021e0c81f85c5106614742928865253a2452292c0130b8a2b14012852b0a4a14bc33a86b111be3b722e2c5c50a57004c292852f0a56123c2688b430cc219d43f784eb11be41c43668cc08fdf209c2958013091e20b43f784e70a3a0cec228866b272e48423f7c52b00262d0c247851d10d221ac46588548c2319ac5ad452b9066147419e802516f6004c562882d104e48443f0904707fa20f21bbc4df08a2130c27987830ee211b2009c52b10661714295883309a2009400d801310261fbc0c887f509d641c441e830b02e603c4308808f06ee2052308c02510260cf424688270bce20b21bbc3770a0a23b22f3c65109961f72295c025102614aca61883c8a570094a51451d804a204a289c31d05b20d721bbc37906ee1fe220ec6510fb9074e27584d10a0d073e05e8512804b179c423841d0a5614742e881cf100a20dc86581d30c2200942f2844d200d073e0e7832b110d211e81881ce8bcf107441b81cf0c2220cc012801b00422f5c41080d72186201442385e71baa113426980b92159221e80b908a90f70d1ca6f48739b9251247c3484f8696426a321c6431b8d20368138f5704923e22321cf3304a63e12289ce8b1d091076308883303a6136c0e7841d120220341bdc8492529074e0e78611106640c465c41cf8c2220cc3219491065a073c1bd84290026008424e844101764dac90484ab03a645bc43941d38c2220cc1bd842909b613cc3c29047039e1fbc5e1884f298e20320e7c1cf267a074c1bd86111066144c214887b110e1ffe94a8741a1fe0dba0e7c0130a3a074c0e7837b085218444198add0e821b3441e84c70ffe4e2c3ec876d258a21a426d836e8e830b8c3a041d3a2560dec30885250a3a004c01088c5017638c40e988b508992316895837b0a4a14740098f1503a6190c45ac2e7012e18c486646438c2220cc32188b487a70d1c8b4437b8c2220cc1e9837b06ee51dc2d888b5907a209c824880c912b42e494246bf8d7e1a723d6c43110410f4e308883307a6526444a87ad0a5614742ec48958c2220cc48088b509b613cc3c1903f196a225245ac6111066240445a84db09e61e0c81f8cb511ad22d62e086111066240426d84f30f0640fc94a88e28f5b0de47ef45d5845a089c7b843d38a5614741e985d5118a0de43d68fde87a7184441988c506f20ddc1e983d50b2a21ca1e9c3d3116921ce26d8872918b184465c8832916b0094295851d0bb218d2398c001070a) (ReplayFast.packedGroup 6 0x418b84bd061612c430b815f074e0fbc01a862111f6031c324c41725dd031e06395110b6b004c01e8315097602748bf808e818f017ca884035874e00d42da803d096e0c443248c1e806b00d42b183a70c2e00040638bad007a000425b8311181e1926793911729b915de2a9865a806b158c1d3853b0c2e1a5425b8311038622a415e83e10f3a1e6c8749319044217642a985771e223c9c610803b21d206dc85c8035033a0dc4366864d16ea17a435b45778a7600ec87481b7217200d432b8bc087df080c0bb824d02be0e9c29d861700020c5c25e830b09620fbc20b82390bae18842bb8031039a16d42b180c7176e46cc5d745b5800230d40e18bbe8aef16d45d043ef840605dc126815f074e185c34a83ef0aee16d48968ba08b6b00045c7803b0a761a542b1923d11521e741f090b921d200d498c81b7044217642a98657174515de1018177049a057c1f783a70c2e000425e84b7096212ec01885770b6a188461a923d0f4248ac8d3858100fa01541d08bf48b6b0e9c4ef4577840605dc1f783a70c2e277c0098031034e0e9c29d86210aee48f43ce87a1217243a48d38035036e0e1c040807d01e601548d98bd117fe2f9c04e804501e915de8d98c8e87df0e9c30b8001062e0c4410583ef15ce18846218a2f18950fbe1d3853b0c2e000418b831115ce18841318ac3049230d45d0803b0399057e30b8001185a14f41f78227176a1fd4620815f172e15961d6802f0399057e6208001185a14f418584b1007a1594a748bcf00be023c0af81728acb29140328b49190a1a04641946121ad0fbe0008c2d0a7a0fbc5cb83ad005e07343fa8c4087df0c5c185800107de08e401e853f18f2019498d453f807a53ba1f7c6170d2a0c5c18883ef172e14fc52285650af218840b68abf0bf207e41304565a366320418b83111882098c12489708a7f0c5c1888b01157618840fc8c811882098c1248aee87df000461683ad005e2c043c0862121d232043ce8563057909360bb8001062e12f418584b1047610541268c7b185a31f463f8617033a150411483ef16062bfc44d8abb0b6a0fb45da853f04162e5ca7a802f190a1e042b286670d7914fe0fc853e87df0fbc28b8c7d18f60eb45229235172d0fbe63e86930aee0fbca854577802631f40008c2d18fe08a42a08c7b0c2e12c425e8415062e0c2c11d86950d262bfc580889915760fb431a853329c22ed48a9853fa33e3104a748bce87df2fb4522424d896212f420a8177000209341f7855f0a7e19242bb8385193a0e74a918a448aef004c324861300021a5434983e9074e2dcc1ce88f30c6a30dc29985770d0230e2324c01300020c5c185823b0d2a1a4c6188c9704520fa430a8b05113a18d4a8f85328a7f004c25884bd082a000418b830b04761a5434985610a6614fc6188c9704520fa444e453f834e15942b38649188a0fa447943ef82ee093425884bd082a000418b830b047614fc1f785650ace19243fc83e915fe08a461c94f5184d1fe664f94f5188919261d39521148914fe3238001062e0c2c11d8177059612dc1888c31192e08a41f48615160a18d43488c8b0bba05b43de818d207e413454443ef8a7e12c425e841500020c5c185823b0c261fe41d38a4507560e143988b9b00761e0403281650df61bfc2fe87a90c920fbc5dc919f007a2f4c04991cd03f23112324c731157a47dc0fc8649239a31123fcc001073a0e141f489d4873b184c29f803b0452495a126c001193230cc65186170076151c1d3824d073a46dc3ce90e923fd0e762b28567000a53d4624424d8026328c00086950d26157c658824d0ac2159c29981a7189109360008c330a8e00ec8db879d217243a401a81eb8cae06da0bbc0130406000434a83170d260c2c25b8311049a069c2ba81fb1dfa53d4299859f25e6466c29a854f0c4a18c411d81eb073a05dca6e8c1d0002303c1148aba82ef05dc3fad1b318f105de00984b1097a10543498695034e14cc29a94f502ee326464e8c9f0c7a326c0008385033a0dc42d185690d6e1bec3b14177875201a40bb91b3173105de18584b11e3e467c0bb477984562eb21cec00118b230a462f8c5d18aa3184631819d0076168c1f483710ad218f43bc875327a214441d48be3073a2e4a0f5c24d0aea07ec101859f062e1894188826703d509361018695062e0c443fa87f921be09323fcc57302da189488e424d80020c5c1888b490f221fe41028263049a30f46148c6318262fe440d8b92849b0c443c88693096e204c40a8c4518222fdc5c894dd00aa00bc0a183a900f23104365854f23ca49e4874862b17c231249908229049a313240ac821102a308c65d8ba5005e050c8ca48218f2212dc1888c0717e630045c694dd005e0ea48ca8bfd0292153c93c8bdc902b067440a8ba1183e206e01787ca902b15b402e82c103ba1c4412488af115a507c33385350b2214542ef8b189027000461a8385184e30e45fa82490c1e0b044568b190b22507a3fccb4906221e442b98001062e0c2c8f692f3233616749b6823b0a6a204c3fc8c35184e30cc61c8bf5185a30dc124856b0b4601741b881de8ff312c425e84150ff231146278c49188208a41f4866d15ed1fe63fc87ad00ba0b040028cbb04524eaa3d6cc070f5a30123fccac1157209243fc4813896212f420a8001187a316462e8c2918be)) (q (ReplayFast.packedGroup 6 0x306c1b3835915b505de000820f18da48545a48c4719520aec0bb41c58aca30520bbc001041e316c18b831103aa4c8c31481c5194902461d4856518f900d60bb8091191602440bb80350406105c5ce841b262a329418b831118b646cc131824d13162d243368ca88837059429f85b4882f316c0008c31005e4c8c28286030c5e1ac4651835104521504a7340ab977646e46514091806a05dc1018001012202ac20d80750416258403a8001062e0c2c1d593230a0a180c314862f0d6208ec1a884171886126c9594417862e0c441318b490c92105c627464980020c5c185823b0ace19241248cbb186a307c870802f0f961eb2324c0572409182e02b94ce8837106c1018177006a024405593150c160c5c188826300020c2c5c8820b174218341248ac70c5e08ec1f78ab48c170594032830b096205622dac0651e051566203867c8837080c01a8559012202ac20d8b99192616d431493228b6b126c62183170622098c64782490cf216d40b28a308b6b305c25b83110a0a120c578818b03262a122acc203006a024420d80ab2a02000418b8311188630bc29e849b264618a43178263191e32342d18249111e19b433386a2893700046178229044e32345db862f27ed106e18594b11101105e620856521f502ae8d9841729ea02ac1888c170d8a106c24d919d13b5126e10180350a0a127220dcc17061612c418884b729ba01b423591e102e502ae85f8c930aca02aa20bc1f92395024601a8203082e024461e4417822a105c5c9802f061612c42828c57169245cc6318c13093612043e58bf8882f14140b2849c82b34eb40ba4115800230a201ac001006a16d408a853d1851045608a8035082e05dc20d85590b6a30f40ac87a1234e015c00094cf185105662b395130b11045608a8035172504562da855902ee00d420b841b022a000461e8c591852317c5e6860b0a7a094c02d90ce822b0c4425b94fd00be05640478c3d18b2317c021803d18aa04545d845b582ee00d462d455982ee00d462d80350ab231622b2c69328d1106e62d8c590836156662b83ad074e2e4c62a8b49235e44ea20dcc57096e0c440b68b4c882f00d4048437d948a322a048d1b318ad00d601a80912372407a126c24b06fa2f2a0e5c001181e307c60d926d175502460bb803503960934063831706220244031806500be310c1308bd1048e25c41148c8c812305dc01a81cb012207e4021800126350246021809086fb12f425b84b10976091c5ec424d800212f425b84b1097630c49158b49235e30e43408c36839700d406381770002072c1268c2f0002322c5698abb04160df43ce90e90f0200bc5cc437d9912185c15e866929ea324a126c001049a46e46178227176d09366468001045230ba0e5c03502ee080c000824d06fa0fbc0e58c310452328a1f7c001171e08a45cf41cb840605dc01a824d06fa0fb400083ad07de30cc29e802f039a072a1f7c3ed075a185c0008537045246cc1058c2715ce53a431a816d17910fb63988c9886fb00041f683ef070a2e6c017837d0f010fbe1f68001018e093430b83ef02da18d455f91b304150fbe1f680c70b6a46cc5c58001062e0c44105826125ee2e421f6c3ed049a000434a8c31192e328c5ce86150a8200bc89186ff0f521c8413a824325160f848fb91fb19490fb612680c7097a12c420d841707de325c6518bbb07da25ea1f7c24d082e12c425e841b018e00041f785b5173e2e241f68565157a22742ac88fd041516d61d689788acb105c4bc83ad0ce1105e00084170ef230ca20bc229044e2ef21f7c001070a2e6c5dc927f06fb1bec2fe837d188a069c47e85590c990df602b930e849b031c00086950d2615548dc85d30bb2180c310948d041609341f783851772326c1be8c4487df0c5c188826307de00045c88c271896526c5d743ef8002159c1f78417171e30d45d683ad049200ac93d44178a7a089c2b28b8887df2aec55a83ad04922e82126c00118622e745dd8ca5188e089c89f40c780020c5c18582392372220201ac177000200d46188c9718fa031c110824d173a0ea436e8057191646cc623424d862e0c2c00082391916059401e815f80ca023a063c177006a31f464b824d040612dc18883ef0752322c5ce806502ca031c0af8649082e0e840c593a8882f12f4258852725ca16d420b4649994a325c5ea84210496264a0afc6212869031e18b83110a7e099c9618621018e057a29fc317062205b413185810f850fbe0bb803518fa325c1268695096e0c4460d86c527220fbc301860f0ba6425c65243ef862212dc60d94dd000230c41f7853f07c222543b045778c42277a29fc3ef07c210f427894a919150fbe97283a1191500d6126820300021a5401a838518f600ec2a383ef1936158c306853f0aee48f4454879d07c243a42ec81b70aa62c2464e4577948a1a4ca918577193914fe3068001070a31ec01d83170616088411c87810dfe43a4390879d247a0eac5cd853f188a092413a43ef98f600041c286950c420fbc5cd83ab0cb608842eb94350f920f841218c9d250a1d342fe91c10c91196e1d5862100020e1401d869521561e041f086fb009e17442fe82430aa64704326cc9d0c931a043fc43ef82be1a5418880dd018e147c96190a10ba205b411083e1148a42aa0afc001062e12f418584b10c9100d612681770406) (q (ReplayFast.packedGroup 6 0x19740d285bb10b230dc1148c60905b221428f853110421974296882d18c2330c44886ab0ba6228c65886150a0a3272448c885114e224445084c709b642943e7903f196a224a442d03d1109226633688e0910b2214410489585c22cb2442c30b27b20b2c442488f911e229c45185b911392216444888510e221e419393da911f223c48d85bd120d223e2e085bb1205221e443822d04563bd2443cd73045235e2440cf8b04523caa435c3a724c521a677f8f5f044e35ea432c1a903560cac18c4859919a194c48d48559072194c4034847829633523e8cfd320661f4241ec30b02e520de2758019003e49140c5834f01b120ce19980ba8e0314b428f903106661744a4946e3866e0ce4456467190da0d3c45d43618ce20d8207cc0e30e021b8c07c482d9122194c4534827834e06a4596861f04c520861969084903719b44df4815a9c625ec4c285b9130d204e4a6842d12951fe6503842d13e91fd61338ee908351fbe0008317110208e431083ee8f930464168866f0682416a0bfd2fd02fd1f0e0fa93a48f5b0d3c8bc477990923f4a3b0c34f00251cc613587d087eb13241c083f48d9b195c3ee46bf9b2a42d41b74661865a1344368866102e51af605a944502dd1a8e26b85648ce3442427a4661a9b616d499f465b86960fba326c4eb0e95004e27591790026062a0a8c191067605440bf464985be0c840c88bea8c5352dc87345c9805e015c77d81dc8b8b014c0a78078805300c41d480288b6b02740228012856f01ac86c427d81ca0adc13e86e7023d159626184f48a7f0c847879065121d03d62d480a107bd004e00980f48a67004ca4b450f80264dd225ec0132705049e0098126896f004c9b7449b80264dc220dc01326f9033e00980ce882f004c9bf4405802641821f7c013163d0df600992e88577004c91c428f80261722145c0132685083e00993488407004c957420180264b320ecc01322bd072e0099152838b004c29940278026009a045c2010a1d020e86b852107bd00d610180350106022c91081c51692072c2b281d9193e0e9c64241d983b20e9c5e341d98aca2c6a0e5c1c5169243f20e2cad30b0a0df48d7869321fa421c33b4177898e136c99584f505ea51f2063c4c709b61afa045c08b0106161401a800104122582045d1b302ee07140bb808b010646cc2c284b70622018c0ec815b29ba083c0e5916b018d076603181770106161425b831103b2537410793ad0397072c609420f8116083a0ecd1b3018e407c01e911682ef022c101803501060c2c18881d9243a16148d9837d264e010c0bb820f8d2a513a0ecc08323662b4c1018505006a2c42045c203006a020c8d9830b0622022c0ec921d15a5076604591b3038b020c2c280350002083c574820306160c441b386b115b6071451282df18d1071619e848f15c62b94a0c83fc8117080c01a808300020c2c25b8311062a018c910808b06ce486c15581c502b653742e241c580c6000418b86930616025404781e3007a19dc5998239185631d46298bb3044e1012045c58523660df402193270116097c0bbd2690c69022e8d98c17062216141be91af18ae4c9c301831704ce18840008c69185e32440458c8c818f12dc1888f27182d02ae228808d89964a82041c083006a080c0008695062e12f4349830b096205dc0e2941321be4c9c315823b051e031c0ec828b0156473c20a808d070a31ac1468c9c811b023415d83a918ce0a3464142bb95d22aec3298229196102360008c2d18660ea4046428b80020c5c185823b159a2adc1f683a9051608a461691ed185d0a2e63f91ed1919031e0638b9305163162147c01328e24eba145cacd075231548f68c5683b300045ca8b8f07de4bc45d141c580020c2c18a81c482ef020c01a800106160c540bb81c58cc20ab20bbc08302ee153c021920c82ef080c188803506160d9c3578177246e07142ba81d8838b080c01a817706220c2c1b386af246e004c349869521be18ac25884bd082a07142998591274a0762126c2d314590766009862b21be12c425e84150d261a540e281d90a6616343f741d98b221fba0e2c001062e0c2c11d88c3118e2244464842b07d905de188830b06ce000418b84bd0d2612c414394130156473c86f86af0c5608ec20a94ab00260a1c0558161007e1a5434980930b1a164429980230211031e0008c5318520a3463040ab800202ac6158c37051e2f7a055cbef051a0a445f240918a9618ac2e94083806a080c0ec8083000202441048161007e018c0474091810600046188c6d096e0c440558c7d012205dc566828b018e2fa20bbc0ab18fa02440418001061612dc18883150556031e90988f481570004636830b062a031ca5780aa818f0004618828d0516329c3cc8be881230244185831106fe48741be4091810600046188c6d18b60c2c188817701220a2c5f49213180646cc60d8367018d05de032800118da316c1858311062a0aac01f92130126300c81d91b31836031e3d88c4681231a4c8d993cd188e31b45648ca8810700046188c6d06160c545ce820f005e02441568ca7051a033456686fb0bfa020c05591b3182902ae62d80011862031c55b8229044e02aa041cb9d18da311c02b808319522d2464540918002083c5ce8c6d038a05dc64b80912366311c5a4912519510716000820f18da316c1858311038a) (ReplayFast.packedGroup 6 0x441c71492011d3d182e305914d104d214600590d8909702841fd90ea9087131c32987c1214917562ea8d76905b137ca5a482989b64a72288c0390a2114de29b8a688ae30e9c2b8482780ae0e4a1e8c03f07a1060e2738182882f0c3c20b40f5880203d2410c3bd23cd205e1688e6c90034eec9bd449b9e2a126a374d3570dd11d1626f8dda8a670cc429945d184e2419a117c2f7045d17361a3892c817f00cc05f434186824e8220bc317082d0d569498782855b085ca1d41ab96ae13d2067c2ad019e1fec2e883330022008c0d58745100106ae40083550ce213440b980f10356203ca4985b11072201c42a8821101506ae3389493034e00440d480230356203c3f581910fe20d3c27585cd04c61fbc31185068ce321d440743558a4e004400c802306aa228c1a7919d210a43043f78c9486ab524c2d885cf102e147c29884d1168605cc32e885501e20d54338834f10ae214c42d882186ae1a643ea872f116919c60088023210a1fbc661435591de241c43689110ce20d548ce84c90fba245a40bc8a109a22d0c0b9885501e220e440b83570d3249cc405481791ce230446984cd25311d166d9834b0fde21922e8c7010ff50ab63fd82ad048614b429381a70032007c06c86010d390ab615685d10e8a1fdc0d380110032069419990312926205c2d8862b10721334a12820b0f9e40fc358931b274e12344144745855a203a2e8c84b101d0ab619594930e02173c2d88243034e20e440b880b099a0ab477094310fe21a7442c861f209a1f843fb9047112a215434b42ad8d5620bc8248822819f1fec06785d105591a7642c8ddf048e3d522e8c32b292606a40d2823901722084296851f0ba216c40d38745117622ac45988ad064a133434e87cf208640fc4138e8f1dc22144a119400904f1aac94a88b68e8b069c3a2834d2862209c31081cf117d2086296851f0656524c0d481a5047202e42e881a710421d141a693d928620d94413ce8f048e36a2410c8ad0a4e14c444e88430cee4bec3368851069a308c41042ad8ff60ab406787fb101e209c182833510be16c42e78839102e0c84266869d0fb61d24416835c904f16c442f85cf104e0ccc3a24827835606a4459882706660c6242fc801109709bc41a4827806a0cf441c87f7064213342ca869d165a1f6c16593528e8b42140d38c11184a09243108886855b0ccca4940cf8ff614b429381a7035200640d280cf109e219419587ab181208e42fb91610c423b82067c80f0ff60ab406782df0fd5033e29685270a3e069c0d48531035606941999493047202e42e8874504c6033c3108c248e8b0ccca4981a9034a08e405c85b1069e1d14413832110964bec4704745907e21b442f8857121e133492e8744855b1fec19982ad06420c7444488cf10c70b949ec42ad8352069419982390172524c296851f0ba206a40d28333047202e4a4982ad104e20b616593d91119209e0d38840855b16c4156833d104e0d7424f84e30e8a411ca12890c904f090c0d381a9067a0d743a18745207e411c35385dd04c60d3c338885f06a71334a1242ad8b62090c165835310c620b43f09047055a2224338882690c7138c431834f104e220a416c1a703521a9c2ee8263069e0b5442b42ad8356069434c94250c8e1334156882c90832104967424f8cda093a057c033015e448a457c1cf115d22fe6d282491b3122f62a38028908b0b9446992fb108922e602e83931daa46a476348b5859a09eca23486586962192457cd991b4a09246cd46438cae190a0aac155106d22a6469833f1161229e311826491471fc4450c82f032a203a44ec2e327b1226e94b87429123069c0088019034a111404786270415223616d82d51179221e0d481ab183e0c6243cc7f526b921063a19043207e210243bd0b528d521d63f58197105d21c613d942a90cf1374887484d89ba1592420d30127ea413229fc53f10cd203646c886f11c11cd6129824b1e5d17e626d86a68823149c28f81a7002200640d2808f0b2e082a1f6c8871efd04c640787fb04e220d206ac53107da149c33b841101aa0d2c1a68335034e006401185f905c20b8c0988735109a139c43a88410cda043c71d824704924ad239ac84d108219b40878e408bf306941f6830527a60352208c0d507da0c140d581a510f20b8483d40d58bf221e406a83ed0bf20d2c1a68875109a21c443b816909ce0c9c20845f9901621541f6834b0a4e147c29886770cba17e445582d10cda3ec41b2902a8bf3147c29885f90cba21541f685310a4e19dc0d3866d205620341b28625165917e606a885507da0d2c29685270a3e14c42fc86770cba14b428f85d30e6a223445c85bb15a91cd60d386438cda2032161c4c7271503561f6834d10da202c29883ed0a4e19dc0b484e711220d2c00c801f069a035419a8351034e201c3fd866d05a209eca1e87e10e6a0e5435482c50586177408b94830c8522461f6834b100122162f780c5256d21662ee8873049609246e1482d8ca6231a208c21325790fb628f853110420c2c442865d105a0fb41b586ad0c06215401a83a50a5a069c0d28c37189a31841138229178232c4a39809107c210446538c830ace22a21f6c82106160dac41688850a3e14c4410865d0a5a1aac2e9889110b2141448d83ed0c2a224e42a8c609123147c298865d10aa32c242cc51f0a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ea01cc20d00820822004c07f1d960264757807d0756341c1d38ec31d72208476a83a5035a01941b880811d3e002474080411d2e183405f87090e161c343d387af23163b74a5880050b461e546b49207275a07d490d919102763a346f88e29033e092415c805d0072038c2f8811b0d72030480540bf80fe3b2c04c8eaf00fa0eac68383a71d863ae40048e811d2e208405f84811c5222e474685810f8502fe03f8ecb01323abc03e83ab1a0e3ae41d292408013020474f807d074a0264757807f1d963ae40d683ab1a0e00240ad81611c5237c488886fb0bfa49940ea400980fa0e9404c8eaf00fe3b2c75c83ab1a0e01949d68d691d2e01fc76580991d5e01f41d58d07074e3b0c75c88211daa0e9429d860d0011020603f8ecb01323abc03e83ab1a0e0e9c7618eb910423b5403283a50a7605949d68e971ad218343c98e81001349ac00482270dfe3a34390858125a60ad46d3407d9d2e048474680bf1a0e0264757803100fa1e848d391411b4e01a4040807f023a0f542c081cc838746340c5407d82423a3403f8ecb01323abc91e8ed50af6075c00285a700fa180c0e1825f0bf5070e03f8ecb00fa185c7618edd0a0a180c04c8eaf017e341c0188da722821b2c85c931307c2113203ec1d7000a0484746807f1d960264757923d1daa15ec75c807100fe3b2c04c8eaf01020ee476180bf1a0e00c40e1807d0d9642e488a90c1091a1fe43108edc83af0484746807f1d960264757923d1daa15ec05f8d070062020475c83b900e23b0c2e187550da6073603e81c380aa43042408e28824302fc68380991d5e00c403f8ecb0a760734761811d81020ee475c40bf81020f0475c4081817e341c04c8eaf00fe3b2c29d8eb903ae02040d685890f42469c0908e9f023a3b74714850528c5048675c81ad01323abc03f8ecb038600140908e81073a3a5a090ceb9035a0264757807f1d9614ec0eb80bf1a0e048476c85890f42469c01882a5250207ca0e1c1211db2020403f8ecb01323abc05f8d070062070c85c931307c23b7431791dc8243020403f8ecb01323abc0e190b90d0e048474f8edd1be214140b1849c83e70ad48a08da6835b01fc0d68eca8103020476e41ad8ace0752040c0bf1a0e0264757807f1d9600c40e190b926263b0c1f58d6923fa00140eb8eb90b4a14ec0f98ed50ac616243cd87a10bfa469c1c38da700d602740d68e81034a0bf474b84bd0dae37c40408e8c835b43a404c8eaf00fe3b2c29d81b70cae06b476c41f381323abc05f8d070062070c85c807f1d963b0c8fe80050aee075e03f8ecb03ae3b0c30b8e9683af02fc68381c300fe3b2c04c8eaf006242e498983e10c064b6c76e41c39d2e1e7436580991d5e02fc683803100fe3b2c91e91411daa369c0b68eb8817f02fc75c41ada17243a4942931907c208848da40bf83aa3ae474b80bf035a369a05fc0991d5e01fc765853b1b7a016c76187b9017d06b674b807f1d960264757853b02da3b543dc805d048101fe03f8d07231e3ae203fc1ad1d1a01fc74f8eb91d2e00247408551260901fe0d68e8d00ae026475780310386075c38791a700fe051c71487911d71070e04c8eaf006206b474683a91d723b0c3c89277038638a20ebc1ad1d1a015c04c8eaf00624b5c75c81d70f2238a20ebceb9035a3a3402b80991d5e00c415c92650f12075c2b5912704863b548ef800507d23b0c93b81c39d2e4a3c6d3418580ce06149d141ad835a0efc75c409981323ae207bc1f30bc102661d980f70132070a154c46b23e907568d98e8c830b03640c2949e81030eb40408eb9029a4a3474f41c39d1a06b68d98eb881ef499c74040af81c603da04cce970013026475780091a0e3ae41e58043076e01940d681d52635026604c80af1d85026604c8da70012341c75c82a91daa05b41d283c303863b2c6b485670c2e3c42154c0991b4e00246838eb90ad6183c15481c31ad200f47888ecb0786214a154ceb90012341c03283a5074e438c76540af8132369c01d80091a0e3ae493b88211d9602bc3c086fb0bfa22e4120c2411c5102be1108229044e00146b4840b233d02660048d0700763ae403280991d8636f490b8eca8133002468380991ad2016c12380bd1d7207541de88211daa09941c9898f0e1243a403d8005081626441c089948133016c2a380091a0e3ae411382a901321bec05785fd07d60e4c76180bf90423b52004ceb9005e0ec475783b51d9615cc05f83a91d863c7493b8e291b4e0eec0048d68817f0ed476583b11d5e151c01780571d7202fc6b483bb1b4e49dc761860b00521b7476a83e107d208849118004876b0ec47578547005e015c75c856707560e742b087b9039a00141218ed526223b0a1d8c02f00ae3ae41da8ecb0a7a10241c991c51daa369c0b683a5076207347614409805e1c242fe90e90d9249fc03d83a51ad246e400243b59d720ed42a78573005e49e41d08df11c524b7c09f86cb232a43a476a91e500f6187c00243bb848e3ae42a3840900f64c640028221088e1584765922307763b5476183a90c15158602b83ab238217f436443bb87763ae2223c3e1081600a47614409848e015c61186fb0e0617f48d38393238a076c8a08ed51d9615841d283a91d86189c425839b1bee53942048446801300ec12382a90132002437d46c9805e1b2403e4853a322) (ReplayFast.packedGroup 6 0xd0633683410e6e14ca1b8c37106ea132c23145a58022062a2bdc4d912150ef626e8169077a20921b9c37506e605a426e81931cf5101622c812d01fe36c217fc40505fe20c22b0c56106e20dcc2798cb30f0a1ff43ac833316820fc22bbc40510611586216881e8a7f049c040451f869e06a40c344a98996147a17fc2ff0952130c1a188da8787131c43b90a481030d340408eee86cb1e143b483c285ff0d9417f84a88a671f8c99c44098b0e1a221b2c37506e6137c1b24405880a209410087f302d2102441d453189d21aac221850687870dc41ba83c2880b1014408452da09a1084980452b809246b2293c333219202c40b980b504050e361c7838d0016497a28fc37106ea365432c9130880b2094202883a82bf010c0af4425885e1092277c851071d12f60c584b789a20ccc864801102e512a61ba866b2422137c9cb446d8e2611b2250c4051049126e217875e88db1f84908446785be119a234c7bd0d19119e19092ce888f0b7c437441b8ca24ec2208c72927b9102627383bc880b0dc41ba8651099644c41fe43658e260d921dec4cb07790fb6335846d079742c43f18b5e878719442658460877b0dc41ba83730ca2388425443658ee60d921ddc467094211a21dac2c10b910ec611a8296873b0fdc3d190f2870f128424f83658cd611b219bcd95011a1f64251876d0ac90bf630e908f20990b0e16a82d705a2294a15dc06b0f990ae66bf85d4854b0c7ca60428f898e3e0494a428b8a5612fa107c7b30f6a40fc8239394802300442da420380221d82009c01100250806008866083e7004427741d58022507a0e7c0110a65073600884bc824f004409341c5802212da0d6c011093506a6008841a834f004420241a580220a3a0aac011051504c6008820e8237004410140d580220802067c011057502fe00881c4804f004401340af8326531a048c05d23b10206255818a804705ec48f401f806e02ba00cc4c709b210c45704011803213c404087f701aa004400f86712725007e3fb80bf003e020400c8011100e20e442a82db098e1dbc19b880a803f1fdc06a880e8023035440780d5019e088400881a9004651d441c82a5069e136c3fa85dd0d4e1f8482382b905850066048882f0fee020426880d5019e088409881550fee035404080cf0442069c00881a90032069400f811b091a00d4047820705da143c1a79475101d046e0d68080812302043fb81a7002200640d2882f09a213ac04881cf023605d40b981d50a0e07340f9820b263612340d641f382e6147c29891e90fee007c10291cf0c56524c9b583e103e60ae641c8651104507ce0d381a51dea3cc47ba8f69117a34820eac1a7002206a400c81a5003e1114221808f0176082c316823a82371fdc0408091039e13ac00881a90046007c182811b112221e208dc51f0a621fdc04083310cba0ccc04881cf09d613440d3801100320694283811b03aa05ac0f9808f041618ac3fd885507d9075628f85310662197442a8e008237134404084eb0a0e147c29883310cba0c140488603034e00440d48023034a007c078907502360f840ea80f507fe4d7442a87f51dea3cc47ba8f7f1ed2189401b85411ef6159c43541d589a213ac1858305004614c425f851d08b9073e268815582aa0c140b98163039b069c00c81a50412081c2ca921a82ab13ac0d381a503164e440ad820681231fdc04084eb09a2149c28f81a7034a02448f9815502e60c149c840918fee020406a870109d61344357851f0a5a174c2838f83111e10fc20840818fee035428f8531012202040ea80bf0cba073442a8f8b1f660d6440741cd8fee024404081d50a3e14c405f865d0a5a069c0d288551eb23cac7c580cf0442220411390231b0e17649ac840b07c23f648098165117a3582040c1cd01221fdc06a82fd039e069c0d282090c4a081c06a80810d6203541b2830506663ba415c888d100e0b44469436589a2242217ec7f701aa02440ea86b109a245cc199830501aa075417282cb0a5a149c9f9860105730ae429385310cee147c32e81a7100e0bf447488b10c86234a17ed4751072299c41141d581aa073e40787eb03221fc20e6c7f701aa1abc3fb8091039a06940d3820b0a3e14b438085d301aa004400c81311f06223c0e7931a839b149c28f85970a3e14b438085d30fee035404881cd1f06223c0e7c52d0a4e228c21f85f71ef220d43038f86839b1c043fb80d5026102463fb80d50a4e14c404880bf0cee073400481cf10b620fc29f8856839f020416583490cda203442240918fee035428f85310cba073c42a8090839f069c477886d119e0c7416d942909ce21043a190811176410c2ee81cf2601024606a852d034a3a5476d8e7f019e08a411083271d9e1a6404887db054a2cb43a4946d101d035628f80d50a621c0417e82e10cba088406781d510aa3e2a0eac51f0a62197406a83651126075217ec0d50656524c0d381a5277d0ae637188a8854b0cf4407424184d6084c19c8fd30bde41420facb3f187e40141d58d4e83e7004401184930211075e2e09187255107561999084839b149c2988677113200220dfc66b001106b600c8023026e20da0cfc3fd0f9e40fc94f4121899604767688b5e82371344008801f02e620cc83a40e3a1f212fa05fc33110c5026616d876e81030cc49ec407f837e4d1203ec6390b4e)) (q (ReplayFast.packedGroup 6 0x4b49dd93b903b24e1c856920909620a6200dc01b20620a740cb8925125e13141558929066613b40c68189061e04b4097893303ea009c05a93b9127605bc493865901e209ec16691be85570ce4818892f017a1724498429d92560a7405e898d13660cfc818808a853b26cc276818d03120c3c4e581f502364ee44e98129134107d605880a7095e40ba094c2cf10e1022e4c689c70b92272200dd19d061a190c928812920620ccc27684f1003607d414e82eb080a418c0818e310d6212b40588491004e1124035848b27ca0acc984808b0c750a7600d919d061a49440948333053a494400d92c709e204a4358865f0d4d07d6928801b258e13c481886b305560bac226849102ca52042cf81f512c10aae8ce830f061a494409483330caa0a7608181670556124414e4655a0620ccc32a86a7a2923ecc73a8f590f623e2a00dc4f1233a0c3481884db00360b2c17286b71376267c4db89c30d7e124421b89b48037006c358865f0d4e270c4d9899f0ca60b6c7d946b78cda4a543f186c122921a3200dc33300351a9e32f91491f163ecc1ac82d113411a6600b800b02111a2e01f940e8d1329dc2f18a6c845f1c5c1174687816a009a173c2e721e119c635690bc86f7136c1bd4661869e085c19986430386147c0d48127278606320e1c12301f6070a32ec51b22951956383940c8c970c149c343f187020fc2321c33328a914fe058853e8c3b0d34851460b864e12822fdc66d162917c619384db0941040608080b52411149e0dd903883bf134429340038006077a2f0c0030c95177e00191f08a2b000c28a45d580061cf22e9c0030d6d16d600186b88b4f19b45b245a5817a042c92244a98d5e141a1add28b0d7641d2149c5051d61071e16b8651254a41ac9e387be834f085c199834f03924d7c0e3815504ce1fd406980d1034e4e22127c1a907b9069e25881ce83371364536411785ba210a04cc6530131026e0628de0806f28142548117168626ac09d81a7139a0c84278809b067a0b6c32985a512a2066c27586f5137a43a413d866d0b4e265c127872b0e861ef445a829306b61a2c01b826b0f01169e336834f13e2062c68a810b0ef61f8a2d2c5a5140a12a408b8b431356194c0d389cd05b61344818833313ce05cc26680f1237e09ec4de45a589ce05a450284a9022e2d0c4d58653034e273416d833d064226044de9271257a1f843f4872d0e92088c1ad44a9834e273449a832105be27e42548796834f281408b8d8501e2069c5a189f9135626f432c84cb2531069e0d38934877b32d40ebc66d102d069e08b820112a2139c4de902513f1045e50081d7132e045c4e68a05013627c40cb893509b6069c4c083bd1e2a242c4f341a7813606544a889f1032e24d426d9031034e279c4fc89ab084f10b435f41179402045c2d28980822f281481889e7098a136c4f8842d0b6a045c27941d79402026c2d389cd032e24d45028321084e2604109826b03ae26ac4de944b13f1075e7188f150152075c4f344278136065c49a819512a227e42e989ab084e36522e9d03113ce0d1c9dc90631c6212ac0588127031202f44f885c98bde10b47f845c39fa610b442445a7940216944c0903113ce131450285b50b4e26aa2dad03113ce0cb426d89bd13f24a5432890490fce41ac13482cb01e20d9c9c789688b4f109c85245a5940a0c9c4de89f90abb3c3c8469294884f1f3c81f8fd313e109fe1eb90e7018a17bc213409b8136138c4f8409b8136254413f8a01040227342ae8a048aef0b7c0d54561867a0c7c7e9826b2069128678790b50ac9103621685ef29410fbe21a85e329410da62dc8c0a850342d45a3417f8e8610849b9409b8136265c29789f0822f1e147a989aa81970b2c206409b8196281404d8981064e045c4d5817f140609c425089cc82ff260408b84e70ac226ac23183691401045e08b8a0304e205fc4e6411789ce045c2b0421582aa501208bc117042a280204dca05019615dc4d583250502280c04d82170696414c3e792bf13ce02e41f786e1098e2802140ca050aee26ac1928281139a26f499b8d9513f10a061408463140115de273817f0ac327342aec9bd0a670c8465a9033282912a633689bc8137273404d82cd1379032e1a480cb135614cc4e6831d06be12a43a14533819626ac5028325094112a681f9271137912861a586551379118e355824487df0d2c10b935120a616c49ef43bd93560da614789bc8503131c1a584e7042e0ab482989e70f062d1c4f840cb84fe28045a180ca84ff281410ac4c70429045e19486ab022e0da210ad291137905fe9fd811785c6032a04dc271130225a412189bd013626ac08b80cb819624d208bc33303764d1410b81c720ee040c17282b105560c3413f82810aa641a41be83ee8137139c19d8169063a09ec84092cf02fe177c2f18743022e410c39d809b2601032e97d89bc8137026c06586df04290dce884941486e3115c9bc4365869a13b42d2920e831f13b408d818e85ff02cc05b802680070bfc2bb883b1056000c3f683bd0fe64cf42508810800720ac00184c706e6136c3f984ed069a483c0c58825025a12a4404836501e2041c1b881a90ece207c2ae880286cb13b41a693bb104a12a440481c51032131c2b040038006065c40840038006131c26d83648007000c4754375966e13d21b2c36509e9) (ReplayFast.packedGroup 6 0x295a125c3fd216a0dba0e8c9f50bca264a0e5c4db059d06ee4f185c112f904be15589c6808f010c105401b8e0204bc5bb870107b204bc00d933d25620d2c10b832b008e44f4a2987ef06320a1428d85232112085c0e8936c808f1c0409783d900364ac41a582170656430c2fa86210bee420c11d80472112092a00dc3d9025e0ab438083d9270a04bc1a582170656006c0e581bb27f60724170935f052e0554876823b109e18ac3178069242a4ecc19794891d6506ee00d8701025e0f640e580bd04f24e140dd948b0ca909e619582ef037a022a0e5c34b042e0cac86187ab0be617d431085f7210608ec0e5829727f5072e10b823b008e072c125d45103dd06ee4ab893b030b4bec4e1417792b617bc4b2412f8e0204bc0bb92ad030905de380812f284e0d3400d8176825f1c0409786a70036061481d833522024a444dc85ef1315061600d84db0d4e40c49488280825f006c09781778d4e136c27a8783207e0c5ca598fd30cda26e2097c177025e1c020bbc6a70036197c26d914909ea05dc3c18785207e411c0c283b50d3e06ec84f827904963a5213cc925133a265419b898883771c8c4ab41858e02061419582ee830b1c040c2832b04f20b840dd903d061e529c11d94610c56433213cc1850e021a9c00d829d09b613d43c1903f0c060d4411084f10cbe0ed48a48e9502ee09e424e86690e420e942ca90310f3e3b2491e82bd1d5a1e9473f42818d4e0a044e143b5a20241341a38940853b1c041a6903d053905dea5981771339061600d8185206225b44ad8963098a10ea1b3c055027e143218bc94113164bec4924185a0620612189ca0b209e255a0c2c18500361e249c28313252221ec4e04313933625041b1899284333b8c99d823a83e715b41da41858e020d3419583670aae1c041a684ed0656006c278818b277604b40c281f3089a1e249c38c1904320c6437b93d6830b13b4380834d03164cf42ab831306560c5c0c247b59a9e398c09f8e1a8f67184c806469d8d3a21ca044c08907170e2c1ea47b1a4fe158c12492ec8f5f164405f47a38d02404a10dc21b27010cbe19783d483a30744310823a8397085c0f0807f084e50b40e545f78696085c19591db063217dc3108c0884730a5c11c479d8bc6291a3cdc4ab23850bbe1a6933d05de0d9a2d0c51b0b411e5699c8a108f2746cca8a820d841a1e4c103429d89da0a72300c14719ad155e9078700847f145c3dd407d8c7201f43004219847e155c11c40a7804e109c05341f5843207d221dc43b10f510de4da8437136d1e4e2a885968f131e2421a842d13d51e264fa843b13c5112682384488f0327dc21689ec8ef7452474e4773a8ba24aa3b3c2df28991d8619981728eab15b42a383b48e831aec945816e82a3043c0a840a58b5602941ef42c38eaa0b0c3a0475585860b7c16d8a508e83296c16e8b308e7b461459e865116710e7e19e8783073e1e32396c99d0e5714bc4fb4281936e26ec4cf89b905023652391c94f1b2a250a38bc9e5085a27ba389d253125d1c2e4e589d31b2a2682383c427205d1c06818938500364a444d994c313851b5e32f86d68893253c22489468dc724c44fb89a7066e27ba36bd1491db51b4ea6189568d4f131c26189fe8d0f0cf428945838162160a19bc0f3066d160e05a811a837b085c0de416da36605b484d41e5873207942c14469803a116439141bd866606f2092c12b0249109e058868684d30194a17408b89da0d3c0c6818b025a06a200dc4270326006c045863f04d224ec353828f1251109e00d808b20621b4c262863f04d2136c35386d7085a2532045c08b0036109c84592b105961c044ab89c322921b8c33684688e03022c21392b100361b26364908b0596136c32a86e30f9e36544cf86f5a29241aa371c33321124ac41a58643042e40fc82685dd26da145c0e89405047119564a185b1851e2512213c427032a274c2138195139640c44e3801b0116136c10b84f10caa26cc82485b1207206ec43046559396268435f843709222712213c01b2062251c4a5894f084e11261fe8956824b0494013408b8116006c224865504d340c4369833309b61b8c0c9893b126624a43289295209241ac3f38269059603c4851938f28f51b8e4ab891f129e1b7e81289448cab006c22486550dbb25040c989248cab006c22490310da61b74216865512991b7600d84db08921a9c81886d3098a195436bcae112ad19560c986548da724bc0c9894a8d4f249c0c989428cab1a9c498444981160ccc08084490caa1b264ff89a90d6f0a3c4dd46558036195426e86b70d9226c44e1865703af075c94a46c9803640c436489a5086e124436246c989221b1421b828f136d1ade35b86bd8d7e1ae63ff89c28d6f1ffc4cf46a7868a03142e44655928640c49c28957214a1f3c81f84db196a2512224d06302060b8c07e8e31095a12ac05880270256059c032848b055f31cc15744278fb21db44a6836f89b210b41b7433f89b2109a045c01b01160bae0ca894f128240c44a584db129a0b3e21687411fa5022e00d9031128e26341a289c9018a022a159c9c713a61afc155c42d1391006e276833300360d3c10b818d0316034435e811a853b062c096829d241d006e00d84ed069a062c096920f267a0a74097c12f0c390a761a693bb01b24e1c0068109241104be276834d0316))) (q (q (ReplayFast.packedGroup 6 0x72c4ff42cf8672119426382cf032e492c499865128ba1dba167c339083609ac92582cf12f9106e263841b13de24cc167c4d9059d1196a2d833913ee24ec26c81970d4e15da21dc19f20ae0b544dd441d8d623ed2208c6731ab61ddc9a040b5820638c49a380b5016212ac09381892822059a1facd5b13750fc678a93e91c610eee299828087631f2439c8b84860f17a42f685de81df0c1c07743958a2e0e6a1b4c553218a1762197cb3b1f650c0e228877524990afe1a485e484af0d2410985ef018a0c0c15f825683070314379818283430c8c10981a0846308c486b42f78d023bda13fc4e704fd09f61a486ac84f30bdc36341a38cd639b49d341a18bde1d1207bc169207e1cec99c866704f9027e0d081a30e75013e0278937013e080449780f704f21aac27484d10dc2118c246850701521b14214891f126624c4128892509ca0f5c3ae83f084f324bc49c891f126624c41a484c9212a24ec3f0865106d103de497827901ed0c5e26f866b20da42cc7874279806e118c10084df1266247c498892502d20d241eb85ef04f103de07b892e848b0d242f3421b8ca60c9408e40f78dc2361402280f104020cb401b8395065e0d2c122908b042e03dca0287ab212e44f408483b1062e086c3ef4395943629cc53f834909921072197c7ed123d0be63359014858b17bc3024279899219ac22887270d5109162eb824504f229dc1628a1a84f30914266843b04f228f43448897143109e626684df0cd60b140028a0f142a285c87b832707ae178c6568278848b29c453c8a1d14ea0f5c271816906920912162c4cd06922d7c12a87e114761da430d409f813e24aa13cc4510821095629c9210813f027c49b804f125e24ec12a84d1058a1114197844506b6134427583950e961eb406881cf0cbe0b0c17682790c5e24cc3288f931f560e0451c42c585f200dc268848d058a0cbe199817301e224cc266865107fa1f3c3ea903f0ed60eec2328381094632d452e42c589a20be401b848d006a13ac1ca834f0e961eb4068832f039e0f7c05282c3058a16a43ea86c10c6a161434786910cda194452f439592660c841fe87db0e92248c494892505aa1cc217cc19f12650b1626692a9214a28ca12ac93312761334268865107fa067c3ea87d7006e1dac3ad848d0d8a0e0423083bb094e03c483a817301520ccc1fa85c11245027e497892b009e24dc2de89390d9a095417c834f013e0374523849b148643242f180bd248a160c162803684ab1b34137833904aa24a217cc4eb097a45e2162c46b0cde19e47c2425585aa0e543f487490fca1c6c3f187370cda4cbc17c82f704aa1694162449b948e0cf41eb85e309351b36495892f123e24e4498940b0fc21d6419d83d709ce05a486480a90d9a00dc24686c507e224ca366c245126510265af866b0fc61b04204461b8ca241ba2dec92f127224ac11d89230b7a186c49843f189920f5c21583f0848b132412246ad89921b322f2c5e507ae10bc30242bf857e060a111c2230e7d1816062875e8a1b450c004446d899a48c2027c46d126e013c23182010a1a247a236c46d125514ce3a1903f1fa624c2236c46d12751436492852f126111b6494853309c624c210ec309043a4daa1bed45329a10916228846c847709c449142318af246cc132409f924a09bc495404f809e027c356404f813e29ac53e8a7b0b721f0c1228a4b0bca013a04fc92f0f8608ec04f850d0f9e40fc1008a1b24e2298204fc93b047616e426886e1065a08049b580a9013e0df4491832725521f5c38c823112490df6491891f25521f3c1a59052847724bc49d837d099a080450d823b0fd6293211dc201143636141a5821720a6422c3e790a514b208ec153860505310df61be8201123d013e769804f1dad0df61be87ed927616e42668925209e1f8482386970ca224ca3cec5e50f390df61be81df123d0df610b834b127616e426690530f9e2e0c34b86510477295c92c8a2881ef085ca02909721320df407b823a8fd714bc53747c392761f0c49547d1884e43223e1c939125e0c8495f87cf207e502c49847bb8cde210a1b0c2df06c11ee610e802682a30b4c0a843e38f9e0f8c3ea47a58bde459a3cfc26f14151cd6089811112891c8e290936c85bb0b744d047218d6a1752380c671248d1bde078810b0101045e33581168d3f356c34f46b98cf206fa34fd3a7151d1a1e44d94148ce306ec16cc9ed05b226dc193855d13c91956193855c898b0c7c32a442d863e0c744b941bb8036131421681bb0f01131600d84c50ce2136c65986b913fd19c61bd89748cab136c19e85768bef17d49f740e981d20422288c34b0a2117ce0c984dd15d5071e33681c68b9317044c590491329155ea049294837727bc4dc81bb209114769488afa8a2313c433841d983b21cd46e282491b7d143651f92a914fd10ee2dc85bd148107667b98f45048e3752053c1d9014d01761a385c880070174001440d863e40da1ecc1970d0d0ede00d803682bf0edc0af43b580be4eca1b7c5430a2108e6845821706960cac11c435d8a7621aa197c4e90a39000e2b68002862f30249aa42cf898e0b3a16cc01b12f50b3e190857683570b6418e81aa8197032c1ae42bd96aa4aa457942ab85be52fa14ec4c508190a5e16a929520660a02142c3210fa10a0618f873084f3197c7d986530ca2) (ReplayFast.packedGroup 6 0x19ac30882b3065a0ddc3c08b79108507460438973134e26942bd89b08387070c92880ef16a6134c8ce830502ea0bfc035933d0102021c278865f0d62195c7fd41c381de020426984db0986021c01b84510cae18440e18eef01e202343ee83471339070e38593e11319048e26d84c30d7e26743bc89f681f707442f785e3133503be87a80ef0246093c09340ef869e147c0c580fb038612cc07742cf859e272a172c289135108467c08fd283830b443dd40c78cae0b440d14087818e021c26181c10e02084412ac9330326253a108c1c1050e095c0c792468383130404340b585c64562043c0b5010e031c3808105850e095c31f81ad0bb2063c88584d5002e00dc28f810b020a24ac4d9846f139504160cb85a51265039620b85ae810f418c255828701ca02041a7939103820a1c07280811e2a38c483184ab069e063433e808728f2467c8ce84db006e13c4a018103066228341f89461232e125486093f907aa10a42798783207e1012043c2e50dd604140438591232d039605a8f1504aa136c40980e4838302d427886b31e2a175c3c4844d102a4032072c1c109e502d607280b5094d0436336868e81cb02d4063828704ae4964a3d40b586520a1c171851d1e2a131412a8287042202d4072846b09ae14e4086881309e514e62ab8a8a842313c410844c585c60ca414384c50a3b456404044c584aa255a21ac6510f824e2a208c651023909560638255032a274c1eec9cb12ee0c9c2ae89b284ab031c0c9825512760d1649189330caa24a212ac28709e2084407280b5068a3c5412a839f110a27ba12ac975138609544db421185c6084404b439f8232104217ec5e305f9031e14380c70102039426b83dd086a0e7c27a43dd815e130414380c7016a0d14072909f0dda031408c89b8873f1e0c81f93a7016904363c18785207e411c08692a9152e356c555410d953e356c55940c7818e043436983dc838311243c2410d821a0f740e084c3063e1a1c4dd41c1821a0f7418f84dd09ea1e14823837313860ff44dd40878382021a086c10d0557131426e84f50f0a14748238321073e2bec1fe8af8821b1374155810c898b131c2618b0687bb031c155810d09ba251a155d2b1015d08469fd86b082ff52142ce410d8a72274a063c34f015e46742ea40af815e16fc1db40af815e0f742a984dd021a4a44063410d898e130c53a40c794c6297c3058a34815f031c97d80af021a130c16f92fb0692137457c831f259e4204155817f16c5043626e92fb069215dc18f8974815f02bc4d940c7818e02bc26384db09ea1e1482383dd29862a1c1938f0f1545031e1ee8435015e0f7455284c5151902be2f28211050e095c26380af069625d426384dd09ea1e0c81f93390cce1e1482380af064e4e2c063864f0b6e0432108c5e5098e0f74a4e410da07e410c0b4834920a650048269339042204342b4856f0e421cea2f2c18507ba255a2efc7352235176626985db039d17562df80368b9f16e41f945c9a90a4dda2e0c1410c0116fe23586b883df1ee40f7421f843e099a1aac4f906aa27f2202cd5b12b90f760dd828704ae00dc338818f869e101488581a907ba063a2dec1cd02dd1696208892887cb284c50b819f14390b6681f869e84af03940ddc46b248d039601b80e507c206ea072c0e51e2a0b62072c5a505f6006c0728193124624ec193893104ae24a2072c2fb00360f9439582fb068a427c062897d103a0c9c07245a585f6020400d8957129a155e7e987e1208e24fc9e7894e8aa7283c50e85f1142d14e64bb860b13950396109834509ba05a427a86ed25224cac88080c70f0619a433385eb0b7e1cec2ea80e50d69095e0b48fd30fc21f943f3871b0de6095a1f2c52f07c9136606289f6886b131c2618ab087cb131c2618b8086ab10d44f743038fc642c492642fb931202d605a8081133a131c78a894102d213744c8899506aa006c01b898b05f60c0c1f2904886ab26442e48970838f0d54a3540b581021b744a084dd016a29242b28783207e1e543368a42816b250426e80b5025f15944ca40b592821e0c821886709b2130c5894081816a0204097898927922632097c081025e1c044ce8925098e134c77780f11316071c4ca44d9a522262a097c081016a2632040c4d9025e02d44d0933d006e26a4261866b274e1f843f1876921624d04085808101e2186c4d845158e22145226cc12f016a26841a6832d0e0242bc269841b8efa3bbc8b6869927690af69f394d0825f136405a93c91e2a2da426d8347057a006c01b812f0cd621f215ecf151c62136c5b4812f0836494401b84f30f061e1481f90471ab60af45a744d9816a1362299c2d70de11366253892b094e136c4e989cb204a26ca25ec3650ce1129e19484f10e02125c1b2c4d31dde0d940ba449b89b210c4279436185aa0d8221dc6790bf6002214bc2d50aad092e26185768337135c0cd40b5816a267419089950aba262a05ac0b51362269c14b89732062269412589a8852f02d414b899e86c319bca2c42cf93de15844bf423da8d648a43c140b5859e006c01b823d1e2a02d417281cb033e259a11ec23d2986065c81889311266092c497423d803600dc26b893b032e1c0405c86a706c21e7c2e7823d12dd0b3ea2d82cf1e2a38c40e5841b24a200dc0cf843b08cb09ac4bf441ba7ce19f20e5c9f713da)) (q (ReplayFast.packedGroup 6 0x8520cdc6710336131c1128ae0835f021c49341ab815e06ac0e0903107b906ae046892a825f0234057812f035606bc12b8081022f045c01b41af80ba06ac0c981c3128625044a68fd30fc2411c6ca82548357131c0d58925042224c20d5c1c3124d04be0978081015e0a3c4d9412f811a18fc02e408d835602bc00c801b006e190c818812f011a02040d780f101561c5c263801900360ca20d7c53f241104be0d580af025e006495886c8825f0064818801b006e06bc0e3812f12960e7c4db41c7803240c438b412f835e06ac00c80af003600dc26b84c708a204bc17d81c70fc21da482381cb0c8e452417191292075072e23083e90d2d071e00c801b274e00da097c4511b2a04bc3e7816905b106be00c80af003600dc26b84c709e61e0c81f83f5082e4e9c17d41ab815e00640d586611396006c01b8947073e26ca0d5c0192062006c01b84d7098e271c4c685c3139104be6ca865907c5030e035806f243d02be27889d3015e095c061808d092d030e057899d01020a1c061893b07060702061c2e5039502be02e8957032624ec00c801b13fe06bc01b408d8cc2006202ec08d067a136c02e80af0382030c156812f03a210b412589a8811b023409780af03a204ec27889a104ae125a061c0c3025e02bc0e889af1352130c1f789a68187023409780af03a226bc4d489a109b6159412b8783134e1a8401b408d8186136c05781d1025e26a409780af03a201740e082ad011a25ca097c0af025e136c19e81aa825f0dd409780af03a208f44ab82570c3a00dc1659149038d08f605789ff0be6270a061c4db018615941aa40c38f0640fc06184c313fa253c82589ee81871e0c81f92951382030ca4e412f86ea04ba0e3c66b0d1a1ef43e387710eda0e1ca35412f96aa2db494840c386c626e2057c0c3015e0e7449d83c309b62c8426394c3006e1f3c3ec892b04ae410c81f876d123e4c0482684f7084224c2061c05d00320f1433081c701864ac409789428187017400c8661078a135c35384f501861e0a0e3c05d003219841e283b1025f0d24353823c8187410c81f882908610176061828909b6030c02e81c701020a5c1ec87470eda04ba14bc05d1319030e061846b00ba10ea061c05d078a249202ec05d01860a2614481c6818701740e3808109b6030c1db82970aca0b3a14bc7830f1a40fc3a48fd307b22722144c13b03820204143838283571a9c0d540c3850e0d7c21b405d851201740e3808104ae030a02ec289038e020402e8297053a0b94499429d8512071c040805d052e10144f7829d13c90a260e38289066e095c01b4337866e0b9449d4337868e0cda144c1c7051201761db805c8513071c040841b05ca0a24495405d80ba248c49585611261106e4e989ed053a27da1c1c34d09a60cb420d90ae838f071c1c1894086eb131c26d83748707071c1a38957098e0e0c8804337a70a08f20e3c1c705ca070c22682fb132a249419b899c889b14bc37141c78d4e19c40e38036886f26a414489ca88634d344a3442393862fec4db441789ae1afa202c9d3052e272a1f8c0eb02110fb611d893886530ca401b43c5876e00621e1c927078624ea1d8c3c312ad0e760578926870717bc4a6437789b226721b9c06102650d9633186e502e1061e86c859b00d6061a093c12703110d7e26b85650986195c6da943e8653135c57043078cd61b62172d0310031041608280ae8573132c30d42b3899649f2155c4e50c51095e19684bc849f137c5ac42258e26013a0ebc32d06c9074609d80ae83870a1c12b41c182761c020c0c403073904761e2920c81870f0c01b409f85720e1200cc01912fe0064061865703ae25d200cc087003226a402e894f013e0c8c26e8169065a259c844899504264af44dd40198032124401b8087098601740e1811d030207044a2411d864e250c8a4811c8387255c4d880f71385023630589b08033017404380190d8a25244d184dd064612844f0401980ba021c00c81c32292137435e81d70119070e26189b122924e2c3ec876d0936269a00cc94312ae00644a641af92ae0e7c4e1418188a2135c1f640f78cae0b441d840c3810e25ca060c611129d027e04f81d109b603043c1903f252a26ca060c5651395027e04f81d100ba0aac49f409f849e0c7c0e88087056611ac04f80c1109a27ba060c78d0e921be4967409f8276021c04f80c101861d0a060c4dd010e159406040c3838613e204fc31f0f061e1c3c683730e92027c060d4291351027e26e833b2086060481f85f908464a6c0b4831f013e0304061835f259e3c1c261872908aa114c08f86e70b6a0c1c1c181af285203dc3418685044a1522159c03725261e0c35182e4852f2294351424f83a2017404384db128650a43a3876d0aca253a0e8c24f00ba021c26d81d1134227244e989cb052e1b141598317892200da159cd950f9e1ccc3e489b2852f10c435f41d183a2093e02e8087032a250c0ca894f0cae0a5c4a241d180ba251a0e1d043207e14b2046c9b9086226d202ec05d011a020435b89fe811b0174077897f13de27942bd89fe80bb070c0e88081011a00dc92880bd09b6017414786bf092210da02ec9f7133a01744f64123824636543e7903f1ab64e9c5874123964a031c5b0408d88a2020426d81230f0218441928317011a1bdc15941d183861d4401b84db03a2) (q (ReplayFast.packedGroup 6 0x1f3c81f89c11a2a27d2108c21101462552108c211047a24e4125c087091e00da11ec23d06822702122c459021108f627389af0422282c2689063127227f481289c0845f3e0ca2b8f7c841f083c30c42158cd6169a0ebc2d703ad080616f905683af19b41a186510a661e5c13c87bc83a304445af81cd8eee093a0b7c51727d505361bc814d108e339a0a6c14d1bca378a05ac6ab1b65028e100822f267a075c02780a303a2020407b81c7099a084c10a82d70869028e05a832d069a08bc276818b0b0605d4258816f2776483c30e80a305dd02d6196834d045e13b40c5858302de03c4100903d0c3a0b2c05a40a3839a028c14c42399a92050c72e422f806e021c10084968457006c16a8212844b153c2aa863a84474b7c36791f484372d0c027401980322c9a027c019009d085600c881a842700644df42118032281a0e8c01913d1072e00c843c838f00644c141c3803227ca0e0c019126d06ee0438036835f01bc03083d4835734240d3c13f1be5068e2689063015d06862a591d2832b1a4c34a80be832721a4114822b1add05a62689346825701ac8e34117810e00dc9288193233902be0438037091e02ba060d0950fd21d2415240af8032045c0678087006e2cec06082cb015d03063a8812b018102be00c89ad139e10b44c18953141202bc4fd89bf153a05a43ea87db14ce09ec3978222822f1ac408b81948337021c18b41958032197c197412b8032273c4c1826b1331048600c89dc822f006459a40cf810e00dc24780ce820b04145768653159d0416328865715a1033e00c8099010e00dc99e8b3b003226b44a989bf09ce0ef2063c12b02c201940b984ad18e1030600c89ad1332273c50489bf289627ea05ac019135a28244df82b313f502be00c89ad02422822055d34f017d02660438037091e006405589ad141227cc04c82ad13d2133485287cf207e34544df4099803202ac330895309ce28244d68653139e0cf416d831d140e03044f484cd0b720264445860d244a26fa055c019206226b44cc8a09020a1f3c81f8fd313e5021e0558331010e02d40558b43019d02ae05780ab018e08046c280f11362250c12289a8818f031c055819b1361031e4d080ab818e021c0578d8501e20cb48448201022e0c9432980ab13762a0413d82d1052a1f2208bca8316be1f8c39b87c915b1031e08b82db018e194c26f833d2575045e4e983250ca6065404389b3128e045c07784cd138d02be00c89ad015e021c1969089003225aa093c66b06924ae2060c019140e03bc4a9833b0ba240c44c140af8032137c0574087810e03045a18989024e03041008b43010e250c4cf8885134d049e09380c11686021c4d0819b833e26a2093c0c11686021c4d841179d261a6a060c087022e0304067c0cf010103061a6903b0181045e00c89fb0032254c4df830324e1033e07b80cf003503de00c89fa819f00641b089be818300644d64087822e265408b8087019e030423281a2810f11ac04380f70402033c14386790cd6045c32f873d16a22bf45b58cbf0341045e04380f70182045c0934197a48a062c0c9c30526c5049e26884eb20ea192c0b940cf810e030407b820109d60a1c81880cf0c860054093806b0326065c0cd41a3864a52e20cdc9e51376133416684a4832f19ac16d9458832711ac33c865f0e7a048e3358ff881ef00644cc80c1003203dc9d341219b2a27ea07bc7e1113e27ea060c019010e03044cc8201132a232c4c640c18182031e26f80f68183021c04082011366031c4e540af815e273a043c193010e137c06040878326253c0438197024604820c9c087032626544f788851375065e4a38087032b272c0c9c4cb043504861438087064a006459d812112a504be00c8b668243006409089fa8247361408bc0f10155041600c90a51b2a13345be4087810e255c27080f78c2227fa057c0190c2227ea043c99d13a6021c04080af05ce2a0a057c9c3110a27da043c0f7010e2cbc5958a950cae10242498b22810f255c4e98087215e02a4818816909be0a1c505898706260c8c13687e1229202ba07bc9d3010e00640828a91165203dc58b4105803242bc054903112a605a400c84df13f6281c4c19283064609b432b87e1015f0f4c11781a2810f274c0408d8501e2021c5958a9504fa2c92043c9d3010236140788347010e2ab43568ab0810f274c0408d8501e2021c5c38b7f057e2e02043c3470cae1f74264812281030064504405d8426173200dc9cf0033006402e8087032e06541a8891f010200dc33881051252249c166801b124a022c05b86d5127603c4159893280370174043819700320d4404080370ce204144938929059a006c1dd8922810306ec00cc08100ba021c00c801b006e0654330894f033e255a040c117015e020400c9031025e264c4ca833f132104be00c9031022e131c00d803709ae04bc4f785c313c904be0578019022e020400d803727c2365208bc0870032006c01b88290032006c8189385006e135c3f3876d0f0213ca057c05d010e0bac00c408da1aa0ad2043c08d015e017409781ab065a4564165819b0382064c8188087022e250c4b98257064e00dc33587971351045e0cd81a704ae045a0d3c05d032616c20cdc19b20620d120cdc511098e066c0e18225035e069c1bd8a508387249c043832d0696085c11c81c926be) (ReplayFast.packedGroup 6 0xaec17b8d0b02ca01647788eed068f46846fc42f780b23bc417a82cf1dda3bac1c291471dea0164778868106bd0aee776834705ee016415d820b1a1624841aac1431cf10bde17b82a909390bde02c8ef1070a0b6c7758eed235e468417b8ef4868f2c2c71642bba3663bb202cc0591dd90aa62828ef883bb10bc12a4059877e463c6858347070a0b7402c91ed1dd501663c88e2d077e463c1aa81fb1dbe077477b80910e1a462c160856d1a160b7402c8eeb1b5a473c15d82a91be90d7e09c8ef686ab46cc10341dd877e04e202cc7911c5a01641df81dd0e1e469c1028d0b05ba4b7c77591cf1be90d1e1a386311df10d1e2b987911c5a0efc3bf8eeb027246cc91a8ef71dbe342c01887cb1cf10a9633682a4868b050c766433f9b5e037a19bc4cb082107b606f894e83d307b450f81e901ed021e00d84e9006e021c49589cb003613a401b866b09d6251c26a8111079641b2197c18704a90cae6c2801a8653168c0014325874a16220e5c3a5039502d61d780b485eb0eac05a42ef886602d2172c42b01690b761d480b485b70e9c05a407780ee02d2167c3ad0169034e86a80d285733c8c1774101802e0402159c2cf0565030619e80c0855f492c492421d842e0872155c3a705c90a5626685ce839b0cf40e6405b80b60b6a0d0c61f034109d62689075007e417212cc37712ad08ae818804e842708a42a0824704ea1c7c38e87a70bfa0e8a0f8c43f0035071e72880b5075233ca08cc1c70232123405a81f1086624c20f8c9310146013c81881c70232123405a891f0bc6412c3f287b70b0e186449185bb1275046649480370ce6028c48f8d5b023202063f190b10101071e494804f0146134448f825508c614c44928931110a00da06fc5e70572194426582f50ed64662038c071013a07c406f41a9899e006a0c7c58100e213a4860418d85be0b72049c00f002e024a0c3c587016904be94090d681df10e405a40d58aaa44ba069c87f247e098205bce051d3a05246964001800200e6275801a800300e405180010802104c0c380b5069e02dc0979391092d02de1a78493011306340c58801002220f201cc0010802104c0c380b509da00e42c58397011100e62e5803901a9000605180ef01a600040c380b50882193405b40ef81a603bc097818f05e102de8e39055218100060698001069e02dc07781c7014604bc27584cf22f219e40c581a9076a00441a7818b01da061c05a8441035a05cc32f830b27da200420783db01ee162c2c780be838f03bc000819581460bc2097c22b025d034e05b808a8113061c05a808908820e2c0454089807a022a000c187016a11042ca80010112022a01cc1952885000600d87ad030e02d422081c70036133c99685950c6a066c01b867901a6034412f8259007208240008213058619ac7cd4213869e143a0e3c187016a066c0c7c187016a11042ca863b01460bb4a3f84eb0359061e1a783a5030e006c0e3818f093108462fa858d2595063e00d8187099e110c996834f031e071e2759390831f063c176418781de061c10980d101a6071c2678443265a073c16141c7814608aa0c3c01b09d6061c10980d3074a0d3c0c5921b02b60c8a0c3c01b04fa0e9410980d3030e438c0e38035069e13ac0c591cf20ea103c07682fe830f0e941a78211030e13b4585818a84fb110c00d421f92ce25bc0cf895e8423349c1088f96825f04bc20e4213869e45e400d41c79f2e42747c641c38ece1dca0e0d243295d03de1ea827d0169031e1c080b4810311cc25184708037006c07b80810386084c65a87e1208e40949e781c1018e071a00dc1c30102084c00d8cb50fc2411c1fe80f6824f13840934211875a3e62090c343043d02d64f082ab052a0cac090903101461b14196897913b24f3c3e79043207e4c0482689d720be178c05a821085570cac0518948852b0abc194832b01462524197832d02420c944da80b50146134406d86ab05560a546d442ab8d56275c1eb88850bde0aac9558036865f0484192832d016a263a192c9df02420cbc4f08337067e0c945c189a2867f1f5c3ad87cf13c20cac37080a901460cbc19f84cd07e62aa481f927113690cfe81f832b01462a9c8258b6e866f0cac2689063009e028c362894925f626d2192c3250d2e19445b8432f93c216e44ea432b855e2712194c6c501462712192c4cb099a2dc2171c66b006d0abe4da866d05aa2784a2c89d8843f0b5c336853325721efc24f93c6836b127c835414d86f205340a285c082cf042c0eb409996860262092c6172031040e1ef85ab043d040600e83310bb252942de40fd836a08b437f87a90a6d031e080832b019e021c0818e3105c600dc05880fd024a009c0b382af018d0c8e268907502e64eb402f917a8387138c0e1431d8e460f7a18bc2050b3d0c4e86a90d6860704440898a9885f7050c67042ef9c5e3bc2175c3f1097d0b9e5ae904a8327064c6ba42e587d636dc92481ca85b715ac3a742d98a8e06da168c13d1c0d0b3e0a481431bd50ace672813d19e90a963b389ed138e51644f2429d8b1a1eba14bce691aaa04fc70f4295963a2dbc0628aa6851f1234906427d84fa2ea42b8885c8513389c682813f1bdd09f65d48fb9075234f213cc517290d09b61a881a2839b073490842578eee20b212ac211141508f605782ec842308444e889fd07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5207cc07b004e027c93b801903f608142a8854b0a9a16442c98517199a332c6678cd10ec61bec38185fd0ea6435c03b805106de0e4c66483af01f101ee0ed8290805f00bc970807a852308142a78d390522009c04f801903f615442a785910b263ce47828229237a3f5c1d791748523153c2a58fd4813f027c0edc027027f141400d409f813e153c7e0409f803207ec2a585910b26027c79e813f22063cfa04fc09f004e00642a882910602076c2828f13100a3fda180c5930b22440a148c593004e1644227854b074a009a0edc09f00ae00c40ed86cb03b204ec03c41db8b22095400c85510a96153487481db1fde3c2c0ec932102c638420edc7630c123c3204fc205013e009c0b181d90a0a35120ecc593093906e610281fb004e141468c413f8c12095207cc027040a16442c9917502c612742828d5e813f08142a68cdd1a82117c0138019040a15442a585910b26343469f8291045206e41f0844a804f164c2a780c3040a00642a88385004e027c2a6837706f2152c7ef807b1f6e1c0c3a98e0f00ee0dba04fc0270aa2030c1c282050a9e15343c8809f1a663f1c70483671c99027e3c880270aa2030c1c2854b0a9a164c28b809f01f240241ba801f1c2903e606181fb0f22027c07c80270aa208142a78379070a00642a685930a6a01ec1148703234e1d4c03c813b00ee0e2424c847f027e117c1d3413f9bf6379c0f98e1881f3015c02a8e36813f009c2a880c3040a153c1bc83850032152c2a68d471a96337c676807b0522117c07c4077813e006a013c163027e009c2a880c3070a0064102854f06f2152c7ef807b0df617f40278205018634ec2c985910186153c00c81fb00ee3cec413815122ea090c0ed856d03b23f92013c13f02c6154406182050a9e0de41c2801903f6152c2c885930a6a1064022849d09320e1c6dd848301ce45b40508fe5004e02e414382e100a206dc88986fb048617f41808f3a870f07ec09f82050a9615440618385003216442c9850b1e763f7c11493ab22063f820ecc51b104e424c0a8c3871f8904fe0b182050186153c2a585930f220544257813f1b7612720a8c79102c6154406182050a9e0e1400c854b0b22164c28b81d908320ad486b801b02a202e408c82ba82a3005c022816301e202e4084924505c20d1c114897d127e25dc4ba84e502a107662c9803503b10ca623d839a83b3164c1d4413f82c6013c24e8503073e3b1200cc1fb040a030c2a8854f0a9615342c885930a6a016400c8f751e5e347c7b687911c7e3dc47b3819d04aa04e47bb863d0ada1d5404885b30a29007e22f813f003d00662c8859322ae16442c98329075e45d493b81d900323e1a1d7d27703f6440c1324329865214147b743298b22164c22741d98b2207ec102851903b20eb428283ae83b31e440fd80c30a9615342c885930a6a3dc47ba8e3f02723ddc8818f2f03b20ca47b943af9a461e449228517260637247218e99028609421d6d15504c90e9e09f8e5e813f0f840fd8205018615442a585910b26112c1c2809f0442302498c86fb0bfa13441d683a922060e9a1d4c5190a2e0ea21d6c5190a2e3db41d4d4bd21ae53ac6fb43a79a760e1c4138f3a813f15441f0844b018e152c28b809f07c2205204fcfdf21ae500c04f897e874b14147f943479cb63afc0a18d4681871644061825482470b7468240c38b260bbc07789e3003610a42a7854b0b221e6c26784a90b260bbc2a583a50aa215342c88517212e048c1a383a9074e435c061894d13de0eae273902513710ea632989a705c2529c81e43a79fde181c7fa41238036145c28d848f260627bc01b86750ca2048a1d2c59305de27da1d1cfbb05ba34fa1cfce630286353a0b0c16109310e7667e82db1a050e5e1ce839705ba0b6c695439d9f1e34a417a8f9e872f34941678f90872b34bc7ca82dd1f510e2e16e8ea6870f0b747f043839a8a0b747e0437786ee3f8a1c0cfff05ba35421bdc2db05ea351a17dc4e705f50de61c293bd007634ca1bbcfbd05ba350217dc2d524dd0a2614482fb029204f467742fb85f637a2154c2a91a010dd67ef83a11cb50d8e7598eb505b63a8a1b0c59126950d7608c801a824b185409242ab812a0aaa1aac30524050d1e1778930815706940554325888a006a15dc3ed12550ae693b862704c90aae2cf81ae82cb02840b242a99d7a0bd475241af99fe3ad417a8ea282cb0fec1ef412b80f245340484115833a15ac02d85a30e121c442f091b0813b02748b0808b01b101c621f804e80b30164154801a80b33bb41c282bb1a16006c02c8ef100e239e415c8115091a124c1d9812b1dd636b428483e1009e050c71681af238d01c615d8d0b022a006c24680591de201c46d680531dda0ecc775853b006221fc685811500b23bc476f856705ed01c615d8d0b022a006c2468493070a016477883251dbe0aac6b68eed0766343c0388eeb1c5a00c40b283e106b90aae1c2811500b23bc41558eeb07663bb2192c2bb1a16015c02c8ef10ace045477683b31dd614ec01882f7864a107c3d042bb822a0f04776416586aa013a038c5630ace3bcc76f8f0904be01c208ac0591de20aec08a8385059e059208aceed05ee0d1c775840307ee04546fb8361072a49e21b0c3471dd60bdc1afc403080e05c21a3c2bb00b23bc417a81659a163bb40b2834685ef) (ReplayFast.packedGroup 6 0x62c02d82ff011205ac5a9812d05160ffc17483e101a603dc9b382630002448451594170a6a00a415d9149016d00a67ae8f2d1eb600a468d405b8076176c19880a305e600ec26984eb20620c2c182818b06621b5407390f300b610fc22193bb061245ec06c80c301460d94036807900f5030e1fc865d01c501ee182833109d6062c9dd807a80f30db40c9895880db13ac9dd83130555016e198803b0daa0c14275818b01ce43cc9dd806100f100ee051803b0036026426881168077006c02d816901fe0cc4368804f0146065401d80c303be109c0369245258e447c7438e2512ba05dc160850d1d3501b60ef80a3002201b4068911f1b3a3a1c123895a81a3028c8908e90818700ec02d8169020e0cc436884d10146030c04f80bb0dd2304c8eb403b80b605a408383310da2134401d809f26c602ec374917901420c4423e40cd93c627b4142899081874e7433e87ac80b7016c02780a30cbe0bcc010877a816b1344188830b002605ca056c3a31fbd016e00d80a30076016c9ce84d1043a0d3c04f87ad015a4d8c18580d1241600dc23e90eb063902b62468067843e00da02dc03b0036027c056806700f613449b1816b00c2013c05182f300b502b601d801b09a245ec0b9943726d5027e26884eb032d022626884eb05fe0fec073812d0a4a022203dc07b027e43847b7407b803641d4073806121e601e632f8137091a12048a4837680c301e403083d1276641d203cc4eb248a062c02f8305276d016e02d814f0296336202dcd1b029237fa01dc03b0035014e33c82e31ec100ee01d903101460264027895d12be0b4c0ef895b12ca0a144b7403b814625744af835706b225bc336879712cd009e9ac80f68033167c2cb80098012030c2a8854f0a9615342c8859300320e14013803b03fa46cc7b683771fbe3e5c146910300a618244d794a7207a1aba029c1511a9100ee2a880c300320e14004854f0a9615342c885930a2e014c7d08fc320123d0c01d80cd0df617f403c9235056a374c84b805a80f3030c00c854b1fbe014e2c8909700a615440618019070a00242a7854d0b26145c29a807b246a0ad49438379013e01e402d8dcb1baa1b6c6c640799e6e3d1c09c807880b7016c6a48fa322b604e4807409f8e1243a40db870f234e027c7d28f371f46372c72285a304a6000c09c8fa6813f0a346a58dd70b8a3b0203dc0c31ed901e63418f4880a7030c00480190aa2145c2c98207246a164412a8609212e3f82013c0c30032164c01391b31fcd009e00c8009018616442c98551070a153c2a685351f963d2ca64803b036e1bec2a690130a9640342a88385033a14d488190110ad6168c2e9863d0b42405200cc5510a9616442c98517004e07f491a805304aa04fc00c93332206426c00f807781f63e1a00fc6091fed006601381fd027e16440298593001215442a7854b0a9a14d4881844b07c2095404b807700b23e2c00f80191e6901de3048ed71f5e3ca41ac822912ed014e004801b00a6141404b40538b221abc2c9854b004e145c91a8ff2804f006c2c98027236600242a8854f0a9a1644282807700f23f048d98f6f1ff6182403d80531fee097c8ba407b9a5e344c6848d5f06b208a43b1917504e61bfa03cc5050a9646cc7f940778b220952029c0311ba23e747898ebb019a1bf42e24027801216442c985170419007e02c805f1ed63d8c146803b036e1c0ca1c875306de380a00ccdc91f063dac7c58f8700760452004c0790032002412380268013027c2c992870a2e435c2a5800900f201ec0fd82050aa2153429a8d171c723d447728031003e37f40b18699050e06dc38191a7015a050c74440278b2615342a58551040a027c03d8009250e01dc29a80530062009c7358139000a1f2c767402780f614d42c9854d0a961544102809f00124a1c03b801900f2014c018802707121d342fe91cd0ada0a42013c5930a96009c04f807b001252f4943851721ae146422f80b5180a37a40b18699093a0a7ca7281650da102d62c9854b013e00242c8802702720ebc78c800480a734446778d59007604e400280910e1242e487481eb0711002600c8079001201ec013809f24ee07ec2c885930f2202d4018805301f200bc09d81d90a2e0ca40c481430a3214141d68e3d049245d473940f980f602d4018809f0f220064004802724ee07ec2a885910a32006c28283ad248a3b9c12491751e5102d601382050aa202d409f8d12816b161404f8593018602d43ab87c50f22006403d8027040a0b2c3b186fb0bfa006c28281b919ea0244347400980f201ec04f801903f608142a880f919ee33e43b185ff001103e601385510b22164c07c91571d0503e603c801900a601ec3b1802f0df604ec2fe8079013e009c00c81fb00123a3c28281d88013145c28d91cd0ada1c140044079804e027c03c830101f249dc00c81fb0aa2365c6cc8229237a076a180d2770a96368a03cc07b01f200c4013809f24ee07ec2a5859300f237043c88d8f0f960a4609c800480f301ec07c8031004e027c93b801903f615441488dab0ec61e443818d8b234e01540a180788493015c124429181f2015c03d80310b26009c04f927700321644a5e928708f60ebc0ed81890493092430491952906064454941db813e164c94380f900f6009c93b80190aa2164409c83af22ea36e46c88ddd0452)) (q (ReplayFast.packedGroup 6 0x6a054c4d1003501fe11781250f664012038c57323660ad4132406d80da01c46a682db1aa501c617a82dd200501b67e78d37059e3f22008c01b00da2d0c258817302ea00d4038801b0a0a0c446128035079e0f345d38143029e303463b801123564b448bc91f9198901b600d824b096205d40b980450d3245b4a1c8035087e197c054804e80c3006c268833302e6006c03f806100da0bcc0ef80e901da45dc05891ef004a006c2bf8061206203cc02740ed8036018434c811481d3006c19984d102e6006c030869900361f4403f80b1002e116407391ef003613a42bf8581091501fe00d80b103c2018407480ed00fe4f2c07c81bd0212006c05880e901da01fc9e586930a5213a415684d108d103e600d86930a5213a4156833309a25314234842680ff006c07480b103c206f4030833300fe197c9f6842702125312076c01b219202c4074867903c20ccc21380ed00ff078c0d2934503ee01fc00d81550262141431a40ed88b60a0c32f864481d3006c05881e303c206f403680610666085c0ef82c305da03a408d80f9097212ec18c825b014e1164076845b0cfe03ca07cc01b03be01b408d806101620bb40f181e1037a03e433c85a1264a1234906808f003203dc282811881f3006c03082ed05860ccc26893fd003603cc274848b091a023c3c940e9803601840de8333042e0c3418a80e9022903ce079803681a3034425f40d3a44e006a058c01b00c201b417682c30162141432f91491f6502c600d833309a205cc00d806100da0bb416181df0162123401b865f026a45242ef8e468163006c030806d05da0b0c07c8333016240c410b8219072902c600d806100da0bb416180f90666085c0ef84d1206205d410c80b1072e0164069826481f3006c030833309a203e4345817281f3006c08b848d01f2046e00d8061045503e600d81df00c204d4036803705da0b0c07c4117803606f4030833309a2023c08b817282330b0c7ce41178036005c0de80610211045600d8333244d042e09a80f98cf203ce33587351c91030e061809881df432400d40a9a2924084610406d8036422c1658d8501e240c4030811903be0264077806d13860d044d8406d8036077c6c280f121160b2c818809901de118c12a86e1015203cc4cf92710fc201b44d340f3803640c404c84cd1b0a03c484582cb08c6095437080a917061f5c3ad8295246226e2077c957128a11b44a140e38f9a002c6c440df99ea34240a28d2e81b3044c0888a9f01be2a6a069c69901ad034603590da819f03cc09040cda20a11f2061c0ef04a902f6247801a816f0e0c7f340998132269405b8053138d02de04c80bd1349026604c894b0136013c1a089b68133026405189c6813327b405e89a50132013c05b89b6813306ec05e89a506a2006c4db82cd13da02dc0278099018502f600d80bd0435030e3a89465019902f61a882a5136d02de09489e4816725fc05b8977130e516c00d80b31e1e1f5436086510a6625d205bc987016a00dc4bf80bd127e25d42739271211a02da05ec01b267a536c4ba8167124502de00d90251b2a248c5a18972816b02d44bb897f00360cfc4c340b592ea0d4400d81a312464f8c4bf40b38346248a057c01b088602bc87882cb016605f423180530dea26e4062898a816702bc00d84430136013c0bc83250dc236142318053008a036c8a4865f0d3245b46c993ad02863342057c01b08861aac02986d68137092c00d407b869201ea044c21702da098203dc3d7058901e629e81b280c32d0c067405d89261234499835d006e017411583e516be1f848238061033e24ea030ca65279e28da02ec35d006e19ac26f84eb00ba299406f80f100c21f3c81f87710d4a093c19a939e80c336540b48a5280bb13ac01b866b009e067c0e6810b248a062c05e834f20620abc5278a4100ba29c202cd151001235c2029c01b1686013c051805909c6014c02dc94f0dbe255a029c01b00a6118c12a80590dc202a482587e10eb2016c4db82951385016e00d805308c6095402c904b0fc61cdc268821d06962d0c02782d70cda043c173941d058d014e02c84e300a6006c5a1804f014601841a1866d00b61aa44a789950fce043c0c1406d8eb20a52030c9bb00b7028c06d805900362d0c0278d8500b609543558097054e0b842718061128a270c4c5865101350186812896e80b7138c02d902513da255c15f899c80b726dc4a282bf1315016600d8b43009e028c02d405380362d0c02780a300b2014c02dc94d13de0eac4fb405380362d0c02784e30bde014a02cc5dd0036361407f81070dc2134410e865a80a726744ca9025131500a600d8b43009e00a401dc19112bd00a6000893c8027502c2f190908003006c01d80a300023c540574001807640c427584d307c2028c03080010efa1b440b980b3002602d4101830d00b60714080806d03a60bc401481c1081e0ffc921848d08ba1904a534029a73a0c340f48053248a01ac07b925b0b92448402c91811ebe1504014405382364484029406d807640c402d81c50146134c00081730efa1b440598203273a1414036924500de3dba036c03b09a640c4000877d0da202cc0b9805b038a14140518203273a01ac7b7405b8076134c00081730efa1b44059820322da491434c80d8800300ec030903109d6134c051830506120c2c8bd83312776) (ReplayFast.packedGroup 6 0x1d0c13e809b009e119c39641d3815e09f404d804f03ee031606281d2843f10a44c6827f139107b632b86531701049e12c812703d9086e0cf894e841b03e431c420786ee48ec7f582039a820b3c7f141fd8bee039204ec045013907160e28eb28297052c75941f7869227244fb819105be21bc4f741e98cda51620f2c0a901f205f20eec1dd0136013c0618115006e27bc9f189b883bb077404c41d5832a24c20e2ccff059e3ad20d1c2a903460e720e0cd39059e3f4205dc761017604a20c5c545057a04b203bc27d2062444c03b418983fa0df4132415d9cc60b6c734415b8312062c1a793e682b3395467582dd1c9503b605480ec82af0d3409a40ed86560cb434c8158817b01a406b40ad9a4e3e5c1678f98812706ec24c4049812642dc056848102c202b405e804901da460c05680bd0002464a056c049012602b43cc8128815b1264049926702ae057415882030cf202b2024c09324ce0704024928b0a560ffc906851b0a2e43e41d0803508fa103c01c867b026a05740ab82b1015b04141838ff8812707140ad8093015a468a0e2cb0b01ed068e15482cf071505860e28fe68247048c7b6414b9d460b7467f402185e600847cb41239eca0b7468e400f801e02b601e81928057047c075802b015a48ec08ec04902c103ae08f802b1a7e3f7c1678fe880b30d7c026c0e9022e1aec026840707ee047403a851b00b203ac05e845c823f00ac0d14059809a03ac82e402b8056016408f813f1aba0bd409f9018823f0164015837b07010166015857323664a1c15a811f03ca07540a58059025a0994128834705ba048c677930d1aad079608f85730c6200620eacccf05ba374a0dbc0190152002c00a807504fa0f7c2d691050a321d842ce85270d31047e015811f0ae60ad48d9801904fa189c04c82b9018e1a744ca411f83b252f2019c0a901e500ae0f4803303aa047c0f2820723663d341018b0b0272399400282c101221c2438690e9231607dc235811b08ea47d420792671c3a36047909279005614d428b81b721ae0a1c34c420781c207960198fcd0ae60ad46e692871c9e052c0968ea903ca008a0f4c033071a3f34a5e928703d107566518c7f0a9e07520f4c0bd03ca013a097c5ff2641047e0198d351aa203862a7923321c500ce0708d3503ee120401986bb051207aa019c1f724ce344429e848119de11fc002847502362e7c2078cc7236600cc68b80910e1243a40db82870d02356482c812e81c307a40fb80e1059e120408f8079068d047e35d828881c30b3c0f58079040607dc235847f0902499c0028e5b070a4ef48d980550a7a3d0c16080910e121c34874918b036e47d408f82871c2a038487941f7a1b207dc1cd4203817a052c86c81f78a2e48ca0f5c04f017a13ba03cc0e9022e0fdc03a847500f107a61678fc3027e3f520f2ce4f1d52050c69a41e3827e3ff20efc3f90105007e881801e83b73f946a182dd1f7d0766054817c838b3fb41678d44838306a4945401f803e3dba0d1c13f1fe502268d9808882c3013409441498ae6006207acfed1f820bd46a2407987364364291801708b901d625f801186160042036c2250721017e03a87b5059e0a5a028c051161601e4028919100da458c09f805f01ed01e60d1806d00a204fc03c8715008a2c2c07b80ef1f5901e60ef806d80a203b409f80350c5601e4036847d28de03dc8c8800d1c6901b6036849880f32c2c028406d8c56014409f80bd02b651bc07b848905c601b2028c07928de0144310862b01f20464076813f006a05241b181c1038a03d401b87d3115e09940b040f5806a0d8c07a8df683a725044c6899d132a0cec22340f5827600d407a41c5806a04fc076811900a218aca37814903820d8c03581c521b637da0e2c0510c5651bc09f8149056e0d8a0e0c1bd06c5052609d8149093105864a0898d0c9226720a4c051027618aca37813f006a03b408c86210292058407b8df701eb16a471a80f5034b11a4006905c82c3025490d8015002e38d425f816108ee115c0c981e5034a500a0a4c13b02d204a43b08369288245240a48e171c160b746714149829204f46784051838204fc02881c500bf08fc00c40518bae014402f921b03b5014606181c1027e3acc02880798136013a028c0c3027e014402c80190b3e4fbc07d82391cba0c5c0a28fa280a304ec08c80c3038203b409f8035038a074c047805100c6077c2eb822101de08dc1c28fdd22e23cec07a82eb050e01e437d930703b1077e2eb81db81da1d820ecc0fb01ba3f820e9c13f0382068c0e2d46f01ed070609c813f038200dc2779241297a19ac03641c1806a03b40e080151c6a37da0e0c11901da00d486b8521079211a438341bd825a062c03582b7069e3c6c6fb41b985ca02620d9c26f1281039605f815501c9068e01f819d807a04a20cbc1cb24924ffa0bcc54f02f106561778254803709b400d409f813e006a02ec05d0035063e0c7801a832709d400d41838646006a0bed2a3003505e6147801a82d305a400d417786b6006a0b9c1df003505b6149801a82cf118c00d416383a6006a0a8c4b70035053ea72801a82974c0c00d41378da2006a098c6e1003504b6922801a825341d400d4125a2f6006a08dc4e90035046627f801a822f13f400d4115891a006a07cc6ab003503ce283801a81db140c00d40e98a02))) (q (q (ReplayFast.packedGroup 6 0xa6c1b8817f25920a72017c0b700e60522016c09b001a01040ea91cf00ea384c0168073005e3fdc2108dd11ede18dc8ca91b91e8235f42ba806923d643940fd8f1325be3e7411386cb21d206c2017c0550c3e3fcc7b7802f24ce3c4a03ad02d035215cc02fc32901e5015e2108072808300348e782b3034d00f616e809b038200f402786bb00bd00f616e81c10136003424c8161006a046c23f8475081e499c80e82c91b063c948d980eb1e9e150411681f2803b026c1ae400d80ae398c004801d03e2003473481491cb1003672c809b00ae398c00e81f107c2303401e882100ca09a49208e73275a0034020814f1ace38cc0ef80fd1cdd007600e80571cc60ee472c401d80ae007473140579cb201dc03a805701c2394a03bc07500ae394c73482cf19ea39648d791a11cea1a0473b407580ae01d4729405780ae01dc02b82dd1cb2463c67a405780ae39a430b8e4280af10a40ae80570782396202bc42902ba39a467a805700620f8488a92490395015e67a803105ba0dfc214811503ba180c03b8e6901ee14ec43f8e3d0ace015c17b4077877e396203ac3b31cb1016e89e905c807b33d41dc82f51ca600f403c81eb056638aa01ec3b9009a0bd47294003812602a407980f5001e023c00b819328820fec03a8477007a000c0f1403da322054c0ce40038cca02a404980111d76095407a80f3091611640c9803d275a5104a68806308163dbc889824300b6376480c8e69000605ec2d9893e80b7184c7f940039fa2406c7348f4f0a86000a025c09b012a440c0c480768023046c054809b002a00d400f80bd02c60044025805b009e03d400c910328c23fdc7fd879d0bc606b40f68a54817b028c357401f890206f2008c0350276005408d80a902c6012c02d801f002203d200fc163089640c409d8015003205240b7801f023d02ee39a8036815f101c09b812906620602055c0b3125624941288240814f448417880ac813f002404f926708324da411a9350813f00241e3809e814b40c49ce409f8b16163c04f40a1822a025204fc1a9017e13ec2e38598813b055c178406f80120832036c11b00de12140688230808f1f4c771806d01c6011a041d00f027e40a203dc1a902f901ce0398009013602a403d817d00ba126203dc0730012058c04d807b03ca04d433c8215006e0c0c73b407b80f601cc0048163015205f401b929f0fce1bcc998821b155d01ee039800902c602a4550817d006e07445b54073813624c44fb807305be27bc0f489b880e703e44e4405b8152013408e80d30ec205c42ac81248097002412a401d8012112a008cb0b0379002600e800901460c9404d827d009e04fc0c680110146012c0964011803a00240518325013609f4027818d027e004402d809f00972c2c025405b814602a401c809b02a206f4025c2ed1f39007600480a9007209f4192809b02d203fc083905d0932022c00e9387025a027c187809d00d20024000809b064a0054293862d26c1007600880a90b06033200ac183007e054ca68812c8013016c0b3801501d2007402d804b008a002488280a1039e0182004c05b00f602bc00a809b064a126403980e9022e01d422b8477027e020c17880f50c5a0022041c05b00f60074008801504fa03a410e804b22c2011404d811705d60c9424c86ef00ea115c0b580af00e6020c18680a7014a00a413c817f035d029609f80af00f6016c192836103fa18b407a40838532099c0f7836102a9012e00a809b064a126402d827d01d2087408b8011003a02bc09b8305066250dc32f80d7010601d41758457009602943118266814b099c313855f02a9020e00a801d013604dc198943701ae0c1402d827d020501ce0748117002209f4192809b21ae053c290808302ca069200ac0e90022016c192809b002e002c00a91b300d6229c24c905d029e11d41cc884b0155005600e807b00b6029400a827d00e612e487583df1c6a1484055c00b002e03a408b813f064a026c82e81b70c6501ce0058017002a03a408b801104fa0c9404d807505d6126482e847d08ae4d9403981c903ce055405540a580160054074811700220074057807b013609f419280bd0176189c05281af01960bac33e9361005102ee005801701d2045c09f8011003a016c13e8325013602ec03a82eb0932417423b84570cfa0724055821105e244847ce40cb8016005c82e40bb802a045c13e832507be148429484b920fe026c33b91188013084400480e4803b03a408b8011019601ec04d827d009e02ec0b88169002a007405084bf02660bb40a6413388f204ca065c09b232601ec04d827d009e053404d816905d902be13e832502ed01ee057862301d2026c192809500b609f403d9441043a149c030407b80b6026c192809506fa01ec0f08355026d01ee074809b064a01ea057c0e900b6026c192837d04ca018c03dd219275a05c202dc09b04fa013c21480990196016c0578191131a01ec4e4405b84fa016a0e9c4490fc1016e4a684e30136016c02740cb84fa0264054809b009e0c940e98941129a032c4a380f900a604c419580971286011416585ef128a09ec3d280370236091403a8177129e212c0638eaa8197074c4a6894104fa026404d804f06723f4c2b087e10fd224fc82387490a26255c49e8943099a0c841a980cb2731074e13e8099015e087c0e993012086) (ReplayFast.packedGroup 6 0x4640fc8085039e02c48a481271bc1003608c80210012017400085950c7200ac75d802100021654004805d0c7200ac01184ab001a03549ac811d1a8a460c00b400d804200042ca800900ba18e401580f7001e0084004811b004600042ca802900ba18e401580f703fe032430184ab001a4174080823c801b003408094a50cbe45241f09013032e3f62006c11b006e00e41b98735001900ae08d818f0f16471c243820b00620a8c34c4029807212ac89e945320ba4d64a034021823600e409a80230232045c015816f0236197433a90d3006e00340df82cb023600dc01c802100520f92010c255023600dc088802d00424042016c03904aa178c4a6402b823600dc81881dd229e08fc33a82f88047008c01c811b026900a60128086804704640114025a8b624cc19b893a8047008c0f884ab096a10541e3863b095612d40f88415078e01fc12a4023809e046c01b803905da05a407880d902320032010c1dd2062021c01c8191129a030449f400b8cd6001600280bb0039001633c809b026a008c7308e4100160f8400280211cae52f4886806e804339047308005000203e43018351039616543b2806f0e4a00841218276800b095430b860f0c2a399c738907d0009008e04d8135027e0032005c09b026a19e40058e411cc2399c30b825500de03e40b3802180fa15e472b400b8cf2026c09a8e6100160084730859501f2395c0238199038d008604d81350cf20954720860f0c2a39c40d08004801719e404d81351cc20774000c02f02ce00bc004809b015200040058023012a0094010821700c2072410c8093005600a401f839905e216741cb402b805e002c011809b012a00940108217043200b4004814a8053046c044847504620c440154025866201cc00580230372026c00482f3004a197c0828fa48043002c05494ab0136008c04a800b00121d0401090e3007e0bc41cb40218046002c3a080730372026c04a804f001200a4010402ba1b612fa011c115006e026c005804f00020bc4890810a8017026c03380a100ce04540178067023600040548009006a008c005800300da11e405b82c923d617d431b4023805e00d404d80010056019c08d80a90012068c0e2802308ea103c0ba402b924200ec49e400b8082019c01782ad001218ac31280710056027c021800b024608a40594043823a05e2020c51b0a461674004809b008204e405340418012019c08d851b0a461674024802f08ae026c24580230efa01049069121072d010604d82f0807f026c890403d8cda26ea017c001005e03e404b800901360cac1ae81e5065a00dc078836b013a0364006402f80e6026c017893d12be064411580aa805f00bc06d80730136366c12880c5127900be0528073127a036c004809b009e03146d081b9022a00dc9e0893c805300a40a5402d80520182011d1b3060a0c24046835480230454008401987ae109200bc1430019002e1c28d0d05ba3c02001c09b001600bc01e8003002e00347668019025a534401c815a80330df4011401780120cba001c03d005e0064005800d02760254020802d03f2000c09d8009002e208403293ad007e3b347478e991d063b5c3d88d6a807f04f470f8e031c46183412a40179d7604f47094003812a002401f921904d2005c049811b02120b841538193000602e42254041827600bc005800d008200fc1348f9d028a3aea020c043001900f6005800d007a010409d8095040a010e0218141028a37ca021c2d11d410106017800b0136045c0c58009012a081404b804b009d00f6005809b007a013c04a8205007e00bca688009025a025c025403d8016026c04a8205007e00bc13480970ece3e72017c1d90125006604d926700160064021809502be023ca688063005e0814020803d0d7601ec8e440418016010c82c808e807b3c4c7098f411ba23fec7f68f6f025e4712017c00b0086023c031809524ce3594104402d813607fc04a40198016010c02c838e801700b4074800b0a2e0064026823302e10066016809b003203a408b8035001a00bc07a81bd008201ac8b0945300b500be016809b0032002412a814922063fdc2f18930803300b4004800d003201540a48ebb0286351200cc02d0062002c28b8523001a161402b80f501be15f48f4802f1ac5002e01680e90012026c01a8019007a03d4225839b21ae053c00b800b07f6417202bc2f5028605b202ac3451aa901060048255030e3b34011c0231bb100f60168117013600d40268031015e013a018c00d056606aa016c02d0b0a0584018803d1a9e0b6c69c858502c2026c24c847f1ac6435c82c802e807b0bd41678fcb02724054340931d202500c6016858502c215f401882cf202a51843d140318b0a05842be8d6328c200be3408d60805b00b46aa802f005a351415a802d1aaa0064018861f1abe353c02b8cd2806300b46aa80311a9e40b469c802b07d20262018c02d1a8a06a402f402f8ae63512016c02d200a00bc0708fe6805f00347e580b7006246cc09c8f4b202a00bc02a812a805f02dc09c901523663d2c8718fcb0062026c00681470f6a02441ca86990e12097414390e905b20e12016c00d007a00b405b81490c06026c2b9832905ba00bc17291b321c652f409c82b51e72005c23584751fb6373c16084211fae187c0158f6b0446084c7068f050d32097486e80a90662)) (q (ReplayFast.packedGroup 5 0x2e00080090132095400589c90bc6138c00687e50d860062006c001001609543c789b28017000400582550012108c3e7903f281626e2005c001001a00dc004801b009e0b7c12a809900160c845fd87db0e92243c0c893db001e253a006c00900360034027400b8036002a006c1130045002e00589570012013c0c881848017002c0598173001e0b8c33c80010012077407d80dd0105002e0008009009e0b7c12a8271063e415c00780368013002c000800d06a206a4004800f012607c435780f2801f000400840098002003c0048255030e003404d801303aa24c417e90310475004e000800f04aa00340108191206202cc20689b8801f00040048255030e003404d891f129a0b7c0ca80c1002602cc0d98061017242a449e4009822a00dc04d800d206202d4000831f04aa09c4007891f001224a2007c001063e09541388200801b0034051809b000226cc00a825513921e3c3f186c1000226cc0078254802b066c08a892b006e4f8c4e5400f8386061c086400da062000404d8255016600344a3894d128a00143c785e312ae04543f285bb032a061c2ad400d801600040d4800d03e2045407980050d5d0036059800d003a00041a48255030e003c4e189b9064e16ec2f18195041d003e16b8a26801b24ac4d9810f002d0016171800480130d0c17d400781a6001c09b400180160004004809b001e24a40068767136602a419e89bb033e0ff4328886f006e1f540c881150d82251401a8691003e00542c2820301ee02b432f82a123110036005800c8047095c94f400f938600060058001001b03e400480328003008c16a809b000224ec336945912650006011809b000200dc337800f0931000601182d5000227fc336802112ae00348a480cf1361003600580a9022a002401a801f013600544ff8169020e022c4ce80731fa600343f490310e920a04059400d813205dc063814b001a050c698402183224bea000c00b00460c8400482d5000202a40798115004a00f4126894f004e45241988169026e041c045899500e64e1c142830f04d602cc8188020804f0b540da83e6804b008c16a81e88047026c49581c313a6272c328866d02421e5c078831b01a500860288526802f272c0eb89d2801f017408981cd00ba044c04083f4801b056424181da8017002c08d80368017003408d80390015003608d81bb023600dc0078087001a08ac012400d801e003408d80370072044409a8679038619ac724400f823600dc01c808703a64a7a006c11b0932008c010800900021654014800d01de08dc00085950012003c0c783c10415003e07784ab0ec246ac07881f50596046c01b8039004e) (q (ReplayFast.packedGroup 1 0x28c0024001800604fc0008255030e0024061800b01360cac0988053008a197c8a480ed2002052410340038016026c004800306560cb402980e7000d) (ReplayFast.packedGroup 0 0x81150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3994 u8 8) u72 72),Z7805,(R u1 Z3 1)⟩,⟨Z1030,(R (R Z4889 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1960,Z6264,Z1960,Z1960⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7235 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4280 u20 20),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1287 93),(R (R Z5201 u20 20) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2224 108),Z6556,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u60 Z3054 60),(R Z7409 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4596 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1477 29),Z5469,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2472 108),(R Z6785 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3493,(R Z7522 u35 35),Z3493,Z3493⟩⟩,⟨⟨Z748,(R (R Z4807 u8 8) u72 72),Z748,Z748⟩,⟨Z1723,(R (R (R Z5821 u103 103) u106 106) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2617 113),Z7022,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R Z7680 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4020 u8 8) u72 72) u103 103),Z7846,(R u65 Z30 65)⟩,⟨Z1095,(R Z4939 u20 20),Z1095,Z1095⟩,⟨Z1987,(R Z6340 u80 80),Z1987,Z1987⟩,⟨Z2868,Z7285,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,(R Z5260 u103 103),Z1346,Z1346⟩,⟨(R u45 Z2298 45),(R Z6628 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7443 u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z537,(R (R (R Z4735 u8 8) u20 20) u72 72),Z537,Z537⟩,⟨(R u29 Z1504 29),Z5546,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R Z6826 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,Z7552,Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4827 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z6016,Z1815,Z1815⟩,⟨(R Z2680 u124 124),(R Z7074 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3799,Z7707,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z4964 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2068,Z6412,Z2068,Z2068⟩,⟨(R u113 Z2927 113),(R Z7341 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z315,Z4426,Z315,Z315⟩,⟨Z1380,(R (R Z5328 u20 20) u91 91),Z1380,Z1380⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3333,(R Z7465 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z568,(R (R Z4770 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1565 29),Z5612,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6853 u35 35),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R (R Z7604 u35 35) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z923,(R (R (R Z4845 u8 8) u72 72) u91 91),Z923,Z923⟩,⟨(R u108 Z1853 108),Z6092,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2754,Z7102,Z2754,Z2754⟩,⟨Z3860,(R (R Z7740 u35 35) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R Z4998 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u44 44),(R Z6484 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7375,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z406,(R (R Z4506 u91 91) u126 126),Z406,Z406⟩,⟨Z1450,(R (R Z5374 u20 20) u103 103),Z1450,Z1450⟩,⟨(R u45 Z2395 45),Z6759,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3413,(R Z7492 u35 35),Z3413,Z3413⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4789 u8 8) u20 20) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1631 u64 64),(R (R Z5678 u91 91) u126 126),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2575,(R Z6882 u64 64),Z2575,Z2575⟩,⟨Z3690,(R Z7641 u88 88),Z3690,Z3690⟩⟩,⟨⟨Z968,(R (R (R Z4866 u8 8) u72 72) u126 126),Z968,Z968⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u63 Z2792 63),(R Z7171 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩,⟨Z3882,(R Z7772 u35 35),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3999 u8 8) u72 72),Z7809,(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z4896 u8 8) u72 72) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z6284,Z1965,Z1965⟩,⟨Z2844,Z7249,Z2844,Z2844⟩⟩,⟨⟨Z183,(R (R Z4306 u20 20) u126 126),Z183,Z183⟩,⟨Z1309,Z5213,Z1309,Z1309⟩,⟨Z2235,(R Z6572 u35 35),Z2235,Z2235⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7418 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4616 u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1486 93),Z5511,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z7533 u35 35),Z3500,Z3500⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4813 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1737,Z5956,Z1737,Z1737⟩,⟨(R Z2651 u20 20),Z7054,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3762,(R Z7685 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4026 u8 8) u72 72),(R Z7851 u64 64),Z35⟩,⟨Z1108,(R (R Z4945 u20 20) u106 106),Z1108,Z1108⟩,⟨Z2030,(R Z6356 u88 88),Z2030,Z2030⟩,⟨Z2874,(R Z7305 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z247,(R Z4364 u126 126),Z247,Z247⟩,⟨Z1353,(R Z5269 u103 103),Z1353,Z1353⟩,⟨(R (R u45 Z2312 45) u61 61),Z6668,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7448 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z545,(R (R (R Z4739 u8 8) u72 72) u91 91),Z545,Z545⟩,⟨(R u93 Z1527 93),(R Z5567 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6831,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,(R Z7563 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z6036,Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3813,(R Z7711 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R Z4972 u106 106),Z1155,Z1155⟩,⟨(R (R Z2078 u72 72) u103 103),Z6432,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z2949 60),Z7351,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4438 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1385,(R (R Z5340 u20 20) u91 91),Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6731,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z7476 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z576,(R (R Z4774 u8 8) u72 72),Z576,Z576⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5633 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2548,Z6859,Z2548,Z2548⟩,⟨Z3619,Z7610,Z3619,Z3619⟩⟩,⟨⟨Z927,(R (R (R Z4851 u8 8) u72 72) u103 103),Z927,Z927⟩,⟨(R u108 Z1859 108),Z6116,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,(R (R Z7117 u64 64) u88 88),Z2764,Z2764⟩,⟨Z3864,Z7746,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4228 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R Z5019 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2162 u44 44),(R Z6500 u35 35),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7387 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4526 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1460 u91 91),(R (R Z5380 u20 20) u126 126),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2409 109),Z6768,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z7501 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4793 u8 8) u20 20) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1655 u80 80),(R Z5723 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),(R Z6944 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3708,(R Z7649 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R Z983 u91 91),(R (R Z4871 u8 8) u72 72),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨(R u63 Z2801 63),Z7183,(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨Z3886,(R Z7782 u35 35),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4007 u8 8) u72 72),(R Z7814 u64 64),(R u65 Z22 65)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1969,(R Z6300 u80 80),Z1969,Z1969⟩,⟨Z2852,(R Z7260 u35 35),Z2852,Z2852⟩⟩,⟨⟨(R Z190 u72 72),Z4318,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨(R u108 Z2277 108),(R Z6592 u35 35),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7423 u80 80) u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4666 u106 106) u126 126),Z519,Z519⟩,⟨(R u93 Z1492 93),(R (R Z5524 u91 91) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R Z7537 u35 35),Z3506,Z3506⟩⟩,⟨⟨Z783,(R (R Z4817 u8 8) u72 72),Z783,Z783⟩,⟨Z1761,Z5980,Z1761,Z1761⟩,⟨Z2667,Z7064,Z2667,Z2667⟩,⟨Z3767,Z7691,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4031 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z4952,Z1119,Z1119⟩,⟨Z2035,Z6380,Z2035,Z2035⟩,⟨Z2883,Z7312,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z281 78),Z4378,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1357,(R (R Z5296 u106 106) u126 126),Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7452 u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4743 u8 8) u72 72) u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5587 u91 91),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2519 113),(R Z6839 u35 35),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R Z7575 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4836 u8 8) u72 72) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1845,(R Z6056 u88 88),Z1845,Z1845⟩,⟨Z2734,Z7085,Z2734,Z2734⟩,⟨Z3823,Z7730,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,Z4198,Z88,Z88⟩,⟨Z1165,(R Z4979 u91 91),Z1165,Z1165⟩,⟨(R u45 Z2084 45),(R Z6448 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),Z7360,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z340,(R Z4464 u126 126),Z340,Z340⟩,⟨(R u60 Z1417 60),(R (R Z5350 u20 20) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6745,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3357,(R Z7481 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4778 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1606,(R (R Z5656 u91 91) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7624,Z3635,Z3635⟩⟩,⟨⟨Z933,(R (R Z4855 u8 8) u72 72),Z933,Z933⟩,⟨Z1863,(R Z6136 u35 35),Z1863,Z1863⟩,⟨(R Z2781 u126 126),(R (R Z7144 u35 35) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3874,(R Z7758 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4254 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,(R (R Z5034 u103 103) u126 126),Z1216,Z1216⟩,⟨(R (R Z2213 u35 35) u44 44),Z6520,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u63 Z3011 63),Z7393,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z459,(R Z4548 u126 126),Z459,Z459⟩,⟨(R (R Z1464 u91 91) u124 124),Z5426,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,⟨Z3464,(R Z7506 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4799 u8 8) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6950 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,(R Z7662 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R Z988 u91 91),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1946,(R Z6232 u64 64),Z1946,Z1946⟩,⟨Z2810,(R Z7200 u80 80),Z2810,Z2810⟩,⟨(R (R Z3982 u8 8) u72 72),(R Z7789 u35 35),(R (R Z3982 u8 8) u72 72),(R (R Z3982 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4015 u8 8) u72 72),(R Z7836 u64 64),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4931,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,(R Z6320 u80 80),Z1973,Z1973⟩,⟨(R Z2861 u64 64),Z7270,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4330,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R (R Z5250 u91 91) u103 103),Z1336,Z1336⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),Z6612,(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4688 u126 126),Z531,Z531⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5528 u91 91),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2507 113),(R Z6817 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7542,Z3531,Z3531⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z4821 u8 8) u72 72),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1811,(R Z5996 u35 35),Z1811,Z1811⟩,⟨(R Z2676 u124 124),(R Z7069 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3778,(R Z7699 u35 35),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z4956,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,Z6396,Z2042,Z2042⟩,⟨(R Z2891 u88 88),Z7327,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z293 78),Z4406,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1368,(R (R Z5315 u20 20) u91 91),Z1368,Z1368⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7459 u35 35) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4747 u8 8) u72 72),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1555 29),(R Z5601 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6847 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,(R Z7596 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z908,(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103),Z908,Z908⟩,⟨(R u108 Z1849 108),Z6072,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2748,Z7091,Z2748,Z2748⟩,⟨Z3830,(R Z7735 u35 35),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4208 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z4987,Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z6464 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R (R Z7369 u35 35) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4486 u91 91) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1425,(R (R (R Z5361 u20 20) u91 91) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2384 45),(R Z6752 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3375,(R Z7486 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R (R Z4784 u8 8) u20 20) u72 72),Z599,Z599⟩,⟨Z1623,(R (R Z5664 u91 91) u103 103),Z1623,Z1623⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,(R Z7631 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u45 Z1879 45),Z6156,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2785 u126 126),(R Z7162 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3878,(R Z7767 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4266 u20 20) u91 91),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5045 u126 126),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u108 Z2219 108),(R Z6536 u35 35),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7399 u80 80) u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4568,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u29 Z1470 29),(R (R Z5447 u91 91) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6780 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3472,(R (R Z7511 u64 64) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z724,(R (R Z4803 u8 8) u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5772 u106 106) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6979 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,(R (R Z7666 u64 64) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1023,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1023,Z1023⟩,⟨Z1953,(R Z6248 u88 88),Z1953,Z1953⟩,⟨(R Z2835 u127 127),Z7207,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨(R (R (R Z3988 u8 8) u20 20) u72 72),(R Z7794 u35 35),(R (R (R Z3988 u8 8) u20 20) u72 72),(R (R (R Z3988 u8 8) u20 20) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3995 u8 8) u72 72),Z7806,(R u1 Z8 1)⟩,⟨Z1031,(R (R Z4890 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1961,Z6272,Z1961,Z1961⟩,⟨Z2840,(R (R Z7237 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4282 u20 20) u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1299 93),(R (R Z5206 u20 20) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2225 108),Z6560,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3056 60),(R (R Z7410 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u78 Z497 78),Z4606,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5471 u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2473 108),(R Z6787 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3495,Z7523,Z3495,Z3495⟩⟩,⟨⟨Z750,(R (R Z4808 u8 8) u72 72),Z750,Z750⟩,⟨Z1732,(R Z5828 u103 103),Z1732,Z1732⟩,⟨Z2626,(R Z7026 u64 64),Z2626,Z2626⟩,⟨Z3758,(R (R Z7681 u64 64) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z7847 u64 64),(R u65 Z31 65)⟩,⟨Z1096,(R Z4941 u20 20),Z1096,Z1096⟩,⟨Z1993,(R Z6344 u80 80),Z1993,Z1993⟩,⟨Z2869,(R Z7289 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z232 65),Z4354,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z5261 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2302 45),Z6656,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7444 u35 35) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z539,(R (R Z4736 u8 8) u72 72),Z539,Z539⟩,⟨(R u29 Z1505 29),(R Z5549 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,Z7553,Z3550,Z3550⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4828 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z6020,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7077 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3800,Z7708,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z4967 u91 91),Z1148,Z1148⟩,⟨Z2070,(R Z6416 u35 35),Z2070,Z2070⟩,⟨(R u113 Z2933 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z318,Z4430,Z318,Z318⟩,⟨Z1382,(R Z5330 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2330 45),(R Z6708 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7466 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z570,(R (R Z4771 u8 8) u72 72),Z570,Z570⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5613,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6854 u35 35),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7607,Z3614,Z3614⟩⟩,⟨⟨Z924,(R (R (R (R Z4847 u8 8) u72 72) u91 91) u126 126),Z924,Z924⟩,⟨Z1854,Z6096,Z1854,Z1854⟩,⟨Z2755,(R Z7106 u64 64),Z2755,Z2755⟩,⟨Z3861,Z7743,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4222 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R Z5000 u91 91) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u44 44),(R Z6488 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7376 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4508 u91 91) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,(R (R Z5375 u20 20) u106 106),Z1451,Z1451⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6761,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3417,Z7493,Z3417,Z3417⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4790 u8 8) u20 20) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1632 u64 64),(R (R (R Z5680 u91 91) u103 103) u106 106),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2576 49),(R Z6883 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R (R Z7642 u64 64) u88 88),Z3691,Z3691⟩⟩,⟨⟨Z969,(R (R (R Z4868 u8 8) u72 72) u103 103),Z969,Z969⟩,⟨Z1925,(R Z6188 u88 88),Z1925,Z1925⟩,⟨(R u63 Z2795 63),(R Z7173 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3883,(R Z7773 u35 35),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4002 u8 8) u72 72) u91 91),Z7810,(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4899 u8 8) u72 72) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1966,Z6288,Z1966,Z1966⟩,⟨Z2846,Z7254,Z2846,Z2846⟩⟩,⟨⟨Z187,(R (R Z4308 u20 20) u126 126),Z187,Z187⟩,⟨Z1321,(R Z5214 u103 103),Z1321,Z1321⟩,⟨Z2241,(R Z6580 u35 35),Z2241,Z2241⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7419 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4628 u103 103),Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z5521 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R Z6794 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,(R Z7534 u35 35),Z3501,Z3501⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4814 u8 8) u72 72) u91 91),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1751,Z5960,Z1751,Z1751⟩,⟨Z2660,Z7055,Z2660,Z2660⟩,⟨Z3763,(R (R Z7686 u64 64) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4027 u8 8) u72 72),(R Z7852 u64 64),(R u1 Z36 1)⟩,⟨Z1111,(R Z4947 u20 20),Z1111,Z1111⟩,⟨Z2031,Z6360,Z2031,Z2031⟩,⟨Z2877,(R (R Z7306 u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4370,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z6672 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3310,(R Z7449 u80 80),Z3310,Z3310⟩⟩,⟨⟨Z547,(R (R Z4740 u8 8) u72 72),Z547,Z547⟩,⟨(R u93 Z1528 93),(R (R Z5570 u106 106) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6833,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7565 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4832 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R Z6044 u80 80),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3816,Z7724,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4114 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z4974,Z1158,Z1158⟩,⟨(R (R Z2079 u72 72) u103 103),Z6436,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u60 Z2950 60),(R Z7353 u35 35),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4444 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1413,(R Z5341 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2335 45),Z6734,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R Z7477 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z577,(R (R Z4775 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1581 93),(R Z5645 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6860,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R Z7611 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z930,(R (R (R Z4852 u8 8) u72 72) u106 106),Z930,Z930⟩,⟨Z1860,Z6120,Z1860,Z1860⟩,⟨Z2772,Z7120,Z2772,Z2772⟩,⟨Z3866,(R Z7747 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5024,Z1203,Z1203⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7389,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4527 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5386 u20 20),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2412 109),(R Z6770 u35 35),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,(R Z7502 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5725 u103 103) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R (R Z7651 u64 64) u88 88),Z3710,Z3710⟩⟩,⟨⟨(R Z984 u91 91),(R (R Z4872 u8 8) u72 72),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,⟨(R u63 Z2802 63),(R Z7187 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨(R (R Z3974 u8 8) u72 72),(R Z7784 u35 35),(R (R Z3974 u8 8) u72 72),(R (R Z3974 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u8 8) u72 72),(R Z7816 u64 64),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1970,(R (R Z6304 u80 80) u88 88),Z1970,Z1970⟩,⟨Z2853,(R (R Z7264 u35 35) u64 64),Z2853,Z2853⟩⟩,⟨⟨Z191,(R Z4322 u91 91),Z191,Z191⟩,⟨Z1329,Z5231,Z1329,Z1329⟩,⟨(R u108 Z2286 108),(R Z6596 u35 35),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7430 u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,(R (R Z4668 u106 106) u126 126),Z522,Z522⟩,⟨(R u93 Z1493 93),(R (R Z5525 u91 91) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z6805 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3524,(R (R Z7538 u35 35) u64 64),Z3524,Z3524⟩⟩,⟨⟨Z784,(R (R (R Z4818 u8 8) u72 72) u103 103),Z784,Z784⟩,⟨(R Z1762 u106 106),(R Z5984 u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,Z7065,Z2670,Z2670⟩,⟨Z3771,Z7694,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4032 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,Z4953,Z1120,Z1120⟩,⟨Z2036,Z6384,Z2036,Z2036⟩,⟨(R Z2888 u88 88),(R Z7319 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z282 78),Z4386,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,(R Z5301 u126 126),Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z6681,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7453 u35 35) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R (R Z4744 u8 8) u72 72) u106 106),Z560,Z560⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5588 u91 91),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2521 113),Z6840,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R Z7576 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4838 u8 8) u72 72) u91 91),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u108 Z1846 108),Z6060,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2738,(R Z7086 u35 35),Z2738,Z2738⟩,⟨Z3826,(R Z7731 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨(R u45 Z2089 45),(R Z6452 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2959 60),(R Z7361 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z343,(R Z4470 u91 91),Z343,Z343⟩,⟨Z1419,(R (R Z5352 u20 20) u91 91),Z1419,Z1419⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6747 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3359,(R (R Z7482 u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z593,(R (R Z4779 u8 8) u72 72),Z593,Z593⟩,⟨Z1611,(R Z5658 u91 91),Z1611,Z1611⟩,⟨(R u113 Z2553 113),Z6872,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,Z7625,Z3639,Z3639⟩⟩,⟨⟨Z934,(R (R (R Z4857 u8 8) u72 72) u126 126),Z934,Z934⟩,⟨(R u108 Z1864 108),Z6140,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2782 u126 126),Z7147,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3875,Z7761,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,(R Z4256 u20 20),Z139,Z139⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5038 u106 106),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6524,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u63 Z3018 63),(R Z7394 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z475,Z4554,Z475,Z475⟩,⟨(R Z1465 u124 124),(R Z5443 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6777,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3465,(R Z7508 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4800 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5757,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6956,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3718,(R Z7663 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z1017,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1017,Z1017⟩,⟨Z1948,(R Z6236 u80 80),Z1948,Z1948⟩,⟨Z2817,(R (R Z7201 u64 64) u80 80),Z2817,Z2817⟩,⟨(R (R Z3983 u8 8) u72 72),(R (R Z7790 u35 35) u64 64),(R (R Z3983 u8 8) u72 72),(R (R Z3983 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4016 u8 8) u72 72),(R Z7841 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4933,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R Z6328 u80 80),Z1974,Z1974⟩,⟨(R Z2864 u64 64),(R Z7271 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z4331,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1341,(R (R Z5251 u91 91) u106 106),Z1341,Z1341⟩,⟨(R (R u108 Z2293 108) u124 124),Z6616,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7440 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z533,(R Z4714 u126 126),Z533,Z533⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R Z6818 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,Z7543,Z3540,Z3540⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4822 u8 8) u72 72),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1812 u103 103),Z6000,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2677,(R (R Z7070 u80 80) u88 88),Z2677,Z2677⟩,⟨Z3793,(R Z7703 u35 35),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R Z4959 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R Z6400 u64 64),Z2044,Z2044⟩,⟨(R Z2892 u88 88),Z7330,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4414 u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,(R Z5317 u20 20),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R (R (R Z7460 u35 35) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z565,(R (R (R Z4749 u8 8) u72 72) u126 126),Z565,Z565⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z6848 u35 35),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7597 u35 35),Z3589,Z3589⟩⟩,⟨⟨Z920,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106),Z920,Z920⟩,⟨Z1850,Z6080,Z1850,Z1850⟩,⟨Z2749,Z7092,Z2749,Z2749⟩,⟨Z3854,(R Z7736 u35 35),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1191,(R Z4991 u91 91),Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R Z6472 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7372,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4487 u91 91) u106 106),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u60 Z1426 60),(R Z5363 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6753,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3376,(R (R Z7487 u64 64) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4785 u8 8) u20 20) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1628 u64 64),(R Z5667 u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R Z7633 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4862 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1905 109),(R Z6168 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),Z7165,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3879,(R Z7768 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4268 u20 20) u91 91),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1255 29),Z5047,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2220 108),Z6540,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7402 u35 35) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4574,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1471 29),(R (R Z5452 u91 91) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6782 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3488,(R Z7513 u35 35),Z3488,Z3488⟩⟩,⟨⟨Z729,(R (R Z4804 u8 8) u72 72),Z729,Z729⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5792 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6987,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7675 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z1024,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1024,Z1024⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R Z2836 u103 103),Z7219,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R (R Z3990 u8 8) u72 72),(R (R Z7795 u35 35) u64 64),(R (R Z3990 u8 8) u72 72),(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3996 u8 8) u72 72),(R Z7807 u64 64),(R u1 Z12 1)⟩,⟨Z1035,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1035,Z1035⟩,⟨Z1962,Z6276,Z1962,Z1962⟩,⟨Z2841,Z7245,Z2841,Z2841⟩⟩,⟨⟨Z177,(R (R Z4286 u20 20) u106 106),Z177,Z177⟩,⟨(R Z1304 u91 91),Z5208,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R u60 Z3061 60),(R (R Z7411 u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,Z4608,Z499,Z499⟩,⟨(R u93 Z1484 93),Z5477,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2478 108),(R Z6788 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3496,(R Z7530 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z767,(R (R Z4809 u8 8) u72 72),Z767,Z767⟩,⟨Z1735,(R (R Z5845 u106 106) u126 126),Z1735,Z1735⟩,⟨Z2628,Z7029,Z2628,Z2628⟩,⟨Z3759,(R Z7683 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z7848 u64 64),(R u65 Z32 65)⟩,⟨Z1099,(R Z4942 u20 20),Z1099,Z1099⟩,⟨(R Z1998 u35 35),(R (R Z6348 u64 64) u80 80),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2871,(R Z7296 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R Z5266 u126 126),Z1348,Z1348⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7445 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4737 u8 8) u72 72),Z542,Z542⟩,⟨(R u29 Z1507 29),(R Z5557 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6829,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3551,(R Z7556 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4829 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨(R Z2705 u61 61),(R Z7078 u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3803,Z7709,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,Z4968,Z1149,Z1149⟩,⟨Z2073,Z6420,Z2073,Z2073⟩,⟨Z2942,Z7345,Z2942,Z2942⟩⟩,⟨⟨Z320,Z4432,Z320,Z320⟩,⟨Z1383,(R Z5331 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R Z6712 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R Z7467 u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z571,(R (R (R Z4772 u8 8) u72 72) u91 91),Z571,Z571⟩,⟨(R u29 Z1567 29),(R Z5615 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z6855 u35 35) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,Z7608,Z3615,Z3615⟩⟩,⟨⟨Z925,(R (R Z4849 u8 8) u72 72),Z925,Z925⟩,⟨(R u108 Z1855 108),(R Z6100 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2757,(R Z7110 u88 88),Z2757,Z2757⟩,⟨Z3862,Z7744,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4224 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R Z5010 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z6492 u64 64) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2999,Z7383,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),Z4516,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1453,(R Z5376 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2397 45),(R Z6763 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3422,Z7496,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1639,(R (R Z5681 u91 91) u103 103),Z1639,Z1639⟩,⟨(R u49 Z2577 49),Z6887,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3696,(R (R Z7643 u35 35) u88 88),Z3696,Z3696⟩⟩,⟨⟨Z972,(R (R (R Z4869 u8 8) u72 72) u106 106),Z972,Z972⟩,⟨Z1927,Z6192,Z1927,Z1927⟩,⟨(R u63 Z2796 63),Z7177,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3884,(R Z7774 u35 35),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4004 u8 8) u72 72) u91 91),(R Z7811 u64 64),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),(R Z4921 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1967,(R Z6292 u64 64),Z1967,Z1967⟩,⟨Z2847,(R Z7256 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z188 u72 72),Z4314,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1322,(R Z5220 u126 126),Z1322,Z1322⟩,⟨(R u108 Z2273 108),(R Z6584 u35 35),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7421 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4642 u103 103) u126 126),Z513,Z513⟩,⟨(R u93 Z1489 93),(R Z5522 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z6797 u35 35),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,(R Z7535 u35 35),Z3503,Z3503⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4815 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1759 u106 106),Z5968,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,Z7060,Z2661,Z2661⟩,⟨Z3764,(R Z7688 u35 35),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4028 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z4948 u20 20),Z1114,Z1114⟩,⟨Z2032,Z6364,Z2032,Z2032⟩,⟨Z2878,(R Z7308 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4374 u91 91),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1355,(R Z5283 u126 126),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6673,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7450 u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4741 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5577,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2517 113),Z6836,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7567 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z883,(R (R Z4833 u8 8) u72 72),Z883,Z883⟩,⟨Z1837,Z6048,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z7083 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3818,Z7725,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z4975,Z1160,Z1160⟩,⟨(R (R Z2080 u72 72) u103 103),Z6440,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2956,Z7354,Z2956,Z2956⟩⟩,⟨⟨(R Z324 u8 8),Z4454,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1414,(R Z5342 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z6735,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3353,(R (R Z7478 u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z579,(R (R (R Z4776 u8 8) u72 72) u103 103),Z579,Z579⟩,⟨(R u93 Z1582 93),(R Z5653 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6861,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,Z7618,Z3632,Z3632⟩⟩,⟨⟨Z931,(R (R Z4853 u8 8) u72 72),Z931,Z931⟩,⟨(R u108 Z1861 108),(R Z6124 u88 88),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2773,Z7132,Z2773,Z2773⟩,⟨Z3868,Z7754,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4246 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1205,(R Z5030 u103 103),Z1205,Z1205⟩,⟨(R (R Z2210 u35 35) u44 44),Z6512,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7390,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5401 u20 20) u106 106) u126 126),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2421 109),Z6771,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R (R Z7503 u35 35) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4795 u8 8) u20 20) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5736 u106 106) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z6947 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3713,(R (R Z7652 u35 35) u88 88),Z3713,Z3713⟩⟩,⟨⟨Z985,(R (R (R Z4874 u8 8) u72 72) u126 126),Z985,Z985⟩,⟨Z1940,Z6220,Z1940,Z1940⟩,⟨(R u63 Z2804 63),(R Z7191 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨(R (R Z3975 u8 8) u72 72),(R (R Z7786 u35 35) u64 64),(R (R Z3975 u8 8) u72 72),(R (R Z3975 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u8 8) u72 72),(R Z7817 u64 64),(R u65 Z24 65)⟩,⟨Z1065,(R Z4929 u103 103),Z1065,Z1065⟩,⟨Z1971,(R Z6312 u80 80),Z1971,Z1971⟩,⟨Z2856,Z7267,Z2856,Z2856⟩⟩,⟨⟨(R Z192 u72 72),(R Z4324 u91 91),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1330,(R Z5233 u126 126),Z1330,Z1330⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R Z6600 u35 35) u64 64),(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7431 u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,Z4680,Z524,Z524⟩,⟨(R u93 Z1495 93),(R Z5526 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z6809 u35 35),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,Z7540,Z3527,Z3527⟩⟩,⟨⟨Z787,(R (R (R Z4819 u8 8) u72 72) u106 106),Z787,Z787⟩,⟨(R Z1763 u106 106),Z5988,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,Z7066,Z2673,Z2673⟩,⟨Z3773,(R Z7696 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R Z4954 u91 91),Z1127,Z1127⟩,⟨Z2038,Z6388,Z2038,Z2038⟩,⟨(R Z2889 u88 88),(R Z7323 u35 35),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4392 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1359,(R Z5313 u20 20),Z1359,Z1359⟩,⟨(R u109 Z2319 109),Z6684,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R (R Z7455 u35 35) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4745 u8 8) u72 72),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1553,(R Z5593 u91 91),Z1553,Z1553⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,⟨Z3574,(R (R Z7577 u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4839 u8 8) u72 72) u91 91),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,Z6064,Z1847,Z1847⟩,⟨Z2742,Z7087,Z2742,Z2742⟩,⟨Z3827,(R Z7732 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4204,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,(R Z4983 u103 103),Z1172,Z1172⟩,⟨(R u45 Z2090 45),(R Z6456 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2961 60),(R Z7362 u35 35),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4476 u91 91),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 Z1420 60),(R (R Z5353 u20 20) u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2382,Z6748,Z2382,Z2382⟩,⟨Z3372,(R Z7484 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z594,(R (R Z4780 u8 8) u72 72),Z594,Z594⟩,⟨Z1614,(R (R Z5661 u91 91) u126 126),Z1614,Z1614⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R Z7629 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z936,(R (R Z4859 u8 8) u72 72),Z936,Z936⟩,⟨Z1867,Z6148,Z1867,Z1867⟩,⟨Z2783,Z7148,Z2783,Z2783⟩,⟨Z3876,(R Z7762 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,(R Z4258 u20 20),Z141,Z141⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5040 u106 106) u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u108 Z2217 108),Z6528,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7396 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z480 u14 14),Z4556,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1468 29),(R Z5444 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6778 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3470,(R Z7509 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4801 u8 8) u72 72) u91 91),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5766 u103 103) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6971 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R Z7664 u88 88),Z3719,Z3719⟩⟩,⟨⟨Z1018,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1018,Z1018⟩,⟨Z1949,Z6240,Z1949,Z1949⟩,⟨Z2820,(R Z7203 u88 88),Z2820,Z2820⟩,⟨(R (R Z3984 u8 8) u72 72),(R Z7791 u35 35),(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z7842 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z4935 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z6332 u80 80),Z1975,Z1975⟩,⟨(R Z2865 u64 64),Z7278,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4334,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R Z5253 u91 91),Z1344,Z1344⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z6620,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7441 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z534,(R Z4716 u126 126),Z534,Z534⟩,⟨(R u29 Z1501 29),Z5542,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R Z6820 u35 35) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,Z7544,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),Z6008,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u124 124),(R Z7071 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3794,(R (R Z7704 u35 35) u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z4960,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2056 u8 8),(R Z6404 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u49 Z2895 49),(R Z7331 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4422 u91 91),Z300,Z300⟩,⟨Z1370,(R Z5318 u20 20),Z1370,Z1370⟩,⟨(R u109 Z2325 109),(R Z6700 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7462 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z566,(R (R (R Z4768 u8 8) u20 20) u72 72),Z566,Z566⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5606 u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6850 u35 35),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z7600 u35 35),Z3591,Z3591⟩⟩,⟨⟨Z921,(R (R (R Z4843 u8 8) u72 72) u91 91),Z921,Z921⟩,⟨Z1851,Z6084,Z1851,Z1851⟩,⟨Z2750,Z7093,Z2750,Z2750⟩,⟨Z3858,(R Z7738 u35 35),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4212,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1192,(R Z4992 u91 91),Z1192,Z1192⟩,⟨(R Z2133 u106 106),(R Z6476 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7373,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4488 u91 91) u106 106),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u60 Z1429 60),(R Z5364 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R Z6755 u35 35),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3382,(R (R Z7488 u64 64) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u91 91),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1629 u64 64),(R Z5668 u91 91),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2558 113),(R Z6877 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,(R Z7635 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4863 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1906 109),Z6172,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z7168,Z2787,Z2787⟩,⟨Z3880,(R Z7770 u35 35),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4273 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1278,(R Z5049 u126 126),Z1278,Z1278⟩,⟨(R u108 Z2222 108),Z6548,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7403 u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z488,Z4576,Z488,Z488⟩,⟨(R u29 Z1473 29),(R Z5457 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2466 108),(R Z6783 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3489,Z7514,Z3489,Z3489⟩⟩,⟨⟨Z733,(R (R (R Z4805 u8 8) u72 72) u103 103),Z733,Z733⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5797 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7008 u35 35) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,(R (R Z7677 u64 64) u88 88),Z3737,Z3737⟩⟩,⟨⟨Z1025,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1025,Z1025⟩,⟨Z1956,Z6256,Z1956,Z1956⟩,⟨(R (R Z2837 u103 103) u127 127),Z7222,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨(R (R Z3991 u8 8) u72 72),(R (R Z7796 u35 35) u64 64),(R (R Z3991 u8 8) u72 72),(R (R Z3991 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3998 u8 8) u72 72),Z7808,(R u1 Z13 1)⟩,⟨(R Z1036 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1963,Z6280,Z1963,Z1963⟩,⟨Z2843,(R Z7247 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z181,(R (R Z4288 u20 20) u106 106),Z181,Z181⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2233,(R Z6568 u64 64),Z2233,Z2233⟩,⟨(R u60 Z3067 60),(R Z7412 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4614 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1485 93),(R (R Z5492 u106 106) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),(R Z6791 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3498,(R Z7531 u35 35),Z3498,Z3498⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z4811 u8 8) u72 72) u126 126),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1736,(R (R Z5848 u106 106) u126 126),Z1736,Z1736⟩,⟨(R u60 Z2645 60),(R Z7035 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3760,(R (R Z7684 u64 64) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4024 u8 8) u72 72) u106 106),Z7849,(R u65 Z34 65)⟩,⟨Z1107,(R (R Z4944 u20 20) u103 103),Z1107,Z1107⟩,⟨Z2001,Z6352,Z2001,Z2001⟩,⟨Z2872,(R Z7302 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z244 u77 77),(R Z4362 u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7447 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4738 u8 8) u72 72),Z543,Z543⟩,⟨(R u29 Z1509 29),(R Z5561 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R Z6830 u35 35),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,Z7559,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1830,(R Z6028 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z7080 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3811,Z7710,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R Z4971 u103 103),Z1154,Z1154⟩,⟨(R Z2077 u103 103),Z6428,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2946,Z7350,Z2946,Z2946⟩⟩,⟨⟨(R Z321 u8 8),Z4434,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1384,(R Z5336 u20 20),Z1384,Z1384⟩,⟨(R u45 Z2332 45),Z6726,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3341,(R Z7475 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z573,(R (R Z4773 u8 8) u72 72),Z573,Z573⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5618 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,Z7609,Z3618,Z3618⟩⟩,⟨⟨Z926,(R (R Z4850 u8 8) u72 72),Z926,Z926⟩,⟨(R u108 Z1858 108),Z6108,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2763,(R Z7116 u88 88),Z2763,Z2763⟩,⟨Z3863,Z7745,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4226 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z5012,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2160 u44 44),Z6496,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7386,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R Z5378 u20 20),Z1456,Z1456⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6764 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3424,(R Z7500 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5693 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z6931 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,(R Z7644 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z981,(R (R Z4870 u8 8) u72 72),Z981,Z981⟩,⟨Z1930,(R Z6200 u35 35),Z1930,Z1930⟩,⟨Z2797,Z7180,Z2797,Z2797⟩,⟨Z3885,(R (R Z7775 u35 35) u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u8 8) u72 72),Z7813,(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),Z4922,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1968,(R Z6296 u80 80),Z1968,Z1968⟩,⟨Z2850,(R Z7257 u35 35),Z2850,Z2850⟩⟩,⟨⟨(R Z189 u72 72),Z4315,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1323,(R Z5223 u91 91),Z1323,Z1323⟩,⟨(R u108 Z2275 108),(R Z6588 u35 35),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z518,(R Z4652 u106 106),Z518,Z518⟩,⟨(R u93 Z1490 93),(R Z5523 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z6798,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,(R Z7536 u35 35),Z3505,Z3505⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4816 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1760 u106 106),Z5976,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z7063,Z2666,Z2666⟩,⟨Z3765,Z7689,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4030 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,(R (R Z4950 u20 20) u126 126),Z1116,Z1116⟩,⟨Z2033,(R Z6368 u35 35),Z2033,Z2033⟩,⟨Z2880,(R Z7311 u35 35),Z2880,Z2880⟩⟩,⟨⟨(R Z270 u8 8),(R Z4375 u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1356,(R (R Z5290 u103 103) u126 126),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7451 u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4742 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1531 93),(R Z5582 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R Z6838 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R Z7570 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z902,(R (R Z4834 u8 8) u72 72),Z902,Z902⟩,⟨(R (R Z1843 u35 35) u44 44),Z6052,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2731,Z7084,Z2731,Z2731⟩,⟨Z3821,(R Z7729 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z4977 u126 126),Z1161,Z1161⟩,⟨(R (R Z2081 u72 72) u103 103),Z6444,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u60 Z2957 60),Z7357,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4462 u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1416,(R (R Z5345 u20 20) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2357 109),Z6743,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3355,(R Z7480 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z582,(R (R (R Z4777 u8 8) u72 72) u106 106),Z582,Z582⟩,⟨(R u93 Z1593 93),(R Z5654 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z6862 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R Z7622 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z932,(R (R Z4854 u8 8) u72 72),Z932,Z932⟩,⟨(R u108 Z1862 108),Z6132,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2776,(R Z7136 u64 64),Z2776,Z2776⟩,⟨Z3873,Z7757,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4248 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,(R Z5032 u103 103),Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z6516,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7391 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4546 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5421,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6774,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3463,(R Z7504 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u126 126),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5753 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6948,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,(R (R (R Z7659 u35 35) u64 64) u88 88),Z3715,Z3715⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R u63 Z2807 63),(R Z7197 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨(R (R Z3976 u8 8) u72 72),(R Z7788 u35 35),(R (R Z3976 u8 8) u72 72),(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u8 8) u72 72),Z7835,(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z4930 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R (R Z6316 u35 35) u80 80),Z1972,Z1972⟩,⟨Z2859,Z7269,Z2859,Z2859⟩⟩,⟨⟨(R Z193 u72 72),Z4328,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1335,(R Z5249 u91 91),Z1335,Z1335⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z6608,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7432 u80 80) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z529,(R Z4686 u126 126),Z529,Z529⟩,⟨(R u93 Z1497 93),(R Z5527 u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6813,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7541,Z3528,Z3528⟩⟩,⟨⟨Z796,(R (R Z4820 u8 8) u72 72),Z796,Z796⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R Z2675 u124 124),(R Z7068 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3774,(R Z7697 u35 35),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4036 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨Z2041,Z6392,Z2041,Z2041⟩,⟨(R Z2890 u88 88),Z7324,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z291 78),Z4402,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1363,(R Z5314 u20 20),Z1363,Z1363⟩,⟨(R u109 Z2320 109),(R Z6688 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R Z7457 u35 35) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4746 u8 8) u72 72),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1554 29),Z5598,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6846,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,Z7580,Z3575,Z3575⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4840 u8 8) u72 72) u91 91),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1848,(R Z6068 u35 35),Z1848,Z1848⟩,⟨Z2743,Z7089,Z2743,Z2743⟩,⟨Z3829,(R Z7733 u35 35),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4206 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1174,(R Z4984 u106 106),Z1174,Z1174⟩,⟨(R u109 Z2121 109),(R (R Z6460 u35 35) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R Z7368 u35 35),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4480 u91 91),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u60 Z1423 60),(R (R Z5357 u20 20) u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2383 45),(R Z6749 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,(R (R Z7485 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1620,(R Z5663 u91 91),Z1620,Z1620⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,Z7630,Z3656,Z3656⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1873 45),Z6152,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2784 u126 126),Z7149,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3877,(R Z7765 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z150,(R Z4262 u20 20),Z150,Z150⟩,⟨(R (R Z1226 u8 8) u20 20),Z5043,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u108 Z2218 108),(R Z6532 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z7397 u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z483,(R Z4564 u106 106),Z483,Z483⟩,⟨(R u29 Z1469 29),(R Z5445 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2459 u64 64),(R Z6779 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3471,(R Z7510 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4802 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6974 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,(R Z7665 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z1019,(R (R (R (R Z4881 u8 8) u72 72) u103 103) u126 126),Z1019,Z1019⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7206 u35 35),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨(R (R (R Z3986 u8 8) u20 20) u72 72),(R (R Z7793 u35 35) u64 64),(R (R (R Z3986 u8 8) u20 20) u72 72),(R (R (R Z3986 u8 8) u20 20) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4019 u8 8) u72 72) u103 103),Z7844,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z4938 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R Z6336 u80 80),Z1976,Z1976⟩,⟨Z2867,(R Z7282 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z226 65),Z4336,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R (R Z5256 u91 91) u126 126),Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z6624,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 Z3229 63),(R Z7442 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z536,(R (R Z4734 u8 8) u72 72),Z536,Z536⟩,⟨(R u29 Z1502 29),(R Z5544 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R Z6821 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R Z7545 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4826 u8 8) u72 72) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),Z6012,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2679 u124 124),(R (R Z7073 u35 35) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3795,Z7706,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z4962,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,Z6408,Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R Z7335 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z314,(R Z4424 u91 91),Z314,Z314⟩,⟨Z1374,(R Z5323 u20 20),Z1374,Z1374⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6701,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3331,(R Z7463 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z567,(R (R Z4769 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1564 29),(R Z5610 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6851 u35 35),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R Z7601 u35 35),Z3596,Z3596⟩⟩,⟨⟨Z922,(R (R (R Z4844 u8 8) u72 72) u91 91),Z922,Z922⟩,⟨(R u108 Z1852 108),Z6088,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2752,Z7099,Z2752,Z2752⟩,⟨Z3859,(R Z7739 u35 35),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z4995 u91 91) u106 106),Z1193,Z1193⟩,⟨Z2156,(R Z6480 u88 88),Z2156,Z2156⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7374,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4492 u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1432 60),(R Z5373 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6756,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3388,(R Z7489 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z605,(R (R (R Z4788 u8 8) u20 20) u72 72),Z605,Z605⟩,⟨(R Z1630 u64 64),(R (R Z5670 u91 91) u126 126),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2574,(R Z6880 u64 64),Z2574,Z2574⟩,⟨Z3684,(R Z7638 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z962,(R (R Z4864 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1920 u103 103),Z6180,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2789 63),(R Z7169 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨Z3881,(R Z7771 u35 35),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4274 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),(R Z5052 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2223 108),Z6552,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z7408 u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4592 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1475 29),Z5464,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2467 108),(R (R Z6784 u35 35) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩,⟨⟨Z747,(R (R (R Z4806 u8 8) u72 72) u106 106),Z747,Z747⟩,⟨Z1712,(R (R Z5800 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z7011,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,(R Z7679 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1029,(R (R (R (R Z4887 u8 8) u72 72) u106 106) u126 126),Z1029,Z1029⟩,⟨Z1957,(R Z6260 u35 35),Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7227 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨(R (R Z3992 u8 8) u72 72),Z7803,(R (R Z3992 u8 8) u72 72),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
