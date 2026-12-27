import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 15570108496) (lf 57349)) (node (lf 1351843) (lf 918828891647868972) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 9298122900026426048596) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 135250333057104) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355835527) (lf 116557896908867) (lf 7305739406784581795878) (lf 13355835527)) (node (lf 59926403915789) (lf 7896071238244798824472) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 1130534357749841932) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 1062924286098276360) (lf 7449927759) (lf 7449927759))) (node (node (lf 711647915559436422) (lf 138549404860456) (lf 8560262136579375169606) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 9298113863140357341214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 11007123492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436585126035516) (lf 1153029266276384782) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10671546515) (lf 1135019267223158860) (lf 10671546515) (lf 10671546515)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 108862053597232) (lf 1024093) (lf 1024093)) (node (lf 3522847) (lf 972859988790345750) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204359) (lf 3309923) (lf 17181769832) (lf 1204359)) (node (lf 1026915284114751620) (lf 12886081600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504854511682) (lf 747682759421771784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907717) (lf 918841536568459288) (lf 1062950674377408560) (lf 9731907717)) (node (lf 61026184060967) (lf 117657945423896) (lf 61026184060967) (lf 61026184060967)) (node (lf 184724396580942) (lf 891797947900542990) (lf 184724396580942) (lf 184724396580942)) (node (lf 16309182643) (lf 1153049057083326472) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 864790088797028392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 15973179502) (lf 5973401685) (lf 5973401685)) (node (lf 141304157438144) (lf 134150351650836) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945329673) (lf 963886881576763476) (lf 48929945329673) (lf 48929945329673)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 6375989279) (lf 17181925424) (lf 6375989279) (lf 6375989279)) (node (lf 3211569) (lf 17181212708) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 31339370061863) (lf 711652309242986520) (lf 31339370061863) (lf 31339370061863)) (node (lf 15637979273) (lf 1130533257969762312) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 878296495940796446) (lf 1108004263508508720) (lf 5167489035)) (node (lf 1071961176664260774) (lf 7822194193255813709854) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 137998641790996) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 1098955282677366796) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3556941829) (lf 954862087988478004) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974287270054) (lf 1135019264605519912) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272277) (lf 1044925283906158628) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 9002893894868871446548) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 8265105214304626065460) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 891820488761327684) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 15570108464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 9076680879959936892964) (lf 1006706695)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 85221546786828) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 8707601867903835865096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401540) (lf 1135014319085289502) (lf 8707908139066776682552) (lf 918828891648401540)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 1130538756333289492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815065) (lf 9530114062) (lf 7986815065) (lf 7986815065))) (node (node (lf 954862087250813060) (lf 12886237248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 972868789379727398) (lf 1826971) (lf 1826971)) (node (lf 3227927) (lf 130851950936086) (lf 3227927) (lf 3227927))) (node (node (lf 52228882882575) (lf 810734804009386014) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 1044943975603830854) (lf 1990891) (lf 1990891)) (node (lf 3178833) (lf 118760409858116) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 16509747280) (lf 155655)) (node (lf 1351717) (lf 918829991159496750) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 123159664394326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241445) (lf 1071975468972752984) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 138548129792067) (lf 8560172046994641551398) (lf 1122313)) (node (lf 130303739125925) (lf 918817892102406168) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 1130538755796418572) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 7231952413996934955016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 1071975465952673872) (lf 783713206178758790)) (node (lf 134702591025331) (lf 9298167906335885885470) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 12349300792) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 675621313334919188) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171532423) (lf 116561319460942) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 138550008840236) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 118757658394672) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 91270471270436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3309929) (lf 134156391448686) (lf 1335435)) (node (lf 10846892702916925472774) (lf 1135019265948090444) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503909063) (lf 828747552714588168) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 1108016360619688046) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 954852741401444376) (lf 107757508788272) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 138548666662936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 9395634188) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 12080021544) (lf 12416606375) (lf 12416606375)) (node (lf 5973401625) (lf 2097307) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1024061) (lf 138550143057966) (lf 1024061) (lf 1024061)) (node (lf 14967038111) (lf 1130512370469748792) (lf 14967038111) (lf 14967038111)) (node (lf 3195187) (lf 11140726822) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 972867685371478052) (lf 9463472261)) (node (lf 57728185999399) (lf 86871619387416) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556637982856) (lf 1130537656016338952) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 918821190502998046) (lf 1108016358136594480) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 7084333437505344225310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 891797948303196180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 1062926485121794060) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516071190675) (lf 1008913530995081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989973884518550) (lf 963886874261880872) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1008925627905638552) (lf 1130537657895387172) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227913) (lf 9003056024455457079316) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850667656) (lf 16912449603) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 1044942876092203076) (lf 876645) (lf 876645)) (node (lf 3227973) (lf 2097200) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 107212585435160) (lf 9003056033251550101540) (lf 1543626759)) (node (lf 11745452171) (lf 783709903281045528) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 882790748511567884) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 6789149491433807593480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750407) (lf 98966985670696) (lf 9003074058645175894072) (lf 25840603750407)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 130851414065166) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836387863) (lf 1135014321366990912) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532881048) (lf 105564659515436) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056395) (lf 1062940781927301158) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 7305658333195195957270) (lf 3490073) (lf 3490073))) (node (node (lf 1288081174635470862) (lf 954849992085504030) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 140750441922748) (lf 117661435084876) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130534361642156102) (lf 1990819) (lf 1990819)) (node (lf 3277139) (lf 134153572876356) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 130856380121176) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1135002773273673774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295867589) (lf 698134917183275016) (lf 14295867589) (lf 14295867589)) (node (lf 16443547845) (lf 1130533264412213352) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188972292462395396) (lf 783709901133471768) (lf 8560262118987189125158) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 954846689524039704) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 738675560569667598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407344877742) (lf 8707691939896383438856) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 94568939372588) (lf 1099005860212703312) (lf 79724123619464)) (node (lf 134702859493557) (lf 94563234840616) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 16845946950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 101165002326036) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1253401) (lf 639011) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 7822338317239982850094) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 129752774836272) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 108862657576996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 17181868148) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 14228258900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564253893) (lf 891797947497889800) (lf 14564253893) (lf 14564253893)) (node (lf 15638257863) (lf 630578719991365640) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 1044943972181000240) (lf 11476770955)) (node (lf 96218744414351) (lf 1008893184392364062) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1107970730014720014) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 9395896332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677893651) (lf 11677319203) (lf 1677893651) (lf 1677893651)) (node (lf 12819308695) (lf 963875879145439272) (lf 12819308695) (lf 12819308695)) (node (lf 6510288921) (lf 90170355744804) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 1062930883168043028) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 14362001443) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 105565196386356) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 1044936279022436408) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391803) (lf 130853024677926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 1098968476816900132) (lf 10000375941)) (node (lf 57727649128485) (lf 954846689523728408) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 698136016963354636) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 129751499767816) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 954852741804097566) (lf 9076689898154307928120) (lf 112709673787525)) (node (lf 35737416605737) (lf 95668115193886) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 972862741596012564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 9002677718788222386190) (lf 974935) (lf 974935))) (node (node (lf 117108257235077) (lf 1135006073083625524) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 14362001448) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 828753601303609382) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 10066722838) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 783709907710230552) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 963875879145553984) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130534361507938372) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 118759604551736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 13087408168) (lf 882796790993518630) (lf 4764917767)) (node (lf 26941055131685) (lf 7084360455804573614104) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 85221547048972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413930598572) (lf 8707610875103090622472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365067) (lf 13086867496) (lf 972885277557784644) (lf 87420906365067)) (node (lf 64324987412517) (lf 7896125284738862252062) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1130511268676403222) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 6125057700878335901710) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 87421443301523) (lf 963882481382768716) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 7896125292435443646508) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1098969578946330662) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 7969822184643240591382) (lf 3473693) (lf 3473693))) (node (node (lf 999886538786652302) (lf 95667175669800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 14227767374) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 138003205521488) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 118760544075846) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 129757942218856) (lf 1204357)) (node (lf 125906229502117) (lf 954862086713409588) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 698140414741495816) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1108013062084804712) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 864774695835664408) (lf 882806686598234160) (lf 84122371432583)) (node (lf 1062952877763674252) (lf 7896161310237346398232) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 137998239137806) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 972852292208951304) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 963877534184423468) (lf 9003074076237361938520) (lf 1204243)) (node (lf 134702859460757) (lf 864786790262095912) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 16846094424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 118757188632596) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31337759301641) (lf 138551552344142) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 963865983540903982) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 134150821412912) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 129753378816036) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 26940786663461) (lf 6420178589958019465240) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564253833) (lf 972862740790706184) (lf 14564253833) (lf 14564253833)) (node (lf 16040911015) (lf 666607517010395144) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 1134996726496591896) (lf 130849266335792) (lf 13624500363)) (node (lf 131404458746023) (lf 6641602572536254922782) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972369477) (lf 738675560972320788) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 135249326424076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3556974613) (lf 1135002771931029550) (lf 3556974613) (lf 3556974613)) (node (lf 16577405079) (lf 954875276826345512) (lf 16577405079) (lf 16577405079)) (node (lf 119311441764505) (lf 882795697320525860) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 1135024762163740739) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 12080234548) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 1130534360702631992) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 13153894448) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 31339370061833) (lf 6420241640352802766872) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 10403020812) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 738665108900970504) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918813498284261508) (lf 10603749406) (lf 8560262128882793775160) (lf 918813498284261508)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 1071941933398343700) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259798) (lf 9529851918) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 954846693886673028) (lf 105558351306816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 7527055302971760164908) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 10066984982) (lf 3244303) (lf 3244303))) (node (node (lf 156136825651212) (lf 954846693550620696) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047702576) (lf 116561118134336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 135252279214136) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 107215269789760) (lf 1044926379994775590) (lf 11208302727)) (node (lf 33538393350181) (lf 98966247473176) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1130531059214909452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 882780298319101960) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938927759) (lf 117660831105064) (lf 8707836088069808390212) (lf 96217938927759)) (node (lf 64325255864341) (lf 954849988058923038) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 78070694674446) (lf 2056435) (lf 2056435))) (node (node (lf 118208171548823) (lf 1008918479804039244) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 7896161321232462676012) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 101165472088112) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 7969876227838769135638) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 9664315432) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1135030259721961550) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 130852286480464) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 134153707094086) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 15838576720) (lf 90117)) (node (lf 1368227) (lf 94567664304172) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 138005219033168) (lf 15906709733) (lf 15906709733))) (node (node (lf 11208417415) (lf 116561319952468) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1098963530625744908) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1071931485487235080) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 138551552344104) (lf 9076843028238220197958) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 8265105202209998159902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 11141341222) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088509751603462204) (lf 972855590743834638) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118208171532435) (lf 1135019269370642508) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 9298122878036193493036) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 138001997414448) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1107967979624726550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3178857) (lf 130857722298476) (lf 1335431)) (node (lf 1026919682161262724) (lf 112159850348620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664488512300269574) (lf 1130494775062216712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927751) (lf 1130537662727225452) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778629) (lf 83568118489112) (lf 1071957873766367280) (lf 10268778629)) (node (lf 61026184060943) (lf 9298122867041077215256) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580940) (lf 1130512367651176462) (lf 184724396580940) (lf 184724396580940)) (node (lf 9224480056519836713138) (lf 666609713886167052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 918833285130780712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 16846323828) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248813248) (lf 135249863294996) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846101) (lf 1008922877850550356) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 882806692436803640) (lf 778271) (lf 778271)) (node (lf 3244337) (lf 11140464678) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 1153012775078117412) (lf 2483200005)) (node (lf 26940786663433) (lf 7822131139562495524888) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143113) (lf 1071941932593037320) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 9127198728) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 810737553727979550) (lf 1062977062656868400) (lf 5167489029)) (node (lf 1071952929991475342) (lf 8264916051025648255006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 828747553519894548) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 7969876222341210996748) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704425477) (lf 963869287243235380) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974287270038) (lf 117653516173352) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622493337) (lf 1062939682415673380) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 15033983072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 117659824472116) (lf 516127) (lf 516127)) (node (lf 140752589668568) (lf 1130512371275055172) (lf 140752589668568) (lf 140752589668568)) (node (lf 3547567) (lf 15838576688) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 11745468587) (lf 94568200896536) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 137998104920076) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 94568939094056) (lf 8781695115361749106744) (lf 1171471)) (node (lf 1466515) (lf 864777995108745246) (lf 1466515) (lf 1466515)) (node (lf 8117540287063797563540) (lf 10403102742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 118756785979406) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 98967589650476) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 135249997512726) (lf 3277079) (lf 3277079))) (node (node (lf 1288063580368977934) (lf 864777999537930270) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115624304824) (lf 138551351017536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315)) (node (lf 3211601) (lf 127556503011396) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 2097232) (lf 548871)) (node (lf 29140078370853) (lf 95667175931950) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 9298167937122211463254) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 1130534362850115672) (lf 16443613413) (lf 16443613413))) (node (node (lf 22541666164743) (lf 734173610880778264) (lf 8560181054193896308774) (lf 22541666164743)) (node (lf 130303739125901) (lf 7896125281440327368728) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 698139315632504846) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407344877742) (lf 7305739390291907379208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724190736521) (lf 918828887084204067) (lf 1098997064119550032) (lf 79724190736521)) (node (lf 134702322573477) (lf 138549069316126) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 13154607172) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 90169885884436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429708439) (lf 117653516173379) (lf 14429708439) (lf 14429708439)) (node (lf 2056371) (lf 98967723868206) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 138003205521456) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 11006246948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3342697) (lf 135255903092846) (lf 1597579)) (node (lf 10847144907794660253730) (lf 116557896908878) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14430036103) (lf 1130504670667014152) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 954846689523949592) (lf 1044942872669356080) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 810734797835272222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 8389566549) (lf 101164465455116) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 14161436819) (lf 14161436819)) (node (lf 12416606359) (lf 1135006070465789992) (lf 12416606359) (lf 12416606359)) (node (lf 6510288981) (lf 2097403) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 882786895388868628) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252196339615170568) (lf 1135023665269669972) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559221) (lf 864790089736650804) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340830) (lf 101165472284728) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391797) (lf 118758396592166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 1044925280483147812) (lf 10000343173)) (node (lf 57727112241161) (lf 810731499300388888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874094915720) (lf 1107970729612066824) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040960235) (lf 9127460872) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 918841536971112478) (lf 140753863868464) (lf 112709673787531)) (node (lf 26941189365801) (lf 7527055295275178770462) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 1130512368053829652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8707836057283482812428) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 12080021539) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 14227767336) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1107975678689460260) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 1153055654958497812) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850651272) (lf 16913031292) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564847) (lf 918839882334961728) (lf 1564847) (lf 1564847)) (node (lf 827427) (lf 1130531062973005892) (lf 827427) (lf 827427)) (node (lf 3260741) (lf 107764488110136) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 86871082819614) (lf 1153049058962374692) (lf 2617368583)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1130511268005314572) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 7305658325498614562824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 105564055535656) (lf 9076897063737167347768) (lf 43432789794823)) (node (lf 31339638579237) (lf 9298023791147809767454) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 85222217875478) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852466233) (lf 134149948997646) (lf 7852466233) (lf 7852466233))) (node (node (lf 47830433718279) (lf 112161125417036) (lf 47830433718279) (lf 47830433718279)) (node (lf 516157) (lf 9298023798844391161900) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 972859988790083606) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777367054) (lf 10604380190) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441922744) (lf 123158993305676) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1098987171132375110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293523) (lf 135253084520516) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 134154915053656) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 864790094165835828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 698136016694919176) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 1071984265065775208) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061028098481635332) (lf 810737553325326360) (lf 9003056034351061729318) (lf 9740061028098481635332)) (node (lf 846771849111306380) (lf 963853888912998424) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 747682759824424974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8781478916191355863048) (lf 1990771) (lf 1990771))) (node (node (lf 9731948684) (lf 107213927071788) (lf 1071986461069115472) (lf 9731948684)) (node (lf 101716973625493) (lf 1008900880973791272) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1269840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 107762072190996) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 13745439023113) (lf 639043) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 7896125293534955274286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 138004547862576) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 11006509092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3309933) (lf 17181884534) (lf 1089541)) (node (lf 11745419399) (lf 14362476630) (lf 11745419399) (lf 11745419399)) (node (lf 15637995717) (lf 1130512367248523272) (lf 15637995717) (lf 15637995717)) (node (lf 15638257831) (lf 639585917098639368) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 10200834072) (lf 118753162035248) (lf 13624254603)) (node (lf 131403384971431) (lf 10603528222) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 698140415546802196) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 127552744914956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3556941843) (lf 11678277678) (lf 3556941843) (lf 3556941843)) (node (lf 16577454265) (lf 1008911876090232872) (lf 16577454265) (lf 16577454265)) (node (lf 12691792317210438565912) (lf 137999715532836) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3285391) (lf 1071938082557001748) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091061) (lf 9298023803242437673012) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 1130531062167699512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 135251071254566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 140748494602276) (lf 11074117765)) (node (lf 31338833158153) (lf 963853888912687128) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 698139315498287116) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 130851011411976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 954849988058832926) (lf 972878680488017976) (lf 112711552868493)) (node (lf 1369121227842879528) (lf 7084360459103108497438) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 119311307530437) (lf 1044920335634071572) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 1153002877996924942) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 15033172008) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 1130504672680280102) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 101165136543766) (lf 3244301) (lf 3244301))) (node (node (lf 156134677839884) (lf 810731505474502680) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806208975238779568176) (lf 12885540928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1098986071620747332) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 127555697705016) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 94567664214060) (lf 891803990382477350) (lf 4765048839)) (node (lf 26941055131661) (lf 810731501045317656) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 972862741059141644) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1067481769849749676) (lf 8781397851398063046664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387275) (lf 116559171977256) (lf 1098986069003206724) (lf 96216999387275)) (node (lf 64324987412501) (lf 8265060166213724373022) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 891797948437413910) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 738668407435853838) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10268893331) (lf 963882476215304259) (lf 10268893331) (lf 10268893331)) (node (lf 1414164371881738282) (lf 112161729380396) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 9076626829067826954262) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459926) (lf 98965710602280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 1008923970718318670) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 127553751547984) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 127556637229126) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 130857453863016) (lf 1335429)) (node (lf 125905692565637) (lf 12080775220) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 10402988040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 878307490654584856) (lf 891813885987192880) (lf 9731907719)) (node (lf 1062952877763625100) (lf 8265096191712208519192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791076940) (lf 828747553117241358) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662547) (lf 1071931485487497224) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 9076897081329353392216) (lf 1543675923)) (node (lf 134702322458773) (lf 918829986595848232) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 15570526312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 127553281785876) (lf 17249042656) (lf 17249042656))) (node (node (lf 48929945346057) (lf 963886874261880867) (lf 48929945346057) (lf 48929945346057)) (node (lf 532541) (lf 11677581358) (lf 532541) (lf 532541)) (node (lf 778327) (lf 138005084799024) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 130852890460196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 15637995657) (lf 1130522262853320712) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 82472499068936) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 134148203872304) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 747682760227078164) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 17181016076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704458261) (lf 1135014320159031342) (lf 5704458261) (lf 5704458261)) (node (lf 12013854871) (lf 963882476215304232) (lf 12013854871) (lf 12013854871)) (node (lf 15101272279) (lf 891802896575283236) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 828743700665794580) (lf 3416479) (lf 3416479))) (node (node (lf 119307280490633) (lf 1135024766928781398) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 1135006070466002996) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 1130537659237564472) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 13288128560) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 8781478931584518651940) (lf 13221798021)) (node (lf 57728186064937) (lf 7527046284777389129752) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 6789140484234552836104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 13087522846) (lf 8707836081472738623544) (lf 7527046280383705464964)) (node (lf 11289920812058490978322) (lf 8264952079822667284510) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307415701) (lf 1130534358286712852) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913385) (lf 101164599672846) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087250813074) (lf 107215269249088) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543145) (lf 783720898397323308) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 118757322850326) (lf 3277077) (lf 3277077))) (node (node (lf 1279072875734794252) (lf 10201727000) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187619047669808) (lf 9298113881832055013440) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 108862053679174) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 17181376568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 112163273441356) (lf 1071947978161651750) (lf 13355786375)) (node (lf 26941055082509) (lf 7527136356769936703512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 1062934733606715404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 74772159791112) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 123156241842216) (lf 9076770969544670511172) (lf 96217938911371)) (node (lf 64324987297813) (lf 10603839518) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1071941933532561430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 1044913185855242254) (lf 2056427) (lf 2056427))) (node (node (lf 10268893319) (lf 13690830883) (lf 10268893319) (lf 10268893319)) (node (lf 1548443) (lf 8265096202707324796972) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 138001057775664) (lf 761941) (lf 761941)) (node (lf 3440927) (lf 9076680872263355498518) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 1179688) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 16912449614) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 138004682096720) (lf 7315693605) (lf 7315693605)) (node (lf 3408215) (lf 135253218738246) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 15972810832) (lf 286725)) (node (lf 1400995) (lf 11543904300) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 9298167936022699835476) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1130531064315183192) (lf 16443580645) (lf 16443580645))) (node (node (lf 13355901063) (lf 123158389719136) (lf 8781478932684030279718) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 105563317338136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 1130537656284774412) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 1098953083654111240) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206245908618) (lf 783720904101576748) (lf 1044953867785797712) (lf 783713206245908618)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1269808) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224719085) (lf 1153051256509267982) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 116559171977294) (lf 14429642899) (lf 14429642899)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 10402529328) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 8560262110191096102934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3211625) (lf 135255768875116) (lf 1597575)) (node (lf 8412526040113556504708) (lf 954875280852942924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 85221278351368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927719) (lf 1099009161364930670) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 83568118751256) (lf 1098979471933243440) (lf 10268844169)) (node (lf 61026049810447) (lf 123155503644696) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 85221681266702) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 666609716033650700) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 954862082686615592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 16510050422) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 17181081620) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846089) (lf 14228414548) (lf 48932092846089) (lf 48932092846089)) (node (lf 499757) (lf 123156980039726) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 101166210285606) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 828752495148138532) (lf 4630683653)) (node (lf 57727649128487) (lf 7895918115857467949080) (lf 57727649128487) (lf 57727649128487)) (node (lf 127557845958852) (lf 1130534357481406472) (lf 127557845958852) (lf 127557845958852)) (node (lf 1621353597059760168) (lf 101164197019656) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5167751181) (lf 810734798842003486) (lf 1099005860212703280) (lf 5167751181)) (node (lf 1071961176664260750) (lf 94568603549726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1153029266142167052) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704687637) (lf 963869282075697204) (lf 5704687637) (lf 5704687637)) (node (lf 1107986675349635222) (lf 639016) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564368537) (lf 1071946881670430756) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 972858889278717972) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 1135030264486920288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581247) (lf 123157382692916) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 107762542051396) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178821) (lf 15972810800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 8560262117887677497380) (lf 2617319431)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 828747552983023628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1153011673687425032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750411) (lf 107213926793256) (lf 9003056044246666379320) (lf 25840603750411)) (node (lf 1990835) (lf 7822284265248361283614) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834406036) (lf 738675561106538518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986683961) (lf 127552879132686) (lf 7986683961) (lf 7986683961))) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 17181098006) (lf 3408153) (lf 3408153))) (node (node (lf 1288081172555022350) (lf 918821195066474526) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1153027620231151800) (lf 13690847308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283)) (node (lf 3244369) (lf 129755526299716) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 127557845188696) (lf 155659)) (node (lf 88253503491431971867082756) (lf 954858788178526254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 1130537661385048152) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061028098481635332) (lf 711652308504789016) (lf 972868784883367974) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 112160387203096) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330887) (lf 698140415144149006) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040935598) (lf 828737103596027912) (lf 16040935598) (lf 16040935598))) (node (node (lf 79724123619464) (lf 918828892922937388) (lf 1108004263508508752) (lf 79724123619464)) (node (lf 103916265447589) (lf 783720896249823272) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 16845930564) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 91269397528596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642887) (lf 117660831105102) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 105564793733166) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 127553751547952) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 101166076067876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3178861) (lf 17181818990) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1179726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777927) (lf 882790748243132424) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1130538762775740532) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 954870333587488792) (lf 108857020432432) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 864777994169024542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 107761535320076) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 963865983540813870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405107) (lf 105558351282216) (lf 16577405107) (lf 16577405107)) (node (lf 53332287332377) (lf 747687708499165220) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 81369229557780) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988168) (lf 1135023667417153620) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 138001057972280) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 127554489745446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 1062939679261065252) (lf 11074084997)) (node (lf 31339370061861) (lf 864774695634141208) (lf 31339370061861) (lf 31339370061861)) (node (lf 127557845958792) (lf 1130538755527983112) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906726091) (lf 118756383326216) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 86866653634590) (lf 9002893914660080746552) (lf 112711552835723)) (node (lf 35737416622125) (lf 783713201815928862) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974708232082422267924) (lf 85222083919892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974963) (lf 1153051256375050252) (lf 974963) (lf 974963))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 1135023662652096552) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 91269867372582) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 90170020102166) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 711652313672171544) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 112163071557696) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 1130533261996294212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 108863999754296) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 107212988088350) (lf 1153055656032239652) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 891797947766325260) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 747672310303211528) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 112163272884264) (lf 7969885260326791331908) (lf 43433863667727)) (node (lf 31339638579221) (lf 918821190637289502) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 828747553654112278) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 135249460641806) (lf 7047159865) (lf 7047159865))) (node (node (lf 47830836371475) (lf 112163272900684) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 918828887218683948) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1071947981182058534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 140747555078166) (lf 3391773) (lf 3391773))) (node (node (lf 105014031999119) (lf 1134993977180651550) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 138552156323916) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (node (lf 3342675) (lf 17181474884) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 135254426697816) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 918833289694380084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758931077) (lf 698139315229851656) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 1130534363923857512) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188972293469052934) (lf 878300893584719896) (lf 1153049059096592422) (lf 1188972293469052934)) (node (lf 1062952877763674276) (lf 10201186328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 1130494775464869902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 1153022668803866632) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948680) (lf 954857689941966892) (lf 9003056061838852423768) (lf 9731948680)) (node (lf 134702591025317) (lf 11543085096) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 2056272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 108861583835156) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301653) (lf 1597518) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 112161863598126) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 130852286480432) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 118758262374436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3342701) (lf 747687701318516772) (lf 872488965)) (node (lf 15503581351) (lf 15033565280) (lf 15503581351) (lf 15503581351)) (node (lf 13356277897) (lf 85221278613512) (lf 13356277897) (lf 13356277897)) (node (lf 16577847527) (lf 6789041405042750504968) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 10939990040) (lf 127550328799280) (lf 11476787339)) (node (lf 131403384971407) (lf 1134993975837786142) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 10403086356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 129751768203276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704425491) (lf 11677491246) (lf 5704425491) (lf 5704425491)) (node (lf 12416508055) (lf 12885426216) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509781) (lf 828752501791981604) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 1098959680723877908) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 14362894422) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 918833285265195060) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 1130533261190987832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 17181229094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7231952429390097743908) (lf 13221601413)) (node (lf 57728185999397) (lf 1008889885857480728) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 1130484879725854732) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 135249057988616) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 963857187447791646) (lf 1044936275599687736) (lf 112711552835717)) (node (lf 1369129474381430828) (lf 7527082316872943042590) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530389) (lf 1130531059751780372) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 90169483231246) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283269) (lf 918839888039215168) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639465) (lf 1135030259721961512) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 107762206408726) (lf 3293453) (lf 3293453))) (node (node (lf 156136825323532) (lf 918817896531591192) (lf 156136825323532) (lf 156136825323532)) (node (lf 11806208975238779568176) (lf 1135012667535769664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 130854232637496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 107214061830190) (lf 91264834207782) (lf 9597689991)) (node (lf 24741897609229) (lf 7896017195049270280216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130522263121756172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135037413930401964) (lf 9002758780282980319240) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365063) (lf 116561319460904) (lf 1107993268392165444) (lf 87420906365063)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 747675606690611214) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 87421443301511) (lf 963882483530252364) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 963864884029276204) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1107976778201088038) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 7305793441184017317910) (lf 3522845) (lf 3522845))) (node (node (lf 999903581552459918) (lf 105562780467240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 14362001486) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 138004279394384) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 129755660517446) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 134155988795496) (lf 1597573)) (node (lf 810742502000967812) (lf 918839886764146752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 140754334580840) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 918823944382414872) (lf 101160438923312) (lf 10268778631)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076940) (lf 882790748645785614) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662515) (lf 140746615816200) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 9076897090125446414440) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 95662746484776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 16846225512) (lf 1777753) (lf 1777753)) (node (lf 17249042624) (lf 129752305074196) (lf 17249042624) (lf 17249042624))) (node (node (lf 48932092846103) (lf 963886879429279828) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389140541) (lf 1135002771931119662) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 135250333057072) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 134151425392676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638143173) (lf 1044920334828765192) (lf 15638143173) (lf 15638143173)) (node (lf 16577781927) (lf 675614716265152520) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 89620801191966) (lf 135247849717808) (lf 1155085)) (node (lf 131404458745999) (lf 7527046288075924013086) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 1130494775867523092) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46730922074117) (lf 878307492533633076) (lf 46730922074117) (lf 46730922074117)) (node (lf 16577257623) (lf 1008918473160097832) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509721) (lf 1130512369127571492) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 8560117993903508357140) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007061) (lf 15033172003) (lf 119309428007061) (lf 119309428007061)) (node (lf 532543) (lf 8265096207105371308084) (lf 532543) (lf 532543)) (node (lf 123709958095064) (lf 1130538758749208632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440961) (lf 655408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 9002839860469435924516) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 774702704026288152) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 747682759690207244) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 7305649318299359805448) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891648401546) (lf 1134996726899245086) (lf 9002983986652628320312) (lf 918828891648401546)) (node (lf 1482931) (lf 98966650126366) (lf 1482931) (lf 1482931)) (node (lf 134704738771093) (lf 1098963531162615828) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913369) (lf 107761669537806) (lf 7986913369) (lf 7986913369))) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 95669054717996) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 91269867634726) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 127553416003606) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 86871082598430) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 117660629778496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 138001997496390) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 108864805060676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134610055) (lf 9664315459) (lf 1098969576328527910) (lf 10134610055)) (node (lf 59926672416805) (lf 864774696573861912) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139655) (lf 1130533258238197772) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 972852292208689160) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911367) (lf 1335336) (lf 972886377069412422) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 1134993975838097438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 1130534358420930582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 140747018207246) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879239) (lf 13690830915) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 107762541953072) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 891795194960723990) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 810742500590780460) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 8265105231896812109908) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 134150821412944) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 17181491270) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 16375513168) (lf 90119)) (node (lf 1466531) (lf 864786795630952494) (lf 1466531) (lf 1466531)) (node (lf 11953940565911115702338) (lf 138552693194836) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241477) (lf 1130533263338471512) (lf 15638241477) (lf 15638241477))) (node (node (lf 13356032135) (lf 1179683) (lf 1153022670817132582) (lf 13356032135)) (node (lf 95119232770189) (lf 9298023787849274884120) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 1107970729880502284) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040935654) (lf 140746615554056) (lf 16040935654) (lf 16040935654))) (node (node (lf 783713206245908614) (lf 878297596391964716) (lf 1062968266563715152) (lf 783713206245908614)) (node (lf 101716973740181) (lf 123155906297886) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 2056240) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 82473304375316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671546503) (lf 116553870327875) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 16844980272) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 9076843001849941131286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3228009) (lf 17181802604) (lf 1204363)) (node (lf 1368103) (lf 13691387980) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 137997836484616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1130537662861443182) (lf 7986798663) (lf 7986798663))) (node (node (lf 684626317392527492) (lf 107212584894488) (lf 140749836845104) (lf 684626317392527492)) (node (lf 61026049777679) (lf 9298167903037351002136) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 1044920335231418382) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566579) (lf 91268860657676) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013723795) (lf 864786790262095907) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1008905279020367912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 16846340214) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 738671705970737172) (lf 3162371) (lf 3162371))) (node (node (lf 10330428896601853558792) (lf 14227767363) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375)) (node (lf 3326257) (lf 107763280150566) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 882795691481890852) (lf 4630814725)) (node (lf 31338833174537) (lf 8264852997332330070040) (lf 31338833174537) (lf 31338833174537)) (node (lf 118760544960648) (lf 1098963530357309448) (lf 118760544960648) (lf 118760544960648)) (node (lf 15638249700) (lf 107761266884616) (lf 15638249700) (lf 15638249700))) (node (node (lf 9887797121270128132100) (lf 864777994370547742) (lf 140753058463792) (lf 9887797121270128132100)) (node (lf 1071961176664227982) (lf 9297933719155262193694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 882790749048438804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 972854491232206860) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 963877534721294388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287171734) (lf 138546787237928) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272217) (lf 1098968479434702884) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 1098959680724140052) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 16912769148) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 138001863278660) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 16509747248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 112163272884259) (lf 8707908128071660404772) (lf 4764803079)) (node (lf 15772000427) (lf 7527055291976643887128) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 747672308155727880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 95668450738216) (lf 9076843020541638803512) (lf 43432789794827)) (node (lf 16308920467) (lf 7896071241543333707806) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 747682760361295894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597337) (lf 129751902421006) (lf 7852597337) (lf 7852597337))) (node (node (lf 17044108140551) (lf 1135012667535654947) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 7822284272944942678060) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 7231862349700968775702) (lf 3424537) (lf 3424537))) (node (node (lf 1288081174635470870) (lf 86871082909726) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1153027620231151800) (lf 116561923440716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1071965573368102982) (lf 1990851) (lf 1990851)) (node (lf 3293521) (lf 130855037943876) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 129756868477016) (lf 548875)) (node (lf 88255274414894044227608610) (lf 11678122030) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 138553498501216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1130538760896692312) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188963496369373188) (lf 107212584583192) (lf 1107976775717748774) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 9298077831044803428376) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 10403037198) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040902830) (lf 8560117987306438590472) (lf 16040902830) (lf 16040902830))) (node (node (lf 79724123619464) (lf 918841537910636588) (lf 1062977062656868432) (lf 79724123619464)) (node (lf 103916265447573) (lf 918828887084204072) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 13288824902) (lf 135804653068487) (lf 135804653068487)) (node (lf 9335178535360133824700) (lf 9932505108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7895918115861830975622) (lf 123158389325902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 138004279394352) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 107763145932836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3195245) (lf 135256305746036) (lf 1597587)) (node (lf 10847144904496058220550) (lf 138548129792078) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 140754334695542) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 963853888912908312) (lf 972886377069330480) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 963857187447570462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309215443) (lf 1098963530759962638) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 108861046964236) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 954868679756480552) (lf 12819308711) (lf 12819308711)) (node (lf 5973385241) (lf 1130494776941264932) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 1044916484390125588) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560971784) (lf 1008923977362178134) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 1130522266074546232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 129753513033766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 1071946878650023972) (lf 13221568645)) (node (lf 26940786647049) (lf 918817891967893528) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557845942408) (lf 140747891343368) (lf 127557845942408) (lf 127557845942408)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 107212987547678) (lf 7969885253729721565240) (lf 95117487743109)) (node (lf 35737416622121) (lf 8264925058224903012382) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726246480931749908) (lf 137998642053140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974951) (lf 81373390077966) (lf 974951) (lf 974951))) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 1008923970718318632) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558297154291384394) (lf 137999849750566) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3326217) (lf 91269531746326) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 83572547715096) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 954868679756595264) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1071964473856475204) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 12348686392) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 10939924520) (lf 828753594659766310) (lf 2617434119)) (node (lf 1417261) (lf 9297942723055982067736) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130512367516958732) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 7969741112153366380552) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961593105863866925062) (lf 10939383848) (lf 9076689904751377694788) (lf 9961593105863866925062)) (node (lf 29140480991253) (lf 7822338308443889827870) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 882790749182656534) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825560) (lf 17181032462) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10256777027746147745798) (lf 954875284275494988) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 7305739397988488773654) (lf 3440925) (lf 3440925))) (node (node (lf 855771350710796430) (lf 94567664025640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 963886874261880910) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1130538759688732742) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 13288210502) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 17181638744) (lf 1138821)) (node (lf 99517413499013) (lf 98965710815284) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 1130484879457419272) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455))) (node (node (lf 1188972293469052932) (lf 864774695634100248) (lf 1153055656166457382) (lf 1188972293469052932)) (node (lf 1062944631225090188) (lf 1134990677303214104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 85221681004558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896979) (lf 882780299124572168) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731932296) (lf 963864889196724268) (lf 9076843038133824847960) (lf 9731932296)) (node (lf 134702591025301) (lf 1135001672419213352) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 14496784472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 9932767252) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346069) (lf 138546787237955) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 954858784151945262) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 138004682096688) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 127554355527716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 1035923583015338118) (lf 16912613500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143175) (lf 137997836746760) (lf 15638143175) (lf 15638143175)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 13087473688) (lf 129749620490288) (lf 13624270987)) (node (lf 105015105872015) (lf 6420241643651337650206) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 16845537300) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 130851279847436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677893637) (lf 13087653934) (lf 1677893637) (lf 1677893637)) (node (lf 16577405095) (lf 112155421147176) (lf 16577405095) (lf 16577405095)) (node (lf 14564384981) (lf 1130504672546062372) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 140747420860436) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507017) (lf 1135024764781297750) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 1071957876786708536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 12348489776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 8560118002699601379364) (lf 11074183301)) (node (lf 57727112224777) (lf 10200875032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 698140415009931276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 17180983304) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774698310208405636) (lf 1008913529518686238) (lf 1098979471933440056) (lf 774698310208405636)) (node (lf 1369129474381430824) (lf 810734799580200990) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510599237781) (lf 1130533258775068692) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 91268994875406) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 105558351282211) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 16912449576) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 108861718052886) (lf 3162383) (lf 3162383))) (node (node (lf 156136825651220) (lf 83572548026392) (lf 156136825651220) (lf 156136825651220)) (node (lf 1441187619047702584) (lf 7896161332227578953792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1107993270875504708) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 134152767569976) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 105562780491840) (lf 972868784883105830) (lf 10134560903)) (node (lf 59926403964941) (lf 8264952076524132401176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 1044920335097200652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 1153012773199069192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387271) (lf 117658683621416) (lf 140750642348100) (lf 96216999387271)) (node (lf 64325255864357) (lf 9298077834343338311710) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 85222218137622) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072827) (lf 828740400520232974) (lf 2072827) (lf 2072827))) (node (node (lf 10671562903) (lf 1008918477656555596) (lf 10671562903) (lf 10671562903)) (node (lf 1548467) (lf 11543363628) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1130538757541249062) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 882787995705966614) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140077751713934) (lf 112159850332200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 15033172046) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 138004547862608) (lf 7852630117) (lf 7852630117)) (node (lf 3539285) (lf 130855172161606) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 135255500439656) (lf 1138823)) (node (lf 1026919682631049378) (lf 105562780581952) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834057990151) (lf 1130493675550572552) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 918817891968114712) (lf 1044936275599491120) (lf 84122371432581)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 184723389923404) (lf 1130511268139532302) (lf 184723389923404) (lf 184723389923404)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 11544059948) (lf 1153055660864077932) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 11677319208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 15838961772) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157438144) (lf 130851816718356) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759285257) (lf 963886874261880899) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 778319) (lf 138005219033136) (lf 778319) (lf 778319)) (node (lf 3178801) (lf 135250937036836) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 57727112241189) (lf 7526983234382605828120) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564237449) (lf 1130531058946473992) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020005387) (lf 107212987236382) (lf 1044953867785797680) (lf 3020005387)) (node (lf 855780147877691534) (lf 774706002561171486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 85222083657748) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 76971183046668) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 98961281540148) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096216887446) (lf 13690830888) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384921) (lf 972867689868099620) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 9002839851673342902292) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 15033720928) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 140754334187576) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 14496235568) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3441023) (lf 8560172045895129923620) (lf 1105927)) (node (lf 57728185999369) (lf 7822194189957278826520) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 7969732104954111623176) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 1134993975838007326) (lf 9076770962947600744504) (lf 918828891447050372)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 1130537656821645332) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 108861181181966) (lf 7986913337) (lf 7986913337))) (node (node (lf 954862087049461892) (lf 12885426211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825541145) (lf 7084360466799689891884) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 137999850012710) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 129752439291926) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 774706006990356510) (lf 34636696838159) (lf 34636696838159)) (node (lf 141300197744825) (lf 9298122889031309770816) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1130522267014070342) (lf 1892515) (lf 1892515)) (node (lf 3457359) (lf 13153992772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 13087408206) (lf 140748628820006) (lf 11208351879)) (node (lf 59926672416781) (lf 7822284261949826400280) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232238784583) (lf 1071941932861472780) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449960495) (lf 1044909887320358920) (lf 7449960495) (lf 7449960495))) (node (node (lf 6420178585566483398790) (lf 1597480) (lf 1107994367903793222) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 116558836432926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1098963531296833558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585662906428) (lf 7969822180245194080270) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14429659287) (lf 13691805772) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 138001863180336) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 8560181045397803286550) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 864785696119324716) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 117661971955796) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 138005084799056) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 14496235600) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p35247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8e30f806f045d0c9e41d876286470c9c1bb8322a4f744c40f352798b062ece2d285bc96cb05e42d4851496bf2d945d983a716bd2d961ce839707322d9293bd2771e2206847e85277833e069478c5275a4ea49dc7cb82531fa549de12b825f1f1949d67278e4504aa38fa939c20100a60872938c3bb0b2e47aa538c35f06b629c2937d26f1e323f440ca8f5aa4df49bc788819d1e0d49be0d181971ea51b2609081568d8b160c2a085bc8cf31b242e986c48ceb19e42e886748f3720fc3cd526d8e3a170a935c615044949a63258688a4cf02bc06b41f586f60dd42d381f4a4cb161c38e526386660cb41c9526187960cfa92fc121031d20ae3db882a842307e401f828104214976090815c81b702bc06d525b8dee1c7a92cc66d0e35495e1e391bc8b8b0fe42c185850835170e2e285510b851ed61b987c30f69495619c8512a4a7169c2de5251815e0362927c4ab0d4549360578100a4970c1c0ab4265840a09940184dfd8db637f2912c067244949263168686a48f0f1c1f15245853a1a2a921c0230bd5446e315842587e61092875d0eb0dd21b9c86f50eba1d61bb488d52418c6e1a1a91fc3f300e6109a91ec2dd072548ee36f86dd21b148e610186390bd548de11792358d1a1d12919c1290a0612d2918c63900f208da917c29d020d48b604887858f0a48ae42587468f4721043d152298c8a08b4909c68d10451f9e40787e68f3f21243cf4859a42621640485227a4161f82912c3f3084a488e04887d18fa2216642487448fdf216442d87eea443366c36d8d9ea43f37fc36d8e02a43b098c15f521b8d56337a90cc6ad0d562c9290bc4c710a61fce42387f2a42b402436d90068d3f17ac37c869f0ad9484e0fd878f045d48463168646a41f07e48ce8214a41b1504392484f87720f5239dc84f0e76204c2d8484590a61bc439ec73d1089102e1f8840a88430fcc210520b90921f42904d20924163eb411c8f96a41709441228f88a4133e2c7e0823f1f45481e2ac856b08e547f60fc821093eb273c1ae89f486130c2430587050e36460c8fe469b8df21a6a8fec5410d810c2630587050ce219bc38e871b075a16148fe85bd0516157c2b081072306450c8b886c306120e4a902cd251a2e1b8468d520387e217cc2055201a01240043708ffea3ff098c1c951fd8e3a0eb40839183228645c413186c3062a0a4a34dc69b0ad947ee17a85f50086084a8fcc6bd0e1507de090815881c305e42d481f681bb037400b80e090370f3440d51eba3d616c28fbc589082211ca8fac3bf01da07a28f9c6b90d6617aa8f8c6d10e2147be1d3865b0e0147b62d991eb87b247a640a88170f7d07ce0e681f28e5b16c426181d68e1b163438641618dee1c2c38686990c1617aa0adc15b003205821f6c201009a184c18a822287d70fb41ba83ea8e57004c396872aa3cf16cc8f2c71523c744bc4084767908e1d9a8f0c5f50421477e1a1851505ba12a40af51dd8c0a191a8edc2e5072547662c48476a3af0b741a051d5804e063a8e9c3f90402016c01851d1895215b2235c60d08d6106a8e7c263052520de4248836a39b32b4655856c8f9b203c3e651cb90961e123c6c0570636057239cc7390f1902ee0e880ba900320ec40051c38c6e18fc1604777a3861dda8e4c67b0589471e39f877ca28f20442d947dfa28e1f7a8e2c64b0d0d470e42d8810a383052c0a88030a37f178436151bd84c60b128ddc58909c546e631d842f87f610ba3adc3fb0c7e10ba399c7330eb546de3e4875390821d4a3adc75b028d1f7642d87dca36b20ec3ad4831908220c28d9c6990d8146c62c28472a35f161c1d991ad8dee1c328d5c84b0f8d46a600580010bf2197c205883110821f228d3c8110ff3216c3fc51a58eda204a39fc73f0fbd1e664288798a34744ec40951a18ff2216c42647ff902e1ffa8cfc73d0ff946763e6880f0f15466e2c68478a3330eb48b451978f5a211c3b751958f8e212c4125193839a074408051918d5a0e8c37f518f8c9619c28c6c7ad108e214a8c5c6350d0d462613182c0a30f461c37386e91fa1461e7e986eb201946167eb90130dda40728c1c5db0bc21a1a8c0c5cf0ba21a1a8bfc3dd10a945f60ec8701017a19548b4517b82aa106427551798e2645de897884ca2eb21748b9d13b22c145c61d683e2a2c30e848b0516f86ce44aa8b6c349070e0b228b5c205040e0e4a8b3d16707ad45a61318298a2cf1dcc38a51658dee0ed4336870ea2c71b7436d900ca2c3160435686fea2bf452c1eb515d8f761db6428876ca2b7452c1ea47ab90a21eaa8acc3fd07fe15b28abc521094a132a8aac4a509fd454e0eb86ff025e1a94272515185ba453e13183b1072545362c081d6a29744ec3dd51498b021bfa40dc1cd02ee07ca347c7830d1b21243c741078d1a17643474105820a007c08347c190ca0f543a1c7430f811ca6394881b0b99451e41f8860855b1c5415688610f3b20fc3ce51458b461c528a1c3c70e3945060908030a27f07340fa513d8952139289dc851109d44e60f491378f7244d642d8776a26707a4898c8630eff205c3bf512f90b62162896c0bd053144ae1d583e2a2530ec414a512787b21dce42c885b0f711d060ec83dd8e821dca1edc3dd06d60f6a892c5750736075a891c5970776079a2dbc45308e116d62db854b0b694486329838d0ad9) (ReplayFast.packedGroup 6 0x8ba7b3cf67067241829a7c58508e14d36909822ea6970534096528180824a029a4c5fd08194d1e8ca8406a68b08bc94bd297084d4d0e14f822ca6830dd41a4472f8e5e03ba99fc55d0b814cf61e481eea677096c7c553398c5e4aa282bca1706a2287a81ec2e3025940de81e9057206e091482253378b8e102a397c7590e5d4cd6271856308e54cce2ae85bca6631f943e447818f02153a997c5a703e14cb6055872aa657115405d4d3d9a7634f42b6516d879645b2994c45f08154c9e20585c708494c3e8ca92bea427484c95f5303a57e17cc02288252356103297dc61d08494bc6035829f0c3e08b2965c7e710514afe2f98644a54b1874212922709414a8694b92a6a50b09cc176c2ed06e54a0622f9202a4970c6427051f1a3e2446a91dd3250c560a7c8f85237a3064c2a914c3cd241b169c89f51f98c5a47128f8c7d90f2e08b281ed1f12096090481e51f18492096c81a51e18c7208da8c3d1b5002546160cb92caa2f718a442c472d8aea1cb2890d15925f5216e305920c90a3091c91b484b8c3e48a2424c5ef261d211e0e693028a0b18d428248418c464a82184c64b061120fe37d91209077461c8c2482180c24bc240fc0652549205e1fc9284902b01cc95f480f87e64a02406c1232495202e36d923a901307e48f048078dee47e23e1c59b23e1103e2c4917a841f07e4107421583f20852106c1f90419084e0fc8212880f0fc4203440987e21022118c3f1081d07ee0fd8230845307ec114442787e6109a116c1fb045908ae0fd822a88470fcc21147818f861e023bac7c30ee91fa640b87e88feb205c40a47b7902e1fd23b4c8170ed11cde3db87368f4f1edc3d3474f8f6e1d3a3d4c80f0f511cd640787348faf203c3eb4755901e1d523edc83f0fb51eb642387ac8f6321443d8437390a20dca3f5c85b0fd51cc641d87308fcb21043f242db90960b6a3a8c84b0ea11c9e42487268b9b20842e64805903e17322a7c80d0a9d200e403854e8fdb20242a747eb9006153a3f4c80b0a9d1ec6402854e894f1fb425347a98fd6129a398c7e9094d0dce3d8837285b71ea416d40138e62004a397c72f00251c9e39380128e6b1cd400947378e6e004a947c7050c164a3a992c62b00e6120c21244eb80da13aa991c53524f14a9e03992a6a4d70804935524f8df2493a108c5fb042148ce1ff9232a23701cc88d40e1839a0382386c6f70e1947d62d091f4a3f709548fd5321878e45c2235c3f908d504b60e7812c8d471be4351426d840a09b211bc203046d115e1fe8456844b080411242238402088a10fc201043d0886100822088370fe420d46538df6194a385c6f70e1512d61ff84b4843b080410e41f1839a07c20f7c1cd03dd1c3e37b870ea2930ea48a451658b1a4592778c06d00e63bc298fc38707020d0298ec0310bba08da98dc17100614c660788030a5331724342429b82424a6214bc29706f20a6a98bc12f03894c5603d842e8f67153c1b987b3101548a61229228a627192c3375311879645423d9c8170f6548c6101923105660ae4986415d85d205723cbc7b70f2d4c3e12d8644a61b0ca41c9530b8c6a1b62914c1fb054248a2984d2130c894c1e0138102a3cf16548f35305814e005c0815303879a07ba980d2930c891fc642887f0a5070fc42f99282a5ff45741e952f387e64bca97ec0850eb54bee34d856d025212d297cc0870eb5141628286d8881b0fc4206422f83f608ba950c1fb09d60a9c95052f780b200c297ac0370342024a979c4f1084d4a460fd92908ffb153c3fe8847100d4bc630f92a4a5df0204217478f8be61864322476390921e3c3b152b78d32184495b52ed8d324bae31e86d8a5d301640fb482b8e9e20ac32252e790561d3a972c7c70125143e08d819702dd1436287850c8e9b1d34169880f0f49135626a856ca5c71624272400d801a03ba417c84b105d1d5e42487569073210441c52e184fe17e423192c88f3f1e7c16952df82124b7614e82d28f5f216c3d78372a54b07ec12192a4812f180c04b44eb8c46123c21244e789ce154c27552db8c0a484296cc42525af03bc3ac87d4a5ab1814969c62f0c8d4b461c382be8f3f1e7c3c752cf86f20afa966c3c5067e0ddc1f152cb808a130408d840d02de1f143aec8490eb90c1e187830707254b26324865ea58f0c5c0ad52c58bba177c01852c386560e4a960c29d02054afe1f99281254e4a5e94b87d688db11b4233856c8a1b14342b652bd80ce4a7295dc7050e392076425881d0b994836382920d0d814ae63eb8685101e20f295bc4df062e1b1a04bc64b0ce5025604a8001012d4ad61508684a5670fc401d840ca56318b4345528da51a19ba957c76d0ef148ae13583928f8f48ac3e352ad80764a2a955c1fb0c5208ba954c6990db14a9e0fd862b045d48de0fd8199246e0252952c29f04594a8e14e8108a5431f5c94b822ca53f01440fb529d87e6189c2778426a53746ac3e95299862e057294bc80f0f294a562ae84708a0b178434845038a0a140c2b65293a416208a948c2a104594a3e338928d8bc21b02945c3f10bfa12fc20645198e120e4a28bc5170ab61462944c539250f12a428a52858d3218442f5528389821032940c62709f2109a1a3c80f0e990d161a2837f068d49fe024810b01b547ee0fc91fa8ec707ec3b1475990821d6293ec015031d)) (q (ReplayFast.packedGroup 6 0x1c6438591ad0c164fd433954af8e3246b2a19c3ab2865211636888452291472607191c8a95b183c10f54a9a95245fc0ed54298b0650a2344c6350d1152ae10f86130c1e1c3aa54c65b0afa1c0a8f7c57d23dd0dc61b8827105fd13fe252852109fd529e2d285c0a94b1fcc26554a384664982a50c09f022d527e1de94798b3651e2a4ec6a52291526e3689499877a1c4a427c34d109d525e1e29378a92b215ca1f54938b3a44bca48c3c328f145e62ce83c30da245e4a1f548f8b0a16f2a46c0cf019200c2a45c2dd06415226069866d28d1456e8ad86fea90f452c38054858ac611daa41c5870e1552060698116a8ff20743e9547d895a04b2a3dc23d20f11fde3ba87f6a8f31b443895477909a4642a3ac5a101da07aaa39c29328e3183c111546f8752160432a8700a8db0eb4a1946f18d5e1bc2a35c6a5064151a69998476a8cf0ea4380546582a60c82a31c07f006150762e9941ca8c301d4084545f8fea16baa2ec0d30531516e2bc9190a8b30c5c33c51c7a38e124aa2bc5a7103551561d79432a85b0f3ca1654538a4a16d2a28c3c322661c4aa27c59f08a21f7aa26c0bd0caa0a62a25c6830e2951260a28f4aa88f04e40eb5445968a1a0c58f47df8e2a1f7c2495443864a0e1c14a54418af21aac37f543f8d564522a1ed1770dfd50ee37894398e7a217aa1bc4a50e2e50d63f48862898f1fcc2635433878e0fa2a18c3c705890bc62ad84e0850b0bc414254298b4a50a2a17c14503b550b607c920ca857150c2c185bea85314d42df542781f20b123ffc7ff10c55096309821ea847214c39e86f4a8430e8c8c8813910aa0f740eb541f88ae15b23b2c76d0ec950762f0866ea8370f14895c3612255506602b821ca82f058c3658342a82b182410f541381da2c7a1f3c3c506ca0f9a7b4c06300ca019c7b4541180ca18ac04987d1084d503e30093aea81b06c492f49cd93ae274407689cca8171824a04c04d0441501e030808ca80b067c9d6878501294f0e02393c3233a4a2aa01d34d0e89450603e9140a80318ac11653ffa45a4eba3c6c4dd0f194ff601c922d27c54fee30f93f98bea191297ac31302b54a0e01b92f50f8e4a0a9fbc11713ed4d262629348a3c301fc8f053f58bc21b1a0dec1bd02b54fce3ca834701214fc63c28212a793015c9e4415d8c0205729f7c5a9227d4fb63049210a7d7185402d9388a7d34c4411b53e780ae184c18d8222a7cb2a5424c8aa4a7c717d49d753e18c2a016c20d53df878a45ba9eec7bb07ad4f6e30e803927b317d441553d78bc2174436353d58bea18649c893aea7a700d49e8c061012120ae41580908f131e2410953cf88b2102a980c1a501291fb630c84812601036e300840b23fa116413780da8fb7016c9c54465881a102c2bb84a508ca1f6c3f653cd84f60b4a948c62525214f2e13d80c6a79318249e3c31304454f0e17b93c2a78b180420553c38bfe084a994c60126514f06311803509024892329c4530ca54efe16e83428f131e240a353bd8c4a019415393bb81224ee691a822ca76f020c9c553b58c7e08da9d8c62300ce00d424093b108494ece03084eb27631f44047428d861a0a32980d30108494e4e9c9840aa63301d408580af26314ebe01f827b23f94eb602282f585ea084a9d5c7f310054ea63098222a74f0b741e58342a74b0ec48b453a381a611d29d0c15322794e7e026807927154e763048220a723472c9c852a589064a929cdc55b0b794e660238601272a0bd49cbc7cf0e72084a9cac4c108194e4e8d59391904a19129c6c25127190a36146821ca71f12644eb538d8c0247f48ce840ca71718cc3049389846e088c9888220a70f18541115385875a0f8c1c08298a7071854110538180ee06d4053537f809a08728dad1cb04251e268da8788a6fb0d2c0e2537b808e17d432288252356472c20591fd08b209bc93f415d808e103410984b702b9484e30f921288f7187c125822c88eb11d42aa847aa3e318ac03982a1090247c29aec04526b94c6631580730d1a4b04116530f82424c6492f51e18576478226bd30f2501135626b84d4a5e701c49794f679ece3b529bcc36507c54dde145864f01610f961e283e4a6eb010422f9326a6e316c43d88812a64f127c3f187e12356482c993536f80da13ac15192d6a6d318f411b536184d617aa7b3cf671f264da49b783371f3e4d8422186331f2a1b749b85361890601b419b8f9f0c4e10943e991ab1f2e4d8436d8f951f3a10fc0df8f8f0be64a942d68549096e137420680451e154dce3688a92a6df3d9c7c6936f088618cc7ca86eb26e347747ce536f9f1a3e5c37186e91f3e4bb47ce536d89be106a9b5c5d90cdd02c6058826ca6d34da47c85361a6c23e5a9b4cf6700f21d6a9b0d3610dc20cdc7cf536784824a9a9b2c5310a4a2a827b3ced51f123e4c7b38f8b00da4c943ec87970c560a7c0fd535fa6624a028dbc5f90156010413f80c7236e102a7b3cf891ece10ec7c85047a30248427b3cf671f2a10e47c84f67a6c24d7c9048f970c3e3d9c82392f10d1a208c95f8f8ea6c7117490153619f2e1bb47c6535f886a3e429aec4c108114d6e3018646a6b3183420d5357862e13829aac7eb0ed54d4e31b842ea47701ac91d50478c3e411c95f876310454d46411934d8d1a4a9a909d21325e13d9e30f806b0dc24d347b350618d1a) (q (ReplayFast.packedGroup 6 0xdec1c682990ad615841c185590712159c41f865f0582084425e824f04ba09643aa82d51a8a384c3498db68eab0e242b38c5b18ee3194349c6090c660cdc8d442d58ab215ac46085610ace20fc1c683830cbe0b0410884bd049e097412c875508f20b14019801b003a0dec14c86931a36542c2b0856705aa368c6e08335066e1d6c21b851485ab09fc0e68abd0bf24b8441982d510691a4e34994fb1b911a4e31183f304fe192431987a71a6a368c30485f925c2118c2f5882d12161a4c39447a78c660e242b38335066e1e9c30491a98bd6087c35147a78ac210742b3851b1a7233946a5846309f22dc23aac05b00b2316c6a08cb91ad210cc69d93b11f2512f6108838d0706197c16085610ace23041bd82991a4246a4608827f097a1004a8e8251049a30f46148335066e30646258433087a30c42898c3509f212045ba44bda352304413f837b071a0a6446083830cbe0b1469080330ad615640e68479185a17e49708463106620d455e82d58eaa1f343d382310af6038c14e80c705aa2db405683bb073616840f487790eda1ec425e81d6a3530dec1c68299118215ac2ac804f009a11e463d950b16e508461c6865f053a23041bd8299235200cca8a82111822013c0268c6918f6316c2fc9522aa4b472c3d0421184fe0b4c3d0882f23964b84108951daa3a016c0278c1caa3b30b40268d38aa2b15ac2ac8c7f188609fc02784792a2a373a8d4c38d0706197c160829d118200cc8d48c7b2a3a17eca91d1fd2a431e1c3d182d2a3530e341c1865f0582230402b829d006646a40e881cf23a6548404851a983a2073c8e991a9012a54863a3874923561e8c169827f18d217e4a85840aa353018c03381d1039e474c0e681912a4246a40c79523066a33240cf8da6aa47018c8d483352a4614240cf81a519a146a63248c57235233baa91c64918ca368c8d4c27f08c646a2a90c06319b233ec0cf83351b6d547663d8c5b1a8a0b4c3d087a5105e0d1c9708d3900b232e404a8d69833e064c69a833519c9197e6b4865f1a01350e2cb94d096b3016465c4b0d983a541c12e82370c66350232fc65f1ad22c34a83824f04a208dc3198c3c961b2c346b48d2118f608443c387a32a3e07440e68109191d2c3632f8d691a4231ec62d8c11049e0dec1c6829903a207346a18b0c8cbf31642ac856b1182013c23c837b071a0a646b48d210c9231ec5ac951d0bf608443c388312a16197aa8fc2a305a554760278d392a2b118c5874b59809e2d64a8a8d3896b3013c128823916b2118c6e494f91aa9543e08491cc9ad335a469054f98c6608da6b4c5590ad607440e791d308f22304026837b071a0a64324950f18d230442fc8d6918ba08dc30b863318ee0974a7c4d69848635a2a87c27f2a1e54562318b5996b21a0c5b6550f84fe30b4a878d55046e18cc6e4825d1629543e1508243161953ee23185f91c3f4b844198d918f9a102a6b4c1d1039a0a843128065045a1e4c41c8685021231442428c7091830dec1c682992a22543c1bd838d0532073c1c181d11b22545463d88c10582080c4908030918331ec0e781d1120e230470f82a11ad24c76101931c9183241c0e881cd0212073c0e8951b040600c41fc88c09a870a8c0848c5098f7350ca7d8c7aaa2b3644a87837b071a0a642b581cf070615640e8847907f200c410182c12a32546c4838d432a2a31ea6a1c27b04fe350aa8dd51b05460a7c6b6551b8ad615842ac856719260a848e6551983a207340844d91aa1e0dec1c682990ad6073c1c1855903a207346c88c611b2a34c4a8c828108f20fe401882030582353448382a70212325aa8ccd31050224342308d84aa2f355414f8c9caa2b31746288c5b053e09f44835511839e0744a88551384723e4a9ddc1d1039a042414e93baaa23088410085d50061543e0e781d12a1a00c4a81c5dd2a0554362ef85e50d0d243e1dd83d6921b073c0e8890d121e00c2a85d50b08c21174634550b98e2118c6e248c1839a244c48788c101da32742318c50aa1354142209507aa0e08e41278c20aa0f34b41218c1caa0b541412882451a5954166a082391ac9540e2f18686aa0309449c88808a9ff019c9ff54fd84fa2482483c1cf03a2241c4828030a9f709f462d54f983a2073c8e98c69009a015c6088c5326061914262882919060d1c3098095033e087c63241e582d20792403c58b0766201aa7bc63f010e4faa10fc315043d53d606281d8a9e70ffc1fd8512a9e315d4a2354ef8306062401854ed8b2a15d43d854eb895214dc27142c786360b1aa74c2690589539e1fc83fd08e1539635a86bb0bd5538e1e685a9031607caa70c5db0b9e1b1aa6fc44f088e18c421754dd879a05dc0f741f18b5205e40f854db8b5205e40f954d9879a061c0f754d7a34a16c2a6ad1a50b65534e2b1855d0a2953460f494cf8eee16c2a66c0e30225532e3268456a993129429184caa31b463418142c78c260892161c2c707020b0aa63c0bd021d52462ce9490a98b4c7c160417d82fa0722378c71328720d4437854c38da213faa60c7730e2542962d2853d0b7941168529425208952be2c394aea97f1ac418054bd896204b21f3c3af0e320f9aa5dc3af235952e61d7871907d15296a528852a28b0f0c8a254b78e360faaa5ac39f04160d5418154b38c1e0882a35c12f28d552c61e3916ea7eb) (ReplayFast.packedGroup 6 0xc48d58057042e102466181451645087e01a8d0503f254ec40f8cd10c0615ac0e7855903a209bc13d8b0d0e8e1d143a491ab24161f942e593f723a611cc04b81d1039e474ca8880571c4a127c2408da71b82332410f93491bd538966e792df1b6e4d2410f8e24a7ef15ac2b085590ace34f469a80671c120cd419b8ce5101e352a704c0672a0e503a2e5cb0d0e8a482c3a38d0504f609bc01a81f92a76207c66882591c124fdc9e085cb1a8a025c903872b281f34b4992862b27763242395c3f9039e0744101952a8b974f041f991ab04de00d42b581cf0ab207448e98473012e373c20585cb0bfa389495e872b19b14fde8d5827b04de073c0e88d3b23a637041f8840b0b9617f46f592bd19921cae05f872a9c13341412c881f0ad6073c2ac81d100ce34ec8e9847327ed2c36682827b04de207c586806700ca018c6ac8d3b19e6544419a80571b4e332412c819f01292c36682827b006a54ec40f8cd10122023c1218259161a356469d8da7066a4f24679819319912c36682825904f654ec40f8cd103f2073c0e883f3161a127c3f0920b084a188c70491d323f23512586c3f31a0a0964121827b039e074424084831c12474c6968d45161a0aec6484e099a0a09ec137953b103e33440fc856b0ab211cc04b8dcf1c124b7e6a28db727923362704c035017e04ec09884090f8a25ec3934cd1839e074463b8cd104f63822395d1ab0e5604d42044cd198ee30f46f98de1039e07446688e09aa6e3502668ccd100ce00d40e881cd049e4f0404893ff1c261d1c2e387510422329c9dd810905763592668c067006a073c0e881cd08be37248e98d41049e09ec04893ff0e92171c3d1922509064b7c653481faa76207c68d4a25a6b607e240fc1f90c06207c31f8646918333440d28cc2903f38245128c351822207c1fd856b039e15642b381d1281e08048e9803108e630b402b845f182a10dc61c84e31181503e0fc881f281e192c301856b071a0dec2ac8293086654f62398672a81f2894610881f1a0a0e341c182c118860a842198c35182215ac2ac8473185a117c5ca4e09944a308461a8c11103e07e4682856b071a073c1c185590ace074412095071852474c9e4843708e630b460a84e31872117c26091f90582310c1508b90944b207c682856b039e15642b381d11c12090c12c950718ba35746a891d3279210dc2398d5509c632ec6b0845f0982045c5124e099a0a207c0fc8e0918ba0194a9e954901221d14346929123f231fa9e6d3cd1a713826682881f03f254f48fc803507f6073c0e8940f040200c402b955100ca02443a3874523561a349488df91b9e336422f935d086e3822aa8d40f03a2073c1fd82010062015c6ae8d551976117caa9874723564d74aa85553812a0684aa8c4371ac1503e01a95511aba3554696940f233a4ca2aa8c03500ca02443a3874523961a349488d45281e373aa9ec433103f54ec682838d039e0dec0e88c77187a37cc6b280350486019440f8dc923a60a4c6a0827b13de04449ff85c72775207e0328243006a117c04887470e8a46ac346840b0b8e207c116953d194d553e01a93f3252136c612c8db0aa9b31746b68d592a5e324aaa5c2c12a31552601a803b18d1551e3198646a37f46fc33855458c464892aa1c24f04b234d26c8cd910f15550601c803518b54af602b82c6a447019c91192bcaa7f488ca91553d853a5462a9dcd051836097408b89faaa7337049ed8d38aa6f474c22453db80ce4f6aa9ac09100ce343aa99c117232554c6039884aaa5f02ac9b7c48f26dd54b631a91c4a7c709449f1552b882a00c2a94c6372389549ea9386390c6a35d2a93ce290c7a35b2a91c067084d54760e7805702b154563259238aa1708fc69854ff8a3a073c2ac856703a235f49ab8cbf09c613040cb88ad115200c29abc1cf0ab2159c0ac935702ad53ee0e781cd0a12063a9d7c21705254b8603280631a9a0cd467552c584be095c6bc93c71a6146a60338253235146de12391a9834a024a5b7c1cf03a24b1252dc2a71a99242e1c6838303a20734316863305820422460c4c1167107e60fc8d048eb710043ad920f081521ce22f8a0083f307e468f408d80c6064c04642118156031a0fcc37b071a0a6446081f9183621cc0278d0b0ab215ac027847904fe0842439c0330ad61564608804f009a012c23c8c6918f6316c4398c772a16110c6298c690ab2159c63984e309822dba439c25110121e2c3e6936318e107e60fc8c58907f019c0e881cd02120aec62e8835848618ac9dd482d80ce17bc12e861d10551e9e19a8da68f0f118c205421188c62dca0fcc21104fe0224460803306f60e3414c856b0ab211dc3d384612a1637cc02d825d1f2607e49f187830f0e1e2c3d1834705a60a74a8c8111194a018441694068f4f15ac2ac847704fe02241bd838d0532045c5004211918200cc10885fb049e53fc01987a6905b00cc500887308c2542c06080590e4e04c466647a7849e17ec9d787870ea609fc9ff8007018e1184a8584331bb51d6e2ac8567028a04e45b78a5b0a8a138a3aac40b05ab1f1c048421185aa09fc044837b071a0a641089507162908469f682108d2707440e682bb02110b56108862d04fe0b5432fc6090c8d12f623191b685ab4784044837b071a0a642b5855908ee04447c9846114010846460801b003a)))) (q (q (ReplayFast.packedGroup 6 0x1d341498d13041a34140fc8383057e20fc2e5951b0f4a5414482827b121a4f8c3c587cd12224a04a8b4911809e1272486cca7053e3592482cd2d053e32423d2c64b2561172e682883f07060e3415f87a506f61d34149820d0b96241413d80c51a7624ac21a92068b9708342e588e5839e07441fc804f0061172e682883f071a1e941bd874d052608342b581cf0ac215642b381d108e6172c018890b2a0a10ec6ac82391a7920fe1c1838d057e1e943a6820d1a0a31b462e8c5118b608e414f83fb039e074441f88e7006120fe05089f08f4b1d346898d05071a0e0c41a82bf0f4a31746288c5b0472120c14f8b1c8f4b0e0c1c68835057e15ac3d2837b0e9a0a4c689820d1a0a15644728473107e117c486891104f621ce0508872922334b47788c910c56120c055829f25b124360e781d100622434488896a91cb0e0c1c682bf039e07440278b6f0062179447286912a35244613d848319212396a8488e6907f34e464e8d5504f6120c14f8b5a906b0dec1c6874d05260834682856b0ab2316440f883511ca11cca82883f121702844fb80c513dd20fea82883e91cb5414027883f9a0209ec24e483583f20dec1c6874d0526083404b8441240d207e1c683832a951e961bd838d0e9a0a4c0fc856b0ab20fe42ea85e32a791e8613d8d388e9b344c0e881cf23a615ac2ac8473041a341462c81d1039e0804026803123a6342c2ac856708be23b468182450482346c68484432792138c68b8cb5098225ba2e5c3fb1a1d12760e781d111c62394018420d9a0a0e341c181d1039a207c1068ddb093a37e42e582c11aba04241508111194a123c50545cb9a0a54ec40f8cd10c6612741c68383046e54cc162449d83f23414a9d881f23f2334210fc2430c564892106c83f1222087c682953b103e33440fc890b041a127422f8c6d0b961caa24ecdc100ce12042418dcf193a192c316868b057620d46aa420d843e20fc488890b1a0a1164a9d881f19a207e42b5838d039e0dec2b083830ab2159c0e881cd07f2474c14980970e561d3469e8de7049e09ec24e84850f421e9465091cb068e042410680950582080c018813900b233223a6c56b0ac215642b381d1039a019c24084831a8a4734127827b0212024414e874c8e571cac6364911839e0744aa091d32a91242e0fc8d052a76207c6688603121628b241fc21f08b23414a9d881f19a207e41c681cf06f607446088c3108be30b48e98293183a025c13d8c4309022dda10fc1f91a0a54ec40f8cd1039e074410f8c11107e30748e98c2d23f22442003c041093e4dd43f180070ea2031a488cc31008207440e68c430902188ca978ced18261f8c3f08109235620dc14e9299081520fe682821f1822207c618953b19a207e41c6837b0ac2159c104827b052620fc126950718520cd419b8c190a36312c27c91f916ea1204621483f86f60e341048293043e3044682827b03f254ec40f8cd1039e074441f8c151222025c90383f900b2238c01849119862073c0e88c4309022db4488891325ee481a41fc37b071a08241498c111a0a09ec40f8c31107e310c2408b10907f0dec1c6820905263044682827b03f254ec40f8cd10c0615ac0e781d10c96025c338920707f247dc21e8415187200c448a84c3189e1c14623449d83a20734a8f82d32546328210fcd0503f254ec40f8cd10c06087c636849d0486551c62e472b890231fa24ec0671a0a073c0e8849d18b6474caa48c6901221d1c3a491ab0fca102c67685c718fe48942e5c483107e314224ec06703f20e341bd820900720a4c04887470e8a1d248d5920b0fca4f146348ced18fe025c3958c5d264a18ac9dd8c50843f087c682849d049e0dec1c682090526073c0e888e3161e2394a959206893b087c01a8d052a76207c66881f90ad60e340e7837b0ac215642b381d1093a0a4c69e80670b960964a83954327ee080c19a83370fb2339428d8d4b0e9e13e4047891916e235a40188b59240d172e0338035278202446a28745012e482c903872b1c11127610f8d0503f254ec40f8cd10c0615ac0e7855903a2474c239849d03a2073c8e982010b962c3c47684470062015c10b8cc9164604e40a28a4f0a8a2ce22e5c2432a8e356224ec56b0ab207440e791d308e6087c01a8d052a76207c66880670b961f4c3ea87d923561d443f2874f04220244047824304b2064424e84811936102425b813b2a3a322a64dcdcf19363272645d2df19764784645449d83a2073c8e98201039a12742ba8b6d15da25b42238597006214742d8821729a2204c5da836b0eda511a2e5c56b0ab207440e791d308e6087c682953b103e33440fc85cb04b215ac2ac847303f23414a9d881f19a2180c4fb890b8222242c3234c9ba3c235522e5c06703a2073c8e980350b96326c5868cc32236109499b8d549987120424191f90ad60e342b083830ab2159c0e881cd0582543a64dd3c900ce1f3c3a78091011e090c5868191039e073465d819319ce0ce40c78d7509da189ca914b0d8c06551a2e5c06703a2073c8e980351b46172c1218d51161a1d1c3f1808f19861f243a98211193647846db8ced8902127a661c19103a2073c8e98da3039a102c20485c7096e548ca8e84ed1986063c0c98cec961b46ac3a8840b0422171c64d842523c212046db45cb83a2073c8e98da30402024458788ed0e8e) (ReplayFast.packedGroup 6 0xcdc1628e130a36386415189d0988737842478b991c25296e48c81e10f3e2dd43d081f900fe020c6c08c9714b6123c6ca8b998c7247125bacb751b1a095c6984b7584ba093c6a041e183c2306a1c4c64b12320e242b3879f14160cd452d825d049e350430787a103f2009400a923904460c5419b86a294b724645058ceb1b02363497082570c3a34c4212860f0f421f640fc8c610e9e005401a808f258a064c65f4a0b9416097c12e8d78941736c46c649199232180c9694919973207845ba87a1183607e4041808500fa47e448c8a5b141636041218d5894b7325c1218c92941707e403e838301060e3415f848f1416546c52d4a0b821a282a61cd54d1a992e669ad8389070618cc1a447a180a61e825bac1e1161a2dbea838d4d1a6208f4612400d801a05ba485c4df0dce351a087c051021d21ee391870a838b05fc0e248358362029a3d0c60f052208820f0c87b1a0601e40f08d0503f21e8441a487b83c234241208d0483c307840df887b066e2c3490248e5821607e243dc87b03c221c40518b6f26b521ee04e81e1871a0e0c2ac856703c221ec03a807900f601dc15f8ce719d63234679824504720a7c67c8ce523f24f241f68cfb088232cc67f84e9091e33bc2628b9690f707840e781cd03f21e8443d8ce3031e0ce4472487b90f60cd46728ceb04a233e23d0c2910f4123962b085670876223e221851083c307843d9c015009207e20f0c7b3111e239403a807900f621ec485844302c615842b3851326ae078411c8f66921747e4301807b00f201d4969890a91cb223c3d981630ac2159c05381f90216239443d843b0886144c9ab81e11ece08e4a7f8d8891cb2dbc0b1838d039e15841c1856703a2080c19b823700620b141fd851b1ece341412891f91a35223e3d98b7511ca080c4474b7580f2223a485c56102c6159c28d8383071a0afc6c28c971b0235346ca8d9d12160a9c4e8c4f9173121eea82887a911f1104a84887b9b1a542c6a647b38c1e088c110829103f201e43d9844110e11ece14881f900ea01ec1c1838d00f20afc18983ed0ab2159c27487b3111e47e4a8d809b141a2744505891110f5223e44781f88f6715ac2ac847303f201d403d8d85192e31846be8d8109062dd20f0c5670ab2138c2b081630a2635846ac8d55197613c426081971531077e0ef81e10f6530c614e8c308f1317fc17d878898631a341164c2da7a648d41144c29871a0dec0e880d901ba014c14a4c1d839e07441018087006130663008047245a47f2609c56b0ab2074406e80d700aa11c2608c23d01212dd622f809b14452dc611e861f27b12db62d181e896b70204a8c4b59802a0422588d33108152c3e2f7824b0c89289603f810893ef36146fc92911ab925ae2c09466925736142408d80923336541218d6c922744dc1eb4911917e242e24284831bcd241604393b491f3160438048f1866e145245fc56b0ac215642b38ca5239a1204650488f80f221c66828d1b048a340a3cfc79f1a9a09746b2479f8486092c6c64739aa424f8a395d2e71091172e150879f2521051e8c38146893b18dc934420d833613c4a0841f983f21cac39c820d23f237ca106c20d0b96080c47287391a0a073c0e88643093a0134018887104b636ac19b83ed1bfa3802438c3fb039e073445f8871014a1114447887b11ea14dc0c788f902d233da43dc4b702765474666449d8e7231c468285cb041a080c472856b0ab211cc1c6837b052624447c9825112161272439c45f008209ec300883f9b2247f23add3e30bea4e4239cc8730eb6172c3958639046e0a7462c867b041a080c47282270e72370464d861d00da02ac24192d88e7307440e785cb04061ce4018872b23c231642b58559041a2394239845f022621ea39cc8731a0a1d6c0fc85cb0ad61564106820311ca11cc39591f923c231641c6837b009a0a4c41f845f25021f243e787e50e72127c9f18c91090634ea439cd050eb607e42e5856b0ab2083410188e508e61cac8fc8c59071a073c1bd81d107f600c40268293107e4a043e7873927c6340241fc04d1232242a3adc1f90b9615ac2ac820d04062394239872b23f247846828c59071a073c1bd81d11b92117c020883f07f600c4026804b05263504669827b0c021d6a41fcca7039e07446f0848312da288c05080308e9b0f441b4472b9a26341410685cb120a1d3410188e5039e0744395804d00620fec41f472b9a0a08342e589050e9a15ac2ac820311ca11cc0fc838d06f60a4c478803300961cac9da829d122621cc6e48d3912324f34a9293e29227244c634472b8ad61564239872b16da2c4448c845f18b6094463b49199b92094469c472b8e5621cc48acdc10902373a478c1cf03a200c42ea85e30ce51d3613787a10e9a24423d0c04d2a211d3610188e50f42073c2b0856703a223c43a683fb0c7e00c4019804b122609ec6a08d450c32135c12d8d35066a0cdc21784390a29244e62d8c7718fe314c30082510c324c0c3c788252396051410948f191ca1e840e781d1083a244c62d8c7718fe1cac300825111e21fb4018806d0142464c628491384f6117c6a08d4526be33b2488cc7104f63e4a3d0c7a118d124162e58633144920fe6898c591a1e348468580078902117c00348359a02093468445cb906a172a3a6c56b0ac215642b38c6d04f634f22e5c37b071a)) (q (ReplayFast.packedGroup 6 0x35640198d6d103e188c5ba8c928f4f1e4c68f800303c247e41138033002a207c3d38ca1194a47c465547a780ca089c04887450d1a482c94889f7264a379a3c9c0030c624d6c68f46938c025012344c6012759186e0a2813b13a5172610080530061000e0018d1a858f120c91240ffa3564f3c06f400380061a240f080ff058e005402a805100a617243c986930f4e17cc410878f257e351466c861b280a38a419b8db69043005441288292356472c1a3840d012202540318191104232cc19a94fb1181208640a8d688f4f34e466385f51b9e186432288251052472c1a391fb011a368c19a8cee8f270154029805107f6078468f87a71a72331c64e85f500c202443a38347239620a4109864505f6186c30c8dd31bae1e4c6e747a780a601441fd808903c2347c410920308b2045406e826f10821d1c1a391cb105220243c792bf1972186c9a487a6908302440308c8e90431f3c8d5874f104a024495f806100c6186c646833d1961205609f82128f4f35146a58d470f27192c34c860b2471172634482c700a2005407f800303c21724048809500ca018c0c88cbb19ce53ec0d08d608b931a24163805300a2015400d80ff000607841a388290b921e4c0328b708f270d1c414874723560fec0f08d1f1aaa282c65d864b0c6e4d2495f8d710c36182c6ba86990bd5172669c8d2d0be6187c32242c781fe000c1fd868903c2347c0e781d1183a172422c846f0f4e205404887470e8a46ac34682c7240634e46aa8201104200c40408792902b073c0e8805f00ca00c41008d2c8f4f1a2407f85c900060fec60e81e10f4e347c237845903c21d1c1a391ab1052480c9fd8d548b93000c1fd8c1d01fe1a240f081d101be09bc2e488090f160d1c3d3c09100ca340a2e4cd1f03a2037c14883fb183a07846988d2d00ca187c0488745068e1a34414882108f64afc2e440ff80061a2468f81d1006600ec01c803701fe1834237841b01be10c41488d3f121632e22e4c793053a2d6a07fc7a11a71000e34480891a3e000c07f8033007600e401b85c90ec711bc68545c983a2037c1488d391972183420d84db089903fe07f81e10b921d1ca9a45c983c2347c2b585610ab2159c0e891ab23961d8c685920308b2037c13782911012172469e47638112078468f856b0ac215642b381d10c1a11bc20d80df089a13641378291101234f46a380670c3a17c441540ff9a3e192c0f0801500aa014c3d3876308b2034407f91ab240654e23d3c053002a078413780cf01fe472c4048d0081ff03fc3a3809081ff07440e6806700ca01846ac8ca1057603fa3b1c05300a201540f087630e8e0244033806500c637046648d3b1ab233cc2f994050f4d1d8e0f08d1f23961d8c6638d390bea084c33982fb0c16374a3b1d1ab1a3e172466493491bd6182c33945c983c2019c048834710522432163c45908de480c6be40038d1207842e482030ec6000c1638de70c3220543c785f3104a20a48d58347081a024404a84b700c6064467983351b4e067c94f8cc8902b078468f81cf03a237041fc80550062205402f93d8858f078468f81d100ce187491280910e8e0d1c8e58829058e21644868dcf108211bc404826f01bd243630e92be90b318740f08055257e373a163c1e11a3e12043c793db058e01540299538858f0b1c0e880df05223e4a163c46f1b89000e10181e11a3e073c0e880010066000c01d8039006e210440a936f0f2601fc01883f92a72331c14882c71ba617c43f68dc4902b15ac2b085590ace074469e88151b8121060e88dcf102a35123c9c1d1193a205464847638b921a240f08d1f03a236046ca861d0ec630b401988588ec73604101807f0ec624ac9124763839e0744019803b00620fe46be45c98d12078468f81d10ec6019430f85c91b0236544208c970f2624ac9128859807600e46be8d31102b11bc14880de8f27019400a8033277517263b186891a42187c03281e11a3e074415092911096172c3c987950b9217cc1378839068e1a14048803301be11bc48a8dc48ec71a240f08d1f1ab24f6c3d08d2c8d1307840fc890d14b601fc344876318ba35646b693c11ab91d8e0f081f914b601fc344890d0ec601f402f861f102a552401a803718c231b462b8c5118fe314ca9888510be2319495b8c82902b07e402f81e10c3e21623b1c1f900be363463b8d652a9e384a344ca5b1a3e192c0fc807d00fe243402f81e10d1220546368d590ec633ca40ac1e103f2017c4868a5b00fe01f468f864b0d122054a968c50902b078401a80910e8a1a34905881519ce48bc23d481583c2203c953867b1a3e549c8e246899bc231dc6b28cf9006a18ac40a80911c321d14618868898a3315c62e8815190d313e14e92689897471468f4c4784660afa621cc9109d63512616cd81192e36346ca861916eb123c9124a5b83c2022408689fa941735946b6878f1aa924360fc8a0b0102021c02f81e114b631dc6538d65121a30b252dc081010a021c02f81e114b6324c6468c510ec700d404887630e89296e04381e114b61d1434692f11a05296e9e98c5894170e0c0fc8081071a021c15f81e11a3e353464b8c61006a4ef424e8d9493a318dc34541e19a3e24640f0879f16ea1e840fc8087071324640f08b750f4207e4505879f00fe020c1c685610706159c52d825d1bc233e46538c430712) (q (ReplayFast.packedGroup 6 0x38ce7198ef704a63bca95bc5650aae138a714ce291c8a3e941258fd2a56314bc0d7504b8e46201a81ad15d07ad39fe39191ac8ecb1d940d74d618af6358272cce59209651ec73f4e599cb2092c12b90348fbf167c3ef52a38af60e6c6b0c13b03ad2cce0bd94a286170e1c185829495073584599835f150549ae743907f047a414a733c3b1060a49aa72cce59047e399a0d6c1ad0ef54a7e1d4914ca4f70f0c2d1927b22893a8675082511cc938261e18e08a53339dc74382451d413db616e833e835b1d9c0d64da38752368a6d3c0bd1b4d3cde79b81931ed94a3642b8702a4d70a241c9525b847238fa921c1f300fa44fa153cfa31db20a9c7e2522d8e360fa2912c2a12055481e02480a6a40b47ec615825b187d47ee6138d7b04be363a8e6c6c1063d47266bd8d4f048e309a8dbc3870525461e31e807f046d45561d4914d0eea5252875c4b50ad93bc67788253048e3e22778ce41047638fa714ce290492091c7274e299f5a097c7204e25878251e270cc68317ed384e03a93049b3b0ea46ce4e0984c60afc8c480e30cf637f45b64e0180f24da26fed131228937e629191549be7058c1a44deb8afa11843804d3d825e34f26ebc12f1bad379e16f8121063937861ce86fe9bb7496c6954dd7817a074a1b6c53906c60712154c36d0551374e35e8cee9b9f167ca254dc980aa138a6e2cce510c93706618941703cd36de2a9856308f136c61038d409b5745148e48b6c9b4716046d14da787ba23926d1c70122fe23926ced13b0eda0ec42c08c2d11ca1c041c3944c9b2b1c847e44d918df6099c1c94d8d82ea4c6a6c4c7bb07b1361616c87ae9b03073c16f914e9af316041d48d7903ad35f629f81c89aa303f46a84d79a2fe45226bac21724a135b6360832283c744dc0f14d69a2ba0f626b2c32318c2139a6b0c35b06ba29526aec02b02013566a7781f29aab0e1c1bc838d1a61354607d80309a9b05240184d4b85c21a8a6a3cfdb20421b8c819491d863e0c8402b82209237246c48e85ea8ed31da43df49bf937e270c2f54d458b42263a6a0c2df006134fe2c484111986138269ec6a5064934ee229845504d90b2613482c89a7340047c9823f1f5134d602a844e9a6345ac9b083929a5b014c9ce4d1ba2ba0f6a684c2e10725340e7728eed0dc23b8a67fc1f3227e01f40814cfb80aa106a67cc44f262a111267bc0b504d933ce10b829699df10442a284e699db34a49884ceb860a0e4a673c2670ca533963a183d699b3452409786a509cd33461dd81e899930f341c94cc38ac611c265fc263225132e66308221009a113a354c6a9103932ce13182949963093c9ff4b0f8c3e2c3a655c065236d0dc61cf8370994f09449fe4ca58b0e5222650c0472719327630e864490a3019442842fb8bfe0bea0f2c59d03c9023601b808c9937168ca284c978742511a649c25127a9324612b93da991b00fc9944c8b808a4e52643c06b26851ea61fb87a88e630fdc39844a787ee129a16dc1ff05b5314e1d28c529863168c61848e587522392641c047278931fe039940098ef01149a44c7380ee5032146c053051931c612292f098db01c44074c69891e188c15186490d09319687586db0dc61b8486e42258c1e089241fc611107d30761fd8c1c98c3016c9c14c5d875e52ba62dc05b24d5315e1e19135225e315a62cc3c929b5315e2d18c3103ce1b2c0b1851498a715fca7a4c518afe4bfca7a4c4b8b4e150c2df4c438afe0f5c8ae94f4987315d41d085310b624694a784c3187861c4a616c3a90b021db489d81d728d645225bac57902760ea40eb4a0b8b360ef436894c114152dc62ca85b096b720442d84a5b8b2215d42d84a0b86ba0f6a0a3c0ab007a051a4fbc59d02d2079a4e9c5b123c61c4a495c177079a0cfa48ac2c1058a02bca3148ff873a5102472c58103b12306336870c844b014c1488224917f182ca8a447b80ca11ea42cc60f051e0882420d1ab2396057241fc05926d920860238601081917260e781d10b911ece305928c85f70bec10947a7a61208b23c9c07d02111d8e03a88e489d718043b1448d8c02011c246400380061ecc0f084eb03c227ea3b1c047107d13ae04d81cf03a223fc47e8030891b4d2417d93968007000c60d4465808e18048fe400380061e4c68740038f4e000c0e78465006a00dc24695492a82314c21e93c918e631943b1815f063613aa3b1c003091a119401a803718a6552421e8c732a824f2463284df09d71bac641448d88ca00e46808d1f0f4e119401d81d105221d8c06f4465922a2304033841d1a0a1e9c0f08d1f10b21e8423280910e8a482c621848d117e24442758df8891b019c0f080910e8e46ac68f81d1244a2104311826f01be116423793c51b9d119668f87a1040602f40f081cf03a201fc01883f91042019c0f080910e8a482c3a391ab1bf237147c98623278a1804912842708a21234232485980ce02443a2868d10b12456001862d1895242e01292429183347c00191f900ce078404887450d1a341468f80030c06242caa388c0921707e403f81cd071a0e0c16081050112045a460c41d1872546ca0048599a424a4468147a78f4e3412420c7470e8a472c90584250b8e188c8fe8d448f4f1e4c3d3803303c2343c68988219a42207e24095448f4f000c3d3863318951e9e3d387931a3e000c0f091f9002a) (ReplayFast.packedGroup 6 0x160c62542fb80860beaa78c6052a8d12ce1d094f085cf0b9c25955bf871a000c32a837b05314fd601c8f92a723161c9fa40db808e036a48ad39112294c3e03e930ea30b0fc48c2517b80e645ea378c3bd0de156d620b934b006139f61cd95b49cbf397c73e51e58b2a47942d855bd81be009c0ac55bb874a0762adcd28d2249567e1d2959eab6f007c00a80deab6b40d40ec50759cf608f483a55b38c22106aad8d17f23dd56be1dd89f6a25b30b447283872259564600f801501ad3a7e31f85ea99f711bc67d4e6fab223a7c1228e6eab5b158c2aa84e4ab570ecc38755a98b2a5262ad3c37f06ea0c7a8f6c595077a47b2758c4631d6104960928158ab4b08e41278e6cab330804acc4d7587620a546ba82988f830b3c3e055a3a7c21122ad0ce5919d6363c613824b1a9d48161de91e6a3f748148fd559f87522daa67bccf719914d2e256934aab3b390c7e0824b1f451ade17086b6999307346644c43874a310a902d20504b209746d9559b87360762accc2050529565e2b8856f1721493e92789dca5e30e7497855958caa000a7b6c17f1ed9564e3028609063d5646121825d2121563e89b9348ab1b1dcca4c47b78f6e1efa185c3b1061531461d282d118a1562e1d994e50e1d274e2ca89d29cfb412483b823d1cf9397eac58e6f0472397aac5c24f048640eaac4c39b121d561e0b194ceab0b0efca67558398a62aeaac0c0d100614d2e16f934aaaff183ca04524f93be0b444f146b78d6e493aabec32306420ec41104d4d80a23532abdc76d18a555e61678e58a8870ec4a214cfb8c1a33ea54cc5311531533e2cb94cf03cd44e61dd9138953314942958a9899d70c3467555778c221b02abac38706f20c92ab9c1790a7e144aab8c07d00fe3db26a0d16b1a820e4aab7c2a3053e3ec2ab6c5db0b9e1b028e6c201040e4732521c5310a56290a580c52b16014b7e1ce92df1bc147362f485d7239955ae47f839d22bd55a62958a50aacf165c1dd87778b661ddc0f455658a6214ac53f54d18b2e0eeca684daba25e44d413183cb1b55558e010801502bd4576629915d26911f061de87c128f155862f385d50d8d0aae1658261055554e663094ad24e611d247cc3a90eda44ec47288f9017a54e2a0bc6af282d557e2948169268627daaaec4a918ad556e8bb8700aab30e4c19482be83cb0794294816903591a268ce8688aa93184c3614c05aa9230145e355498d5a5522aabc0930f0a47f2718ce311d8e06847525361802e4d82aaac017002a0402aa9c04d014d50be1d0857b285d50e62c584e08de750e4379555186ca0faa6acc5a91ab145f61d683c722f9553e125907ea50f16a4943548987965222aa6cb5304162e12aa5d425295a49cc62d941908f155263558bbc8d3f18ec34f55458cf240c2aa1c13f29915506130839f06e51c0e1d18702a60b0f0c9829478a79b303c9e68b8491830ed4460553d876a0e4a8b9c3a122e554ee307866ea82f0e84a0b944c980b1abc60255398caa0a5a17ec3a102720bf464b5537a2ba546aa07c3b50cda503c8b25167877a459a259c4b30d4533966728714aa6b44d48978daa97e7166c2cf8bf2aa671c6ca36552b872e546aa7fc39b29fd549ea26917f28b533961d48ce4aa470d3c81a8c9699cb217443282f919c9505e0a294169c3338645d2551f82b604ec78840d9809203628a6c2e306850bce426876b074245341799148aa3b0f241d683e8a8431604a10551b877a46faa8cc7b92a2f44bca3c427784ee1ebaa88c0e31935543e31885eaaa170ddc1a15507894a1322a82c3cd27dd06a60d4876ea9ff0ef48b9d1730f7646fe1a883d685f30ea417c4ef78c1646fa495d4dd02ee3bdc49554fb8c1e528aa7ac2e3072553061319169052a52fe02994af8c12088aa51c04d0445525647292af16d9522689a912f1b820e1c6d5517d84c645f442e87791b5551ee8b0946ba2ee51e2a33c6050c8e176c3615463a75a158c8fb42f98eda44ec8a682f9229151460a294bea89b0e842bd814503ad45f61d485810eda44ec8be4dab878636aaa25c5cf0d85511e02d938685fb1dbc3d682fca82f465c18054118032008405351878b020ea48c388e4a81f0a6414a940d80a64ea2a02c55d08e55006029805106394ffe1e783e2a7fb4bdc3dc53fb802a05629fbc3b3123a1c3a9edc5a30786079a9ecc3b30d7a162c3874b6d87862db223cc58908f2158c27453d5a71a013418e53d38bb6191a9e7c3ab248d4f3632d8beaa78b10a422653bd8c12181419153bb8cf6038c16153b58a6e12a49d6c41123754e563058670a723081410182c0a26745141e185a322654e3618e931b044148ae37d922aa70712a429b8589082213829b7c5d90ce1061e0c381810061342637c8d08a6db01440298322a3a316248e853699c9e390411f8e3ea6c300540814bfd8a5e2ff29afc7ff09f54d5e258856ca6930e641ec53438ef606a63b381a8a66f1744360497792ee25e40185329a2ee38926e0c5a307863702992c84d2881370689a912f1b814c6e18e861306414c561e6834099930b74664491d863e183c48e471790c61c5a982c8630efe27da97bd12f18614bc61de83d8a5c301d405352dfa2960f6296cd14b22914b1622e8c82a57f1624238515582764552946c3dd10c545be1e4916ea0f3095483c51878eea4a3277bd1870685))))) (q (q (q (ReplayFast.packedGroup 6 0x58e42ab856509d21a4429b878710921b442a08b4f09322d0a424c6d116751e1e30986fb0dee19bc708933920491a4625b861d260506f6b1c85570aca21249f381bd096e138468a86910082117c47684090a6e1f148d58b3b0d1a20943688787149e240c30e84d6949f1bec37c86f7040218242f5862f0cde40923c3c90d0f0e240e70d92eb2c151a4668a884927ce15942ab81bd09c212dcb1c86f712062c8c348845d080e15048d58825121a1c6c70e4691a7ce240c59184b70df6293c9e383130b9e183ca0c8e1104de364c64e8825104e46ac3d1840d00021fb471092dd0d21293e9f38cc51206333c3d08a4e999f36d43748e10998b388c3d08c84964717cc2fe8e16920712dc9f3878708862c8c16a87a10bfa388a16acb230f423104033803b05aa4aca3c3c6090df61be437b820108ba23b429b85410bd62cec31786d10e3638ba0dec1bd1a2911fe0208786837b21249f396390df61bdc23f845d08be06f430489030cde23d630486fb0df208047118d9311ea17ac319862d1ad6305e8f88e2091eb23d422184bf1c0d240e30493e70df61be437b820116461e847118c410bfa019c01d80910e8e46ac206881f1c4218b42f586ab12052c8e30486fb0dee19bc63e41bd88be11749f381bd149e4f9c3d08db52c063842527cc67190a1ba463c41bd883a0c4c0de844488ff2124b1c8b39182e11fc18981bc88ff58e437b8b410d56212460b96390dee2d042bc93e7083a1bec59184491c2e06ec527847f2a76388a23fc5f30c3a191441288232356482c9b195fb000211fc23e8427094a4eaca644b379c4e120459b4b2391da1bec37c8385071608043048b22982f58e4476841d0df61be41c2838b0402111430493c9164717ac3199620909358e46678c5510922c8c59c86f71682552490d4849999e3154b1c85570aca12dc27492b7182e552466a88491989315622e845f19ae1e8462a4c178a6e2cec99c86d119c1212630e884909ae3152424c5f30f42335c660845d268e2122591d639199e2c8c37c86f70d82333c20e86fb0df20df41c582010642088c00e804d00a617ac60b844918aa4f043168cda96470df42ab86f70716159430786132636335c66f84e908ba2ce45a086b1164536ee37386ed1b7559062778d76890f121c3f5563f833e024ab1dc6132c754f1e02b93c6ac7b1b6c706963b8df21bdc9f392b70d8158e62b4855708e61e842385637854212045cd563585422c7ab11d50f0402185474f8d6718c2363c12196229bab1b8c36d8da52a923752b19ce2b0db6389ab18c6db1891543e10086092a1d582631e8da92c12378ab17c03b26c53a7e37d86f907f63a7ab16d6031b6920be6d28dcb0dd23752354c82f0d5219723e8c7d10845089618d8224a5d71be49754ce999d2358caa48d732c561b6c6bb562b8df258aa674c3fb0df615a41c8855f0aae08043708d770d3e184c674525d8abe0fe410086150aae1bec2b483910d3e35dcaa486db1ae533a63738d7298db357caa48d730be2019cb02805b0fda32746b78823105218d490583471aee31b4048809519d200dc0c88cbd0626136c92e562b8c76141c36c56298c2a0fe437d85690722157c2ab82010c8a17c46f68e0d0d3e1b8471656278db640924e8c6fb13a1552637c86f72a9158966cf86951b354b9e32292e72bdd552618a9548ac4709bcb0280651b1e18dc2e58e14ac4318bc1a0550f8df61be41fd950eac3f1bec2b483910abe155c6ec8dc307f61a7a972d2e52565587637c86f70d81586e01a803718a958663748dfeac2f185437c86f72c25585601a8090ac271364360561186fa0e1437b83e30e39583e70186e31b5957feaff8daeac1b184c360560ba54e359ab04c6e31bdd581e2e786d8ac0b1bec37c820107f218542f552418df658146d2878f248236e2b02c3fb0df615a437c83910abe155c10096050d3e17ac31b96070dc63762b03c78f0dc638aab02c60f0c26581430f86e91ae5581642496038dd2388ab00c6e31aed36f637686e11b7957fe3718e0eabfb11742fc8b110945575e1d795d6a3fb09f48fe406b80d6091414f87a6abf711742fc84250002102a3d3c61f0f4d3e269b4825704963e22087c04b021d57e62d183c123ea1a0c38bc77f0e2d57de09d81a91ac1574e1de85732ba557d6295856f16e157ce3dd87bf0eda44ec3fa872d8e5a4522af8c5a7079207ca907c601241d555e13e824f2aad503618a940cabdb00d4af64c1180723042af7c0652bdb090c048523f8c5648fa70fc4630082387aaf5cf8d1f4a08f47224215808e08526b4cd69224957a628f8a5aaa9b55345e255e78b061382af2c5630aaa1382af1c25904a64132af0c58909c1483e9078230abbf01e411b53fb80424feaaeec0d3052d35661e48d58abb73e2c7cb82430c06551c7c455d99e163c647878f1b049e110c71b55d78e321c2a89ec5830a6a44f2aead29f255f4abc0f354b786ce52daae9c39d16e2274c409881922761d0c6f086df07ad519616e836328c957461d69496ab9f16b439146538cc2194a35cc6670d721c3a8dfc397237d573639188c0ab97164429285b0a94b516c35894a4ab930e840eb55c780fe53e2ae2c3c303d5570e3688500ab830f044e94dd382a6374a952c06d254946a601c91a8a4270914909559f8736567a5f9c59517e5373e1e08dce9897) (ReplayFast.packedGroup 6 0x9746749240911f372c6c78d67007617e422e89030815141e59b950f037a223c6e68e11007617cc2838d6b1b2620ce125861f25cd141e44782010df21bec59b83fb0a0e388431b85eb0c26388ca878e110db6409419b962c8a0f223c59b950f1c2208044198d6b1d3e184c71186e71c0e021c31f842f0a0e589a419c88f1b9a2cdca878e110be606f4032884b1b251e1e1508848837b189cb1c81bd071e0df410087870c12543c6e18c332816223c6f2829908ba23c46f48be511da20ca478c6fb0df218b44bf85ea911f58e452747878f0e2cda419c48519451e1eb1c87871066223c5278c40911f10e4b1c963b111e1b9c5278e22911f0fec37d85690722157c2ab82011c0e383430786db0d3e383a419c78707f6189cb1c86fb071e1be41c285570aca08047088dcb187e1e843078c791d3e17ac6c7845f1ace18dc70a82c10542282458d8439085202941208e051726299c6d985232a9213845c847878f0e20cc68e8d0d0872223c47882011d3e184c69148f18402223c74f86130aca155c270862708ba58e403d88f1097e3462478c63f167210bc47886e71b16096c6d748f18abe159419a88f0911f189c22e83fb2c721bec37c8201111e18dc2f5861311ea35cc21c86e71ac523d647a82451b361b9c21c8d8a91eb187c31b85ef0df6191441291ab26c6000492287a6911f35bc6cb8245167d20ce3c383fb0df61be41008c3f188a18dc2f5861318921f3636d86e7189a58ac61d47878f0e309c3138787185e117461f867b2c720e3c1c28c37172a2cfc16091fb066e5524b188c4c8f0f189cb1c804d192a17bc3e6883308ba387c21c88f5111e1e1c63a86130dce321247acb3f0cf60e3c1c282c5120a2e5415188f4906717bc33d838f070a20cc44782c5193e24140358d56906719541c7837d053231ac230827f16e51f3631396390f9a184c2ab85651afe366c22e84391932362a3e6c04d0c4e19ecb1c838504023a7c1108d7f231211745ca868317c91e1e0de82010f0e0134110826f0abe0fec10085570df615a41c8869f0bde189c22e92c910661f349408c890dc210e4b1e4c958c4e372c22e8d8f1b9658e42ab85650872381464a86131c2e326627084bf17cd3256b1c867b070a080474f8cb91ace46241508b94906b01dc41a4c7d849601943d34c55854211ea61bc29d054224146114b37837a3442481c7c72bdd21261218065277257ba3c3cdd52c3d189e0de8ddd2a1e37d431381bd1bba543c6fa83fb0df615a41c8855f0aae0804309869f2a92583a313cdff0db61b9c701962b1be106f668a86fb109249244248627037a58e420e8a4f0f0e2c8c6c780e323c2359c1208445089236cc03a81bf2aa6042c4818c788f0f58e45278849083a0e3c1be8b230f0e02f414c8449009a46041104b238df60e3c1c28687020e18e415f4787837a10748f08b23166e353c12e825b18461e1c6a94b37837a107412582450492309c6bd878780ea042c3c395529647318c1228c5e92071be47088ca90bf211fc8f087c51ace482c91f84ed0da24c2c70d48f5995232641228c9491db0134447c10b24a12126424841d0c4e06f4b1c86fb0df2157c2b28201149e388422e88ed1c2a18246cb897f0bd618bc3198e2b1ade090c3688c45111e2fa2476c627109258e45278e2108ba1074b1c81bd0abe15946cb825b048a36e46b78335066e146c67e8e2b09f22fa2424d63909022f94b1c8627083a23b424088f5149e38442248445037a117c63e89030b9e0e3c1c28d931092096c03c8db5046e06fc162890d8216481a481c62708be58e45278c7d037a155c2b28d9304b636d49e3940d09d2315471184c517e123b624086fb0df2080430488ed0c12120437d86f70c6619bc47a8849871e0e14160884891eb11745f248499ad6364c1508b9a8c4f58e437d86f71092372c30486270cde3732313cdc71206374424089031ba2188c3138dc72c722f9447a8461107a31ac3eb80af084a017c0338071185e33c4085955302ee0402481c6270caa21246e586090df60e3c37c837d040218b42f5801d04420a644248dcb0c12080437c86fb0c5a17ac00e8223044247846ab81bd2c720e3c6bf8243185e042c6ba48f59092372c30482011afe23d430b862d0c6637446ab8649256923d637d86f911db26542f546279092372c6e38c9f0906189c3ea88ed1afd189e03686f9084a108c30b862709da1b646ec48ed8df620e463492491ba121260de8d7f04b609146d28d5705ab0cdc16a4787837e1112348c06d09064bea0dec1bd1a190b566ea8dd8837b58e416a87870d22182416a85f9037a011409788492c3a12dc95b840d2a921f3c6d6874f11da110c61b48ed80ce58fa424c12f0aae15942748dff098a2d2a348c2d5037a011409796390aae1594348861309d223b430e88f5109237fa47ad363232a2432476cdf51c2e11742628b388d230b54b1c86910f0e37d2348c2d52c721a443c3c45d167d1a4630e81bd0df21bdc34842d5ac721bec37b82d52a7637da348d303096e13143608dfe85ab0b54b1d81bd025e0b5495b9639083a111c2228a4f11e90b560de96390d221e1c4768903198a17f42628a4f1c2223d416a4a4f8df61bdca9d490388be2ce42628e23166e47e470b48ed8c3a135c0de86910f0e18746628849898a4c0a3c3c6f90dee5832348c1bd025e)) (q (ReplayFast.packedGroup 6 0x362c6b18e0f048a1b445a843918abe06f430a808d086a10fc2b296050c6a14441c583910c6e141c9f393c71b750e462af81bd0c2a023421a843f0aca581431a851107161be437b86c1072118de2af81bd0c2a023421a843f0aca14441c586f90dee130c36086368d3f091412d8d528a0f332c6608ce10a0e32f231bcded1b3638b46b9850789de09145a843918dce366c5a58bff048a59046ad438b811a06f42208d1c811b06f430a882f07164f1c283808d2c4606f4b0286171bc6332c3168633006e360c6f487871ab5023628381bd0c2a0e2c9e39447062a20bcb028617072237b466585f1006e360c12e88330c8a356c4148347011a172e19a8cf4872308040de86151d3e0e2c92e81bd2c0a511c28382010c2a3a7c321881d0abe0fe42ab86fb0ad20e4434f838b062a20bc16a861700ca23b40488347105210c4b144507837a511c1c58315105e30cc624950f0f9a30fa1c5c82f037a18541fc86fb0ad20e442af83850aae0e2c100850718663a7c34f83408a0f20bc0de96050a0e18cc31f96088a0f20bc0de8c6104de581428396231bc6360c6d48d5b0c5a096403285cb1bd1141e41782d5037a581430b864323f6223c3d0850718de360c6d48d5b006a212437182a11bde18d46f445078c8606f4b02861718c209bc30a83f90df615a41c8855f0aae080434f86370a0e23d46bd8db90f0e354a47ad60100ca1b8c6cf85cb1c55223e0de8c6104de58146f28d931ad618dc03285cb1c4120be44781bd2c0a20bc31e86fb07f21be430a92390c6623d48fd89d1161e38ac3718db8961f12045a249d185aa384470a87a1278231e247ac1bd288e0c5441796050c7a18cc68e9221111e06f4b02882f0c7a1bec1fc86f90c2a48e412e963300ce0b549e087ed0be23312447c6fb037a0fe437c8615105e48e416a8c41188a1e842408117145920be16a81bd2c0a20bc4e8888f1b26363c3d0862d18c6365c9d893c123924f2466081a1087a362a447c1bd2c0a20bc4e882d5111e18b431a8e111ace386c3d082430a0e45ea447c2d5037a23d46b38d6b1ade223c3d0825918be354c9d893c9197a068421e8d6291eb0b540de9605048647c47108e150f4218bc47a8e2b006a45ea4e8c38f070a309c6118c3f0c5a0b04b1b8c44905f20bc4e88c271846311412291f093a3190c0de82d5288e019c40e888f2806024401a88f50f42305c6c948f598c647c4640488f85aa35ac6b787a12782317a417c64305aa06f4b0294470c6a20bc40e888f1ad635dc3d085072446358c63686e31aa5223e0de94470c862074b02863505aa23b4683888f2bdd23b632181bd0c2a00dc28387a1204a335c37193c71b69223e3a2868d245e31fa283c1bd0c2a00d4b0d93c70a0d20be0de96050c6a511c62686e318560c54b1842d5837a581430a820105aa20bc44788f511da30ca47acc27187e0e3c1c28e9f0c6e308c62282c1048a58d2476c1bd2c0a0b54417888f187e17bc613861711da308c12293510c8923b641782d5111e30fc0de8c610caa0e3c1be82992c0a18541fc86fb0df248e431e8c45189a12045a291fb281a58c2447c1bd18c219541c7837d0532223c4768b22911f06f46308655071e0df414c88f511da223c51681bd087e511c63083f90abe155c37b85650402034c04d80a5291a4f843628a95029a139465b871b1a320fb40d18dbe91db06f4a23805b07f20e2c2b2820111d923d64e888f51bd1274621a81bc91eb20bc32a81bd18c20e3c1be82990c2a155c2b28435087e378c6c18ddf11ea2d1412d8da907da4f1c6f68ccb09ca240e2618bf091eb06f421a944700b60fe41c585650402121465188ed80ea042c057924d014e474c6c68d4d025920be0de82d52c0a185ca87862d0c661104417488f89061204656482f9866309c6228c230c92120415092b92235141e63c8c890dc6319a16ac2d5011206f4630826f2c0a141cb11844d0abe1594316862f0c66144441788ed111e362c6c18d9f090223c62778bf4911f019444748ed8abe15942888d5b1ac61204b208bf4911f090c2e5482f8abe15942888d971bd238ac7058d6f048613bc5a8450785aa157c2ab85bd0c860b5404481bd288e18546308201089a3a7c283881d16a62d1424c8b3f01a627ea283c1bd0caa141c6304627a78e139216ac82f037a5814a23843d05aa18e440e8c610caa0e3c1be8627053120be0de8c610caa0e3c1be82992c0a0b5431c843d1b1e359c1218626903b02241c78391070a47ec12e95a08a0f0e3c1be829885ab06f4218843d01121954b02861718c20e3c1be829905aa189c12e82431ace18f48fd940d0a0d189e0de8c6113f62d1406993e1167e150424c8b528a0f378c70b8e151c360fcc03385f70902192434a8425132251fa16ac1bd087a1954630838f06fa0a6421880892c0a185ca238391070a360c6cb8d8f07e6019c24086490bde1fb4212899123f656843e9940d0c7a589440e41bd966e543c68e8201166e223c74f8613120a0a74283950f037a022431396390dee0b544178d9b0db6113cb158d9e905f58bc3e7874f0f921e8c22e803b04ba0b5c5a080952bfa14c4ae942d584022cdc4478e9f0c26543c41782d5111f141c59b950f037a189c44785ef11da35fc6ab806518fa212c14e89d11ba123b63138507037a2cdca87888f2c5e46ac4128b0f1a9e) (q (ReplayFast.packedGroup 6 0x11c907484387f20ffca1c47dd8c8e11123e1c3cf227d1c9e2c294e68da704ec78c465786a2243a270d5b118a5124e1b18f6c883f204c2da437383fa07fc1b9416ba25e373a056c0ad02d6178c2ee85d50bce26fa0b5c41f02d60fbe6898d150e52402a0b5c3ef02d626a21f7c5e70dfa05ac2ea86c10cae293c355901282d705ac2a08b3682d702b40178025003a00ac0b585510aae15642c489770cae124c42e80ad0b02178c2ee85d50bce0fbc49784e10da622c4426885510360f7446b8c531b56246a1f7cdcf131d05ae056816b163a0fbc42e85450a6e22c44d794210da22524a4c941b12b913862c085e30bba17542f386d310aa0f746298c9709c11b4e2f185dd0baa179c8f7919109c3246c988894887df0fe41ff84e082d705ac05685370a820fba0b5c0ad166e05ac1f7c727135d05ae2c7816b1a8a235a0b5c18b29e502b620f858102d60fbc056865707f2204c3b6913b168e4a7c472914912d604bc05e86a50caa11e44d443ef8cae0fbc40984938eda44ec472846312d50fbe20f858102d716d42d9858f0b2e16442c983fb07fe233c4c685310f85031e29888b6815b107c2c086d310ce195c20f83ef07f2204440987dd0ff21db489d8b47253e23948a4896b12de011423f85fd16821f143e4851d0a8a14dc41887530d4e22844ba81310b2225b40b580c7015602b496484928f8755cc45346d38b66163c3694657883e195a369c3fb07fe16d42d994530a62165c4ba88a12ae6232a32bc3f91fbd14062ee85e70db1107e2808657083e311458d441f883e195c36989788caf107c61f83f90da6195c4d18d0d1fda342c394c5bb0b72456232bcc3f083e195c2a08c1d10ba263c4d785dd07f6179c1fc86d90da21f0c24090ee8e4f16644c746d38dfa17542f384b70d821b4a377c76f0fe61322369c3f90d563fa232bc53b0a7e14dc45891551345107e61f851d0b02107c24c8c1d102630bc29f853713124554453441f987e160420f881310861bbc61b441f8eda44ec1fc841e8a0330fc2c083f9169e221458d8979186e204c3b6913b083f23944b580bd0caa11d45c9416b817e195c393872902d6107c3698500986f14742d88c2f0b2614dc4c44b1b987e150461b896e92f3268c4bc8589163522165a78b471026210c377cc45187e14742c091550dde14fc45885b10b26229a377c6ab187e14742c083fb07f230bc44289af0892190c36886ee985f30bc2d84c45987e151c61b9155114131061de83d6910b455444280a5116130fe1fc83fb088a30ee2ee85d50c8d30de2c28b1a986711847f24c2f8b2616444c649a18a4a268260ec3a9182f1db489d8deb11c92e4e4ca849912fd2d063b6913b19b24a7a270cb4109c12d3e22f845d1b452d1e3b6913b253e13148a44b3787f20ffc2c18b371683138c59cc6a5025e35e259bc3f907fe579a58ec3f907fe1db489d929f229204bc35284e896370ff41fc94e708e61954587c0bd1b45293e25f84c11af108c6262823093a3012469a49038bf6555a47ad0c109f23daa344c0450c020934344823091db0cbc986488f8c96193c16248518b9e17643394849964a04ec525482f8d7a519223fc5f908fd207640e8f5709e63fea40ec4f109de3d8a261c4c31e2612fc79044c3898613047f447cd9ffe1b84804456584a215923c3c5830b791a7e1f583e3075e1c6a31bc6271f8209547db462784a209347e945658a0e095484e4507a1aa093485a43918bea094464e438b8c562142124c5872bad06f602d808d183a53da046c249011a37c40de9605288e0e446d683151bfe1b9c36e838a87231b94376838b9c0618bc6fa4249871602341248df4871710f40de4249849202346d696192c2e06f2124c08d037a5814a238315049218f490f81bd2c0a0924319808d1be9092604681bd049210f46fa4249849202340de8e03288e0c5436d8dfe849306f4a238315037a581431a862f0c7602346c38ddd1bfe357c6fa8dfb0be254c2046c1bd011a10fc12442d581a6044a124c38b037a581428385650c7a09242ab855f037a0e442b286270c6e0b54208869e85ab06f4b0286350dee2d1c31e82d5071e0e141608b1d265225aa34fc1bd2c0a159431a863b05aa293c6f284811c4118de5a18411167612642de8b4e8c4f06f4b0286d70ac9172e1d4915f12d5092634f8d4f049235ea2b2c38b0a0e36f41c595ff0a0f0e4404681bd0c2a155c2b283ed0c4d0e4604681bd2c0a18541fc86fb0df2157c2b28435087e0e4491c863d0a22141c5a58b4516a21e1c24085211bbd141e2af81bd0c2a023421a843f0aca58141c8863d0a220e2c37d83f90df248e431b850717fe172c6cb8e0b04b636e41f693c71c4e130c66d45cb837a023421a843f2c0a0e4431e838b0c6e12046ef86e11bdd141e283825b0f0e12046d48ddf1bde13cc2e547879bd238ac2778e0a8c6f06f40468435087e58141c8863d0abe15942888bf50a0e511c11a8b9b059e506c5e945079b06367c2778d8a872306f430a808d087e10d41c586432c0a0e3c1c283910582190431b85071b06353c6cb8d8b049212046bd8bf107da4f1c6cd84c3198118de37b8b45163e1a0c70591b30dce389a283c1bd07160e4430a808d086a10fc122869f1ab6358c6b783ed278e12046b9890319790e460de808d087e10d41c596050abe159431a85110722) (ReplayFast.packedGroup 6 0x220a43cc0c7070a21e2467c0f9079e46f2453c3cf284d1f76a68927105464792394cb710bc720643a183fd873631021fcc7dd114d0e161fc8385187e540c06383fb07fa0fbc38e86f70e521d8c488899487fb0e141fe8c3f015a0fbc2f1899887fb0e1461f853b11ae0ff21c2c0c70e460e1245bc0c712c9225644a80c706ba0d5c49e4895818e226c1a8889490db392c280cfcf033e3c5a1fec02f004a063c8058f650bc631d446743f987f60fe42ee85d50c8e11221c2d503205a0fec80585011ff90a9e07182a6818f338445b88db07860e144e18597018e0ff4a8185b3102244d489781e901c6495c4368936818f031c1fe8385125e270a45bc0c707fa0e144e188b7125f2e4c4c189ae916f031c1c289c30b2a15d42d98811225e21b44e5893690ff1c6ca8e486d9b9e2652063d50307f60094015886d0202031c6478d0f10fe3482436c1cd018f0e144e1886d149e0ff445b86f7018e253c2ba95c1262224da45bc385149e1c6c1f2894e90db24bc1c289c3149e319c2ba88b70a6221b42d84c9f878a327a497ca4f125e33c436583c9129e33fe1b091d699e300bc012801d00564c72674c5311161253e1c289c3116e32f44a7492f87fa0eb41c29503078e098c674892f039a0fa41f1871b0dee23b2497d50307fa24bc92b4ce9878e4622153d56f054d21b6408913507fa540c012802b0202495c4364ce1870a335e2ba89c299ab0e946b04c9f86c24efa649cc93209a416412c8e609927324c748824f2141324eaf1824d1d0108ee81b823b049a094411c90828477335411d9078934314ac4d04c3baa6a451a527c9af12430ebca4b43fd87fa24824e5c3c92a0603e4162933d05860de419a83e292ff123c77047ddaa0633a467845e3aa060fec7fe848120590ff62f183fd017a17742ea83fb07f21f7428e8385138615d41d281d90eda204c5b843fd87fa0fe423989cb08e92216a8594968cdf14c42d845e38baa007433785e304423e4a2f1c5e30cde540c44294fd217122162f183fb07f230ec224866f12420a0413e8ebf215a49fc4428ef88bc730ec2f185d50ce619bc88795032226007401590b701be324c764473b9cf6093474647278bf2387a337c3851726270a20fc73b0e010e16a8185e30baa0fec61f841f0e3216ec2dc83850ce21c9c4bf8d1f22b237947108df70a0312044ca43858a020eb4a818c3f083e16e42dd8719005619bc32a800322b20e14b088a4f2be233fc19a9188949f30fca8185dd0bce14ec527466f99ae1c9c6148c9f22b114061d68c3f083e16e42dd87190bc6175466b80d30cde327c39481cd0a01327e1c78c9e8a0330fc29d841f2a061c64280441f99c216142c385830baa179c3608c3f0aa23434aa8841e9a1b0eb467ec3c507d1107e2f185d50cee25fc20f911e99c3338467ac3c5297133c6a8183fb1fde3b7c2428ff699d3120c2408ee899c3540c2ee85e70b8216942d38a4f8db2293a66dc0d308e521fe247887e99b33e4cad290748ffb1ff46fc4cd7804a07e48ac837d071e02341494cd5a0de08fc84f4ccf877a0d7473e4ccb81f25412662c365264133062ba91e487cb0eac1f24cbd8b2a30e2458c8b1096513ae13e84ea997317cc0238251272532de1288f92995b038c89947c381f21f0a654d55b228932161bc8335057d263605e811293131db4add495b88be117475a48a7931a262445388cf12b60d740b48c7e9397178c2ea8c850ce525fe4bf89ca99473f7c7589002993f023414a4c99a9aa314a64ac3a504fe0762644c08d071e0df414a4c858b1a19c2640d5af226e243a45dc0ad117531fe1cd95f698f3358409d876498eb26340b488a698df0b449a44c6da3d20f5a635d57b102522b624c85b28acb14c429588ac8a0f15942834c678b26165c4674c63a0da432c11c909698bf16242744c4d811a4e22624c57b0d5e455a622c1d70eda1eec6204c37a89a1fdc2654c2f86aa3e325a7c4c31e312d1e8a5890e935b0ef44d643e586c20f9259bc3b3064127161fc83ff0d7a162c274496f8d5625ba4d6c3972a32546a4d4c6d122ea30c24d1d0512082090c731498387fa0fe433680d3233518a631481fa92df0e748ad493b8b5255ca470c0a5039522861fc83ff0b16138a20fcb37114214742c1858b0b12155c2ac83fd09aa02b445d8983138a107c4b785b51022204c40c91350eda1d0c259895311c24c4449d48e1876202b44d189692a3a23848fa899893470e6c1dc83d70696522a4b7c9c509322662492c2dd06c20f1419f441f815a260c2f185d5003a0fe401580df0cee24940628c531d8a3b343b6845d083d22c68d285b4914326b4017801d02b23c9459b85871162163445083f912de43dc26289a89163268c09d88b092df12645a348a192de04ec4504b47914e04ec4c449ad87f23fb4017801d02b202b44d684c51e492d061e091e4966f34ac694915890eb3bc4af5486d90da21fc8fa8874963b1c4c58dd1e30b5d1f061ad87c08a031404527c0ad133223844dd86d1201240ac2428c9a91af161c37b83fd07fe235a4dfc5a50a2126be05689ca91af073446b498f9b9e45dc47f497f92fe196c4904979903a3d6a4bbc2510472424247ac8f5215d25d62d2851292db0f249f7495d8dee1c724a4c3c7243924be0128d5c923717ec8fe48d78b4e15b2465c3cf29b52216247899490cf)))) (q (q (ReplayFast.packedGroup 6 0xa7ea0d87411b1a175c101801b040a008c2f4820718c60e4c0fc8d970d86042c15f8907121236646b8829f195d318e2eb85e907c21b0c4848c6311c536c600d802d0372055a631c2030402318a3a0c91f07c61d0410082030476177c2eb86468e83367c2eb85e904020e541d589c711d21604361895522c21d0413fcdb1050209fc8284db19d7a09f47604d8d9b3e36346d883ab1b66175c10185e904021b0c4d188e3219609f48364db384060804484895524d609f47328243208536c61f48d8d9b3e08141038d8d072608041018b6f1a02341413e88e29b1b0f8447e8201040621d26bbcd771aeb1ab46ba4741817a1d0442a49a39346363483e823d1d0936be07c82be9b3f000c6cf916a9b5b40ec12290649b5341a412290409b3f367c6d2c5df0bae080c10086472411367e47183ab072a23a448085811b3e1dd442b86ad0e05367e48085810bca175c10081d90ce235ea6cbc01b004600a406b81f89b27081410383ad2b3256541c94d8f929a1ab44e34d8d849e08e473a4893828a224a6c5c203004600b41039315031d361e2c294689b073e249b48fad047a3e5a690c59d02d234826bfc3a12a45282e376901092132424356892292e31eec978495591d21ab4480489d913a25c450589549af735ec7cc827b1f8535ee140827f1f1535de4a886af135535d635589409ae73e347d282391f6d35be35e93a09ad718c49774d679ace436c36e90e89acf1b7c37291189ac716b49f28a8c9abf279c24c89e49abb28d424c8a2c9ab70f24a5c49139226079a6acc583082246c42a0856309c50c8616e83630641355e7ec8fd10dc23f4a6aac5a718e9354e1dc82cd22b9194e13586529aa305a429394ce9a9f0f3c07c81ee9a9b315c3dc4a5b8a4e296a6a2c3bd06ba3506a3c877307f911f623e84810f6221743884d37873a521c1ec488384c6220a69ac263237a220e15f916911060a4a622c39b188934ce097876d253d1da60d7876907ad34c689a91229a470ef41cb85812a4534861dd8d1fa686079a68ec76d2276454a68cc3b30e1534461cd835d1a1f40d46b04cf1877a274a61bc57b028a30da147c289051e0e4a051c0392a7d0276051809d0061338612192908eab00ec032875499af02bc028801c917f3184abf847488f30c8c63084788cef22fc32586b30ced0b6e6389235280d047e08f82db0ebe05ba647c56f0b61051e94f814711c931d62c285c098cf05cc0bd88b6988f015467d841b0c221c3a326c64d0166115a00ec01d228130fe00e8d5898570074ada4c27803a562a611c01d1b61304600e8d40830f00740c34b93803a35425b8c01d1a612c8600e8d54922b007448a45c9803a1722527c01d2a2922fe00e88be949b0074a7749cb803a47024e2c01d29c9270e00e948c937700749874265803a09924dac01d23e5058600e81608bd700742f54031803a00c2117c61f00ca094c11780650bea094c01c87910f2a472c1a3821306ae024a4d7cff10dda3fca02bc0572715107e2b98595083d26862bc94a4933300e40318092932b04840d8804b1081260e5e48b630cb62eda4bfc08d12fe30ac1268c1e92ff023412782591a6d1f1e64687c72c2925a60328c1092cb023469949538df21bdc3089612929f18749fc49478bf2011c13e9500927b08e41278c22927702346a78d33047a309a49bcbf50d062e8a497c34f1901244609d81d491b700741e5826305ba4c446c081d12b7e50040189571188d235e1d480c5295122ee02d8c61274a4e1a39cc25104f61ce245bc01d01965602450cf531c8a064c788489b821e055a44ac895149a0d44525489586ae0d74590484982722122441c01d0c1e545243dc01d0b9207e2434c01924f9210e0e5832b0385118e42184631d8e1174761446388c2118c8784843a20e3b2c22f90f88caf56742f38e4f04863eb22f3c25d048a39022eec5970b6620643a1839f0cad17566e7913123e9121e1a8872887ff0d8c9d340ad86965222015c52513a5007600e802b19ad007601589c3003a30fc28e853f16e22044897802b138622dc0568c67293626d21fcd12507fa04bc9be40c789f23fc2056c01d018e02b44e18543187d02b645b80ad073615d41fc801d16e2204440c912f0e860ffc39495a92a360f340bb834b0d964efc4a943ff916e0fe42ba80c716e2204c3b69125025e00742a288a087f715d45b88811225e526a1fcc51d018e073445b839b015a14941fc86f70b16210c45091590d7a04bc2d489472a6e44921fcc01d07f60ffc49d89ba87df0f340bb8363277d031e015801d29c60fbc1e6881b02ee15444e188b7134217742f386d9018e1ca41a58343277e0ddcab0887a87df00ac4e1857529c622dc06385d50bce0ef44d0871f0d82274c81886df0e5100ae015801c870b03e4a6e410185ba3702015c547187d00962cd84a50ade16bc408912f0ff21c4424384fa803b00744e18c3f07de00744e18c3f0a3a0e1406380250056150429d89af11ae04041fc45658f72243a017d00512fe3fba00ec0c70aca007444188130eda00bc434889b0e52449444a812f138921a62d680c7096621a4825893c805f031c2b2801d015a22ec4348968803b147400e853111750076017801d1142210c35e8156910715d45b848798a6221a61ae87298aea1ca22b2c575070a159443c839b16e2204c3b688691ac2) (q (ReplayFast.packedGroup 6 0x15cc0154d938dda40526c6c6ed1fb1362e2ae855b23ee375c9d64d77862a4ea208cc03b25c9002601d8119001221043a380929aeb136c67d4d6f823606540b74d6d866a0ca4096475b84a21d6a6acc1cf138656fa672c3bd0b2a33926a0c12f03b5141e2838f929a6b0f2c13182bf04661bdc1da8d351386073ca7a4d35876a1bdc1e582632b7e476c69a4d3d873647aa699c35111f933fe2ba83bb0b2e14c42d894cf10261db467f8d2f873623f267fc195224933f61cd87b90f7644d43b69123032e075a675c59b2b850a3e046828e99cf14e46b7492f872e24ba488c57b1221235e2bf88d699c31654a4d4057811a015a624c145189108c6022823099630194af64cad811a53da3edc08d0fb531b604693b698a301946704835809620d260fc3c519fd20be1d9882e8d73163435c42158c020852590c5a32b89248e1c08922938f02349cf464d88d219324dbc609294526ae3328ce6934b0234697499d811a307a4c2c3cb2ab126061d7939092c30ea4a284955811a399a01fc03f19611a4e129869292a358149f54933811a33aa491c38f16410b9617286a2923f4f9c14b4917a926204247ecc6d0b61177e1da866d28b9008e48f8205040e177c1d695990caa000c47e802311b923f64e38205040223461d68293017a566432a8da28bbf177c468896091bb1bdca9e48d192660b3c47e45e5840a081c37b83b52b32195400180230725177e2f285df040608141e586870581230e101820505820afc33d8cac91732db41519144916b1a0c81645e9a00a3f9c22e90228053169c2a385bc80470f341e585e50bbe1a1c10180230052042449982a7854e17a2454c6010ea9222e2bf8e7c8baf175c83f823f218d175e11c8251212908ee2ef85d70406080444588fd0c8e22a41ef823a91531bdc44ecd9301ad222e1d78cfc8bd33b5c77482a11db10c7e1cd8d68863b0d6c628431987960d2214fc39b0afe075a13fc58724a500b63dc912f2b51006e00d802d113a230c13f853502b20c6414f85351aee175c2f486c11e410c6618c88c3113a09fc29a89170bae17a4360802d003605641038201116a0c9218cc8c3113a09fc29a8917069622e41de88dc84ff222c18c88a911a20f44100831d06ea0ef413f831e922f175c00d802d0bd208040ac8d6c91a30c64461889d0bae006c01685e911a122a618c88c3113a175c00d802d0bd222a4468c6c302ae44f46bb89b691530c644458d3c8633222c461889d11720d744548319239a160c25483bd0b4a0e6c1eb8d410f710c6644e88c3111622e41ae88a907620c6449148a99172175c00d802d0bd21b0c0ab8951227a04e46bb8f3e86330df41bd88c311720d7444e83bd0b4a310c68789811356161425483190ad9222e1a588c3113a175c00d802d0bd2245c44e88c306960e6c4d288d11172222c1dd890f2ad636343dd88a90d4a255246ecd0f135523461de889d130a0e6c1a583d70f72269436585a511a212a462b88dd133a0c3c188913c91a30e6c1eb87b9226a343c46185d70406006c01685e9040e08040ac86c111a20c949ed83751be52696a71889c930b22744e383bd06960e6c1eb8d8d0f761a943b6913b253e04bc89e943f07360f5c3dc912f130a167ca4c494d8d4a253245ac30f062244f445a91551349245e3618157227a34cc14f89ab0af63112461c89d122e0d8c1a58d591aee0e6c46189ab1b1a0edc1dd94db11a1230e1cd88c312a25134a0b876d06de4f72461c39b1b1a549c1db83bb29b6230a6acc53d24f1245e48b889d0a7a175c2f486c30bbe175c323883a9a83494c62b88dc92ab1db44aa431f8b020e6c1ec831f25bd245e48b837504063db444e4d3d87620c72699cd75136f0a7c6bc427f8406081413f950d05810c7e35287bb1a660c8a18ec20704020c7c59c831c933b0ef41cd8207040216046c68d3d1889250e2d381f284eb1ee43dd87af0eda09d4add489d877a17a42ef86d90406081c44e834b06a20d141a081631b160dd41e689171186250ca3c913127b5245e10382011b6522761de889d1a8226da44ec3bd07360f4410382010b0236ecab58d8d188a39f44ce86a50d5a04bc05e894306460c941b183b111ee245c62882d11ab222726ddc3bd1a8136e62c292528633006c0168411275a579418c81569b6b08e412890929b670c740a991cc968f15cc1ce8351168e46426d8d1a32b95367e29d85c285e31e1c2c182f09b371db42594d9984f632826cbc5731bc1363eaae87b89b1b4b641eb4d7187363412687c39b1a1d35265b693bb2289323e2958c8e9a0b165c2ba83d71cfa1ee405e913503d2038c0884caf8b2e14c4631c5730b61255694f894d825e44f24a0c52f2bed24261018205079e36ba483c5950e29224e2968c8e853f0a7c44988a88e833c9c75182811e610a7e09d8139128109fe499891f059a258206bc3c5123e506c2eb80d70dee1794338827f0bae17a437b86c31b1e388a13fc5d70bd21bdc36182011b1e352413e8d9a81af035c1028207075e0e4c48f89070005035e2eb85e91b1a1d0448483ab07c2035c3618db11b1e22d47a581391299035e6c6874112120eac6d8829f1b3e175c10185e9040206fc36180d712aa35dc27384412411035e2eb85e90d86006c100802904fe029406b48f5903a23d2484c29f1b3e08141038393120f0804680827d1a09) (ReplayFast.packedGroup 6 0x25421a8e54812b08bc80f8837041a08bc80f824b1f3e4f247ec8d2500b20bdc7b18c6d1f66091c21e9015034a500c04a42f7841a08bc80f843d202a092c7cf93c91fb20694044816303920bdc28b881d14a6127612c8fc685ef08bc219901e84bf1bac817424b845e407c41b82c7045e407c21e901500ce107401c87551f66092c7b1881d0336024c3a387452396482c97984230c4640ac12f8eed0906402212fc2bb1f8e1e9448d902484971d547d98203041a08bc80f843d202a092c22c803900b2048419a80831fb200c48d480a90e8e1d243a887e52012097c77682db8906127a12fc20319ae3f1c9e58eb884970bd4106822f203e10f480a805908663fec41f902f04963f643039009083612dc19a8f630a2e207412f82c7849e3f1a12fc19b00ce266459d87450e96482c4008423093214ca125c5ff007246a417b825327e108be1178fb304be08bc7d982db19223fea117c2c70822092c3a2868d08f60a741178089041a01643aa8f9f0626316c7e3948118e2057cab193071dd90b1e106883f205e1b9c80a84db27c20ae2125c24b05731d547cf424b845e092c1068313057210440ad819101290ae6106883f27c21274817422f845e3f1a12fc2b91f3d08be106822f05b6097a117cfd91f6608bc7cf93e70d51097e15c8ffb1fb2137c815861d04be3e7c01c91e11dda0b1c80442b99f8e0b6c7fd820d1a4a18549e38fd909be40ac3958eb9006a20b48128a4f0dd240bc95e869d051e0ae4083472b9ff61f547b181991b26097430e820d1aea409439580948fab083402c87d5202a136c0d981f68fab0224321851d0899137e12e8d9300ce083426d90090fda4f042f78eb919f6409216dcfc705b640ac30c8431202a083412e87d5012a1bb437383471fb240bc8198829062e137c33c86450e0a17bc81247d5834a066c3c5cfd90cef0cd47b145f184ba3f1a16dc431202a0c247e3820d05b654a481242dba7ce24147cf829d00720b6a24ec4db05f71b9c80a42f58eaa3eca10fc615278d08367e3821f087e083480f821f202a0bec7cf82f507da0c2217ac2f5203d0c26373902e843f08347918e55006e087c1848ffb1caa3ecc032901f04ba20cc2f78091204a1d143468c55093a11ea184ce55043e3ecc106901f04ba3c8c01b900923e220cc81585f10bde40bc81283092065087e106901f043e19dc815421f843e47847764685a0660c24817467784ba3c8c01b82fb1f3e3494804881f0fb50bee10f8eed041a407c791804301b617d41288fb30f16395441e90250c1a1f5441291cb27c6202417d8eb904de40bc2378cfb0cee4024342902a8fab407c128883901b63ecc80f82510faa18fc15d9268907b036c7d9901f04a2010c48d91cb104a4fe430c87828f17407c128878b2396209421a8839929e3fea3c5c25127c6202448d8eb904de4094237927e843f083480f821f1f3e17d4128878b1caa10d47fd90090d224a4c64e478b843e3e7c06d8fb3041a407c1288f23008601849e88ca70f161d1c1a38eb9204a472c414860d08de33ec40482fb04de40bc33b87d5a05618649fc478b841a407c10f8f9f04a23c8c021878b12350b6e128891b04fa548210fc20d203e3c8c10f8001007a00dc75c8e5505b6185402d8d2500f206f43d08c4d1ff6409431c902b091e31a441e87d725f5087e30a805b041a407c692821f1caa212c03c81bd189a3fec31c806d2056123c97d952f0faa3ae441c87a118d24092425c21f1caa083480f82db9f6631c43ca87d7086a3fec3489008843f083480f8f23043e067c0c98fd91ec60cd47d98c710f2a0d1caf7421f84ba349416d8fb3043e1f6e6568ffa85eb363480a421f84ba0b6c7d9882d276640945cc902a841b20dc804820d1dda01b47e38f23090610746928441087a395480a8037043e06847d9808f0e8e1d148e5920b084a108c2e3881d01060cd43ed8fd91f3e093417a420d9e46212c03e8075010201fc7b18e551ff63ecc7e38037048608344a3484b928e10cc7fd8fc710963e7c2208e551a4a1f6c7d98f23034200dc12180652806024a425c84b2011251e21e901490971d547d98f231f8e010c22084331caa3fec127881f0f074784815475581b63f1a354c6e9205d036e3548e5501b63fec3aa84351fd51d5680487551dda1aa472a80db1ff608e421d8873203e3ae430f937a8eab1aa472a80db1ff6484c21d901e8d531e0c80f89691fd61804032823920121aa43aa8c192056116422e826f012e40923c1c9691fd6180403280db1ff6187c4a387831096409424ec29d093a40aa4b4c03912d2407c2fa883292d3036c41bc4331ff51e0e11c861f08f61a343c1478b8f160d1c9e840db906e395406d9008906f402401c88370c5601cc11c91f1205625a431687470e8a472c346891b045a313c8124837a03e18ac039823920c21e0e2fa88230c89036e315823924763bb406d901f0bea32743ad882326323ae206dc23924763bb46d18eb900924c6408587830f8a036c41b4da3847221cc41bc4411fd51aa64b4923518a11a1630c8203103e20ac3228ffb00c620a47b1834719ae025479181a125fa142480a402b8dd23f62002c45d0c9218642f983f1090200acafd93631906101c3e98005008a3e7c3548f230cbb4f9c817402b890219243e287c9241620dc41887e508421a1432e849b0782))) (q (ReplayFast.packedGroup 6 0x23e003901f0dce40bc3768fd9000a395401f80951fd64a0c791808f1f3e184c9e3408f807609f4481852f194101ae0028e55012a3fac01d8007203e17cc4194005a01201ac8128fc7000a3ecc06d8f9f009a001c80f861f007e02547f584d724263ae4776810b0522499a035c007203e00147d9861f1f8e00fc04a8feb0be6191403588251dda46ac03a847f1d72042c057900926c6000496087a6800b3f1c01f8007203e02547f58d2500f2001430b861d1ff610e48049015011e024c812845d09d63e7c62686130611024e003901f000a18747fd8439202a1864815802b800e407c3738684800b001401f80951fd6001c80f85f30c8a4e4c41184592416402422e84d7204a3ae401584391ff61a44776937b24fe0a447cf402b812a3fac01f8007203e00142f986452012135c75c939308b620948d5840d0aee209c3d191cb1f8e405422286e70972322c8178f2301463e7c2328213132a4dec13c827105d23d8c7768847005602940dc89dd1fb20bac0ef402b80920574091890507960a741a1874d05ad0016003901f012a3fac0208045008e3ae47918f9f27ce1e848179025000a00aa01fc093007e3952049c0070be2407a01fc007203e024c0549025007e3ecc003901f1a4a349c026957f1f8e2164144825b11da3f6201fc007007e407a054c007203e02547f58fc704ba0914128825b1caa3ecc7cf8fd9000a3ae425e87270f063bb2002c3ed205e001c80f8d251a4e0a34918902b000a3fec21c82fa800b4024003901f012a00147f540978e0a1eca049cf9f04a23f1a047c007203e02547f580490096013475c8f231f3e13046cc406185c652f201fc2451f8d00262f08672800f001c7d982b90012395404b80611e464f2401f4061a012197c316902b0012395421d8ffb000e3ecc04a8feb0902446c3e991ab00c24d7201fcfd927ce097a004c0071f6600fc0048f9f0c123f1c6289211205500fe0038fb305721e541a387912356001c7d9803f1fb202547f593c91e4631dc817940d1d7232c47e3403f800e3ecc03280951fd600ec12380091f3e00fc3c8879523560d1c3eb8cab012640540c8819f03323c8c7b18121086e1e347fd902f247e446c2fe859908164acc228857709761ff201fc0071f66091c04a8feb007600fc3e287cf0e9e32ac80a8437269a3fea01fc0091f3e001c7d9824700ca02547f5803b011e3fec21b9015255a402481780a30b8e17e4116803f2049028e04a8feb0816322c22e845f1e4640941128eb8811f001c7d98247254d00fe14e80071f661e949128fc680130bd4003c007007e3f6472a80091e4602547f586931f3e015e3049546807f001c72a83351ec6018c04a8feb007e00247918045011e1d1c8d58c7729e240ba01fc0071caa0024791819f03261e2a003c0951fd6002479180451a4a271c7cf803f000e3f1c7768eb9201202547f5845f04f608443a987c91919001e01f8eb91a4a271c7cf91e11f8e40ac804827b012a3fac00380a8807f02547f58d25138e3e7c300807929f20f2c0048f23009200fc8f082b10216245421d80a71ff6110c0b990151ec601c402b403f9dda00fc05180a988763fea051cf6300d202547f58d25138e3e7c30080091e46107402b80978886405202bc81d230900fe69289c71f3e002479183351fb202547f584431f8e405412693988013080c04a8d251a4e0024276803f1caa110c03c804b08764054a7c83cb103a04840d8883518e60cec01889bb227e09a42ad85510726226c92581f6807f402404a8feb007600fc7b1806300ae3e7c9e493e71fb240bc0cc85fd011e1d1c8d5840b00c3117422f90250f423ae202bc2c7201200fc7b18063012a3fac01d863301221d1c8d592c526b6409201fc00909da18cc041803f085e3fea01fcd250106015c7cf83351fb2127409080951fd6402401d8089083a019c3e38eb900a20244223874703662102004d009012a3fac00493c91f3e180402383351ec600fc72a844300f2012c0dc90150876029c7fd807100c23bb424184230fa646ac206928b096e4b1c8174061812a3fac8f0810b20563ae42409374807f02547f5800927923e7c3008047066a3d8c03180611dda3f1c127803f0122306475c874704de02bc02880fe80c302547f59009066a3d8c03180890c02011c0718fc7022a093c9e88c190e8e09bc13e91ab204a102c4fc8459090a025c8154009815239547ec8203012a3fac69280a31ff610dc04390152012015c24e81a51f3e01847e388731d724c0466b80510e8a3d8c0e4875d00c600240b74061812a3fac9e1902f0c0239540d290091dda01849808c1902321d1c13784b723564b14812928f2065028e0548e5500ce3f64692849d041a01fc8f0805720563e7c31180a2841b3f640548e55093a3bb472a8067012a3fac01d900909061f4404840a9840601e402594f9053a08bc0908835087600c407990091ff602a4776806d041908be03c94f9053a0f2c69289c71f3e012c7ec8203012a3fac7b1834305c600c4054843b20123fec038820d1dda02bc7e38eb9049a21ca106c48325ae108a04ac20d203e02542208e54841b092c7cf80951caa402421f9015045e3fec30e820d05ee208c90592f30d223d8c77687551f66080c66b8fc70eb63ae217bc24b1f3e08bc7fd83911f8d092e106865d012a395421f82fa845f) (q (ReplayFast.packedGroup 6 0x15cc6d891908a1304fc28445eba28a17962428b6c8b7f4a7c2c093548a67161c38c85be899b1edc26645098d5e1332275d13b0eda4a7c4a69148812b169404a4419845a00c420c84e289bf1af48b244cf89be13cc61844c987ee0fd42f544c78f72184a232c12f098d116e3dc952a87e714ec1f8c06b24ca170a13fc45b07e623341f9827f08ca0fc41fb85a709921b144cb89870af2142447f86ab0a3a148429788531316133c45243f38bca0fcc30f44cf8fe602940bc84eb099d0fce13f85a70f860fcc1fa859f0a6624e46e7868310c21cfc24b80e3245114ce13f85a70d8a1f0ca71859f08ca0ef41fb83f50cee14cca3c4677925a263c4cf461f8bca116c46f859f08ca0ef422d83f707ea16043d887e910ba2154a3c88ff11aa4c8c46945e588b62364264c58704fe169c3e1925300d624d428e89b30782179213fc61f0992116c13f465f882e53aa13fc86b04fe222230fc4650a3a14ec2a08547077a17944cf861f115d19763578c368c3f0fc41fb857b02761bbc95145e587ee0fcc2f245f18da24d7ca3c45e58da251e42cd935e868f10441a386a51a7e579432a8b0f23ed16663d885e48993116c43585a709921b1444044c98b0211941fb83f511fe21343f5859f10f9119623285a712c61b1426485990b3e166c4c3898b0a5e3164452459992c611946ad85a713920ea42cc44c988ca258c6ad89c908ca169c36285f10b3e13244c345f1875211942d385998d8a16622f5cdcf0b3e50d2264c58107e20fdca1f86ab242d131e35e913c88cb236422dc4c70bd61c644b18993098e17c44be85a30b0e13240ee948f00d626cca48845b073621746c584650af6269a2f8c5f10b4a131c2c384c90b7917c62d189b3292217c442e461386ba0ff22f8c57f08c917ae26485c289bf0fdc1fa84de8bcb2174a3c45d7873a243a2e3d1350efe1ee4431890f0dca5262299c5812869131e26389c90b460fdc1fa85810fd61ec4426885d0a6645222ccc9a707ee0fd42bc87eb2649153605281c28a671b7461844df8f02079a263c9c909be131c99189b2898f269c2d184c68a130fc41fb86ab0af2485c47f44fd873a378436f890e89d704bc0e144c98a3a14ec2a384c909be22ba263c579098d137e2ce83f707e61b4427e84fa899314ec2a084eb0fe2132428e859d09be13f68cf885f292113264cf857b099113ae2a0853b0a3a1fec275854b09be15ec4cf44eb8a8214ec27585a10b3a262a275c7fb0a3a0fdc1fa84df133e4eac264c51d07e20fdc09d84c8898f0fc41fb83f50d56131c40144df87ee0fcc0b484fc89a30eac91e44cd899a153426844db92ee36b226bc287126512ee2988a7c89733cdc743449da26a44bc45c447f85ba2cda232c3f507ee1ec222dc76d0f761dac89783bd07fa373ca3c834b1746522458243478b1235e48a4812f10aa369c99a433b8cc208120d9c5870e1d06c60d881b2861301cc94e929b10410bee2d382f7830e07ca100c04704010bd61de839d2ba615cc1eb86e50dd650f4ad442ef8d06479a175c39923d90b5e743824720fd0b1e27984ef1edd0ae607c82c2855b3dbc7b984ef1ee10a3e12882128037006c69a428d80363562144c01b19ad027600d809c8503006c63342798036236a13ac01b116d007600d801c84e3006c61f425f803630aa125c01b184d061e00d81868477006c5c9422f80362932116c01b1395089600d89c4842f006c4e14211803626ea106c01b102d081e00d89b482c3006c0b04205803617aa018c01b0061080e147822084032084300939680df01bc95541df80b635da00dcda500350476828907d047e431206bc24f1ced028e1218e6480870f0415640238b0e00a200dc86f004623ac021890911ce0ee41cd801b1202179447181df04c24d243dc87bb225e1ebc3b680a30aea15ec47d88f3264651e447b40a38402008c02185e503be3e2c7e488e3040e07640eb8d7b025e0bbc3848705064a23a200dc02311d6010c10086fd0b02006c10b88fb11c6077c9a48f8b01461eec14089888047035c02183c9113a09bc0118d068087010c08e823b11d5047645e8203023a008a101c8bd07360eec10183d90f7244d48978d4911ce17544774043920222f41028201041a23ec2ba8043042223aa021c3bb042e238c021811d859a239c1e588c280870e741dd859704023e2c96f83d923d635a413a95f319fa010c08e8788842f0e74100826f00460f6447c87ba841b083448082050402084646880d6841b006c47541df91c623ac166886f1212239a0d9c95b1d5906c6651895b186505762eb8fa082330d6c4b740ff8da2001206dc8ff109a44bca4f40a9a87a5242051c5731a6d025625485350a29024e0ce81991c99023e2c6870e80d714ec5d9403f8da251e429486f28057085c611400780d202ac39740059f8e01ac7d9803f000a395404a8feb007600ac414834727a23bb403f80070892113c31f8092805700ac80a806b1f6600fc003901f012a3fac3c7902b0c72001472a803b0be6191430e8ffb010e402404780910e8e46ac9408eb901460454003901f012a3fac80480051caa00fc01d808f01221d1c8d59203085e14ec6ae40a3810e18e415d80af085e538c08440938122023e031842f0a123d8a015c03f000e407c04a8feb0f1e40ac0358fb3000a395401590250dda3f6404780630ced) (ReplayFast.packedGroup 6 0x212c2d688a5005a1c8c80b8107205a14ac42c88b782a64ed242cca0d0d0628aa425c02d114a573c22c82e904de405c416852b2706104442c93b49067212c41948398a6220e2452c5ad0e462292457c39b06ba31e2455c8891ffd2296444900a913b18ec317844c90cf05349d6485986363fb44338fa0908316b46ca47b38b5a1eca3e3c58d049500b60168a208b7f2274a26402d943616fc2ba87c7005a286ca7185ad0b2622b42d88841146e573442c48418b2622b444d8b4713c912462c9845109321242016c7c70aea285c1cb9057005a16544f3890f0f761efc3b687f5224a16cc09793b5111100b650b87c70a6e12a42ca8c3913ae2d94365802d10811f1e3e38a1b0b7e164c6478a308f8f28ac50b944d0eda1eec82b87c7237d227e09793b4913b1db44098c8e91374e0c59c93b4913305146224801876a154c257870b100246b230dc15b0c363c92446c1cf26ad202640480cd0061186e30d89d902722862444ca2d0932289a440c44d088e181c20d487d877646fa43bca2f093228a23bbc5970eed21ce05b845690df06340c2803090d70d6c16783da90b3165450a8a2313ca54ac1cb83510f7e171c8b387f516da12142d9484b8a5628ac2ea8a0c908354ac50b483d8baa28ba41cd38f13a920de2ca85b11022204c89a913b16da20d64f489e311fe27b2419c52b13d120b6295853113b119ae16e83488ccb33c4ae08a06889719ac3328204841b08342254809901200c2413c6d70daa242a40fd4af288e112a265c6ab0995205e2958ba09013099499548058d9633c2401c17f07fd200633486c68ffb14c42958a908ff70b8c46e47ed8702490c13247e98a562b920bec53f006202740be47e58932287a3edcdcf1529035e06b90428faf14ac6a140098ba600223eacdc110211f4654c8bfd153d0c6611a83188f9f0d7468d92a28f9310442a084468deb1abc37a47c786de505a266c34f0a5e04fc266472795321c9a3dbc52b16f11ed6171834882df05bc193c32700251ece391900a8f4f19a433182048f470e840ec47878a861e1a3cad17728b51cd639a85cc8f1f1db4896478d874e165436f400b8df2476a003c00b000d051e00581468027002c009473780161cda3c5c00b1009173600585cc8e6b002c39a4789878e0eb413192c3264106c60d88ca28e0715e435887028f07111431d8cf88f03160464b47618b262a4a3afc4b317851d6e2988b5a87ef0d841fb475986c21d56a4488108ea714bc3559423287d1d461bb892a8e9f1a0c24c944e8e57165424c845123ea03b434191c68e4f152480b46f386ba23f2376c3bd0732373c16691268dbf51048d18c8e8d53126434192048bcb16cc2dfc8190e8654aa2a7c7b9102221341eb84cf98c61bac6cb44c987760b34ac791f487f30bccaa043f787560b7461680ee87eb4f6c0808b6c854b16043b5884d192a25aa13fc71928d9040600586ad00d250848b08d7910aa046c0a083dd02de2394996875e81df1de442e8c3127b600463658163193d003e1e283610201002e13f85750022003c00583f707ea1654a76854f26e221743bc88130b660fe426481910bca16fc3549145099e0f0c5b693db186212140b186cb0dbe05bc1e28365105e0d0c3b0894505b21d641d087b5054a03ba36fc3f707ea09fca76885d0d521de48a285950aea204c2d98b6d090a17942df858b09920fe49b8851d0a9e1dd4673893f2b9204bc1b281c48d5317942df858b09920fe413f857507ee0fd42ca93710a3a153c3ba86a918b2339c46295c9025e0d94470886a8d5316fc2f284c904fe16542ba83f707ea53b440985b326e214742a787752b96235436f89731ba6206c4a283a11b1516fe2f284c907f209fc2ca857507ee0fd4a7688130b664dc428e87e910aa153c3ba86a90dda316439583a90b7e23948a487011bd604bc05e86a50caa56b48ec95cb12e51bb62f284c904fe16542ba83f707ea53b440985b30fd221542a7877511be0ea42df88e5229237ac09786a519de2322354c27f0b2a15d41fb83f529da204c2d987e910aa1de442e9371228a2db46188485132e1b748a445e589920fe413f85950aea0fdc1fa94ed102616cc9b8877910ba1bcc62c8727228a2db42428c8f130d1326264827f0aea0fdc1fa859526e214742a7877529da204c37695cb115e12a42f2836b03ae04bc9d688a5115a227a2f2c4c904fe15d41fb83f50b2a4dc4a7688132b9622bc37685b30a3a1de442e87150d52179445244c984fe16542ba83f707ea14c49b843f984fe16542ba83f707ea4dc41fc874f0a6222621fcc3f90e9e09fc2ca857507ee0fd4a7688130b661de442e88c7228a2db4242895887f309fc2ba83f707ea16549b8851d0a9e1dd4a7687bb02ee1d446a783f904fe15d4264475190ee1d3e13f85950aea0fdc1fa94ed26e21eec42e839b077a56a437283d6899324a426489588a9f09fc2ba83f707ea16542a7474d86c24f3a2dfc3f707ea16fa13fc27f13811d2e348913e8e93038c24b4207840e4e0a3a2c6dd0dfd1cbe27990ee8d5322342ca87130d961aa4943472b8a4a26e2376c5310dd91c9e29588d28de7149437944cf87ee0fd4a1a84ce8de714ac4cf44cf8786133a376c52b11551b7e24c898a899b0e5c35784cd07ad1aa60c5817f11191a4633b80f100611a161e7823b03dd19de07a94d88c3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc08083c90b5225b492181f301e2060c11782170142045a080c4990a621fc41e08595093213b460e885d0ef21c4c9ed8b6d11461b2c0b18101193e19fa49fc5950ae2224644885b091c714c42958a5e91ab14c452e84e1152d22c63418afa880714c4524426784ce039417794e3080522b66748adc880716b438d840284cf22b4133853114d9099e1778267115b039417785970ae216cc4089135077e079c0b191f5102644ec8978c310d962fec8c88c9f17711fc62988a4084cf077413347a791aa115a33fca7323ea28ea14cca51028a292a133c67f14d9086e10b87a705320a5c13382650436081233fc5b5102244bc89a8ad111624f6c61880111715100e5248ce907ca2b72072c8ad29c612642b882ef1ac62e6c4c88afb0a6216541e08d43299e03a407295c10b624794151816302ca1b2c36786cd102619fc64f87f11772100c5f885371f7d22b6456802d0ae2165449f85b30a62238a49fc02d0b6a283c409876d102244bc6e78c5316ed238e409876d102244bc3ed88e291ab19441c9465f8b16197a456c8d50a6222b454a88111273164c2fa48d585de538c2da8811226a0ebc37b8fff127e24e446a8b45156647d458f48d5928a045c46a80af144925166898443013624a408480b511d924fe7ff8107200a3b847de8115054610e40178b9a92730f142d6869e915b44bc3ed8a6c900312a4400474f87821d3a454c23d1151080e30782028beb15c4456428f8bea0a3a268c3c509a10bee1e682fa926b104495f492d805a28ca486c075121908c62fe823088fb167c23e49138776244a012c51f004921260c8884884f30ec413c490b81c6010a3eec39b0fb924261dc83bb15a11bce2b9839d0a621bca2f1c5751a5d0bbe17788790bc50bbe6b182ee9193307442e48918752305c409416b8b2614c40b546a98a624792112c3b3044a1c2a2f1c2ef0a132f34202c49917a50bbe2ba84ed05de14242f183bb0d52165c2d988111026206489a876d0e8610140f346a98776165c53388910ae216ccab388111026206489a876d0e86079c892959b07fa046c0348d6f007a030419345e38a120bbca718acb119228e2284c2ef171910161cd9125032a243a177c575080a178c1774405a9c61aa42b88ae10baa2f2a201c509080a100c39a46a98d5216542d98811226a47d45e946a9a9c616542d98811225e373c57142ef85de538c35489090ae21754544490985de538c354956701da2a52354ca3f0ae21aa452048f38b262bea475c5951931239e1a5861a917b0ee445e48e398a62962464c5710bc522f616693488bc716542d9835d0bc520ce2b886a885df29f45328a7b0ae20f041774827842e0a623f2c3c10d062c6c38a478f9446196c501472b8fca2872066c3a116bd00b601680cd28da00b4066874d005a03341e38263075a16b4a71871b0dee4c84a0788891f7a344c4c288ed2aaa3ea446488e313f505f6001817d2b7d186e89d878e831b0eb416e84d11b2209940c68827277d0b5e479865682a3319488a40cd805a033462c810505ae1cac1b2815085af00b40668c59106623aa120c241214e421c1218e9484830b5c12c8240819b186c0668537202e22ae29889da8c37033401683e50c3509c612b9052841b013c20d40cd805a0eb42d680cd0e36083470988e712da012402682970cda1caa106c0cd0b5a00b438d8107120a09c429b83c529c61cac34f916513560cd410642718b5a00b4066871b13f6241441688ab04e2242439595c712d909c637b802d0b1a15d445e827112d922f62ca88bc92132224ad19001196e3ef2455cfbf1156393412e916529e24032475c5950aea22f62d88811226a242a066c9fb019a22f429b85ad0e3600b41d68657125a1ae492c93b50c8e4f6446d80510d9223aa066c9fb105a033445ece131211033601685ad0cae24d421e88d51112496423a80d5019a22f448449359f7e3eac1218e4c925b222446a4929a0023ea41228fbc923f14c4660478fa8de1e3a485ca2d141e47d44f5472b93d6283c516872b144d242608382a7141d240e12e82432129240612e824f20d52346131823511a223b247fc6330891216620a84488daf1b5436b885891f723ac32348f79de63bec11f8ef48e0f1c1c331941e82fb19546144151a76a05440a5817d003e2022479d553241121661968858841b145c31e92d5041923be298956891d710a4317851691d3154494a48e780f2525c05348e39a2608e41228f932002182426b822291bf38a4482844c91b719b448f916491b311342238607242123567258fbd04863ea2172c04f0096138a0c2c4af05c901860c2806085cb1b5417244db89b6412483b823f217d234e8068fab048a3efa468c6f908963222466c04f2b6509c69b083c90b5207340f98271016e140a464c263075a51cc8cc48c7a4ee38dc72281a31c9923162e7936a8e5b1de489a876d2276204439648c39f9e392c1238fa8917b09c408244c5969e404c2628fe0917315cc2b88a8e914b3d1474c81931f0109061208e7690b33644102484babc20c6c8dd402d805a288241bc0ed0eed05ae2d8816b102120d62c58ce687b71114027844c805b573c01683db1a5633b227ec55319850f6e425851d0aea2294ae788c10a6e14fc0838665205a538c2ca88370b622734409881906ba44ec3a183db106a13f41518a109097) (ReplayFast.packedGroup 6 0x30243dc87bb0cf6058c89a912f0eda2db4618944d01c61b2c0b78c02911b0ef41e88aa5111a1c8c5418807132f343c601488d954a0f44391888c932b2e145d286ed17ed264e35e9382932309ac8c5498f84162ac24c5c3b31cfd050e0a1800682df194c8b68235040d04d609a816e93131b74a5a47c78cce1f1a4c3c3d108b203044c3857f018a333a4c3c3d10e461164060835d077a15fc6878d7f16f6201c5b0497d959e224456d48eba5a20d223d7c57f1afd15960528d7c8a171b44a1d8e24863b070428581ca829f00c4116865e823f44bc3d78c310d9a047a060cbeb17c21f7c0a7897d0181053e2b280c181821c8447540c197c21f7c5a9814f06b603020a7c31d029e159458340c187362d4c5d280c1160e1f04a718c08818326f4060431d96a62e141de831c923b1c1448e497d870a2c1a475cba5020e22d45fb456587362d4c1de831d170a0d6c2b2465d960e2e942ea8bf682eb50bc3fb8c4882e30264018414f9a9e0f3c07c817102ea23aa0a4c149029e00c20ffc4a50a4219720fec1fd03fe1eba413c59b0da213fc8d094408aef1144341857687471ab41d180a88aef15dc3689436892f13d424b457d8b0e1c642e044cb8afa32a21eac0af021107d625284ca83130b441ad83d4830748340fa932f070206240c188268fdf51e43f7897c9117160c27245659b56159224ec3a91a39030e1de876b0eda12746c440c18afe0ef444580c301820ff462287b9226a44bc4bbce2512ed16662528598930b3714a4c47df8fbe2a924bec5212a0d21ae16e83248fbf1f7c67a886a92e71c64a2a486b90d62a141de8a63151a45741688a5692df15fcacd486b92de29b45428a5712e621aa4bbd3db16da046c074816e92e71ee489787da92df276ca168a851492295c1ad83fd1b561ee24b4d0011f7a096c7e74963800a458c80986e12039256e1da86690c0a1c3a4acc89106d11fee13183cb0ff5253e2278631088d225644a835514e11f7e5528a8d0fbe253c55484e114c5253e4ed8a8d1552253c5368107152a373c341885d183a40124a7d42d22fa29220a3c11b028d23261a585d68fbf2a3455289db150a0ef4554894f14920f34a16920d14da2a5407184511b9e1a0c46487de929f2aa42708a63150a253c53685d51529253e6d587b914ae0d6c2eb494d82c602520d4c1a9192d251e2c586bd27ed1f0e14287c310f22f323e1c2850b2a30e4a0d8bb68ebf0144ade41a9827206a2332c66517b11c9e2d687268ccb1abcaa1457184d22242142c8790cca15c400882850ebe28cc29385950b62204c3b6879b98a627fa332c011050a1d7c51985710b2a149c2d685b110261db46ed879b039a149c64b83cd0da2284c8a886648f3715c4519875913c51e261e289850d3d1d7e142875f0ae2296c4088813225e1db464b8a1b0e9a3894507475f802228ca142c75f0f361e242c885270ae216c4409876d039a2f4c64b8c53050a2ec45b48b8d2622157c3e147898ae2164429385b110261db4408912f039a325c62989470f86353ca0d855f0f122d8a4a3d41b115b38945c5475f80221d7c5ee479b802215c43cd8bdd0eb22ba23cdc75f0ae21d643cd85710eb2506c456475f8a6215c400885950b62204c3b6941b0ebd0a162b88284850709841658282927f218c24c945e8eb30f0c6a847458a5219be36895c08c370d8430d401180221d622dac7b9054a4d2217ac39d077a1654ae982f50a9e1eec897913b0e8a56a2008c8790b6a00442018a1c802324fc2da8403128e0f0c2da85ad0e46165400884030aea19bc4088819226a44bc3a181e71862058c365888d274e0d2c1fe8bcc8cdf165c337494790f22b822dac5b50eb3100c54645b5802216d42018ccb144d16d600884030b6a2bd44a385310b2a15d461c85b10eb22ed22dac40315ea14c42da8811226a44bc9ed8c3102c625343658c9e929b33a45db43f5a2c2213489a83f4928f15d41e185310d5212146a1428384160a0a3bbc3c30eed23ae8de8217076a460c44145f58b2631ac2fa44038806222420189470ae223aa4a3c02d1409100e201893f8b521f0c0084403927e100c524493f928e100c49f88130eda25124a3c403127e20446d58010928b314c531493f8b2e15c446acd630b65228e562865b161522461e5923c8f37126457d477181e603dc018475585a22ca2201c8a30f361d5420188130eda560c1ae88908eab0044451879b0ee220643a188130eda1d541a58c5307fa2da2201c5950ae2100a451c0110f36228a201c4030b61228e2d687230b5a376c69493111119224629885950ae216c4409876d0e52560a446c3691fb620e644a835314e11e6e008879b0b2a1d3461c8adc8f371e6c00847f18b2e30e23cdc3c70ae21dc44088813226a44bca9a876d27b630c41318c9718a6058c3658c9f16c51dc62cb85710cdd1c46a9a94768cff223401842ef87c20e4a142c4990fc9099e2ca8b1b0e2108be1d3865b18a603143b58771230e1ebc3cd82848203058caea40e5820e1c6c816401180222e542ba83c117ca1a0c8f386a91ac50046008810104de099c24c80e5145e1e3c1d38839083d04061338499002200b450140118022099c0728499173a29a42ca85710a622242008c26701ca0bbc24c85710202538c2ca8a9715fa14c461c95852b8200445dd41018202126446a893e8203)) (q (ReplayFast.packedGroup 6 0x42498c52b132624962ea8bf08fbb0efc2ba87dc91e71f3c48f88f30a6214ac542883517b123ce2ba83bf1a8603b45e947cf80862c1402187cf0fab2ba44dd8b0a8f9f010c48f89310f9e1f5457a883315f51f3e1dc87cf106a249457f852b11e626e2498c04315d11f3e00887cf09be2ba41dc8a491a222bfa3e7c011124a2ba44c98a490f9e2bfa379caa10de63032492cae9059a2b1248fc2ab171524760348134922f029408b410191c2029409781010391205e097881691cf16b4a5b43fb922e572a155c3fb27be0aaa449c14703d114fe29f88e08baf0ec41dd85970ae616c42f188e710250aae02183fb0556224c2cb8573032224c45c683bb073a133e2a786df226a448c0f481470eda1dd43dd881310ae133c2eb414780d2051c0eb48938ae60bd456442ab87f64f7c155481786ce0eac0f381e902c6038c0e089950132027c1c3932b18451ca63b586e525ed04d61d295bb017e075c01e81348557010c3948ad1171a2e8c1dd82aa8fab16b44c5472997520fec41a8817171a1ca41ad8b1e87f72e2c02183fb14da2b442cb8531078a0b741b085750faa16c21fdc043171a2b4467f8a6c80870fec0218893171645bc5c6489380860fec48f8b8b12162e341d583c90b5a48b453683c90b5a26d448e853116ba2e8458f835f112524761d593d9100e0b741b0891c923f010c507490b8f8629b246ac5db28951d465b18bb723de2f22021c751008622d61e485ad06ca1a7a021c04329c62ee45e18dcf10c61fd452d8a788ea3010c1fd8bb08e8b1d44a4b451f928a2a32021c92b0085103e3418bd2804b15d4252851f081e009223ec5750cdd103e23e84fa859724b4155c575138105ae3688b1c808722d42ba83fb0e8a247c0b58a850b26373c43187f511aa0f246e788630fea21843ce885f233e1a0c1e085930b5a26d42078a5714c60b2c15582610086089c24194e3124a4d94550816319d5103e2d7840f1532238c477896d04c20b2c485440f8a3a1af44e3840f0d2225b49b249b5a2ca19b44da95dc923f1d141fd816b150a0f241d585ad245911e689d876d0752239494f8701017a04bc32a847882d715d40b54745952a15d43a283c10d52538c49b4893874a3354afb876d02c6204c0f9858f112522d651683c10d06247c4ed43fb916a0fec5c5493f8a4a24fc67048b587a216b439183fb020e22d45dc466f8a4a19ba1fdc9c5138624ac00887c313920fec53549c39256270a4e4c5310a4a29aa4e1c9c9138621e453549c987a216b44e5898b1391272e1e885ad0e46272437b83b30e1a198467b9504939315d443c82f514dd271e9a5814d02524b8a4e2c9c512570f3416e8363125527161e885ad138a1c8c40389c700221f0c54c85752b821b4455049c7938a0f442d68723118221e44e38a62938b15d417a89c48ec316443b049c587360ee45548bfb0d0627124e3c6ed152927162ba859523ca459c48381a32b71270e29283fb8b220fea4c5c58d0cda262a4e0d5cb2a2e20424ddc57305e926e62ba8d3c821f043c36449b39b0a37022e5c3bf28e909de2c085b50b9609dc73e44198b121062358d45b0d6205148c649a782e645324cbc3cb1b810bde1e682f6931f0ddc9a0497da01e39440d08f1c8e9301f48ea87928cbb3c64783819b1c6d15de042818e89eb2b0c4c78ada85fb005c5ac421b8142026c018416f8bbe0e041da83e2801705bc00589a702de573400540c1819e33ca005c00b28360302104c6f700364c4407b828c818303040c887230016201c5418be1077a265a01fc3bd1a1d002e0b7803f001606ae07c801a801726cc01f83c702de098c14e83b50dee006c07b828d0ff6002c10d8235035638244be41ab818205bc4d9803f078e098c00d80f7051a237416c83b50ff6085c14982090016086c11a8e0915e60d5c2bf82fc807f2e945e280c102de26cc32e94e3076a0f141f1834b02722fcc08383c117d630245a98bf70afe1b4471285290aee00fc228868310ba217c430850b18061ec43b3873f0d4a162c3878669137209740d5816309ea1d240f749b99e6643249e38337209e08fc83d49b397c203041de8beb0f5e2f124cfc1c9062e070a0bdc17b02e6085a060c0c11366267a4dac3150d3d26ce0b789a78cda034c14b9165270a0fb408b499f82de03041da94970fbd03060b795cd018103460688116932b4f540e04899ab6e037c1168dc8911b03cca74414b85c6052ca3e4789a7fa0ff23bdc57b113106be09c8f1083530f3433b81ef111a044a0b7c16f17c2506c0b78be1124205bc5f083af133e491c5a981a9035e2c1c6a78335132a48220d4cb53178a2e14a55858b0352300a0d7cbf70b3e05bc5f0899f075e55345a98aa5178a2e1437b8d01035e038c3c489a705661b6e8239208835f04e41e18357073e07a464d87790ef61db43d5876703a652d44c48d7b0db6576c0d749a79f363b542428f92933f55345a98b85174a0b2c1308bf7020e167c3418043209e038c4ccd27326fe04324cad04705730cd415c498786c20b74ac986472a8e18bc60f46f58a5e1bd2446c18104e906a63578145289a465ca5a418982d214a40d4416f932a05bc1c280f9154a54146a28c0882df26541e583bd170a0e64583888d02de0b741b18dc10f7206245a9416f960e261c5f58995170a2f141a883990b4626b4a9591671226) (q (ReplayFast.packedGroup 6 0x1bcca198fc901de402c22c901700c2110c21c843f20423ff47f6861d19723e8445f810b1dde120c5a28bd305a22dda030c2e9020203bc08a81170de6395c80b80bb031a0064a198fc91a5216b40308549096e162420884ad029a3fb479284e90d7e07bc1108fdb0d263e82030c0bd00c204bc2ca81d48403253c22786470c0a180c69f41d58aea535c0ea40bb84d203cc22a80cb0175063610d8115022e03dc13a415d8b9e17443e341558b6e1a1a08dd383062e4ed2077c285096e0ba40c680ef0a3a149451984a9270610449da8fed10960c5c7d08fdb040209347e440ef831a405c0778459050a063429b8a3308223fb47e482e9020250cc927811b1a5234ac25b829d0b5a16ac0aa8f25029a137426a903108aa17f4018840700be08cc3e28fb50d1a07ec114862502ba40b20aac04508121f1434689db02d23d942018fdb06724e0419a80051cae3ed40328628823712dc174803310d205542048f651e4a1f2c08d81690e6506362d68285283606320aed047230208840ae807904e1100e4fd825904b6395c2219020850b20b414243678822111218ad1c325dd0b5e2a9948484e309c44808ea084e3431c1388e86856b4a64481954f218d097e09d8bf084773c940cf8e5684571b2c01241959f0213e487e407980f2029a0c6d04b0e3d061e7de8251200103f61d2857503ad03be2018367031a13b41748101079e073407780f901f603f47e48727096e061c0f98f6504be4d2c2ad85511fda08ec0aa8f2509d207bc7ed819513b507be69582e90622256418a82b11f423ed411c8200830f0d9c0c684ed08060ba408080ef01f21c9c25b8fc901ca34ac07d8591039a4c4428f845908223fb40f7818702aa3c941158fdb06220c3419a90311f423ed411c848c84571a247d0804d1cae09644fa41ef9a5603f425b80fb01f20a746648187056a0ac4019902d1f6a102431287c50d1a07ec115807305ae35ac7fe40ef83de03bc1b3818d0b220ba408081cd1a5606a4988851f8f8622e46b185b3097b204c3b6851e83df03bc1b3818d09da0ba408083cf039a34ac7778fc9227e1c9c0f7855b0aa24c443e7837904d2061c0aa841709d23fb429f872d204e037425e8eba8f9f0afc162833d066a411c6a3472d882207346959311079e44fc2a8855b03de2244134818702aa13a429f88e881df100c077818c86cf16b439183610b5a0d9c39146f38b5a186c39146bba1f613e47bc461b86c20ba49e7810088070d841b3c2e902020eac9ff418da8360632142c9db0b2a15d42d888130eda281466a8a30831b05bc142840306ce06322efc0f9079e073413183b1119e034c68488828a7f223c9ca440385d2332c080438184c60ec49d743678b262f741de86f2850b05bc1748101199603920c6cbd110f22a4a0b7d4e314650406007847d123d03be27680e58b5a1c8c072400f923e010c267800f01de4f7c0b78101160a2fa460684030ae6165c1d585b10c36204a080cb05020205be22c8285154104064b6818d126e15d45a040ef8086133c0078b0502022e04629876d01dd0406021891f099e003c582816f17d20d9c1df85970a7e28cc2ba8b81181a0e042d8851d020114fe5c083bf0b2e15d45198381191e374c5ff416f8086247c007816f1609100e2d6851d0fa20d1c2988aa282df15d41df93651a8603b45fa40e5900e1c9a007c4cf001e11649ef84028183204cafa4099822a044c04c8274801f133c00780e5123e0304473816f0a5b17545f2416f86ce05bc41a8575124a14ac1df85971a8616c40768b770703204c3b68811226a0e94add81d7017a205a060c0c1144d0c2e0a381e68183247c072800f018222dc49283bf0b2e1f3c0f4872d10790306072800f123e20d42ba889b0a7d003e26780e50a5a247c00880c10ae6003c28e85d50ffa12a42c485310fb6127442e400f8ae6165c2d8800f1021030600889b1018225140c6c4df132503064d8898b01da2fec00880d32b7e0efc37b91650cda177c46d86bb061615d4aee80c10702533c18a8163297a06324d8c9bb01da26cc4a2851d002226c44c9885d09521af42ba876d25c604bc0eb83a516ed26ce4dd80ed0aea165c2d88811077e2ddc13083a5078a0d844d949bb877e165c0f4877f10c626c44c549458a6225124d8c5310fb5264e2ea87fc93170efc2ba8d428a5b247c021852d0b5a041438d87cf1ddd14b600889930aea14fc2ea8a950a5a28aa29fc3bf0f9e350a072c4cf123e010c072898a82e3027c0b840e593d62bd42d6853f0dfa22c4072453f96160d9c0b783671362147429f80a5122e04544dac289039126c62ba85950b62204c3b68ac506ce0e940eb812f0a7d26562958afe9317247c0218a490a620f042ba88b123c925b63e18a8a8e5b0ea439649458baa2a5a1b6c15306d924c62958b7e91e7044ca3081168fbb1f0c55047cf81da28b22ebc5d517a5133e48f87cf0b2e0efc2eb8bdd136215d467f839b0fba133c60647dd99fe2a843ee852b105e2ffa41bc7c31501175e48f87cf11e620dc2eb857512620bd45fd4931873615d41df859723ea03b43bc91352ace1db424c9125025e153c44d93b517d9226e29589248baf0efc2cb85751372534416680ed17f6175c5bb4837923e0efc2cb8be30ae60ea436f8bd91136142441b8bd291e71f3c48f88f30fba14ac4988925106a) (ReplayFast.packedGroup 6 0x12145d540e18a3a121c28e802501c2165c2ba80fa81c303bc55c80e1097903ee2d888130eda03ea081c0ef15b903ee4c6959a81c30b4455540cda89a2b9202ec41709ce509402e409f9b6e46ea012c09f02ee03ec070802502ee027c51981030aea03bc06685a902f24a24365814f10ee1cac1de95a910ba44bc89d87010f1e12645008a1505f20bcc13b414f81c200940bb809f1466040c2ba80ef019a16a40bc92890d9614e42548513083a16540f880e329b6232c1db82850e262174430913b0e7e1c043c784950d0612445044103804a05dc04f814f146503ee62c8a3281c3009404f817701de28cc0f880e1040e14e425485a902f2144c0408103270611540578ef723b1038629c84a90b5205e428983cf01c2020407d82ae840f14e425485a902f2144c944863b039a1bdc8e88453040d053e2d48179251214e42548513039a1bdc2c5850d2a0a052c04080b7029d100e2ba8a1514260314a6a896e85d70e7c1de82eb250a31021f7c0ef14360db64d68a2082ef22d427680250b5a05dca6e87231eca151480b84f109e63ff4002833f8c764bba18ec55b08310abe11693ac85573e0c88684f121fd027e01294dd0cee05dc078814b045a00c404f8545038503d60f880f501e208b40bc85390a990a165178a110e9e28a2112c595173e2e5c5c89597127d009601282251461009611282ab0b2a16fc0778043079e0c741578177050a1b2c2ca8a33142e57a48d38024863b03bc62c8a12855f03bc50942ab8ade089415580ef14350aae0a2835118890a161b28884844b0e141e6822506ca1d12112d4e3070a0a141128b7917de2e7c3768bd6844b08944d6804284c31654a6d83b706fe05e40f88575188a178c097851d297a09840e14285870a010c060d44d0eda0302130c09f0d2108ae1c28042844b165402194dd29c605dc1e680e3171a0f04207871510ba217c430919f0f3a2da41309541055e0b645ee8bd317b2089c115834883df04bc3f7418d8176063204cc0bb013203dc13a94a1006103be2ba82e901de003c33782aa81df00b4077836d06c60a1418e8575044a07bc58584e115ea100c40995cb16090a1618e82850aea08940f782f5158d0a16112802d03de52c4574422581de0ba40168493044a20bc1b182850736165c25b81910aea0cfc2d8851d091a572c606433f8736204c40c876d0e861024ac4832186b62d5a142c57507360eec2cb82e9005a054c25b8191064216c428e8d650d4a0fbc37f8285067e21321f7d5cb17050c862ba839b1022204c40c91350eda1d0c891832107de5622190c3bb0b2e051c2a7431d805a03bca58831c844b124c01680ef2962165c4178575044a16cc2d883210a3a0d1c2844493805a0db4077448d850a10262b983bb0b2e16d419fc1471a610a1601681530eda1dd43dd88572b12365c1a58284828f44d40f481fd028d0c86ae58bde863b573c403411f8396070428e958681df07bc08f8ac5023e0c7407785250f6d0c762cb85750b62089640884dd005903be077802d07661bdc16e836304d2200c9ea831c823f07bc08f8995044a0f442ba80ef07661bdc01685ad0e460b741b183cb04d20c8498d86b5067e08d46948b70867f00b416e8363079620141a0422583de047c016840903de047c2ba80ef005a16542d8881110261fe43b68c53044a52c45724225805a07bc2ca83cb06c60b741d985ad29621c8c570870d0b1a19841128235067e124c0b194c315cd071e1dd8c530e52310a08fc48d0732165c07783b30dee00b408f84ad0a3a28c42e3912302c602941b18269038d047e246852b0aea047a246c4d5091a00b2202cbcd18a61db440984050b6513562958575005a06441e189c109a9137616e8363132d13562cb85750b62204c3b683a51a86533c0348373026912b61d2857524e207561688b4a81df07bc0ea84ad158207bc07744ad895a07542ba82f50752165c01694b10dbe2d9a256c1d5005a52c45b583bb2b3e165c2ba893111fa0fbe1ad8b1683ab15d41f782f5005a52c41f784ad03de07521f7c4ad07de07bc01694b115d612f41688ab4897b16541de89b8895b0fbc01684ad296215d41d285970b62204c3b6913b0e02325442044ad8aea0fbc01694b1023e12b45ed411f8b2e16c4409876d2b760e94408913505d200b40c883bb24e25344891827300d244bca3c811e895b00b4a5885970b62204c3b68811225e44d40c8896707864f6c5b6947912391236a588bd887df0fbc0f78b0107de15d40f7802d0a5652c417a8ae487df15d424683ef074a165c36f82f517b112362958c0681df2b1c1d480ef0dbd11e6292852b17fd1026a5887e8880744eca4e847887df52c401642858d4a3592134c2dd16660524114c1d10ae107be1e7802d05ba05dc1f783631666498411a94db103653742ad80fb029207040968685009a4aa419140618f362872016c06105d2040401685ad04121d3438f874d1bb633b2016c2e9020201842d6802d0e9a376c0be9310805b018401682e9020216b430d8ddb262234a403085ad0e4a07bc26f8a991a2d07be39284df0a91075655d878d15c903be2c98abe81cb04bc07e406180c203943e188b901de12f4ae540ef80221f72072c0610022506c07240618de603bc174810101763f24a19818d00c214740ea84ad10cd0756471956505a223ba030c2e90202)))) (q (q (ReplayFast.packedGroup 6 0x1c5449b8261020505ae1d08575019a05aa239c3c1171905ae29285910aea14240b5445b88b617544ab83f517a9116e49383f5171d106617a8ade882f16542ba8c3a829f16542ba814e8813082456e40e7a2c22f8a003c007091603ac07387eb0e6e13dc34b84a680bb534402e81e8880b0d8c13c4403872e0b3c427426986c609a21fdc011106d0fbe1d086b087570d5c37a4381879653121a6c3ab130d07d62bc81f4864f166ca61431f9ac61f7a179c0cf0701047e1c2892a8203073c3fd40fb85d20402007c2e9001d03a60c887c2815b1bdc383405d8b46171a012c3330dad00360128597001a01742ba80ef01d22d8c8c888550fea02b42d940e981d200345c440e58aea0fea04fc545082257243d1812f017a047c677860b013d017602e800d1409017617980fa804b00340128ac4801b0394006805d0aea165c44485b310261db46298a26823f151467793ad09561b0a072c00d00ba15d407d83c3138215d42cb8a2d1466075407293b4801b003407d8545014a01741e18365023d0abe052854508220abc2238d6b089d0bce05285450403104410042ed8a8a405a02ec02513d6029401280fb0a8a03bc56e800d15660174105835506ca3e3202ec21d24e6506402e42eb9ace4092166c6b90822052e4a78647089d03ee07d8b7d01f603040778b6281f7052c07d8a30850b4a346184273936a072a103c0a5136a238208fc5750b2e047c0e4812f02c64abc07e414b840e052c00640fb8a5603ea103c47901f5071e08a8289022d053ea9a8b5a82970d940bf856481f703bc0748575004a03ec0a785970b620304409913b22c2301a07dc57515ba165c1d285b1102644ec5e49441177d03a6490800c81c3095c41540cd8b22149469940c585a22c7a05fd2d3069101860608bda80272eb41e187d6801b15d4009800d01c6018405f85090eed02fe03080130b2a15d40778b6917622f4c0ea95bb01fa513405e812f040e2f62030c0e1002702fc0308597001a038c1dd81e9226a1ee400980ef237e27f205fc061002615d42cb800d01c60eec0f491350f7256243bc876d224a566c1cd83d901de0b4413982ed13e501861428013801a018400940ad96e612645bb40618b2e038c1dd81e90aea53441cd85970b8d004e006802500c2004c0568abd004a03a455b40ad804a0184006801301f6354c0e34013804a03cc07b8013157a2afc49c88190e8602b2009c025002615d407780cd018a03044d682f515de2bc457b822d00d2197c018401381de004c8d280be815b0094077952b157101a60b9814a80c315d401280ef15ba0ef48df87bb0eda4494acd944d025e02f41038afe801b02b400680690e5616542ba85b310261db40304069801a02b401280ef00d20eec1668a231406415c62142cd804a003405680690b2e0bac2ba82cd0bc90bae07789fd142a126420140698b2a15d407789e113be357c034427784ee0b360f8845a84ef15d403440ad801a28840068575015a03bc50d83ef04ee28ca142c02513d502b601289eb145a281405684c9141d02b62ba80ef1462286ca2681450ed602b462241f1a26a44bc2f541c7956e17d4566417987360ef417940fb95962bb43768abc81d320cc55f40cd8aea566c3b687bb102654ac05fcad512722b5a034c5b3102620643a1876d2b360bac89240139572314c56a400d802603a400685d71719004e0748597001a03342ba801316d2101428e80bb0a4a0abc5ee4013819a12dc00680e9053a15d42cb85b110261db4408913501de2ec44af8b690f4657240a08133078647944e993db16da02fc03480070026122ca7684f70d2e1cc2074c025001a2ba2070c02515d10036142800d01c22d742ea8b7681c303340708285001a03bc07480fb1aa614b207dcb9b0bea2e52074c51d0b12149407482af0822032c22a847281d32e8c0748bc2801b0a1407082cd001a2dcc0778b63162a0d34ac487bf0fea05e2006c52501f615d414e81912a56071c2ee800d0f7103ee0778bb703e203ea166c28501c2033405d82cd07360eec17cc0a505e70d4468242cd8a3a03bc2928bc3055f029420893b5088e10ac116428581c2033401280ef15ba2b141428af518a61db44098102850b1494582857504ef0d4444f8c4481c309dc2ba83bb0b2e16c440c8743237e03bc0708b6284ef0094077848715b9081e2a2946283ab1dac3b69135225e204c2f585b2819b03345ec852b019a2f64066857501de009457485970b62204c3b6944d176103a61cd85750776165c45e82cd01861ee418f81d9226a44bc0fe8141026602fc89181e90e2613cc07483270a1d00361dd8597226a44bc0f48715090a0eec2cb9123001a07a20bcc93916ed03ee49c8bb8819b03ec066817903aa03045be41d5819a03ec0bc80c103aa0eec1cd857507b21eec3b680a5298e0762006c069093e1f843ab875d001905e60bc80ef0a562efa0f8c3bb01de20643a1817782ee4d220bcc39b0aea0eec2cb85e3299e16c41a5816310261db498b81d682ef1d545b1410395f624e457a40fb81f60094081814f81822bfa081c0ef0a562b6207dc025020600942ba80fb0b62164c0608af881f7204c3b6944d15fd03862cb83bb0eaa26e2066c51d004a1ecc07085750b2a16c44088813226a44bc3b680fb019a45145b68485289a2f3a07dd12f226a03bc569914516da) (ReplayFast.packedGroup 6 0x26b407e413181024d4a07ec3bd28f221943a183bd04de05da07dcd87017a350400840c7903a031c00240238b0a336a00dc01b0046039400383bd01f645cc60540fb800e0e5c1de80fb28f60e145d387c116a903ee00383bd0da20d44a3d8789161103960038bc48047006c01180e481df166c2e5868301da125a072c71d17922f0c2c080db293e2efc42e85430b0650ac2ad849c8047006c01183bd135a45cc5c1402386a2515c077401b81ca008c003800b0b0e0ef45e18bb90da251e4431877f00522b748fa8b8b1936038c00d402380460d44077c9ad160a2fd41fe85d50f7236ac5d14023800e008c00540e596c626b45c040cd819a054463290e50dca4472066c6a51016319488b86eb21cd03063708004813f001c27a404380862d343568b2480871aac3578b2a805b1e546184011a7364b8a004c0090969003e25285211341003629081f4800f001c077802d008652c42d68ddb0809001e06080110086027c0068add001e03ec2ba800d00861d64003917d12962d8c0668bb8800f003c2ca8575018200440068043053a2f240728b63074a2ee40ea80fd1ac2076409b8131000e1d6a07dc00d001e2b740068cff1761003e00680c1001e29e2066c3a7078616542988caf0d521b7c4e994cf1a86107c40886810cfa1b340b2848b0cb217343d487ea8183286c006c0c1019a0044006851d068e030407d800d019a15d4a9384b3026616540218ccb15fe07545f841338a4e549c5ff40fb81820334008800d0a3a0d1c0609527019a003c54e40c1819a03040068531001e2aa2060c0cd0086004407d8133001a03041d783c70a3a1ae405d86f7276a4e0c16686b30436073c090812316e223ec2148366826703340079365001903062ba800f00862a642ca8ccb14861ff40ea84b30181033606688ab001903ee09980fb0022010c072800d0aea0ef46bf800f0b2a010c29281411996298c5248277152905062ba83bd1afe003c550413381f60034298800f150903ee0668575001a03ec1de8d7f13b503ee2928a3329c61494519956507f60e842ba859509764ed409781d703aa278a066c00d0a4a03ea006c00d0022010c14e85950aea0e842d8881110261db43d1944d2b92050409980070966027c0d54007a25e44d41e18b6d27b6451461881fd000d00362ca800d0aea16c4409876d0966276a006c043001a33141b680fa808716540218179019a29b407dc00d001e24b2066c0fb019a283c0bcc1790b2a010e07d8c39008505e60bc81a913b616543ed885d10c61db43fa857501f6004402185b10a3a1e8cae480bd025e518a0d4c0fb008603040bcc3c1001a003c16540fb82f2003c0d480fb123e32f451c40fb835203ec56e8201078206a402e89071b362172100c1a902f206ae0078a48835306a448f8597187206a40bc800f14d906a60bc80fb035217543f88bb8835317540078a9482f327ac50785d5145903060608a9c82d701dc0c7414f82720514528410383fe2a72079c243207103a633693a2819b003c066804314f200442ef80ee819b187c06640e581a619b41da9168819b149407283a10199039e3768a6281cb003c4d68a84819b003c55483af0022003c04f8a5706aa29b4712850b10ba1a943cc9165011e298c32a8282813f03e40d4406190ba44bc1fc4011801e00440748aa101ca003c0748a49019a027c03040cd801e03a4524800f005a03a40308a79001e03a4542800f002203a4550800f019a03a4546800f0aea004407495cb10261db462980e6819b003c467867b03560332073c9ad14c103362ba80e9240a033424c8ce5151d03366728a96813f003c2ba80e9063e353c1e385ad0d3e003c00880e915424d9436882670cf60ae2030c00f0aea242c074831f00224d941e0801101d21d842d78811225e1f949b9871280bb22c45684013980e05145e4400f801a57442d680130e3e027c006800f04c602941e580f300ba01842a282010a12105a030c061175a14ac0a740618aea1c44030405d8aea0eec0bc8d7106b60bd45954013819a039c04f8597001a003c2ba82090036038c009839b07760172073c09f014a03040bc8bd9019b003400783b50b5a162c39191ad0caa000c2a280a50199027e00695d1001a003c1c2810301ce027c56980a50b5a1c7c1c28363155a09e44bf8da08207039c04f800d001e0e142ba85ad0e3e1064079c3631a5609e2073c09f001a003c1c28408813f003c1c2809f15d1033613183cb0036237407980f7045a210a04fc09f001e0e143ea409f8b5a1c8c00683b501820d44174800f070a098c2ba8aff077a26b4622858b1cfa2c1409791ad017a197ca39400f801a574404f80cd123e039400785d51771033604f83c3019a039c2d68723001a0f0c2ba845b118214248f380f5881e2e32073c3a105f10336072809f813e247c066847d099d03361158adc813f027c1de8472813f05ac066809f15d216b43918107205a03045ec80f5126d027e0b580cd237e1eec3b680c122e60d4417485750206027c585826118010336066946b01cd03361d08575019905ae0b583b7044a0ef41e08ba329b62b22112c16b001a16b439188c10a4a13b406085ad0e4611cc1dc82ed044905ae2d68723001a23040b580c10aea040c2ca85090b662044897871517b2103c49b80f51591040e1a891bf0f721efc89787f50b2a)) (q (ReplayFast.packedGroup 6 0x38624f80e1284228da070c49f02c228840f88a310a5e04fc357834f07760e5c2d1952b0de2347c3dd87bd099a1da436781670f561cf401d83030756180407041f1881e128c51985a502c2288424f84a90a6a07c2251c161144224bc24f416182c228cc24f8357078604e4aaf4161893e103c38c8161285228c20b0c3570742103c2d282490e32161ca5d860b075e0ba425b894127ae1b1ca70816302c212bc29d85148943169429e8532893f127c1e185a30022103c443839b13f60d6c1fe878912261ee436586d102c644d48978a3316da02545188d110af6276c73e8c45100600f40558977141d127e008941b144112762c38d188793353c07c83c900161c6c34f8c8507d1126e005871a8933170c93285bc892f536c00d4493a9be124602a8116871b002c33a872106f7114481342998d96012c4d391de83cf1ffc19341ad8b460f0c0d681e6843324d42ae86c482fb173c9b74155a38a05520abc8a315e9035624981cf06f607341e380d50ee203dc3b1803303f20f8c028805504ea11f409b818f02ae0d8419a849110921564a7541578006333423c8cc6826f32d460d819319c503561bd83c707c6000c32a8493071a073c1bd80e3078e125c0be95bf052a0354486940d10f6245403f81570432503405e9211000619542ac837b0e1e073432b813682af56fc06a80030caa0e341bd8295039e159c14e94c1288e088c0ab849118be17b424c88490531126665d8cd318fa305224bc0030caa124c0e783612326005403f80752b2208740ab8b6f13de273c4f9813918f61d02248cb6f0922005443d449583f221ec1c6837b0006195414a8c1289270dec1e3937889232dbca57879f187a30841228c2489170d741cc402b87620e4c608802b019e122a246c3a50812105c1fa801089170ddc8db4487844a47d411542a5800a1b7481440e5a01a13c47f940998dee0ecc66483cd0b4e07342c385e10bb2193c32886d92b564f642b69121096a19ac0108236802303940088add01f62f2404c8d5b176104ce0c8951e81f70ea407d8bc300222b740728099176257c40b18133104e2efa099c0e5002207d456e4099813229e409980fb8022538c56e409981ca0044a2b8adc8023004404c80fb143504ce6a28bc281f700445d880e501f629e400d853d0b8503ee07280fb1b3e2f0a07dc0111a8a2ec2008c0fb143604cc5e18011260a29e207dc0e501f6122c5e440fb8dfa0f0c2438b631f9203ec15295171785121e686848d1792286c24380e3022602f4472876b225e04cc8be88ad17851236072848b92e615f45dc8b8b0b4a57e43688bc2890f2db43bf88630ef244ec3b6826f1296239405e8c9b12d645148a488f90c42195432485f70d2a1e2c418944703624b22003c0071c31002e003800a88fb001c3ef4479800e57f2239c0072a99116e0038c0488a3001c9e6441f800e4a9220cc007148d105e00389bc881f001c51a4409800e303a202c0070945100e00384a087f7001c54d43f9800e2c0a1dcc00718110e9e0038c0a874b001c5834399800e2f821b6c00714ed0d9e0038bbc868f001c5e3431f800e2a92185c007154d0be60038b8685eb001c56142ed800e2e12166c00714a90b2e0038b268573001c5894283800e2ac213bc00716a9099e0038b3c84c3001c5a9423b800e126a116c00717f108ae0038bf6844b001c5d24209800e2faa100c007180507f60038b088267001c5e2871901f7001c5e48bc50b4a00a45df9155287e29e4426853d18ae154c85240298786168c275885d0ef230c40f386cb129900460088bbf178603ec0038bc50e3245e45e44011802212dc0c8802915ba04cc5198099000e16745e2894b0e322f241d4858107861b44a3c8c9b10ba218c3b6877f061504ce003802915ba2f142a18583096e06444a585a5095204cc5d8871917920ea42c085a30786127462b87790ed6224c0f3413380522b741e880988053001ca2b8bc48023001c5e28583002200a456e40fb80362ec2008c007178a026438c8bc926460ea42c08bc301525744008409981f62efc04c8a1a81f72ec41dd8d1114f21c7407d8bc3000e2f142c390a481f7286c5d883c328f2218c3bf95af14f213b400d409997620ef404c8add01f62f0ca3c88630efe56bc00d8a7881f7001c9918bc48133001c5d88bc501324c8c5e14099800e2f140998d4514f1004600386a5178a2f243558bbf26462f0c3688011109a44bc61881fd15b900460038bc526462f0c5b18bc9074e1d442c0896b0caa03ec5c5942d01762b741e1949110c61dfc4fb8a790132008400840fb800e2f149918bc30b060f04712885d10c61db43bf81fd15ba27dc53c854301f507f60038bc503eb169c36240118b06150c116801083e3353443e41d5889a075422441d984763f6a0eac54127c10366057810b01b106ae3dd8612802f005c00a82f3021106a629d85a5291d05e649182c482ef180c98941518df21bec102414187364bfc9514137956652545ab40fd800e3f447228f530392066c3ef40ef9b9e1dcc201402f88a2373c42e886110c61ec439f877f01dd006e00380fd0036002c5e094ff1815006ea2b80fd00362f0c582835107fa1ee409b83fd0f721e2489a8b6d01c64f6c0b183990b46459c33d86cb22da4be489a8b6d01c62fd40f8802e826f44bc49b91448267160c01440fd8036) (q (ReplayFast.packedGroup 6 0x4c066c3e128361bf433c836502b616041a583cb053a0044356919110a621543d683dd019a0fbc4b08145285e0b6479a8cdf19ba0e4c39c827b04c61d4c53140cd8f022a7204fc21d24e6013408b4013819a491c1bc943101c60f2c1bb834302c6229c1d793212836043404f801304ee07f417c85a307862c843bc877f0f56218c1aa8c3129220e9c0bf830b0272262468f401382c62c2c5ab8b2106aa1dfc4319491181a05fc991815b00263c4204fc10d019a491c1bc943101c60f2c1bb834302c6229c1ca9321070208cc446941b013e1ab48b0884d10a644d43d68b21158a2acc1058355296a41141f782ff02720dc457f836f149208bc3c38543134e0c740a1409f819a491c1bc88a707960ddc1a1943101c604341ca93212836058c3569161109a214c89a87ad16420a0c04f82f506aa52d417f813906de1064a3d817f07f10436a0d8010819b0f2ca0d924706ee0ebc1a08343046a0aec0ab80bb019a04340878171063e06bc07d8346835f0d4c0d742558c6e3d9a0b8c27705965084166410d8502269c0b8810c819b161408a91832302411c0aa86c3087e03320abd41b0796491c1bb834105760eb44cc83af072a19ec33a826705d6055c823825482af19ec9238377075e0eb41e58267285a0d0c0b1927b02ad0bae175845182862c5432d8b5685d750b40a18b5709962aca133d247075a0ebc175826684ab128412a904d04b6419a12ac255049a430a175d41b0796491c1bb834105760eb44cc83af08a219d4649849f25b6110c175449f9332114464984a1014a127a250d0a121c2094482c449f86be11f215cc6371f2e4cec7c6426784ee0ae4270826689130f2c475447f88be4a04232d3310809107609c8010881f068c7e640d781ae41fa19dc66706750fde005887e87cf1c6c1f243d982b60da479e43d382d249ea1e7ca6d152a175452443ab968a504c55943a392120e6c1e987b90f7644d43b692a315fe2e848fa8bf0872f20746904373a022394c0cd8f6086a33d84808819d1fa906ce272935903650c9e2a9939a86432ab458c85d516590c0e1d8886a858f0b1c868429989de13c47c3427f89b256ca134cf6103263c7a104cb2f03ff45545f141a5834a3d6a0f8c65d03e2064c0d08f5a83e339340cb8e3a83d72ba45e983bf0b4203b40f586831bf904662bc811883df2414ae3844c8393030c5ff402f95d22f4c2d08143171a2f4c5748bdd0afe00ba0e2c691265d06ae2aa933e83171554999416d8b0a5014a47414382da2f341e2912b02da2f340a1847d041206ac0b195f115ea05a45f485a5078a062c5f685870e320924a5d860b038a14d44c086c704fe200434c869d0a3624141a441c5841205b45e681ab02c6050c23e95f115ea05a45f4818b17da1694299418b831600420d5c01102da2f3410481c50e3206aa0e2c011028611f410481c515ea0f0c09c83a127b61de43b68d6117ce50a45f483572abd0716008820902da2f346ad81ab97da062e0a1942108f905b60d58bed041205b42d2814308fa0d741de86131a1e1ee45f3912f0a6a071457a818b2932152c6bf8c4508ca00420c5c2090d96062c04a41ab82da050c23e820922aa2f9c27581aa82db05b45f441c5828611f46a286131b1e2fa20a1c20903de03845e681430022515c1b18af503922fb437b882f0766030c5f4853d038a09a45f285d5172907260f78bcd028600441b186fd0e3a07247ed41ef8412050c008945707ce2bd41fb8bec82db0e6c2cd86d102d907261ad8b3e82db2cfc1ad830282870ba41048143179a0f9c5f6945715ea00444bd816193520fd20a1c0e107a2082400d85a503e1030e0b0859d0736030c368830306b62d2a061c16103fe00442bd839b0b3a0eec27681c902860a7436894790606030c64d800510ca0d2c0eb85050e8604bc1ec847f25da55ba0a1c1610af60e6c2ce83bb0da251e40f381ef0b32326c42e816d09121db41b981d70286566a0e4c0db02c20e6c2ce86d106420c0a0b0c1c902c205bc2d383d103e3151c24c41e783ce51e20f7c521094a17c20e4c16102de2bfc25285210af60ef42cd86d128f2217c8cf832709f6058c20e8547014a111c0e1840103dd05be0b0816f1a8a29220b7cd45285a29b41cd87c114ad0586005820101b6102209fc00b081103860b7859b081e03844f5813f146e356c51083bd02c228c42d3839b0da251e442f919f09fe058c0f983cf141e1f044fd416f81c205bc4f54161881e03844f5813f146e05840e48a2105320d441de83d70f7244bca3c81f114650d4620780e113d604fc51b816103920e6c510429981c227ac207835d05310c0e1de898483e3103c07089eb027e28dca2b89db02c20724510818b012a1b2c51686130b3e56320e4c5a70a650586207854313b603844f5813f146e14d46ad81c9144104fe0b0813f1442103c07089eb03e228c48aa8299a8ae276a0f8c40f01c227ac625942913b607266a28a3282c304fc37e871c827f506c00886ad027e276c1ab80e113d6538c5198529108904fe20780e128ae27aa070c0e102c228da070c13f081e03841f389da82c316040b08a330746127a0b0c0e113b6103c09f849f0b4a128429e8a3722c221341e2836502fe071489781c9053230c209fc0e113b6127c2078a21072e168c1a889ad12261e243bd8a3302c61b2c51885a52511) (ReplayFast.packedGroup 6 0x924387870b0b72045c056829103d6151c0928325038507ae96983448387151c1b440fd804e0084084401b801603c408b80cf05f5005e00b81c309b203f200bc01b02f6005c08a417b80161c641f54017802e03f608b810f076a034c62340178016043c92980fd002e03f49ec801b0d7a0ed437b81170caa000c06487a10516569cab88c1081fb002c00d81eb021e494c1da944702f6045c069847d2646231c41c821101f905ee067817a83d709cc08b401b8036045a0bdd1cf05f9054e5c681c903d500be01380ac8037033c08a801b02021dc200dc11502f60ed40e19165019e043c005832703660a24387806b0516311c06492530caa000c1248109010208640a9801b005d0866083812f069611f440688dd06660dcc07a8937072e01720e1c10f076a1c3c32a80030e16459400585b9022e032462384d3015905ee08783b502f61364a408c47022d05ee08783b5022e034c623883f0d7a08640bd81c284330da4105c00b0e32170a103cf451e12066c71c41fd83fa028a100ce83047a41ea0fecd770481076e5ec8d4517fd074e0e481d316da44d426341d39a8a2c120e4cae902d22f720b3c35f02cd07060e48bd8835f2d440618b348313050c2bf829f03ae05fe5748bdd06d6557a0b3c35d1669059622e814282af3f3476d841f1f9d051e0a18011083a15fc1d081db0ede1fcc0a3834f1889051e3328bdc828b002c070413f821e038208fc6791092010c79f411b91760a5a086c719000d02ae3688a32807b0e741de83d70f7244bc8a285a3226a334448987bb22761db4ab5929f0b0225ac8a4917311ca17dc353803d0f12051c0b3816501561b3c324873481ff07c423e40ef864e001a06ad42d000d02e6a26917f0e0502a6054801080570a34015406181720e4a009c3d10035001e070813f000e0e940098399077603bc8b98010802703bc00880e1027e001c1d2801301aa4582003c0e1079a03bc0038399027e00446918497063d001e077813f0022003ca7183f7044a001c5f982ed0782018438a40ef81c2506c1cc813f05ba03bc08f83a50776043408d80ff063e168c9ed8b6d18621c540b186cb07fe4efc1128375054630b44b8411f81c2047c086831e81ff038409f885d225e03fa086c0e10016043208dc0e1027e1de489a80ff985a16d41d882ec81f70d5c00840ef81f603bc18f811b01fe0e62077c11b01f60e641b1801104c203841c2822b01de089208dc0fb0732105c1d280e1027e046c18f83630022006c27683f4823703ec1cc80e1027e0e7400583a506963204086848c81f70d9418f80e1001603ea086c40901f60e641ce80e10e4a122c7ed80ff074a0eec640890f2ad60ee43dc8201023644d41c68dab090d03fea718d45077103ee20480ff07ce03ea07fd421081103564269135090d03361e68cc903e606043f6402d8362050a012c5d32c0d003e1e38013004a4c8408694b9285a003ca0d809f005a035406686ad17122d5c1058c2e81ab235495440cd819a2acc5a889a916ad03361aa905d028a082c5c489a9170100b636593230cf202a401683551fad00b65598b4b005a2d5a054c6ad01fd009600783c7066e02a41d69189129248dc8c080d5004902a61b28013021a0f1ca5c80a91712458442a83dd0f02298a054c013021a0e7c0c481570b0a003c1968365066e004c086942d078e05c406a817f05820de41f4858122c2033442a932307ba1e040548a4882af04340c486ad06ca11f40ab81428313004ca1683c72972003c19b86cb161654440b8417f878e18d491b91812306529c0a883e116e105c615f89910585055e09c88d6829f05445b840f98a8e245c05282070229004e1e4941b0016004c276848c8027004ca0d800b0e36554418f80f90b020e940088189077103e61a5849b07d5004e005801304ed035e4d2896504862672009d41b00160d1c00786cb078e004c1bc83ad05f2082c06b822d0b3e30bc19b80f9057e0b040fe80e30cf60f0c38b8b6c81af004c1d6800b28360d1c007941528324dfc32b833d066e070418583531141004e005941b068e003c1e3949707c60c2c19b8339065a04e46a781fd0026023406b865710e247fc9bf40d78c124b4a009c34707421b2c904862f26b6530417c8d7b050a074a007c00f0016035c204400fa836004c1b283c72972003c0a780050da230320a7d3230cf2056c554801102723c8407fc6af180d003ea0d801306ca003c07f9421002105160088ab304162b1207fc47d264616041d4942d01fe28ec53a949110ba44ec3808655043103fe9918581075250b407f80a995421ab405440ffa64603fc522410f8b0e002a06bc00f28361bf438d810f0289028e06b926b0472028a0a2c6fd028a11cc7d04145a95a552c1bd410f8dfa54ca007c6fd00260d94a0d815b0cf2043c007814508b6053c0ab8366829f506c37e845b0cf20d940ad813b1e9503e61e580f9267a0cd46d74145821e506c0a2814e82af04e47a5414f8dfa55120a2c10f0026506c90c86fd283651b41b2815b028a19d43568983204d05161e583e906f251b4a0d8c752a72156c0c68d6d0db60b02007c10f28361bf4009836502b60f2c23e814528da161463a83e90b86027c0d594a70ab60de40c68d6d0582411c8c0918f08e210fc1388a4b029e29440078a52828b1bf433c815b08b60db4a2483fa821f))))) (q (q (q (ReplayFast.packedGroup 6 0x4be4224429f918a4d6a14cc11701a634b214bce61048640fa14ac44f18c23962149d071047a39e2148c04f09210a362948a32834b02240df8199034908b61168424841b1834106428b896225d20c2d28f03090a1629e80068507186420292cb0c890a061cd9166820b01cc082418981021122030c061031109ee01c824f0121046608c820884ef151c6b58446843b12142408ede843321ac1b441dda7f602140f841619e2a103c7f840db95fe2ab455780db15690186030856c826b3e4c9fa80471d2d04660618b50821f042c08741038aa2154c92a851081d744e41fe40e788aa23ca06bc7490229025606b893d127500a60148a9502062a14003847d01c2355406a871d14da002c07340298052298c54a8a4903ba13b42d08103150a22cc00381190f721eec89a912f0eda4f6c5b6949902c603ac3658095026a2a7208cc103150a0eec6378a56805300a400580e0805329240ee80e11552001c0b08a6302062a141dd800700522a7452b82d1023107765508103150a001c23e949f10ba03843b680c30d8a15041cd8d8a820709dc5508103000e1c64554821903ba2a7210cc007075245e441382191491077600381dd03ea29220eec1dd079e003c0704103800e170c003827715421504081821c84ef001c0d4847c84e70dd496742699f7e13bc7dd42678c46092e240824a816317840588d088237046c23a411f82b6047a0cac2ab032a13cc2778f7c84cb00146ab86e50dc64032130c547000d095ea2b8006849708bc212424180da120c1168422845f489c201422da44e08ea10ec3e5002108660b195f083d30ab40f490cf09f2437a0f4c4f1058d05860f483c3043245cc0b041e9843a004423e83c30b46034c11594cd03d108ae3bc91351b3a1ee4464422585ba0ec4adf826305e64e941e5820305250876542821983ba003c1e7416180162a1c8b09527109a29fc89781610a6a2a04a488e25147a0354532416188fa002c54388971b72058451e41bf9c8a3f440cd8f52837334ec0588476836b31849a787a1236106160c2833a820b4a84212409d86ca027205ac4c30989027600381bf07e2029404e80ab8156001204ec00728ae06fc10c822b06660d8c19b80a5044a001c0da81bf0372511c193903d013a48dc10e8105016a0b02115c1bf044a111210ec2c90439089600381b5037e029421d832712ea28cc063802525a50876153920913e1086621a843b0f05085e05280e0840f1aec87640e581ca3d720ddd0b1211608e4831411d823a36d46d441b3a11242ac11c905e828b06ec0d94099813205120fec03b08f107ae0c8883883cf04fc12541db893a05120e9c13f2b5504d62bd813483974a7c60641c385fa03f40ac41bb85323e1427c9116818f031c4bc41b39efe4404279910283131e9c2b6418384ae3d720a9c1850daa1a6ca69845510dd05362e2806a828f494c00340878c7e021c2d2842e821f0a2446340fb859e2e82074c0772452063a06cc771058503360e588c708f900be03e8264802f09a4729400b81d2002c00b810f028603ec01788cd028e033406a85a7020e170438281b10bd2036407a80c3030624da066c00b002e03a407d80cd029a051c23e80890311051e67a800a819b005c07480fb0016022408792530b7a170c2d28719019a070c0a3402f81f603a40058017021e0ed4124870f0cd2083401785bd0b4a054c052847d03b6079c5a741538016043c01785bd0b4a494c07d801701d2092404480cd98e603340a3c0a508f903360ed852f1eb622bc0e4402f821e0ed4387865500061c2c07d80e9002e002c2dc80cd009606ec0ac8125005d033600583b5021e1c2c2dc80fb002e03a43878669041a195400182490dee06cc05085470a7611f40ed8167028e03349888152828f11f40b381e7028e0da41ec8f3b08fe3ce20d9c443002d03ee07480170016053407d84410366150417841b380161504074814d01f6005c35e89b700164c8c99c843b088211f40a18089021e0ed492985c3064e138c382812f18e60a540e98263103a041c49b85e8829b029400b40e9802e002c652843f01d103ee005854101f502de05b811281f7043c1da800b002e11f40a181eb0e3203ec387865500061bdc19382f105ca06cc04d89631076498c1b4814d04c903ee00593230afe022408786a50d7a004420e80fb0742150492995c90ede1d9c3d681a7060207241b787ae83d7002c2a085c2831314ec0c441d38286004407d857f0eca57220c4c16703b6079c0c4876f0ece4ac20a9c03f02a5070e0ed852f0da5006e4528207032e068471e40178036043c00b844f12b6070c31886468387005c223801b80360452080c63f11fd006e00d80f7022e040410b401b8016150400d40ad80ba05a449b401b802e03a4005810f076a1bdc00d80fd015a070c0e9870f0e16195433185b90006115c08b856d05162374350806b0969074e0878017003602b40e18109010211244ad8a250f26002c0e986c70d321a741a441d3889214ec99c866a815b02b40e1c0c9022d02b600d80fd05fa038c3c98109144a02041e280ad002e112400581c30a8e1ad4005810f12b60edc1c1801701d21bdc323853b0bb212d422b856d0b7207f40e941e78276076a0e9c47d03b6074c0f38b508387043c00b844912b6538432340ad821e005c224895b07060dfc074800b076a) (ReplayFast.packedGroup 6 0xcc4096408f85fe023c102860f08ea23a4185834725de10bc21c8249022a5642124c60f08ea085e06980e0811f0bfc04741f985fe18c42198609040a023e22985b70f420daa03dc21700f6046c069808f11be10d40b6411b831606d2047c07b0026085c069811b089618fc714818b03f101ee124807b086a023caa94249842e113c0de8e28842f10e41a392f91c5107e60da807b086a008caa941bf840a26ac1104173839e07e413a849482931c7413840f9849206fa06ecf5103363efa05cc01301c102961348004811f098410b844e80d300445ab80b91695004e130828d06e203e41b1891700d204fc1bd828d038202f400983ce80d3098448b808f13a202941dc8115089a02040348030811f098405283b901de045448b828d011e0cb4157837100162262047c261014a0ee408a80f9122e0a340b9854d00a203744cf8149061e0204223888119f6023c1b840dd922e095c14280a5022a09dc06e415f864e0e7a06ec26102e61534052891700a2057c0919563022a0ee40c5836501ba0ebc08486070796551c05f4365850a098405281730a9a245c028811501a635ac4404285851a0e520b9c28d050a05ca13bccfb04ed05ce052811500fa0ee40b98031052209da1a2c5d327a50a361b280f901c106fe05489a283230384146837d037e026c077834506ce01ac289843b0aae15642148435032249bc7db8fcb1fa6056c17e810b0ebe3b6c9f492131f490d16294828d0a5e2ffa146c1bf051a0dbc7e78f5301360f741fd8fcd25f20d121fdc07104ce3f548c092111aad0f767e791b91f9a01c413392371fa90a361b7828c86fb06a40df83930aba0df414691f7126a10440d4845902161e847b38fcf07863f2a1bec393064e163c0d4926f1ea63f3c1be852302d22bfa1bec19102b6506c29780eb95fe2fbc5eb80eb090a0a021bbc44307250c0e840909b04863a2a13fc377014a47740e9836883ab0f741654119849a0d4c1ac8fbf175e148c5d6400784c20d1c02a843d000d01561a78cfa800f046402a80070c22104c0ea828902290756181818d81be56dc8ea411980aa07341938115015e01f4144869118460754094846d01be09fca21400785ba506c434834f083607dc0ea800706aa035c0c681cf025211b2003c007005209c408c41d586fa0fea015c34f022e0644434802b07fe0752015c191011a0b7443480850aee497c01383ff01be002c143802b066255f4ab6842e87ff034c11043fb92a60c921fcd59f18f10bf67558fd31f9e11fc7e5420d841a11ac67d82fd02210fde1a392f887eb010c4248f491da23d1c20f8f42860f0c1c0ad40dd81ba01441dc80de801b2fec5f8825f16ea1fdc00643ef894a04ec488857b0ddd07ce5f88bfb075231e20c0c3cd030207ca09bc34f06aa0c041f0834704c24fec09b90ea877b0bec32342159906467410a417582ea00421c2c32706390d5e347828e85df2cc40b48aac813f0f840088357069e09841a3827b07c204cc1bb80a90cf210fc04d83ef013e0bbc0a1815b083a0ef422e8f4085df003c1e282ff08ea4e8c1d785b711d209d41c281b90ad615a417182ee813f433486b83f108ba41740a193a3013d04ce1b48895026607021f3c24f007105be0b78b0484f709841a7815b07ce045c05e826100520fbc1a3834f002210740ba827b1e5a07f41fa427b8052107412c824f04f60ddc0058369013e3ca213dc67904f602a4a238f9c82eb2d2c0ba8b5087eb3cac218843d288e3eec7978c911f150f9e130802907ce107471b427b883a19e41de80a903fa3d0201cc03912361e1413d43f3847a38fc1f8c45d07850fbe1f083e7083a3c721f3c261069e056a1f2c06704cd0f8e6968c6108e90f86130802887bb12a409243d996a22f74abc8ba287af118c0a142e585fe46ec172812100610f460638936818b2e340628b5c879f2f740ba8010836f06dc2b6850302520f26074869102d5012e639804b03030f340c0874a816f193405b94ca877b02a420e8f46840f081c1de84ef09e23dea1dec72f1ee903fe2a680fe850b0a141de423d9c8e3e9c11e8f8e878710141e0d33119050a5e14b824f047239c21dec367073d0ee648b80af02290ede00583b32719001e8d7800684ef09dc00341b5836a001a1dac975000d021e0438006835306a400340e981d2001a1d7d34f000d0e9e4458006874b520c00340f981f2001a0e2c1c5000d05b60b68006829b053400343a19b3e001a0d5c1ab000d062e0c5800683eb07d4003439f8932001a1cec943000d07560ea8006873336e400340238046001a1cbc57d000d0e561f980068727523c003406b80d6001a1c6cd87000d0e1663a8006870757c400342498492001a1bfd4b9000d0dee852800686ef31740034371a4da001a1b7d323000d0db62e2800686d746c400343678b4a001a1aac5b9000d0d3e2a08006868f14ec003432d8b06001a193c5a7000d0c7e2e18006863b1704003430b8b7a001a180c5bb000d0bfe2c2800685f7214400588c485f310e4098c13102290a2e003886f05150bd697792f905850bce7c58fb91c8622a47d142f18902188c11642ed800e161431687a50b6e1a2a175cb0d05850b6600385850c5a0552166c007022e110c220816c859726fc00342c9800e0144144812101d24c8c0fb42c788ea00b2156c07b26a50aae3e480068547)) (q (ReplayFast.packedGroup 6 0x39a203bce9304ba093c12190e320b6015c842404fa2864622008c2ff0172004403b9411009e384c03580e9108d01de008832701720bfc0a38347014201dc01382f680ef0f240e2403f807e07fa01ecaff17ae30044cd83590079004605c81a9009a01dc047804f01c200440628749018d03ae07a83590745031e08980d3023603ac7b340c5809a013c0d4808f017201dc22284110052038400880c5018e14a446940c788222ffc5fa8b05174604ec8fa92090ef231843b6800b039503161138e0111ea2ffc5fa8b05174615ec09d91f5077e03b43bc877d0eda1e7415481d6802302e40d480e10052013403b808f088a1044027811900221d2429488d31c02031a008c04f035202e4047804d00ee1114208802901c2046407d801101ce148c062833506be3bfc86c90cf083e434a008c0b90052013422284130822082ca0d86c10a52031400880a9066a0d4c86e411997fe2fd45828ba3027647d4167877917ba1db410581ca81f7026c0b9844508260f6c07d8e01028a094412d8f6703d231849e3832f0652034c404812d04060b5a07dc0c50889039e07d8bd8818b14a426d82d518c1023e0708087817206a421f8077009e01340438e01261601e448680d3011e24a40738fc0811f380490482a72a72506c0624087809e10fc0438079017206a421f8077009a116448680d3035606d47b3808f01d73f040c380e79db2107c7dd408f84a23f8c1e19000810f02e40d4843f00ee013c22c8079121a034c043810d014e1e840be8f672bbe023a053d41b013d021e05c804f035210fc03c80cb01a6026c0b9834f0052028428e80770112013417f8087013e16dc1d781b90ad2059c0f3815d0766041ca048c110c820cbc15c40878172026c13a817301420bfc42d87a108d21c741aa8029069e1bdc384856d024a04ac192813280f3039c1b540778882110c0b680770886013c05c84410352013417f890d061603bc18f855f0ac223a496987a126ee3d9c03c809b0052034c065827529f2021c63982e5024e4a3c053935b066214640be40a786460d041e281191ae502761e88350810f013405c804f035211041768443121a0c7c17f830b00ee4b4c03c80d311d21e847b3845926b605f43828087126e0a948084087840e0f0c0ca4079a82228cc0b580c680ef110c220809c809f038405c8029017601dc0aa804f009a021c21f84110826086c03c81a9029e029c1a580eb022605449048335018e05e65ee803f17fd03ae0708155087e0e4c2c780b9029e0d2c0d480a7009a021c03c84110052035403b890d01a60b0c63083351ece031c0c380eb007e2f720a7c1a9014e055421f80b9031601e407080bb0436104c027804d010e053c2378113057205460df81bb056e19020a7c2ff08ee24340698c6104a9029e07080b902aa10fc03b8087014e4824630800b06e1029e03c8155082610fc03b863d040a194c1b840798172038404d81730176086c0aa8413087e00a4027804d010e0bfc145807907960b8c0dd80a70c6a08148e2814f08a611dc48682731ece0cf419b8251049a064486c40a782aa038405d821b079606ec026804f087e104c05c809b02e60a2c2088087241218e48f081511ece029c19a862680f3038405d821b02aa02e40438079079606ec7c58179066a18da0bcc15501c202ec10d80b9079605e40ddc08d288e360463040798172038404d81730176086c0aa843f009e021c03c890d05760af41c69209288e0b7c101407980f22c8c1e58155087e013447a80b901c2026c0b980bb043610440438459014e0afc1318c611f1634e447b8241037608fc83940a785660b8c1a180ef060e35b203cc155082602e4070809b02e602ec10d808705fe18d410291c507960b8c229847724562434069827318c20cdc31b8f8a80ef0554027804d0172021c1e38261001e01e405392e1087e104c4a48077044205c428b8f6704a205145194261801e0f1c0aa804f009a02e403c80a725c210fc03b81710a2e23d45194249a0e6120483d415582aa0382047c08f1a71055605c809b02e602ec10d80a1009a021c2228347069e147404483cb001e0b8c0aa82032746027ca0483e102ba059a0eecbe322aa2bfc9828bd683670ea41cd8be282ab02e40438155241105e6043920882ab013405c8087088a06cc1f0890d01a608d417f8155001e0f2c02680b9010e11141a3834f0a3a0224162892302ce057419d809e82cf059c0bc41b3846a003c17f847506d60cec2ae871d063905e61fc81c0810f110404382d903660b0c31983cb02f106ce486836b0aba0dda043c60311d20dda026c0b9049210c42088435009a0e4c1b3842f03ba00a2026c0870366092421a863f00990926043836b0492062a12bc41d0051092621c81f9822e03820dec11101c106ce318843326b611d2026c04d1b05023e1e181b3047e09448384087837a0134043808f068e07e2047c04d037a021c17f844f13a2104c23380e10196023c0fcd2f90cad021e21c8393010e48220dec6310c8e10dc219809d8c0623a41c9408f86ce4f1421581510cfd013602681f9086a06f432b407b8e3a0ad2026c1f900f6023c2e7842d278e092432a87a103c20dac2b1845504ae113c04e804d014e502410d94fb05be04b4198895484af18fc21c865684934f1c23a83af09fa014c2e4845504460884018830509ae) (q (ReplayFast.packedGroup 6 0xa24280401b8036029c0cc8fce8037006c7de4033a7e64a9a00dc01b069e00cc1278f9307c2064c059401b8066093c7c981630112004c22693c900360a6423e403382c60224009809100664fd401a8037017211349e4939d1d4a006c069847c81730d3c059c01325ea3c5a048c091014f004c014409183363ffc0c98fef1e2e0d3c03380910e8e472c009815b05d20c5c1898f93051e084c30085ff222210f4879404980aa1132013c113022a015c1aa80490192009c1cb8675014d009e1a781150092009c08980c90166074402b8355060202e42b684b50ba6176c2f08673013e079c38e40b9822a257402b40498226045402480df001610e41a78443002611f402b80bb118a1e8404b80b9001e577ca0d815b24120fd205dc113022a012406f80a70173002c08a871d00ad02ae2fd827d05a65494107408b9f7a3ee422f8ea8810b004c1b483c507d20dfc1d6867480ff40047f1845f1d6501ee3c887d303f6109c84684ef211d015e02b831e803f0e6c00f4057a01601ec21f8443010a042c8108057083e3c0202bc07b088601fc042810b00260b24810861d011601dc769804500ad022e221807b00fe021408583e100260b241a390210be6117420f8efd1da63c1402287a101163d9a042c43f08860212045c39104a2209409c91b480ff10fc221807f0216402c042cebb204211fc7f6407f868e01ec7b283e1108e3bbc805848315f605a45fa407b88723ff203bc06d00ed01d603a818880ef120c116405788ca480a026c50d2371008615d8a24803f243c1dd81e2802b02e400883450bb6174c00a801f004210546309447009a08dc063807f0379013600882e107621be413c8d77066e23442b386a2804311241fb814a803f0054008834524ea0da419b8021003e052411986b70df217842ed86b503b6079c0c283b305ce4be411488590061007e0108011068a49d437c85e10bb6241411b801f029209b40f383b3071223b2010c011068a052435a9164802b00441a285e10bb638a41b48015068e01ec0f3802108924bbc08a80e0804311bc0fc401580220d1471485d3089a052c010829518c2005473786d5066600a4294833f02e20f62010c011068a38a41b485e10bb601ec33681e6802b00442e9814b082a0d1422685db052a31847379509005214a400a92ef085e0f640428488802b0bfc1b38152802303840108011009a113414c80e1002a02e40088021009a113422386072a8e191c30b88d90052116466c8e5f00ae14a420287e12416109c03b808b00e639ca02bc057049e03ca03bc4810841005605c801100ee0084026844d088e105430395470156005416e834b0c8e227446c802907320aaca408c611f16397c10080eb063202ec437852902f102ae1b494af10e901de0088021009a111c20a807705560c7c223810d2aee111c3039547069a207c07c407780220084026844c804300440268021089203840088021009a216403b808f864e060203bc0b900ee00541a58029068e10041a7851d0022023c08b80bd01a607040e483ef02de0eec5c082d10281023e05c8077002a0da40108011011e5204630408f811e045a04ac1c118fe57dc09d817e811f001c71d81831e9901de01080112902318408b927508de0d8404f40579cba08e4735402180ae0d3c00880b9087a0d1c061801506d202ac0708029018a025403b808f0c064b4c06b866b079a008417f8117022a0c740658469021203f409b40d7a46603a419380d681d30bfc2b6864d022d031605c80c3002a0da4070834b068e551c19a832f02ba0e740d98029069e07740bc8c8102dd030e1a68057017200a4321834f0a3a056c20e95d880af015c06187a101c2004408b40578caa02e421e8057005211d4047834d297d030e04681e1087a11d402b94bf1a5a0a1c1f084d1011f01340088449018603849d183e3011e3362061c2ff0b6e11d40268011089202ac03b82ed012a02e400a836905d20d2c155845901863e2c149821504de06e4051871d07663f1407a8cc90745030ea0686091a5a4f1c8b284d70e3a0cc425c40ab8ad624641d7407781720054008804d06d2116403b84750796025416e914f089234b466c82f3011f08f414b81fd07e501de008804d088e0d1c224860325a601dc08b80aa80ef004402682ab088e02e400a836905ba0f2c224860325a60d249198095229e0bfc69684690ada00861aa80a2802b030c00880b9009a116400a808f004208d4119817300ee551c02b935b0826324c0748f8b04a600a4045811a811f00440268459018a18e4119817300ee03148f088d923f2015c21e8c93011e03a612782591f2607f482a408f9f1638cc129909d213642641e082da80ef11244a8927480430f2c714887507020b04304862f1245005600880151186041c06180b9009a1164010807701d2091c12440778606019c08d402184b200a4181808f00ed0056008804d055602e407d95470c0653e401080150232181c070809f088d046e84d909d05e2428a08cc159277903ee008804d089249d40fc80c7842e3182061c0b9018e030a074c35f06b629f2063c35f0051030e008804d055611647468e8b018e3a4c311848104762f4c3f0920b01c2030c21040c79d163a3446c80c523c238d4241806d083e3a3c21e80571d12396c0239326818b38a49f68874811f230c133808b00e6) (ReplayFast.packedGroup 6 0x1c009845d1fba3ee47d38067048600e47c78053004e3f2c1c5819f1eaa084478940279a164f240598f130662064c7aa40259ca21174723401f86ba4c1401f80348013002404780a101a100260128009003e0c04a0d83eb010a027a012c009027e057c1808057022e023c06786750012057c1808057022e023c0678053004a04fc04f802726da0cd481380a308a1009e0af809f0012155c0e681f501aa04fc1808057022e0454078802503da0a240478053019e009c664801308fa0c440ec402786f209b4aba80b1266d00961e6839c803f19dc04794e30142124a00cc115021e045a004c147070a07d419381cd0026009404f815b016e0064004801f00160e0c04b941d2466095c0548cdf0ad9009601280198032023a012d41b070a1c74035941b003e00940a380d5004e0264439402580d6506c1c281f5064e073438e86f703a615b435a84b4803f0e14004800b0e39002605b806b03ea0c9c0e686750dee00242b6401b822a007c009801b088e0aac97488c70051007e0718013008600943a4800f069600940b1801e80370454009847d005e111c00d88c7088e113430380250026010c434836d00fa063c094802f00362204272844d066a00bc022820b183e519a022c01306d21af41b8404380b600be22684470c0e4b4a012c44703ea0e641488880803f2f4c00f8afa8037004c02c81d50421001e01280a700363fbc077802f02c60ed40038445009606742788191032e3c5c10f8f93030e2d0a003c01b1ffe3fbc017807102c60094053801b000e06742788191032e392c78b842308824f243e98fdf1f2646ac0468601008e10347d484bf29e2401a017c02f1eb2009400d8fef066a020c859908d0c56010c88282450209010e041801b0026001c74c80a1007a0f240908f45004a3fbc19a908d00e618ac21287d90f2e1f4c8d590b3014e00ac220833121e20114030810b00f63e4c11c804280f743c41f6807b136e255488584630461018685981131e060184a898c868107006c0128fef007a0ce44788004807b040c035402f9eb23f3c00d8fff00360c7c05380070346392c0488f16804b00bc7ac801b014e00940418fce805f001c012803d014e006c0178091010e3f3a048c0a100261b240fb941b05ba1c740058946810f3ffc0d18f16810706747ff407ba8163184223403d80ae3a72012c01b007a480400d803d089a11147f7804b004a015c19c83370e3a002c6308d39072a3d642788b50804b006c01e833707b61114077807b004a0ce41da407b80f6506c00782231a725114802407ba302053491b404b80363ffa01ec01b1fde00bc02b808700f6012c969862f0c0600f203dc4410416411c884848f1e06042c166829f07ad012e01784410036021c87890b31fde020c039862b0096015c009836905d21c74823800b2212502c1508f9300f608e430080472369021e01780570142021c7c98609295e0884005941b0e39021e041802f011a0ce40178083011a021c22080a11fde004c04890a9217a0c2426084bf096e3cb414d90ba81233fbc0418073047200da046cfef00e618ac04384270fb21e5c22080a7011a14bc18490a91eee08e4037408d810e3fbc053852f00e618ac21387d323561104046882121e90236039862b084e1f4c8d5844125a617b401b82392152011c20640878a52029a041c04b1f51016e07782ca809700bc02b809b0c6653e49ad800f007b09fc38e40378c564d1201ac03d1691006e0038e4b00ae0d541f084430142006c1a38181006a0d2c01b839728360f1400792cd22e2027c0be95de806f3d647de900104b60d741774035868e0d3c01a81af1f9e110c0c3900112523e4c19b83ed242900d602b80a106aa06041a78013072e506c007809f29f600dc0ad8034806f110c69c95df0bb6021c462403580ae506c1aa839707c20d3c0098037023d006e00d8fcf0026006c04180a1068e015c1e4812706aa012c1f0805b069e02340bd941b006902361a781eb076e0d74104408387c2071c436405b8036001c02d8f930a0e110c39d405b8036001c0158969068e004c22188c3010631b4a7c80d510d1006e003802b1fde006c22183350662016c0468cd880b70cc4221802b00b6023608b8061816652fa02dc443066a39b4039843d1d2e39ec7c98135022e0f8408a82891c72010c3c89291208e3a6a021c6012356472c40a840c80373fbc00d83e11f260d3c1a38013005e015c050843f07920d5409083351a7200dc1b48fbd1fbe3ea480082e9008e0d5c9534037872e0d8401ac849008619e47a3402f800e392a00dc08d068e001c01580130662006c08b8057014210fc1e4835506020cac10184750252027c1868060805707440e7821b1869006ea068339242a4002003cfef01120244053802f022a045c00d8035089200ac02a81cd03da09ec00384d718c100d6044811500fa045c19a803500a64e74a5f887b0662135a01ac0891f524fd405c401b80363d62017c01b1eb20244044844d088e029c7f7833501120cc419c802f01764fd401a8037279238c466680b3288d00be19c8331066a181c66c944700b64f240ef8c610186159c09480b3126600bc08840c3874e352c008841a817700cc8469223211d02e666c803380ce00ca059c4d71a5900ae1a78cfb04f60d1c003861500550246009802900363d640448115022e)))) (q (q (ReplayFast.packedGroup 6 0x22408b8001001a0d1c02a800f02024be49ad8448801f0224000800d068e045c1a780bd001e195c0138174801f0224000800d0c06005417f81170c9a004c08a807d00120d1c0c781290caa000c057879307960064160838f0ada0d54135837900aa008c00783e1069e14740b18671074a4ce498f834b0129006608b8055068e0be416c8448802b045c0068055068e045405780090f26005417c9047089100560048013079621a48c4818c801b045408b80af00121e4c144831f001a06a4035836f019a04fc67d8335089e05dc0278674801b03bc18f8115022e02bc004879300fa0a24a6f8cfb001e4aec1d340018002003408a81170032393400a806300ca019c7ad8fab1fe20a2419a92f90352033200ac0190002005400e800d1c9a403c0fe8fe10522045c08a80af0012004c1f38f950c2a053400d807d0f2600ac0c7401b801a0004009801b03e200a200dc019000200740068e4d201e07f47f08615002600a49e381a48033003400a8001014e00640f8801b033606947af8021089a3d5c9e4806707ce3d32010c019001a029c00d819b002a00747af81fd1eaa00040f88117022a02bc0048081086604247ae829d0bde097401092f925de3d3c30b930908f50086028801303520dbc06f815b27c232fa00dc00d022e029c000801903e2014408a80af0012004c71d80931c8a006c04081090062048c01081a906de037c0ad8313197d008604092ef23720c6200dc00d014e000400c8e3b0126391400a801d1ca2045c0f88115015e03bc004844d1c920ed49e4807109e238fc133827d06e648dc01081071702263c6594019801a029c00e8117022a0004144801912fa00b40d08025005e006c2268e490902411c7294025801a029c0008019022e0454144897d005a068400e818b004a0ebc0a1402f801a029c0008019022e0454144897d005a068419c800508661b84727402d801a045408b80af00121e4c19a807d0512007400a8e371e1a07f412180651e2600e41488f0b006200ae1e581ba803b003408b811500023ffc72580a7033606847ac82891e2d0036000818b0026022404d800d02260074003802b1a2a3ffc21a843b075e400423e802d1f9e00bc7ac81971e2e1f348dc804d06de04fca2c86e7200d00be003843b20020ce4060402d802606740d18f5905923c5a00ec0130002062c00e8435075e11f421d8089005e2d141af803525f200b4469403580d60dbc09f8bf10a5e07ca017c00d003a10d4000818b075e00bc0a184850bd20ab40838033801e0e52017cee702ca3b7200ec02f006600d424284831fee3fd40098029001a0054000831f0012411c08384451fe6003c00e871d1ece002c63040358066004c014800915f64c145fa4033802600a4017800d0226000407784ed076a00f41648161090601b41178422805f00340008ee31dbe044c0778013005200bc1da803d05923b6c0d18ece805f3b8c01684811dd248dc0028d030dba4b6c775402d8a522fd200ec251168a2acc00e80ed015500765598b35125e2d42006c0130002042c1c6847d01c6022400a8009003a003401681b1086a001c017803304b600d430e803b0902100c3f0920b0842079457d403ba046118475b40359fea1184757403381de00245598c9b260a1b2c1658b50805f001c0718015001219ec8f0802f048a44cc559402f9d4e11847d7402d821600041c68142801b00041c68eb32002003480c401d8002042c1c6844100590056000818b1f7a3f0c00a8fc1003a110421d8fb9075e11742fc802f1db2042c754804108ca102a017c01308fa3eec7df8fbd0a52090200ec0011f7e045408b8e43014e03740d082891e1d00560008fbf0026190c00a8115022e390c05789d1005203740d0801d1e1d00567e185ef1f7a00047df818b002600547dd84351f720ebc22e847d080a1f8c8d5852f080d00567e18fbd0002107c76c810b071a3aa4006c46102850006000802f006a00347218fc1087e10e47dc8fbb08fe107c754810b1db1003601780350002027c1f0834f00660054727843f08723f8c7f983f108ba17e47cb84050fc646ac2058407027a010478d8eb30636042c0e98ee5090600341204035800e10e47254015802a00cc2f7809f07c210fc21c80351fba0fc423f845d1f223abc202810b0fc646ac2058407027a3c5418d83131ff21ba40ab4035813e10e421f803307c20d1c01a810b058d00d630e841f0bde3b741f8845d1ece10143f187e7235620a420584070c8a04f412d8ecf0626055a019c001005e400c7289019087e10e47f28ff508fe107c75a810b1dcd00be0448015822e0004004803305220454057809f069e0d1c0178a25056e0ac43b8941b035e06ec00a912901bd00ce000809f069e0d1c22492f9005f195c013d41b035d00062218437087a001c0138001005e07f481183e51fe900be0038fdd07ca3f9a000c0071ca2392472380251ca6099c2fc84810476000458840278886045408b80af086e001c21e83e100120084013802f1ca239247238e411c8617e420283c30fc61f8471f91ab0d1a102c203813d1c6e4f249b38e44805f110c08a8117015e00240108027086e001c21e802f03fa3f747dc8fa7048610149a687e0805f10f421b802e804f10dc0038443022e045421e809f07c20d1c0128027005f3f947e18faf1fea00ec1218032804f) (q (ReplayFast.packedGroup 5 0x1c01087490046009c24089ae804f2fd45a2825b01c9008e003801700263edc7df8fbb1ea212040ce84f11525007e011801e804b11fc754401f803e001a011c0010032005c0048021021601e401182fb25dd008e009800900320084085807908fa005c3a4801d088a0d3c0e1802304ce1204038825f1e0d008e7578ff308fe3f72010c01d0002002c08987a10572007c10e8b44803f0064005809b002e10e48dc8264803b006408380171f8a401480d801d1fce11fc75b810b1dd2107c9098ff725f23ec200ec0190016041c7ea843f1415002e00086550006002c00e83df0032028400f801126b6577c904957f12aa51c200fc0091566004c00b8029003e05a45a8401f8012003c00b834b002600a493d83ab00ba079449b4019820e003c00c94451ca5007600780571cad002e00e800b069e005c0d7400b803e004c1b483b3001604fc00e834b002e003c0008009063e0c2c01087050052163c01183212afe0ff410c87bd025e1d9c0d380ad0501007e00f83708047002408a83d5022d0086007800100be026c08a8e4d001a07bc0408e3b1c8239242788036803f007400b800907c20d3c06d801f0641007600e801900ae008438e4019801e00040048115022e390c05787a1144a0062010c00b0002110cabf92090022577a00ec001003a02841b8800b296600449ad95df241100760078001022a045c72181ef0f42006692d8e408023176c00882fa802f0d1c1b781a9000200240098033002e045400681c301fd005e00081a905f600cc1b7806b027e0d1c07783a10caa577c00c8017012e506c05494fb023a01a200cc3470c0610ec96982ca802f00cc00081a905f6577c1b7806b0012083409f8675068e19540098143002e48243d08113011601fc0e180e704b602d41f682fc802f2c7c59a8b4515662d5c034822b23e9003e00080090026022408a8117001e006400e8603002e0d1c0d4806b07420dbc07f813f0ebe070c989804e802f00740448115004203dc00c800f1ad63da4011801d01120454000802101ee1e94012834f002600a400780090386005a011c0130052001c0048022804b004c0148001003a022408a802101ee1e9400c800f1ad63da4003800906e6008e05682671ead008600e80890002006400781150012045c0578109208e0f2c30182c1070e02fa00ec019001e022408b8115015e0004004801d089a113c4e880810c1a053401881092372006a00ec019001e022408b8115015e0004004834700aa01d4224810923720f2c1a483870629006e1e587b48033022408b80010032006c1a380550545006e08b844d089e274497c860d029900665868000801f) (ReplayFast.packedGroup 4 0x141488431086a0364006801a800b005c97c800b05860cfc00282f50c2e00640078001003a179c7208e531c8e17cc322828310461164346801500de38ea00ec00b002e4be416182f5000210e4085816d05f500660058017001e3ef4721809b003210d497c843b26a63ee47e0801d058500660008fbb00323d44038801f1f82180c9698005101e1f649ad95470f2e008a00fc01f1f7e00647a88fbb0002187497987d90f2e0084325952d0d0e001431c8023802201bc7d140219f76187400c8f5100e23ef41258fc4803f3eec0078e4308863f047de801f083e3b6200fc00f1c86110c7e0843f1f723ef400ec10b004900660078e430142026c02b8d071f7a002c00b80010caa000c0048013031e0f2c17182031f1600641aa8301087e06dc7dc80b708b20f0a00ccfbb00160a747df80191f6e0cd419c8fa3014a01cc315929703f5006600480170026003c7218c731e1e068c014400b8002006400e860325a6001400980290886026ca7c843b020e002c00b8009003e31cc3a4818f02c2044c15382e30f420d041ba8de7174610742778f18803f004c0008019003a00a421d860325a6110c083800b002e027200ec0190016005c0048013003a007c21a800700421d240118fcd1ea601c413340238032002c00e801f087e10d40098009002e))) (q (ReplayFast.packedGroup 3 0x1c41268e411c760cd47224007802e0034003867b000a000400491f91fe6471430b82fb0022116455980772265001600980010c86001400e801b005219ec00b8009238a00445a883d31565007608b80490891006e00c800500160a7400080a10036038c085801f00423abc39c801d1f21008600c8005000e005c0078009002612041338b4515f601c40148bf504b6326c27781ac803f006c050800b0216006414e80011d6e1ce47cd801daafe0894a38401b8032001400380170002044c3d08f6704a22d1410e8ff7083e3ba2002c017001e00340028e4b002b10d400e400d855a04c2002c01725f2002c00082c3067e) (q (ReplayFast.packedGroup 2 0x2400980010caa000c00b800b000a001c006809b0142003c800901b00223fcc240826700e62d140388fad1eba0cd415c818f024e0f2c1014011801a001c00a400f801a001c00580010c060bac08582cd0779003600380050032005c0078001022a045c7258e531c9e1e846b58e3f1c9212041338b4500e6) (ReplayFast.packedGroup 0 0x1c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35247 : (runProg 6 (evenMask 217) (s35247,get4 s35247 0) p35247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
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
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4804 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6622 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z127 65),(R Z4023 u8 8),Z7579,(R u65 Z127 65)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z1983,Z6088,Z1983,Z1983⟩,⟨(R u63 Z2804 63),(R Z6824 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4306 u84 84),Z7776,(R Z348 u103 103)⟩,⟨Z1330,Z5296,Z1330,Z1330⟩,⟨Z2214,(R (R Z6294 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7136 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4614,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1490 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6458 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3467,(R Z7370 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3773,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4855 u8 8) u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1786 u36 36),Z5978,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u100 Z180 100),Z4088,(R Z7638 u88 88),(R u100 Z180 100)⟩,⟨Z1155,(R (R Z5043 u56 56) u120 120),Z1155,Z1155⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),Z6134,(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6873 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4356 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5341 u84 84),Z1356,Z1356⟩,⟨(R u60 Z2245 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z580,Z4652,Z580,Z580⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5568 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2397 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3546,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7498,(R u1 Z42 1)⟩,⟨Z994,(R Z4929 u103 103),Z994,Z994⟩,⟨(R u100 Z1860 100),Z6012,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2626,(R (R Z6780 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z256 14),Z4196,(R Z7671 u88 88),(R u14 Z256 14)⟩,⟨(R Z1196 u88 88),Z5215,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,(R Z6188 u88 88),Z2151,Z2151⟩,⟨(R Z2993 u124 124),(R Z6979 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4442,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u91 Z1408 91),(R Z5388 u84 84),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u100 Z2279 100),Z6378,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3337,Z7254,Z3337,Z3337⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4695 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5638,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6534,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3619,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,Z7529,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z6054 u88 88),Z1940,Z1940⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨(R Z299 u78 78),Z4248,Z7718,(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,Z6228,Z2183,Z2183⟩,⟨(R u60 Z3060 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4538 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1440 91),Z5438,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2321 109),Z6422,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3425,(R (R Z7303 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z742,(R Z4771 u8 8),Z742,Z742⟩,⟨Z1645,(R (R Z5743 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z6578,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3689,(R (R Z7446 u16 16) u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨Z883,(R Z4817 u8 8),Z883,Z883⟩,⟨(R Z1734 u36 36),(R (R Z5853 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2552 113),Z6638,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,(R Z4043 u8 8),Z7591,Z141⟩,⟨Z1128,(R Z5021 u103 103),Z1128,Z1128⟩,⟨Z1990,Z6096,Z1990,Z1990⟩,⟨(R (R Z2835 u120 120) u127 127),Z6829,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4318,(R Z7799 u104 104),(R Z352 u103 103)⟩,⟨Z1337,Z5305,Z1337,Z1337⟩,⟨Z2224,(R (R Z6306 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3199,(R Z7180 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z556,(R Z4624 u103 103),Z556,Z556⟩,⟨(R u93 Z1494 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z6466 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R (R Z7398 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R (R Z7483 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z957 u27 27),(R Z4874 u8 8),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1799 100),Z5986,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2590 49),Z6694,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z4094,(R (R Z7644 u88 88) u104 104),Z194⟩,⟨Z1169,(R (R Z5052 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z447 65),Z4379,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2252 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4660 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5582 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2421 109),Z6500,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3555,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7505 u88 88),(R u65 Z62 65)⟩,⟨Z998,(R (R Z4933 u56 56) u120 120),Z998,Z998⟩,⟨(R (R u100 Z1867 100) u104 104),Z6020,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4219,(R Z7683 u88 88),Z276⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨Z2158,Z6198,Z2158,Z2158⟩,⟨(R Z2998 u124 124),(R Z7011 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨(R u91 Z1412 91),(R Z5397 u84 84),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R Z2291 u124 124),Z6392,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4715 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2491 49),Z6546,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3635,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3976 u8 8),Z7554,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R Z4971 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨Z2778,Z6807,Z2778,Z2778⟩⟩,⟨⟨Z317,(R Z4262 u84 84),Z7724,Z317⟩,⟨Z1307,(R (R Z5264 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,⟨(R u60 Z3067 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z519,Z4548,Z519,Z519⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5460 u56 56) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z7323,Z3437,Z3437⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4777 u8 8),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5803 u56 56) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6588,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3703,(R (R Z7450 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R (R Z7470 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z906,(R Z4824 u8 8),Z906,Z906⟩,⟨(R u100 Z1749 100),Z5954,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2556 113),Z6656,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z4065,Z7612,(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R Z5029 u103 103),Z1140,Z1140⟩,⟨Z1999,Z6114,Z1999,Z1999⟩,⟨(R (R Z2839 u103 103) u127 127),Z6834,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4338 u103 103),(R Z7805 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1346,(R (R Z5319 u84 84) u103 103),Z1346,Z1346⟩,⟨Z2236,(R (R Z6316 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7191 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R (R (R Z4633 u56 56) u103 103) u120 120),Z565,Z565⟩,⟨(R u93 Z1498 93),Z5552,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z6474 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R (R Z7402 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z962 u27 27),(R (R (R Z4885 u8 8) u56 56) u120 120),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u100 Z1846 100),Z5994,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2604 113),(R Z6723 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4104,(R Z7654 u88 88),(R u65 Z226 65)⟩,⟨Z1186,(R Z5203 u84 84),Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z6162,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4405 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1392 91),(R Z5367 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2261 60),(R Z6354 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R Z7233 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z593,(R (R Z4677 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1531 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6510,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3591,(R (R Z7419 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7509 u88 88),(R u65 Z66 65)⟩,⟨Z1002,(R Z4945 u84 84),Z1002,Z1002⟩,⟨(R u45 Z1873 45),Z6030,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z4226,Z7703,Z286⟩,⟨Z1212,(R (R Z5231 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2162,Z6206,Z2162,Z2162⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7050,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z500,Z4462,Z500,Z500⟩,⟨(R u60 Z1426 60),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),Z6406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4737 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5726 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6556,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,(R (R Z7437 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3988 u8 8) u84 84),(R Z7568 u88 88),(R u1 Z103 1)⟩,⟨Z1096,Z4980,Z1096,Z1096⟩,⟨(R Z1971 u104 104),(R Z6070 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2782 u120 120),Z6813,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4284 u84 84) u103 103),(R Z7741 u104 104),Z328⟩,⟨Z1316,Z5279,Z1316,Z1316⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z7082,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z539,Z4598,Z539,Z539⟩,⟨(R u29 Z1477 29),Z5475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7346,Z3455,Z3455⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4785 u8 8) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,(R (R Z7454 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7474 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z927,(R Z4831 u8 8),Z927,Z927⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6666,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,Z4079,(R Z7633 u88 88),Z172⟩,⟨(R Z1145 u88 88),Z5036,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,(R Z6124 u88 88),Z2032,Z2032⟩,⟨(R u113 Z2921 113),(R Z6856 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4348,Z7824,Z406⟩,⟨Z1352,(R Z5329 u84 84),Z1352,Z1352⟩,⟨Z2240,(R (R Z6324 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3306,(R (R Z7195 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z573,(R Z4644 u103 103),Z573,Z573⟩,⟨(R u29 Z1502 29),(R Z5560 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),(R Z6482 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3528,(R (R Z7406 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,Z7492,(R u1 Z38 1)⟩,⟨Z990,Z4923,Z990,Z990⟩,⟨(R u100 Z1853 100),Z6002,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2614 113),(R Z6756 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4114,(R (R Z7663 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1192,Z5209,Z1192,Z1192⟩,⟨Z2138,Z6178,Z2138,Z2138⟩,⟨Z2989,(R (R Z6944 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z471 14),Z4415,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1396 91),(R Z5383 u84 84),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2272,Z6362,Z2272,Z2272⟩,⟨Z3328,Z7238,Z3328,Z3328⟩⟩,⟨⟨Z605,Z4687,Z605,Z605⟩,⟨(R u29 Z1555 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z6520,Z2467,Z2467⟩,⟨Z3614,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7517,(R u65 Z70 65)⟩,⟨Z1006,Z4952,Z1006,Z1006⟩,⟨Z1924,(R (R Z6042 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2752,(R Z6794 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4239 u56 56) u120 120),Z7712,(R Z295 u78 78)⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨Z2176,Z6218,Z2176,Z2176⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4523 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,Z5422,Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4744 u8 8),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5734 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R (R Z7442 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u8 8),(R Z7572 u88 88),(R u65 Z117 65)⟩,⟨Z1106,(R (R Z4987 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z6819 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z334,(R Z4292 u84 84),Z7749,Z334⟩,⟨Z1323,(R Z5285 u103 103),Z1323,Z1323⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7110 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z545,Z4604,Z545,Z545⟩,⟨(R u93 Z1486 93),Z5488,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z6450 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,Z7355,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4791 u8 8) u84 84) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5830 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6614 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,(R (R Z7458 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4805 u8 8) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R (R Z5843 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z6624 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z128 65),(R Z4024 u8 8),Z7582,(R u65 Z128 65)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1984,Z6090,Z1984,Z1984⟩,⟨(R u63 Z2807 63),(R Z6825 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4308 u84 84),Z7785,(R Z349 u103 103)⟩,⟨Z1333,Z5298,Z1333,Z1333⟩,⟨Z2219,(R (R Z6298 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z3183 u61 61),(R Z7145 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z551,Z4616,Z551,Z551⟩,⟨(R u93 Z1491 93),Z5497,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6460 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7375 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z7479 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R (R Z4868 u8 8) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1787 u36 36),Z5980,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2587 49),Z6680,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4089 u103 103),(R Z7639 u88 88),(R u100 Z182 100)⟩,⟨Z1158,Z5045,Z1158,Z1158⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z6136,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨Z2942,(R Z6905 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5343 u84 84),Z1357,Z1357⟩,⟨Z2246,(R (R Z6340 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7200 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z581,Z4656,Z581,Z581⟩,⟨(R u29 Z1507 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6494,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3547,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z995,Z4930,Z995,Z995⟩,⟨(R u100 Z1864 100),Z6014,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2628,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z265 14),Z4202,(R Z7673 u88 88),(R u14 Z265 14)⟩,⟨(R Z1197 u88 88),Z5217,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6190,Z2152,Z2152⟩,⟨(R Z2994 u124 124),Z6994,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4446,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u91 Z1409 91),(R (R Z5391 u84 84) u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2281,Z6382,Z2281,Z2281⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4696 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5639 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6536,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3620,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,Z7533,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z6056 u88 88),Z1943,Z1943⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨Z300,(R Z4254 u84 84),Z7719,Z300⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5260 u103 103),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2184,(R (R Z6234 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u60 Z3061 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z512,(R (R Z4539 u56 56) u120 120),Z512,Z512⟩,⟨(R u91 Z1442 91),(R (R Z5439 u56 56) u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R Z7305 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4773 u8 8),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5748 u56 56) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3690,(R (R Z7447 u16 16) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z11 1)⟩,⟨Z894,(R (R Z4818 u8 8) u103 103),Z894,Z894⟩,⟨(R Z1735 u36 36),Z5855,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2553 113),Z6640,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z149,Z4054,Z7599,Z149⟩,⟨Z1131,Z5023,Z1131,Z1131⟩,⟨Z1993,Z6102,Z1993,Z1993⟩,⟨(R (R Z2836 u103 103) u120 120),Z6830,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z380,Z4333,(R Z7800 u104 104),Z380⟩,⟨Z1342,(R (R Z5308 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2225,(R (R Z6310 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3207,(R (R Z7188 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z557 91),(R Z4627 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1495 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z6468 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R (R Z7484 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z958 u27 27),(R (R Z4876 u8 8) u103 103),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1800 100),Z5988,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4095,(R Z7646 u88 88),(R u1 Z195 1)⟩,⟨Z1170,(R Z5195 u84 84),Z1170,Z1170⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2958 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4386,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u91 Z1389 91),(R Z5350 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 Z2254 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R Z7228 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z589,Z4666,Z589,Z589⟩,⟨(R u93 Z1527 93),(R Z5600 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6502 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3564,(R (R Z7416 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R Z7506 u88 88),(R u65 Z63 65)⟩,⟨Z999,(R Z4939 u84 84),Z999,Z999⟩,⟨(R u100 Z1868 100),Z6022,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2708 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z4220,(R (R Z7686 u64 64) u88 88),Z277⟩,⟨Z1202,Z5226,Z1202,Z1202⟩,⟨Z2159,Z6200,Z2159,Z2159⟩,⟨Z2999,Z7017,Z2999,Z2999⟩⟩,⟨⟨Z489,(R (R Z4453 u56 56) u120 120),Z489,Z489⟩,⟨Z1413,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6394,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,(R Z7291 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4716 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5717 u103 103),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2494 49),Z6548,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3637,(R (R Z7434 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3983 u8 8),(R Z7556 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z6064,Z1967,Z1967⟩,⟨Z2779,Z6809,Z2779,Z2779⟩⟩,⟨⟨Z318,(R Z4270 u84 84),Z7730,Z318⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨Z2188,(R Z6246 u88 88),Z2188,Z2188⟩,⟨(R u60 Z3068 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z521,(R Z4590 u103 103),Z521,Z521⟩,⟨(R u29 Z1468 29),Z5462,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7336 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z750 u13 13),(R (R (R Z4780 u8 8) u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5807 u56 56) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6590,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3704,(R (R Z7451 u16 16) u80 80),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7471 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z907,(R Z4827 u8 8),Z907,Z907⟩,⟨(R u100 Z1750 100),Z5958,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2557 113),Z6658,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z165 u36 36),Z4070,Z7620,(R Z165 u36 36)⟩,⟨(R Z1142 u88 88),(R Z5030 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z6118,Z2001,Z2001⟩,⟨Z2893,Z6835,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4340 u103 103),(R Z7808 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R Z5322 u84 84),Z1347,Z1347⟩,⟨Z2237,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,(R (R (R Z4635 u56 56) u103 103) u120 120),Z567,Z567⟩,⟨(R u93 Z1499 93),Z5553,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),(R Z6476 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R (R (R Z7488 u16 16) u64 64) u80 80),Z35⟩,⟨(R u91 Z979 91),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 Z1847 100),Z5996,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2605 113),(R Z6736 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4105 u56 56) u120 120),(R (R Z7660 u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1187,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z6170,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R (R Z6940 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4406 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u91 Z1393 91),(R Z5368 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2264 u36 36),(R Z6356 u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3324,(R Z7234 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z595,(R (R Z4679 u56 56) u120 120),Z595,Z595⟩,⟨(R u93 Z1533 93),Z5606,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6512,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3595,(R (R Z7421 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R (R Z7511 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z1003,(R Z4946 u84 84),Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z6034,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z6789 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z289,Z4227,(R Z7705 u104 104),Z289⟩,⟨(R (R Z1224 u8 8) u56 56),Z5236,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2164,Z6210,Z2164,Z2164⟩,⟨(R u60 Z3007 60),(R Z7052 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨Z1427,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6408,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7296 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4738 u8 8),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1627 u16 16),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z6558,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3644,(R (R Z7438 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3991 u8 8),(R Z7569 u88 88),(R u1 Z104 1)⟩,⟨Z1098,(R Z4983 u103 103),Z1098,Z1098⟩,⟨(R Z1972 u104 104),Z6074,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2783 u120 120),Z6814,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z329,(R Z4286 u84 84),(R Z7745 u104 104),Z329⟩,⟨Z1317,Z5280,Z1317,Z1317⟩,⟨Z2199,Z6258,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7083 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u91 Z541 91),Z4599,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5477 u56 56) u120 120),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,Z7351,Z3456,Z3456⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4786 u8 8) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6606 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,(R (R Z7455 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7475 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z928,(R (R (R Z4834 u8 8) u56 56) u120 120),Z928,Z928⟩,⟨Z1763,(R (R Z5970 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u100 Z174 100),Z4080,(R Z7634 u88 88),(R u100 Z174 100)⟩,⟨(R Z1147 u88 88),Z5037,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6126,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u113 Z2927 113),(R Z6859 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,Z7830,(R u1 Z408 1)⟩,⟨Z1353,(R Z5331 u84 84),Z1353,Z1353⟩,⟨Z2241,(R (R Z6326 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7196 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4649,Z574,Z574⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6484 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3531,(R (R Z7407 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7494,(R u1 Z39 1)⟩,⟨Z991,Z4924,Z991,Z991⟩,⟨(R u100 Z1854 100),Z6004,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2615 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z4116,(R (R Z7664 u88 88) u104 104),Z244⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨Z2144,Z6182,Z2144,Z2144⟩,⟨Z2990,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z472 14),Z4416,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1400 91),(R Z5384 u84 84),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u100 Z2273 100),Z6366,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3331,(R Z7240 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z606,Z4688,Z606,Z606⟩,⟨(R u29 Z1556 29),(R Z5630 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6524,Z2473,Z2473⟩,⟨Z3615,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7518,(R u65 Z71 65)⟩,⟨Z1007,Z4957,Z1007,Z1007⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨Z2754,Z6795,Z2754,Z2754⟩⟩,⟨⟨Z296,(R (R Z4240 u56 56) u120 120),Z7713,Z296⟩,⟨(R Z1278 u27 27),Z5242,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,Z6220,Z2177,Z2177⟩,⟨(R u60 Z3054 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4524 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1431 60),(R Z5423 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z7300 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5736,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6570 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4016 u8 8),(R Z7574 u88 88),(R u65 Z118 65)⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨(R Z1976 u104 104),Z6082,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,(R (R Z6821 u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z340,(R Z4294 u84 84),Z7752,Z340⟩,⟨Z1327,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1327,Z1327⟩,⟨Z2210,Z6278,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7112 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4605 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1487 93),Z5489,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6452 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3463,Z7360,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z4795 u8 8) u56 56) u84 84) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6616 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3718,(R (R Z7459 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z5845,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6632,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z129 65),(R Z4032 u8 8),Z7584,(R u65 Z129 65)⟩,⟨Z1120,(R (R Z5008 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1987,Z6092,Z1987,Z1987⟩,⟨(R Z2810 u56 56),(R Z6826 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4314,(R Z7797 u104 104),(R Z350 u103 103)⟩,⟨Z1335,(R (R Z5299 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2222,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2222,Z2222⟩,⟨Z3195,(R Z7166 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z554 91),(R Z4622 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1492 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z7377,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7481 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z934,(R Z4869 u8 8),Z934,Z934⟩,⟨(R Z1788 u36 36),(R Z5982 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2588 49),Z6690,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4091 u103 103),(R Z7640 u88 88),(R u100 Z185 100)⟩,⟨Z1164,(R (R Z5047 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u45 Z2084 45),(R Z6138 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z6909 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5345 u84 84),Z1358,Z1358⟩,⟨(R u60 Z2248 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z585,(R (R Z4658 u56 56) u120 120),Z585,Z585⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5577 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3550,(R (R Z7412 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7501 u88 88),(R u1 Z44 1)⟩,⟨Z996,Z4931,Z996,Z996⟩,⟨(R (R u100 Z1865 100) u104 104),Z6016,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z6782 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4203,(R Z7675 u88 88),(R u14 Z267 14)⟩,⟨(R Z1198 u88 88),(R (R Z5218 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R Z7000 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4447,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1410 91),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u100 Z2283 100),Z6386,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3351,(R Z7265 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),Z4704,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5643 u56 56) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6538 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3632,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,Z7546,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨Z2770,(R Z6805 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z314,(R Z4256 u84 84),Z7720,Z314⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5261,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2185,Z6238,Z2185,Z2185⟩,⟨(R u60 Z3062 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z513,(R (R Z4540 u56 56) u120 120),Z513,Z513⟩,⟨(R u91 Z1445 91),Z5441,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4775 u8 8),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3691,(R (R Z7448 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R (R Z7468 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z904,(R Z4819 u8 8),Z904,Z904⟩,⟨(R Z1736 u36 36),(R (R Z5858 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2554 113),Z6644,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z162 u8 8),Z4055,(R Z7605 u104 104),(R Z162 u8 8)⟩,⟨Z1138,(R (R Z5025 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1994,Z6106,Z1994,Z1994⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6831 u104 104),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4334,(R Z7801 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,(R Z5313 u84 84),Z1344,Z1344⟩,⟨Z2229,(R (R Z6312 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3208,(R (R Z7189 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z558 91),(R Z4628 u103 103),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1496 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R Z6470 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,(R (R Z7400 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z959,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z959,Z959⟩,⟨(R u100 Z1801 100),Z5990,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2602 113),Z6704,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4096,(R (R Z7652 u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1172,(R Z5197 u84 84),Z1172,Z1172⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2959 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z455,Z4399,Z455,Z455⟩,⟨(R u91 Z1390 91),(R (R Z5365 u84 84) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2255,Z6350,Z2255,Z2255⟩,⟨Z3320,(R (R Z7230 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u16 16),Z4668,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1528 93),Z5601,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z6504 u104 104),Z2435,Z2435⟩,⟨Z3566,(R (R Z7417 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R Z7507 u88 88),(R u65 Z64 65)⟩,⟨Z1000,(R Z4941 u84 84),Z1000,Z1000⟩,⟨(R (R u100 Z1869 100) u104 104),Z6024,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,(R Z4223 u103 103),Z7694,Z283⟩,⟨Z1203,(R Z5227 u103 103),Z1203,Z1203⟩,⟨Z2160,(R Z6202 u104 104),Z2160,Z2160⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7030 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z495,(R (R Z4454 u56 56) u120 120),Z495,Z495⟩,⟨Z1424,(R Z5401 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2298 45),(R Z6402 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R (R Z7293 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4734 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5721 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2505 49),Z6552,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3639,(R (R Z7435 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3984 u8 8),(R Z7565 u64 64),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4975 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1968,Z6066,Z1968,Z1968⟩,⟨Z2780,(R Z6810 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z320,(R Z4280 u84 84),Z7734,Z320⟩,⟨Z1310,(R Z5277 u103 103),Z1310,Z1310⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z525,(R Z4592 u103 103),Z525,Z525⟩,⟨(R u29 Z1470 29),(R Z5473 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R Z7342 u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z767,(R Z4782 u8 8),Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5812 u56 56) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,⟨Z3706,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R (R Z7472 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z908,(R Z4829 u8 8),Z908,Z908⟩,⟨(R u100 Z1751 100),Z5962,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2558 113),Z6660,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4072,(R Z7622 u64 64),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1143 u88 88),(R (R (R Z5032 u56 56) u103 103) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,Z6120,Z2002,Z2002⟩,⟨(R u49 Z2895 49),(R Z6838 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4342,Z7820,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1348,Z1348⟩,⟨Z2238,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,(R (R (R Z4636 u56 56) u103 103) u120 120),Z568,Z568⟩,⟨Z1500,(R (R Z5555 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6478 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,(R (R Z7404 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R Z7489 u88 88),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u100 Z1848 100),(R Z5998 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2612 113),Z6737,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4106 u56 56) u120 120),(R (R Z7661 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1190,(R Z5206 u84 84),Z1190,Z1190⟩,⟨Z2133,(R (R Z6174 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2979,(R (R Z6941 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4407 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u91 Z1394 91),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2269,Z6358,Z2269,Z2269⟩,⟨Z3325,(R Z7235 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R Z4680 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1535 93),(R Z5617 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6516,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3596,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7512,(R u65 Z68 65)⟩,⟨Z1004,(R Z4947 u84 84),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z6036,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6791 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4231,(R Z7706 u104 104),Z292⟩,⟨(R (R Z1225 u8 8) u56 56),Z5238,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2166,Z6212,Z2166,Z2166⟩,⟨(R u91 Z3041 91),(R (R Z7068 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z505,Z4518,Z505,Z505⟩,⟨(R u60 Z1428 60),(R Z5410 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R (R Z7297 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4742 u8 8),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1628 u64 64),(R Z5730 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3645,(R (R Z7440 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3996 u8 8),(R (R Z7570 u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨(R Z1973 u104 104),Z6076,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2784 u120 120),Z6815,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z331,(R Z4288 u84 84),(R Z7746 u104 104),Z331⟩,⟨Z1321,(R (R Z5281 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2204,Z6260,Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7095 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z543,Z4600,Z543,Z543⟩,⟨(R u93 Z1484 93),(R Z5482 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6442,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3458,Z7353,Z3458,Z3458⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4788 u8 8) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6608 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,(R (R Z7456 u16 16) u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R (R Z7476 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R Z4850 u8 8),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6672 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4086,(R (R Z7635 u88 88) u104 104),(R u100 Z176 100)⟩,⟨Z1148,(R (R Z5038 u56 56) u120 120),Z1148,Z1148⟩,⟨(R (R Z2052 u8 8) u36 36),Z6130,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u113 Z2928 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,Z7840,(R u1 Z414 1)⟩,⟨Z1354,(R (R Z5332 u84 84) u103 103),Z1354,Z1354⟩,⟨Z2242,(R (R Z6328 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4650,Z575,Z575⟩,⟨(R u29 Z1504 29),(R Z5564 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z6486 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,(R (R Z7408 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7495,(R u1 Z40 1)⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨(R u100 Z1858 100),Z6006,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2616 113),(R Z6771 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4190 u84 84),(R (R Z7665 u88 88) u104 104),Z247⟩,⟨Z1194,Z5213,Z1194,Z1194⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨Z2991,Z6956,Z2991,Z2991⟩⟩,⟨⟨Z474,Z4428,Z474,Z474⟩,⟨(R u91 Z1406 91),(R Z5385 u84 84),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2275,Z6368,Z2275,Z2275⟩,⟨Z3333,Z7242,Z3333,Z3333⟩⟩,⟨⟨Z607,(R (R Z4693 u56 56) u120 120),Z607,Z607⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5633,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6528,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3616,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7519,Z87⟩,⟨Z1008,(R Z4958 u103 103),Z1008,Z1008⟩,⟨Z1936,Z6050,Z1936,Z1936⟩,⟨(R Z2755 u56 56),Z6797,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4246,Z7715,(R Z297 u78 78)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5243 u56 56) u120 120),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2178,Z6222,Z2178,Z2178⟩,⟨(R u60 Z3055 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z509,Z4536,Z509,Z509⟩,⟨(R u60 Z1432 60),(R (R Z5427 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),(R Z6418 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R (R Z7301 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z724,(R (R Z4768 u8 8) u84 84),Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5739 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6572 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3680,(R (R Z7444 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4019 u8 8) u103 103),(R Z7575 u88 88),(R u65 Z125 65)⟩,⟨Z1108,(R Z5004 u103 103),Z1108,Z1108⟩,⟨Z1978,Z6084,Z1978,Z1978⟩,⟨(R u63 Z2801 63),(R Z6822 u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z343,(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z7769 u104 104),Z343⟩,⟨Z1328,(R Z5290 u103 103),Z1328,Z1328⟩,⟨Z2211,Z6280,Z2211,Z2211⟩,⟨Z3158,(R (R Z7117 u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z547,(R (R Z4607 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1488 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z6454 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R Z7362 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4800 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5838,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6618 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4815 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u36 36),(R (R Z5848 u56 56) u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2551 113),Z6636,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4033 u8 8) u56 56) u120 120),(R Z7587 u64 64),(R u65 Z130 65)⟩,⟨Z1127,Z5010,Z1127,Z1127⟩,⟨Z1989,Z6094,Z1989,Z1989⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6828 u64 64) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4316,(R Z7798 u104 104),(R Z351 u103 103)⟩,⟨Z1336,(R (R Z5303 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2223,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨Z3198,(R (R Z7173 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z555 91),(R Z4623 u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,Z7386,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z936,(R (R (R Z4872 u8 8) u56 56) u120 120),Z936,Z936⟩,⟨(R Z1789 u36 36),(R Z5984 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2589 49),Z6692,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4092 u103 103),(R (R Z7642 u64 64) u88 88),(R Z188 u84 84)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨Z2107,Z6146,Z2107,Z2107⟩,⟨(R u60 Z2947 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4377,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R Z5347 u84 84),Z1359,Z1359⟩,⟨Z2249,(R (R Z6344 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3317,(R Z7203 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4659 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1509 29),Z5579,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3551,(R (R Z7413 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7502 u88 88),(R u1 Z45 1)⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨(R (R u100 Z1866 100) u104 104),Z6018,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6783 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4211,(R (R Z7677 u64 64) u88 88),(R Z270 u8 8)⟩,⟨(R Z1199 u88 88),Z5220,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,Z6194,Z2157,Z2157⟩,⟨(R Z2996 u124 124),(R Z7009 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,Z4448,Z483,Z483⟩,⟨(R u91 Z1411 91),(R (R Z5395 u84 84) u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u100 Z2286 100),Z6390,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3352,(R Z7269 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z615,(R (R Z4714 u56 56) u120 120),Z615,Z615⟩,⟨(R u93 Z1581 93),Z5645,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z6540 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,Z7552,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4970,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨Z2777,(R Z6806 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z315,(R Z4258 u84 84),Z7721,Z315⟩,⟨(R u93 Z1299 93),Z5262,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,Z6242,Z2186,Z2186⟩,⟨(R u60 Z3066 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z517,Z4545,Z517,Z517⟩,⟨Z1451,Z5457,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7310,Z3434,Z3434⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4776 u8 8) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5798 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6586,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3694,(R (R Z7449 u16 16) u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R (R Z7469 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z905,(R (R (R Z4822 u8 8) u56 56) u120 120),Z905,Z905⟩,⟨Z1737,(R (R Z5864 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6648,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R Z4060 u84 84),(R Z7610 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,Z5027,Z1139,Z1139⟩,⟨Z1996,(R (R Z6110 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6833,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4336,(R Z7803 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1345,(R Z5318 u84 84),Z1345,Z1345⟩,⟨Z2232,(R (R Z6314 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3209,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z560,(R Z4632 u103 103),Z560,Z560⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z6472 u88 88),Z2382,Z2382⟩,⟨Z3498,(R (R Z7401 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R (R Z7486 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z960 u27 27),(R (R Z4881 u8 8) u103 103),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1817 u103 103),Z5992,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6712 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4099,(R Z7653 u88 88),(R u65 Z221 65)⟩,⟨Z1174,(R Z5202 u84 84),Z1174,Z1174⟩,⟨(R u109 Z2121 109),Z6158,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R u91 Z1391 91),(R Z5366 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u60 Z2258 60),Z6352,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,(R Z7232 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z591 u16 16),Z4676,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u64 64),Z6508,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,(R (R Z7418 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R Z7508 u88 88),(R u65 Z65 65)⟩,⟨Z1001,(R Z4943 u84 84),Z1001,Z1001⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6026 u64 64),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R Z4224 u103 103),Z7698,Z285⟩,⟨Z1206,Z5230,Z1206,Z1206⟩,⟨Z2161,(R Z6204 u104 104),Z2161,Z2161⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7038 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z499,(R (R Z4456 u56 56) u120 120),Z499,Z499⟩,⟨Z1425,(R Z5403 u84 84),Z1425,Z1425⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6404 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3359,(R (R Z7294 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4735 u8 8) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5725 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6554,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3986 u8 8) u84 84),(R Z7567 u88 88),(R u1 Z102 1)⟩,⟨Z1095,Z4977,Z1095,Z1095⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6811,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4282 u84 84) u103 103),Z7739,(R Z323 u8 8)⟩,⟨Z1315,Z5278,Z1315,Z1315⟩,⟨Z2197,Z6254,Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),Z4596,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,Z7344,Z3454,Z3454⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4784 u8 8) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,(R Z5817 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6596,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4830 u8 8) u103 103),Z926,Z926⟩,⟨(R u100 Z1753 100),Z5964,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2575,Z6664,Z2575,Z2575⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4077,(R Z7631 u64 64),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1144 u88 88),(R Z5034 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,(R Z6122 u88 88),Z2003,Z2003⟩,⟨(R u49 Z2907 49),(R Z6840 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4346,Z7821,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1349,(R Z5325 u84 84),Z1349,Z1349⟩,⟨Z2239,(R (R Z6322 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z569,(R Z4643 u103 103),Z569,Z569⟩,⟨(R u29 Z1501 29),(R Z5559 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6480 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z7405 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,Z7490,(R u1 Z37 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4899 u8 8) u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1852 100),(R Z6000 u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2613 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4108 u56 56) u120 120),(R (R Z7662 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨Z2136,(R (R Z6176 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2982,(R (R Z6942 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4408 u56 56) u120 120),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u91 Z1395 91),(R (R Z5382 u84 84) u103 103),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u100 Z2270 100),Z6360,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3327,(R (R Z7237 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z600,Z4686,Z600,Z600⟩,⟨Z1553,(R (R Z5621 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),Z6518,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3613,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7516,(R u65 Z69 65)⟩,⟨Z1005,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z6038,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z294 u78 78),Z4236,(R Z7709 u104 104),(R Z294 u78 78)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5239 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2175,Z6216,Z2175,Z2175⟩,⟨(R u91 Z3045 91),(R (R Z7069 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4521 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R (R Z7298 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4743 u8 8) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5732,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6562,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,(R (R Z7441 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4007 u8 8),(R Z7571 u88 88),(R u65 Z116 65)⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z6078,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,(R Z6817 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z332,(R Z4290 u84 84),(R (R Z7747 u64 64) u104 104),Z332⟩,⟨Z1322,Z5283,Z1322,Z1322⟩,⟨Z2205,(R Z6262 u104 104),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7107 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u91 Z544 91),Z4602,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1485 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6444,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7354 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z776,(R (R Z4790 u8 8) u84 84),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6612 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3715,(R (R Z7457 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R (R Z4851 u8 8) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1783,Z5976,Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4087,(R Z7637 u88 88),Z178⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z6132,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4354 u56 56) u120 120),(R Z7847 u64 64),(R u1 Z420 1)⟩,⟨Z1355,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1355,Z1355⟩,⟨Z2243,(R (R Z6330 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7198 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4651,Z579,Z579⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6488 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3545,(R (R Z7409 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7496,(R u1 Z41 1)⟩,⟨Z993,Z4928,Z993,Z993⟩,⟨(R u100 Z1859 100),Z6008,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2617 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4192 u84 84),(R Z7667 u88 88),(R u14 Z255 14)⟩,⟨(R Z1195 u88 88),(R Z5214 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R Z6186 u88 88),Z2150,Z2150⟩,⟨Z2992,(R (R Z6974 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z475,(R Z4439 u103 103),Z475,Z475⟩,⟨(R u91 Z1407 91),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u100 Z2277 100),Z6374,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3335,Z7245,Z3335,Z3335⟩⟩,⟨⟨Z611,(R (R Z4694 u56 56) u120 120),Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R Z6532 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3618,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z7525,Z88⟩,⟨Z1009,Z4959,Z1009,Z1009⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z6799,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4247,Z7716,(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5245,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6224,Z2182,Z2182⟩,⟨(R u60 Z3056 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4537 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1433 60),Z5432,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),(R Z6420 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R (R Z7302 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z741,(R Z4769 u8 8),Z741,Z741⟩,⟨Z1639,Z5741,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6576,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3684,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u8 8) u103 103),(R (R Z7577 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1111,Z5005,Z1111,Z1111⟩,⟨Z1982,Z6086,Z1982,Z1982⟩,⟨(R u63 Z2802 63),(R Z6823 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z347,(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z7774 u104 104),Z347⟩,⟨Z1329,(R (R Z5294 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2212,Z6282,Z2212,Z2212⟩,⟨(R (R Z3181 u61 61) u64 64),Z7121,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4608 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6456 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3465,Z7364,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4802 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6620 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35247 ok35247)
