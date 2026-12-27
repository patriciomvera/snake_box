import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 1130538761970434152) (lf 57349)) (node (lf 855771350710796430) (lf 1008905279020367907) (lf 8707836088069808390212) (lf 855771350710796430)) (node (lf 141300197728441) (lf 7379472334386467536924) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 7896107289032050409536) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40134926082057) (lf 3473789) (lf 118756651761676) (lf 40134926082057)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925323) (lf 7084333437505344225310) (lf 1925323) (lf 1925323)) (node (lf 1080994218402152620) (lf 1130504670935449612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96216999387275) (lf 900803493190197272) (lf 11006427172) (lf 96216999387275)) (node (lf 7583686701) (lf 1135002773273673774) (lf 7583686701) (lf 7583686701)) (node (lf 1108007568621101266) (lf 8265042157312772997160) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974935) (lf 16845930564) (lf 974935) (lf 974935))) (node (node (lf 87421443301511) (lf 1134996726899245086) (lf 17181802604) (lf 87421443301511)) (node (lf 101716973658265) (lf 6641611576436974796824) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338079) (lf 123156980039726) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 1130531062167699512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3293523) (lf 675614715594063880) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 14362632278) (lf 1071975465952673872) (lf 88255274414894044227608610)) (node (lf 55530505150469) (lf 7896017197248293535772) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911015) (lf 8265105225299742343240) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 107212988088350) (lf 140746884251660) (lf 110511187370117)) (node (lf 1400875) (lf 83572548010008) (lf 1400875) (lf 1400875)) (node (lf 14899822734) (lf 10603823134) (lf 14899822734) (lf 14899822734)) (node (lf 16040911023) (lf 1107970729880502284) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 130853024677926) (lf 79724190736521)) (node (lf 12148170899) (lf 1080969473349779520) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 7895990184446622285868) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 2097403) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346057) (lf 1134999476013858856) (lf 8560262117887677497380) (lf 48929945346057)) (node (lf 1548443) (lf 117657945423896) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 9298122879135705120814) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 1071964473856475204) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 7231871349203642138632) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 105558217089088) (lf 1153056760107286632) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 9298023790048298139676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 738675560167014408) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 9664299043) (lf 90169885884436) (lf 13624254603)) (node (lf 95119232770189) (lf 774706006990356510) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1134993975838081054) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 738675560972320788) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 89620667269148) (lf 118760409858116) (lf 1220629)) (node (lf 101716973740197) (lf 7084252369413516525592) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765570287955020955674) (lf 123156845821996) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224653533) (lf 1107975678689460260) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119307280490633) (lf 1080958479508570156) (lf 1071947978161913894) (lf 119307280490633)) (node (lf 4362575901) (lf 1080947480969445400) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 8855337974269622157364) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 130852286480454) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1062924286098456584) (lf 1543626759)) (node (lf 57727112241189) (lf 963880284506996808) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 92369580261406) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 1098963530357309448) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 878288798956634136) (lf 10066903062) (lf 95118293082253)) (node (lf 3154436111) (lf 1134999474738790440) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269854691524) (lf 8264925063722461151272) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056519836713138) (lf 738675561106538518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 810734798842003486) (lf 15972810832) (lf 10537345173)) (node (lf 9002839869819446395028) (lf 8855148807692109463576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 1135001672419475500) (lf 1810525) (lf 1810525)) (node (lf 141304157569216) (lf 1062940781927301158) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10478164980977407000588) (lf 963865988708352046) (lf 9003074058645175894072) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 8264852999531353325596) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 13422395464) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 138005084799056) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 140754334613612) (lf 548871)) (node (lf 8191210140077751713934) (lf 1135006070465912884) (lf 1153056757691367492) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 9297933718055750565916) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 963875879145537600) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 17181016076) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 1135030262339436640) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 8264925058224903012382) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 137998105100300) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 83567984533528) (lf 129753378816036) (lf 9731956871)) (node (lf 4362444841) (lf 98965710798900) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568621101206) (lf 1008898681950797864) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 135805928259798) (lf 1269840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532423) (lf 878296496611885096) (lf 17181868148) (lf 118208171532423)) (node (lf 101716906541208) (lf 783709903146827800) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321431) (lf 864786791067549742) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 1130537659237564472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 107761266884616) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 15033720928) (lf 1071984262045827152) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 105563585773596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161865) (lf 1008923970718318668) (lf 7584161865) (lf 7584161865))) (node (node (lf 110512261177481) (lf 107213927612460) (lf 101164599672846) (lf 110512261177481)) (node (lf 11611234443) (lf 711654512695427100) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 138549069316126) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 738675560569667598) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948680) (lf 783715955829489692) (lf 107764488110136) (lf 9731948680)) (node (lf 1482805) (lf 1135017066924834888) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 98967589650476) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693417238545760312) (lf 1130504672546062372) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846101) (lf 810742494416699427) (lf 1153051257985663012) (lf 48932092846101)) (node (lf 1564827) (lf 7379562404179991855128) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 109963242962996) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490073) (lf 1107993270875504708) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 1153012773199069192) (lf 10000375941)) (node (lf 96218610196615) (lf 963875879145463872) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852103) (lf 9298059818845317169180) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 1130504670667014152) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 117660831580246) (lf 9932767252) (lf 1155085)) (node (lf 130304812884133) (lf 864777999537930270) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564352197) (lf 8855446048566051340318) (lf 14564352197) (lf 14564352197)) (node (lf 132507124990184) (lf 882790749048438804) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004465157) (lf 1008895937198424092) (lf 135253084520516) (lf 29139004465157)) (node (lf 134702322573461) (lf 8264843990133075312664) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 864785691555921964) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 828753601303609382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972861642219094152) (lf 1135014320024813612) (lf 1153055656166457382) (lf 972861642219094152)) (node (lf 8389107765) (lf 8855446045267516456984) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1135006070465986612) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 135250333057094) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1062924286098538504) (lf 4764917767)) (node (lf 31338833174537) (lf 1135017065582231619) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 6420241643651337650206) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 140754333794312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774698310208405636) (lf 774702703288090648) (lf 129752439291926) (lf 774698310208405636)) (node (lf 61026049810447) (lf 864785696119324716) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269451923604) (lf 8855247895680004816936) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 137998776188950) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626117) (lf 13087522846) (lf 127557845188696) (lf 99516339626117)) (node (lf 35737953542185) (lf 92369177608216) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 9298167914032467279916) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 1130537658029604902) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 103914386137229) (lf 1080959579020197934) (lf 1044942872669372484) (lf 103914386137229)) (node (lf 4362592287) (lf 92369446043676) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 138551887888456) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 17181925456) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1130538762775740532) (lf 1204357)) (node (lf 417827) (lf 13087801408) (lf 134148203872326) (lf 417827)) (node (lf 565315) (lf 7379481341585722294300) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8265105220901695832128) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 3506559) (lf 8707691942095406694412) (lf 92918464454791)) (node (lf 128105521160357) (lf 711652313672171544) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 7084360459103108497438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 1044920335097200652) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911371) (lf 1008913529116033048) (lf 17181212708) (lf 96217938911371)) (node (lf 11216124835161132335144) (lf 13422952520) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 6510288983) (lf 9298122875837170237480) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 15570526312) (lf 7986913369) (lf 7986913369))) (node (node (lf 963853893275631750) (lf 864783498371137576) (lf 8781397866791225835556) (lf 963853893275631750)) (node (lf 499739) (lf 98966247473176) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 900815588086579246) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 138001863196740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 127552476479496) (lf 2483101701)) (node (lf 125906229469349) (lf 16912449571) (lf 140753326932048) (lf 125906229469349)) (node (lf 125907571875973) (lf 123155772080156) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 9298167937122211463254) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454313395251101828) (lf 107214464483380) (lf 130851414065166) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 810733704497758236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 8265006123018195828766) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211025) (lf 137998239318030) (lf 7584211025) (lf 7584211025))) (node (node (lf 3422740499) (lf 10469531676) (lf 127555697705016) (lf 3422740499)) (node (lf 64324987412501) (lf 1080987065535823968) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 7896017206044386557996) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 137999715713060) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560988168) (lf 864785697394393132) (lf 828753596270444582) (lf 10330573028832560988168)) (node (lf 2056371) (lf 8855301930079440338968) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 138550545711156) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 10402529350) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 882780298453483528) (lf 13221666949)) (node (lf 1035923583082487970) (lf 1080969474624847936) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933166964745) (lf 1134992876326453276) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 137997836664840) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932933) (lf 131952335257712) (lf 135249863294996) (lf 42333143932933)) (node (lf 1062952877763674276) (lf 1134993977180651550) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832836805) (lf 6641602578033813061672) (lf 14832836805) (lf 14832836805)) (node (lf 7986913395) (lf 85222083919892) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 756694358199435294) (lf 15570108486) (lf 86321931657363)) (node (lf 134702591025317) (lf 6420178589958019465240) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 9298023798844391161900) (lf 2056415) (lf 2056415)) (node (lf 210014640521278) (lf 91269867552806) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850651272) (lf 11678277678) (lf 101160439038008) (lf 972878684850651272)) (node (lf 12953559221) (lf 6346391615862070296604) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 9298167918430513791028) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 118757658394704) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1153040260990173192) (lf 11208302727)) (node (lf 2751766537) (lf 123156241842252) (lf 2751766537) (lf 2751766537)) (node (lf 127557845983428) (lf 7379472335485979164702) (lf 127557845983428) (lf 127557845983428)) (node (lf 132507057873069) (lf 698140415009931276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 878297595049787416) (lf 8707745990788493377558) (lf 1171471)) (node (lf 131403384938639) (lf 1080958478233501740) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 123156577386536) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 1130537656955863062) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 900806791725080606) (lf 17181638744) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 9297915701458217795608) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 810743595539005486) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 882806692436803640) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 12080930868) (lf 972885277557784644) (lf 990895282651873420)) (node (lf 516127) (lf 7895963154052764991516) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 16912449612) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 1130537661385048152) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 630578719991365640) (lf 1204359)) (node (lf 1466531) (lf 1335372) (lf 140753058463814) (lf 1466531)) (node (lf 1614019) (lf 9297942725255005323292) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 9298167925027583557696) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 83572547936280) (lf 1044912086343876620) (lf 84122371432581)) (node (lf 1044936279962468516) (lf 810731505474502680) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114897932) (lf 8855247890182446678046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 1071941932861472780) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480967) (lf 1134990677303123992) (lf 11140726822) (lf 10671480967)) (node (lf 1466419) (lf 16107307120) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 95669054717996) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 15973179502) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 107213658619944) (lf 9002839860469435924516) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 7896017195049270280216) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517712) (lf 1008901980485681198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 1044942876092203076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 135249057988616) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 900825489529700416) (lf 140753998102608) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 864776895462899740) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388457) (lf 1130480481410842632) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 105564056191040) (lf 828740402130911246) (lf 1138699)) (node (lf 7315234853) (lf 85771571265564) (lf 7315234853) (lf 7315234853)) (node (lf 5839151123) (lf 9298059819944828796958) (lf 5839151123) (lf 5839151123)) (node (lf 7584161873) (lf 1130534357884059662) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 135252279214136) (lf 14161191059)) (node (lf 64324987297813) (lf 6346382606463792283672) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 105564659515436) (lf 778333) (lf 778333)) (node (lf 1711436585126035516) (lf 1130533259848810532) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462601) (lf 94568939356204) (lf 7969876236634862157862) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 8855337958876459368472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 8265006135112823734324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 127553751547974) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 9002893888271801679880) (lf 1006706695)) (node (lf 1384489) (lf 1135012667535679552) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8855446047466539712540) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 1130531058946473992) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743115) (lf 138551552508028) (lf 140747421122580) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 864783497096069160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564237461) (lf 774711499985092648) (lf 14564237461) (lf 14564237461)) (node (lf 16443662515) (lf 1130531059751780372) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 878296495940796446) (lf 2097222) (lf 10537312403)) (node (lf 134702322458773) (lf 7379409281792660979736) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 9298059827641410191404) (lf 1728667) (lf 1728667)) (node (lf 141304224686273) (lf 972868789379727398) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1302683) (lf 900815593925050414) (lf 1071957873766563896) (lf 1302683)) (node (lf 12685058221) (lf 7084261378811794538524) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 117660629778496) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 129752774836304) (lf 3244331) (lf 3244331)))) (node (node (node (lf 747680011046158471) (lf 3375485) (lf 91268860657676) (lf 747680011046158471)) (node (lf 57727112224777) (lf 138549404860492) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983368) (lf 8855211861385427648542) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091565) (lf 1130493675819008012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997189164187654) (lf 10939990040) (lf 1153040261929697302) (lf 1215997189164187654)) (node (lf 1071961176664260750) (lf 864786795630952494) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 7896071247040891846696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 16845684774) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371475) (lf 107212987531294) (lf 135255500439656) (lf 47830836371475)) (node (lf 4362543129) (lf 774702703892070424) (lf 4362543129) (lf 4362543129)) (node (lf 16980353181) (lf 105564793733166) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 101165472284728) (lf 3350935) (lf 3350935))) (node (node (lf 10551960965571011592206) (lf 900818892459933748) (lf 1098986069003206724) (lf 10551960965571011592206)) (node (lf 105565935485086) (lf 6420241642551826022428) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676901) (lf 131956428636256) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1071984265065775208) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 140754334580840) (lf 90117)) (node (lf 999886538786652302) (lf 1008905283517022260) (lf 8781623064364780814404) (lf 999886538786652302)) (node (lf 106115624304824) (lf 774704902915325980) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 8265042170506912530496) (lf 1892455) (lf 1892455))) (node (node (lf 9740061028098481635332) (lf 3506557) (lf 129751768203276) (lf 9740061028098481635332)) (node (lf 101716168335525) (lf 1135024764781297750) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663115) (lf 7379481342685233922078) (lf 1663115) (lf 1663115)) (node (lf 1135039063399415980) (lf 882790748511567884) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 11006509092) (lf 9731956875)) (node (lf 4362461225) (lf 12080775220) (lf 4362461225) (lf 4362461225)) (node (lf 999917878962176150) (lf 8855337967672552390696) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 135805928259798) (lf 573467) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 1134993975838007326) (lf 135255903092846) (lf 118208171548823)) (node (lf 106115288604825) (lf 95667712540696) (lf 106115288604825) (lf 106115288604825)) (node (lf 778327) (lf 131953073193006) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 1130533261190987832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3342675) (lf 90169080578056) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 14362001475) (lf 1108004263508508752) (lf 88255274378863047984037892)) (node (lf 11953940561512800755778) (lf 8264952078723155656732) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 9298122893429356281928) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 92369916657704) (lf 8707836057283482812428) (lf 110512261111941)) (node (lf 3154485291) (lf 963853892805378072) (lf 3154485291) (lf 3154485291)) (node (lf 15973564558) (lf 117658348077086) (lf 15973564558) (lf 15973564558)) (node (lf 1080995317913796782) (lf 1130538755796418572) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 756694358065217564) (lf 134151559610406) (lf 79724123619464)) (node (lf 16308936883) (lf 1135012668878323776) (lf 16308936883) (lf 16308936883)) (node (lf 15101272279) (lf 8264925065921484406828) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 747687708499165220) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846103) (lf 1135014319756378152) (lf 8707908128071660404772) (lf 48932092846103)) (node (lf 2056381) (lf 123155503644696) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 8855446057362144362542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 1130534361507938372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 747672309632122888) (lf 10000343173)) (node (lf 56627600613383) (lf 107215269232704) (lf 1153056760509939822) (lf 56627600613383)) (node (lf 48933166964805) (lf 900805692481929244) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 1130493675550572552) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 10939924556) (lf 91269397528596) (lf 11476787339)) (node (lf 130303739125925) (lf 783713206245113886) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 8265105202209998159902) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 747682760227078164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944596496403) (lf 107212853313564) (lf 127556503011396) (lf 15944596496403)) (node (lf 101716973740181) (lf 7379400274593406222360) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 131952938975276) (lf 1827037) (lf 1827037)) (node (lf 141304224653501) (lf 1130538757407031332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119309428007061) (lf 1080971124496269356) (lf 140748629082150) (lf 119309428007061)) (node (lf 8389140541) (lf 1134990677303197720) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 9298059832039456702516) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 138004682096710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 1098953083654291464) (lf 2617368583)) (node (lf 3825541159) (lf 1008916280780783688) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852041) (lf 756691603917439006) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722466349) (lf 1130537656016338952) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 878294296514854936) (lf 10066984982) (lf 95118293049477)) (node (lf 7449468967) (lf 783720902826508332) (lf 7449468967) (lf 7449468967)) (node (lf 990910679371776148) (lf 7084360464600666636328) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 747682760361295894) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 878300893987373086) (lf 16375513168) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 9297870665461944008728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 8855401020266358947884) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 1130533259983028262) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478164998020038606868) (lf 963877534318641198) (lf 1153056756886061112) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 8855148809891132719132) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 117661166649416) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 135250333057104) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1130537662861443182) (lf 77978150488493595035746308)) (node (lf 303139) (lf 12885426211) (lf 118753162035270) (lf 303139)) (node (lf 140750441922744) (lf 6641611578635998052380) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 1008911876090331200) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083657170950) (lf 3408255) (lf 9002749775282748817420) (lf 9740205152083657170950)) (node (lf 128105521160359) (lf 1135039058432458864) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 8855220868584682405918) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 85221547048972) (lf 7584211051) (lf 7584211051))) (node (node (lf 96217938927759) (lf 107212584878104) (lf 130852890460196) (lf 96217938927759)) (node (lf 7583670313) (lf 1080962876280012852) (lf 7583670313) (lf 7583670313)) (node (lf 1108007568553951382) (lf 1080956277062467624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577773782) (lf 2056272) (lf 16577773782) (lf 16577773782))) (node (node (lf 711652314142883974) (lf 783718705078321192) (lf 17181884534) (lf 711652314142883974)) (node (lf 105565532782744) (lf 7895990173451506008088) (lf 105565532782744) (lf 105565532782744)) (node (lf 1843423) (lf 7896071250339426730030) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1130538758749208632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3359067) (lf 9127378952) (lf 1089541)) (node (lf 95119098552453) (lf 15033172035) (lf 140753058463824) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 109961632350236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584161833) (lf 1135024762163740748) (lf 7584161833) (lf 7584161833))) (node (node (lf 110512261243017) (lf 95668451541038) (lf 107761669537806) (lf 110512261243017)) (node (lf 15772000427) (lf 756690508969213980) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 7379562407478526738462) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211053) (lf 747682759824424974) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731932296) (lf 783712101566103580) (lf 12348604472) (lf 9731932296)) (node (lf 31339638579221) (lf 123154966773836) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509721) (lf 7084360466799689891884) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 882795697320525860) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 810742501865848876) (lf 1153055656032239652) (lf 48932092846089)) (node (lf 2056383) (lf 864774696439644184) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 117659824472116) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375389) (lf 1130538759554515012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 7231952413996934955016) (lf 11074117765)) (node (lf 127005338443943) (lf 963877535526600768) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 963856087936237596) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 882790748243132424) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957888523) (lf 123156242235488) (lf 129752305074196) (lf 24740957888523)) (node (lf 130303739076749) (lf 900806796556959774) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449555) (lf 9298167906335885885470) (lf 16443449555) (lf 16443449555)) (node (lf 140753663541484) (lf 1130511268542185492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182836931263069331474) (lf 1080953531236483100) (lf 17181474884) (lf 10182836931263069331474)) (node (lf 103916265447589) (lf 8855139800492854706200) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 7896071249239915102252) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1130504672680280102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878684850667668) (lf 810743593928343587) (lf 1153056755678101542) (lf 972878684850667668)) (node (lf 4094009373) (lf 9298167903037351002136) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 8265105214304626065460) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 138005219033158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 1071931485487497224) (lf 4765048839)) (node (lf 57728185999399) (lf 1135017070347386952) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 6641602572536254922782) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630630988) (lf 1130481581190922252) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 774704907479523466) (lf 878296495538143256) (lf 130851950936086) (lf 774704907479523466)) (node (lf 131403384971407) (lf 900814493138354220) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854576788) (lf 109962437656616) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549875) (lf 85222218137622) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 864780749256523806) (lf 130856380121176) (lf 10537312389)) (node (lf 35737953542169) (lf 7084306412609045069848) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 9298239971626505338924) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 1107976778201088038) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 1080971124630487086) (lf 1062957271447289924) (lf 846763051944411276)) (node (lf 532543) (lf 7084306414808068325404) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 14362001484) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 1044953871208480856) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 140754334679156) (lf 1335429)) (node (lf 1351843) (lf 13422362659) (lf 135247849717830) (lf 1351843)) (node (lf 581699) (lf 783712102170083356) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 8855401031261475225664) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499207) (lf 3539327) (lf 7969876222341210996748) (lf 110510650499207)) (node (lf 128104447385737) (lf 756688309945958424) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 810734799445983262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 1130531059214909452) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480971) (lf 1080953530968047640) (lf 101166210285606) (lf 10671480971)) (node (lf 1369155862459154472) (lf 1179724) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 53332287348761) (lf 8855446054063609479208) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 16846225512) (lf 7986913337) (lf 7986913337))) (node (node (lf 963857191877664902) (lf 900827139132686376) (lf 9002758795676143108132) (lf 963857191877664902)) (node (lf 516147) (lf 7084360455804573614104) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 8265042160611307880494) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 107762542051396) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 129751499767816) (lf 4630585349)) (node (lf 125905424130181) (lf 16912769148) (lf 1099009158747635792) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 131951865233436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 9298239994716249522262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793297612932) (lf 1179683) (lf 135249460641806) (lf 7379454317793297612932)) (node (lf 1417261) (lf 10470162460) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078755400) (lf 8855301933377975222302) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 1044920335231418382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570224147) (lf 13087506460) (lf 129754720993336) (lf 5570224147)) (node (lf 31339638464533) (lf 1135039057157390448) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564270233) (lf 8264952087519248678956) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585663037532) (lf 1044925283906158628) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10330573028832560971784) (lf 900814488306286627) (lf 7969822193439333613606) (lf 10330573028832560971784)) (node (lf 1400987) (lf 9298023787849274884120) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 7379562419573154644020) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 16844980294) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 882780299124572168) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1080971125838446656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 8265105201110486532124) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 85221278613512) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 131954482741360) (lf 17181081620) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 774711504548495400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443482329) (lf 94569274638376) (lf 16443482329) (lf 16443482329)) (node (lf 7852679251) (lf 137998642053140) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190675) (lf 878294296917508126) (lf 15838576710) (lf 99516071190675)) (node (lf 134702591025301) (lf 6641539518842936737816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 900814488574951468) (lf 1826971) (lf 1826971)) (node (lf 210014103650366) (lf 137999849930790) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 237595) (lf 13087653934) (lf 1098979471933358136) (lf 237595)) (node (lf 12953559213) (lf 6420178592157042720796) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 9298239976024551850036) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 138003205521488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1153049057083326472) (lf 10134610055)) (node (lf 7046766629) (lf 123158389325900) (lf 7046766629) (lf 7046766629)) (node (lf 118760746287240) (lf 774706002426953758) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104127639725) (lf 10403020812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 810737553325326360) (lf 1062931982679851030) (lf 25840603750411)) (node (lf 855780147877691534) (lf 1135001673762045996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 131952670539816) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 11007123492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 900827138461597726) (lf 129757942218856) (lf 1237015)) (node (lf 3825639449) (lf 94568200896536) (lf 3825639449) (lf 3825639449)) (node (lf 15101304989) (lf 7896017207143898185774) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 1130511270958104632) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 864790095440904244) (lf 1044942872669454404) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8264898035527627112476) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 123159664394326) (lf 15638241445) (lf 15638241445)) (node (lf 3440961) (lf 1130538760896692312) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 81372987424776) (lf 1335431)) (node (lf 1351717) (lf 622659) (lf 140753998102598) (lf 1351717)) (node (lf 1663171) (lf 98966515908636) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9298239982621621616704) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 107212585435160) (lf 1062926485121794060) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 10201727000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040681615) (lf 9297969747952281223198) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 1130534357749841932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222791) (lf 1135014318682636312) (lf 118758396592166) (lf 11745222791)) (node (lf 3557187603) (lf 16912613500) (lf 3557187603) (lf 3557187603)) (node (lf 6510288969) (lf 7084333445201925619756) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 16846274670) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 963877533915988008) (lf 882795691616272420) (lf 31337759301653)) (node (lf 1564861) (lf 105563317338136) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 1080959575597350958) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 1130531062973005892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 17180983304) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 900825483422752832) (lf 1153056759033544792) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 7896071240443822080028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474212521) (lf 1130484879457419272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1006739467) (lf 105562780491840) (lf 1153022669206519822) (lf 1006739467)) (node (lf 7315234829) (lf 1080949682140479516) (lf 7315234829) (lf 7315234829)) (node (lf 12470512451469747699730) (lf 963857187447865374) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577312605488510992464) (lf 140754333843470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 900809546141335580) (lf 17181376568) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 6420169582758764707864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761939) (lf 109962706092076) (lf 761939) (lf 761939)) (node (lf 14020088509751603462204) (lf 1071946881670430756) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507017) (lf 107213927055404) (lf 91264834388006) (lf 119307280507017)) (node (lf 1548349) (lf 9298059816646293913624) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8855301945472603127860) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 138004279394374) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1153029265873731592) (lf 1543577607)) (node (lf 2751782949) (lf 1135014321366990912) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 9298167905236374257692) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 1062934733338279944) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 95118293049483) (lf 734172511369134104) (lf 1153055654958497812) (lf 95118293049483)) (node (lf 1433647) (lf 900812294115098664) (lf 1433647) (lf 1433647)) (node (lf 16443449493) (lf 8264916056523206393896) (lf 16443449493) (lf 16443449493)) (node (lf 16577880275) (lf 1130533258775068692) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 783715955963707422) (lf 14496235600) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 711652309108768792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 963864884029259820) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 1130522264866586662) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1098979471933440056) (lf 1269907)) (node (lf 12685058205) (lf 7379409283991684235292) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 123158187999296) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 138004547862608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3391869) (lf 101164465455116) (lf 1122313)) (node (lf 3825541129) (lf 138546787221571) (lf 3825541129) (lf 3825541129)) (node (lf 1044953874296242312) (lf 9297933719155262193694) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997190170861578) (lf 10201096216) (lf 91270471270436) (lf 1215997190170861578)) (node (lf 1071961176664227982) (lf 900815592649981998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 8265006128515753967656) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 12349300792) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 963857187447791646) (lf 17181769832) (lf 10256777027746147745798)) (node (lf 3825541145) (lf 7895981166252251250712) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 109962840309806) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 138001057972280) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399830) (lf 900827139937992756) (lf 1107993268392165444) (lf 10551960982613777399830)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 138553498501216) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 1130534363923857512) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1130534364192292972) (lf 155653)) (node (lf 999903581552459926) (lf 1080962877555081268) (lf 1153040265016705092) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 7895981168451274506268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 8855337980866691924032) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143286557491204) (lf 3539325) (lf 134149814779916) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 1135024762163740739) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 783713201681711134) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 1130511268005314572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365063) (lf 83567984271384) (lf 118758262374436) (lf 87420906365063)) (node (lf 7583686697) (lf 864790094165835828) (lf 7583686697) (lf 7583686697)) (node (lf 9076798002144061571222) (lf 9298059825442386935848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577872102) (lf 1269830) (lf 16577872102) (lf 16577872102))) (node (node (lf 118207768879239) (lf 1135014319085289502) (lf 17181818990) (lf 118207768879239)) (node (lf 105565532881064) (lf 7084333434206809341976) (lf 105565532881064) (lf 105565532881064)) (node (lf 6376054815) (lf 138550143057966) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1071957876786708536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3359063) (lf 91268592222216) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 14362894422) (lf 140751984590928) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 8855247889082935050268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996326) (lf 8855446071655795523656) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 92919001391241) (lf 107213659177000) (lf 1153056753933271052) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 1080947483117223960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783528078) (lf 123155906297886) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 140747891376140) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 774708756574732316) (lf 135251071254566) (lf 79724123619464)) (node (lf 16308920467) (lf 109960827076680) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 8855220876281263800364) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862694456) (lf 1130494776941264932) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759285257) (lf 783720904101576748) (lf 9003056033251550101540) (lf 31337759285257)) (node (lf 1564851) (lf 131951596797976) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 9298167915131978907694) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408153) (lf 1098986071620747332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 747672310303211528) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 963875879145439267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 7896107269240841109532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 747682759421771784) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624270987) (lf 13087408204) (lf 101165002326036) (lf 13624270987)) (node (lf 130303739125901) (lf 810734804009386014) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 8855401012569777553438) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 1130494775867523092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465171) (lf 963856087935901724) (lf 129755526299716) (lf 29139004465171)) (node (lf 134702591025331) (lf 702645109854011416) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 138550008840236) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 140748495478820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007049) (lf 1135001672419213347) (lf 1153040263003439142) (lf 119309428007049)) (node (lf 4094074925) (lf 8855401009271242670104) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1008905279020564532) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 134150821412934) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 140746615734280) (lf 4764852231)) (node (lf 2751782921) (lf 1080973872671359048) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 8264898036627138740254) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1130538755527983112) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6346382602072256233604) (lf 774702701744513048) (lf 118757322850326) (lf 6346382602072256233604)) (node (lf 4228243471) (lf 810742500590780460) (lf 4228243471) (lf 4228243471)) (node (lf 1098999269854691476) (lf 7379508369780556333096) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566579) (lf 882790749182656534) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268876933) (lf 10940039198) (lf 16509747280) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 6420223625954293252120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 9298122878036193493036) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 1071947981182058534) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10478164998020038606860) (lf 1008901980485435427) (lf 107757508804676) (lf 10478164998020038606860)) (node (lf 1564735) (lf 9297870667660967264284) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 123158724870216) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 138005219033168) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1130538762373087342) (lf 1106053)) (node (lf 319523) (lf 12886237248) (lf 129749620490310) (lf 319523)) (node (lf 140750441906360) (lf 95667980976156) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 1080969471202000960) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152083657170948) (lf 3441023) (lf 7231952416195958210572) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 1135039060579942512) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 9297942726354516951070) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 137998105182220) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671497359) (lf 963853888912908312) (lf 134151425392676) (lf 10671497359)) (node (lf 7583834157) (lf 1135006071808557108) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 1134999473396219944) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 14496784472) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7895918115861830975622) (lf 810740302842593320) (lf 6789149506826970382372) (lf 7895918115861830975622)) (node (lf 864792845361676440) (lf 8264925054926368129048) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101321375) (lf 8265006131814288850990) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 140754334187576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3391835) (lf 9127460872) (lf 872488965)) (node (lf 125905692598437) (lf 15033983072) (lf 1071986461069115472) (lf 125905692598437)) (node (lf 15369576645) (lf 10469605404) (lf 15369576645) (lf 15369576645)) (node (lf 7047028777) (lf 1080987063388209228) (lf 7047028777) (lf 7047028777))) (node (node (lf 6198790635083801870468) (lf 107214061830190) (lf 9530114062) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 774704907478728732) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 864777994974527518) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 828747553117241358) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 12348686392) (lf 1543675923)) (node (lf 64325255864371) (lf 131951059927116) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441666201) (lf 7379508371979579588652) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056435) (lf 1130511269615927332) (lf 2056435) (lf 2056435))) (node (node (lf 10330428896601853558792) (lf 11544059948) (lf 1153056755543883812) (lf 10330428896601853558792)) (node (lf 1466539) (lf 7896071238244798824472) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 123157382692916) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391773) (lf 140750642962500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 828737102924939272) (lf 13221601413)) (node (lf 127004935774343) (lf 1008911880586788928) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 1008892084881031196) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 1130511267736879112) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 123158389719136) (lf 130851816718356) (lf 42333143932939)) (node (lf 130304812884109) (lf 86871082893342) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564352149) (lf 9298239963929923944478) (lf 14564352149) (lf 14564352149)) (node (lf 140753663541480) (lf 85222083837972) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182836929063844724740) (lf 1080971123422527516) (lf 655430) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 6198817661073102192664) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 8265006130714777223212) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 882796796832153638) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7969822186296669536392) (lf 810743601377476654) (lf 882806687403638840) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 9298239960631389061144) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 8855401024664405458996) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 17181139014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 1098953083654373384) (lf 9597689991)) (node (lf 57727112241161) (lf 117653516156995) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 94568603549726) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 698139315498287116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774704907278172292) (lf 783709901133471768) (lf 135249997512726) (lf 774704907278172292)) (node (lf 105015105872015) (lf 94567664287788) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 11274911784) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 137998776270870) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 864777994370547742) (lf 134154915053656) (lf 12147990677)) (node (lf 4362543157) (lf 7379454317788934766616) (lf 4362543157) (lf 4362543157)) (node (lf 8389369885) (lf 98967723868206) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1130538757541249062) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 1135002774548742190) (lf 1098986069003124804) (lf 990878240020267148)) (node (lf 4228243487) (lf 7379454319987958022172) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 15033172044) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 1130531064315183192) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 140753998405750) (lf 1597573)) (node (lf 1368227) (lf 13423370312) (lf 17180524614) (lf 1368227)) (node (lf 614467) (lf 7895990175650529263644) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 9298122889031309770816) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001325703) (lf 109964249595939) (lf 76971183226892) (lf 92919001325703)) (node (lf 128105521160329) (lf 774702708455473176) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 7896017198347805163550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 1062934733606715404) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 1080971123154092056) (lf 107763280150566) (lf 11745222795)) (node (lf 1369155863667130408) (lf 14362476630) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5973401673) (lf 9298239969427482083368) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 15838961772) (lf 7986815065) (lf 7986815065))) (node (node (lf 963857191810515078) (lf 92364077334563) (lf 1153012775078117412) (lf 963857191810515078)) (node (lf 516123) (lf 7379508360984463310872) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 9298059828740921819182) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 138001863278660) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 130851011411976) (lf 1409392645)) (node (lf 99517413499013) (lf 16913031292) (lf 1108016358136594512) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 138548935098396) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108608430249) (lf 9298240000213807661152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399558) (lf 1335440) (lf 17181032462) (lf 7379454317793767399558)) (node (lf 3020251149) (lf 864776900026302492) (lf 3020251149) (lf 3020251149)) (node (lf 1513271052884082760) (lf 9298023791147809767454) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584194665) (lf 1130531059349127182) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 864776894657355804) (lf 130854232637496) (lf 10134659219)) (node (lf 64325255864357) (lf 5829873772398985314328) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622395033) (lf 8855247897879028072492) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711436585663037500) (lf 1130531060825522212) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84122774184073) (lf 900814494413422636) (lf 8560118003799113007142) (lf 84122774184073)) (node (lf 2056363) (lf 900803493458673688) (lf 2056363) (lf 2056363)) (node (lf 876647) (lf 864790089602433076) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 118757658394694) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7969876220142187741192) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 1135012667535654947) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933703852101) (lf 8855401011470265925660) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 137997836746760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 138549405024380) (lf 81369229738004) (lf 9887797121270128132100)) (node (lf 1062952877763674252) (lf 783718703803252776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832836757) (lf 7084324435803647606824) (lf 14832836757) (lf 14832836757)) (node (lf 7986896979) (lf 1130522263658627092) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876947) (lf 774708756708950046) (lf 15972810822) (lf 10268876947)) (node (lf 134702859460773) (lf 86871619387416) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 7896107278036934131756) (lf 1728715) (lf 1728715)) (node (lf 1720439936224313406) (lf 91269867634726) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 253979) (lf 864786796906020910) (lf 1044936275599687736) (lf 253979)) (node (lf 12953559197) (lf 6641539521041959993372) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 109964048269376) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 127553751547984) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1153056753664835592) (lf 11208351879)) (node (lf 31338833158153) (lf 131952334995532) (lf 31338833158153) (lf 31338833158153)) (node (lf 127556839309448) (lf 7895981169550786134046) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091621) (lf 16845471756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750407) (lf 878300893584719896) (lf 1044917583902015510) (lf 25840603750407)) (node (lf 1071961176664260774) (lf 810743600102408238) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 138549740404776) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 16845668388) (lf 16980549813) (lf 16980549813))) (node (node (lf 17044108140563) (lf 89620801486878) (lf 130857453863016) (lf 17044108140563)) (node (lf 35737953443865) (lf 7084324427007554584600) (lf 35737953443865) (lf 35737953443865)) (node (lf 2072797) (lf 8264952088618760306734) (lf 2072797) (lf 2072797)) (node (lf 3260675) (lf 101165472202808) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1062957271447371844) (lf 1302559)) (node (lf 12953575583) (lf 8855193845887406506012) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 131955757547606) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 1062977065811017832) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 666607517010395144) (lf 1597575)) (node (lf 29140078370853) (lf 1597516) (lf 1044953867785797712) (lf 29140078370853)) (node (lf 1728707) (lf 7379508363183486566428) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1080973869248512072) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 107212853870620) (lf 1071933684510752780) (lf 110510650499205)) (node (lf 1044936279962468488) (lf 864774701003046936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040845455) (lf 105563719991326) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 1098963530625744908) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 734173611149213724) (lf 127554489745446) (lf 11745353871)) (node (lf 7717953587) (lf 900825488254632000) (lf 7717953587) (lf 7717953587)) (node (lf 53332287234073) (lf 7379481350381815316524) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852597305) (lf 16510050422) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 1008913530189774888) (lf 7969876235535350530084) (lf 48929945346069)) (node (lf 1548467) (lf 109961363914776) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 1135002771931103278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 1062957274601717828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 9002749773083725561864) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 900827140743299136) (lf 8781713156148537688168) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 8265006121918684200988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789159081) (lf 10402988040) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 107215269789760) (lf 882783597659455502) (lf 9597722763)) (node (lf 59926403915789) (lf 1134992877669023772) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761491) (lf 1008893184392658974) (lf 1761491) (lf 1761491)) (node (lf 132507192107241) (lf 1130485979774369812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 900805692213452828) (lf 13153910852) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 6641530511643681980440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 11543347244) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 1130534359360454692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007063) (lf 963864884029186092) (lf 972868784883367974) (lf 119309428007063)) (node (lf 4362575925) (lf 963853888912982040) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 9298023803242437673012) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 129752774836294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 74772159971336) (lf 2617319431)) (node (lf 31338833174565) (lf 109956263641155) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 9298239962830412316700) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 1130533257969762312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720901) (lf 878287699444989976) (lf 1153056754470141972) (lf 86321394720901)) (node (lf 3154468903) (lf 92368641032232) (lf 3154468903) (lf 3154468903)) (node (lf 14832672917) (lf 9297933724652820332584) (lf 14832672917) (lf 14832672917)) (node (lf 16577880243) (lf 1130538756333289492) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 878297595452440606) (lf 15570108496) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 7895918115857467949080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 1008900880974053420) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 1044926383417786406) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269899) (lf 95668450983982) (lf 140749837041720) (lf 1269899)) (node (lf 16980091061) (lf 711654508132024348) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 131954281152576) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 138004682096720) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541666164743) (lf 3416479) (lf 107761535320076) (lf 22541666164743)) (node (lf 7046897705) (lf 138551552344140) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 6641611579735509680158) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1130494775330652172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1215997190170861574) (lf 864780748853870616) (lf 101166076067876) (lf 1215997190170861574)) (node (lf 3154485289) (lf 95667175915566) (lf 3154485289) (lf 3154485289)) (node (lf 122610110881943) (lf 900812289551695912) (lf 122610110881943) (lf 122610110881943)) (node (lf 974963) (lf 16845832248) (lf 974963) (lf 974963))) (node (node (lf 87421443301523) (lf 963877533244899358) (lf 134156257230956) (lf 87421443301523)) (node (lf 106115288703145) (lf 8855211858086892765208) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338135) (lf 11677564974) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 1130522266074546232) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399822) (lf 98966985867316) (lf 140750642348100) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 94568469331996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 138554572243056) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 1099005862830047336) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 1130537662727225452) (lf 90119)) (node (lf 999903581552459918) (lf 1135006073083625524) (lf 1153049061109858372) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 8855211860285916020764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 9298059838636526469184) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152082650513412) (lf 3359103) (lf 135249326424076) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 1135024766928781398) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 7895990176750040891422) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366828) (lf 85221546967052) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 96216999387271) (lf 89620398833688) (lf 127554355527716) (lf 96216999387271)) (node (lf 7583834159) (lf 900818891184865332) (lf 7583834159) (lf 7583834159)) (node (lf 1108004270019068054) (lf 963862685006004264) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577872086) (lf 2056262) (lf 16577872086) (lf 16577872086))) (node (node (lf 118208171532435) (lf 774711505823563816) (lf 135256305746036) (lf 118208171532435)) (node (lf 105565532881048) (lf 7379481339386699038744) (lf 105565532881048) (lf 105565532881048)) (node (lf 778271) (lf 7379562416274619760686) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 1130534360702631992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3424599) (lf 101164197019656) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 15033172003) (lf 1062977062656868432) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 9297969746852769595420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 9298239987019668127816) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 94568939913260) (lf 91268994875406) (lf 110511187435657)) (node (lf 11745468587) (lf 1134990678645768216) (lf 11745468587) (lf 11745468587)) (node (lf 15973728398) (lf 131951999451166) (lf 15973728398) (lf 15973728398)) (node (lf 62129856946281) (lf 16845488142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948684) (lf 783712100156727324) (lf 17181229094) (lf 9731948684)) (node (lf 1089970077883973778) (lf 1080973871396290632) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564384921) (lf 9297942734051098345516) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338057388088) (lf 828752501791981604) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945329673) (lf 878297596391964716) (lf 9076843009546522525732) (lf 48929945329673)) (node (lf 1564843) (lf 138548666662936) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 105565196386356) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424537) (lf 1130537660042870852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 9002758780282980319240) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 963875884313002048) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 8855337961075482624028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 1130494775062216712) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7453250302387237781643) (lf 117657408553027) (lf 107762072190996) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 10604380190) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 9298122870339612098590) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 1130504671472320532) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004497941) (lf 963856087936163868) (lf 130855037943876) (lf 29139004497941)) (node (lf 134702322573477) (lf 7895909108658213191704) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 7379562415175108132908) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 140754334023716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828746454143238280) (lf 1135001675037114412) (lf 1153049059096592422) (lf 828746454143238280)) (node (lf 4094074909) (lf 9298122867041077215256) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 1080962874132234292) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 138005084799046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 972852292208951304) (lf 2617434119)) (node (lf 7046766631) (lf 1080973874818842696) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 8855193846986918133790) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429613) (lf 140747891343368) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 702640716170477700) (lf 774708756306296856) (lf 127553416003606) (lf 702640716170477700)) (node (lf 7449468943) (lf 11543904300) (lf 7449468943) (lf 7449468943)) (node (lf 1098997070428668052) (lf 810740297004122152) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 85222218055702) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 10603749406) (lf 2097232) (lf 12147957909)) (node (lf 1515577) (lf 6641584554839210524696) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 8855446056262632734764) (lf 6510321693) (lf 6510321693)) (node (lf 141303352131776) (lf 1130534359494672422) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 972885277557702724) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 6641584557038233780252) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 131954818023496) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 17181139024) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 140753461534830) (lf 1138821)) (node (lf 352291) (lf 12885450816) (lf 130849266335814) (lf 352291)) (node (lf 1597507) (lf 7084333436405832597532) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 1135012667535753280) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432583) (lf 3473791) (lf 828739302619283468) (lf 84122371432583)) (node (lf 101716168319113) (lf 702645114417414168) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 98966650126366) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 972862741059141644) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 135250937036836) (lf 11745239183)) (node (lf 7583834153) (lf 12886081600) (lf 7583834153) (lf 7583834153)) (node (lf 53332287348809) (lf 8855401018067335692328) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913385) (lf 16846094424) (lf 7986913385) (lf 7986913385))) (node (node (lf 963857191877664914) (lf 11275624488) (lf 8560036937906308562980) (lf 963857191877664914)) (node (lf 516157) (lf 9297942723055982067736) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 9298023799943902789678) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 107762541969476) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 118756383326216) (lf 1409359877)) (node (lf 99517145063557) (lf 16107462768) (lf 1099008059235991632) (lf 99517145063557)) (node (lf 13490495621) (lf 117658213859356) (lf 13490495621) (lf 13490495621)) (node (lf 108807456308923179341512744) (lf 1135030259721961548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379382255801213173892) (lf 98966986424372) (lf 129751902421006) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 783712106733486108) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192781) (lf 7896071241543333707806) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 85221681184782) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570207763) (lf 10940022812) (lf 118759604551736) (lf 5570207763)) (node (lf 64324987412517) (lf 138548129792076) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272265) (lf 810742496027377708) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 90170355925028) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988180) (lf 13087637548) (lf 7231952430489609371686) (lf 10330573028832560988180)) (node (lf 1466523) (lf 8265006119719660945432) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 131953475846196) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440925) (lf 140754334285892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 828737103596027912) (lf 11074183301)) (node (lf 783718705347707014) (lf 1080969471201902627) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57730333745223) (lf 1080949679992700956) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 85221278531592) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888517) (lf 131951059927075) (lf 134150351650836) (lf 24740957888517)) (node (lf 846771849111306380) (lf 1080950781652107294) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14161584277) (lf 6420241649148895789096) (lf 14161584277) (lf 14161584277)) (node (lf 140753663525096) (lf 137998641971220) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10182836931263069331460) (lf 1134996726765027356) (lf 14496235590) (lf 10182836931263069331460)) (node (lf 101716973625493) (lf 6346391613663047041048) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 8855301941074556616748) (lf 1827019) (lf 1827019)) (node (lf 210014640652382) (lf 1130511269750145062) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667656) (lf 11677319203) (lf 8707746009480191049784) (lf 972878684850667656)) (node (lf 8389107741) (lf 6198817663272125448220) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 9298122882434240004148) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 17181925446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 1107960283043332104) (lf 10134560903)) (node (lf 3825541157) (lf 117660831105100) (lf 3825541157) (lf 3825541157)) (node (lf 128107668906121) (lf 7084324430306089467934) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091627) (lf 1130484879725854732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907479523460) (lf 783715955561054232) (lf 747680006213517334) (lf 774704907479523460)) (node (lf 131404458746023) (lf 1008900884195442732) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254343) (lf 117659019165736) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 1044920335768289302) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925125) (lf 878307491057238046) (lf 135254426697816) (lf 12147925125)) (node (lf 31339638497305) (lf 756688305382555672) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843421) (lf 7084360467899201519662) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 140754334040102) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 1135002771931029550) (lf 140750642266180) (lf 990895282651873428)) (node (lf 516143) (lf 756690504405811228) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 16107044940) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 1130534362850115672) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 140754334695542) (lf 1138823)) (node (lf 1400995) (lf 622627) (lf 140751984590918) (lf 1400995)) (node (lf 680003) (lf 8264925057125391384604) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 8855446067257749012544) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 89620399390744) (lf 972854491232206860) (lf 110511187370119)) (node (lf 828755251310133384) (lf 783709907710230552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939107644646129676) (lf 8264952079822667284510) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090799) (lf 1130533258238197772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911367) (lf 1134996726496591896) (lf 11140644902) (lf 96217938911367)) (node (lf 1369155863667114024) (lf 15033565280) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 48934106505241) (lf 6641611587432091074604) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 16846258284) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 92369916100648) (lf 8560118002699601379364) (lf 1253401)) (node (lf 417835) (lf 810731500911099928) (lf 417835) (lf 417835)) (node (lf 53332555800657) (lf 963865983540887598) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244303) (lf 1130522266879852612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 134149546344456) (lf 2483134469)) (node (lf 125906229502117) (lf 900825483422728227) (lf 140753863868496) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 7379562406379015110684) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789388489) (lf 698134917183275016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767399556) (lf 1597584) (lf 1153012773601722382) (lf 7379454317793767399556)) (node (lf 3020201997) (lf 900805697045331996) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756680) (lf 900806791993557022) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584194641) (lf 1071941932995690510) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 134152767569976) (lf 12013707411)) (node (lf 64325255864341) (lf 6198808653873847435288) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008925627905540248) (lf 9297969755648862617644) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436585662906428) (lf 1062939682415673380) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 882796791798988838) (lf 101715094462613)) (node (lf 2056347) (lf 7896107267041817853976) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 7896071253637961613364) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 138003205521478) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3195245) (lf 8707745983091911983112) (lf 1105927)) (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 9298122869240100470812) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1044920334828765192) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 138548129792067) (lf 1044916484390387732) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 11275468840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443449541) (lf 7379472340983537303592) (lf 16443449541) (lf 16443449541)) (node (lf 16577896691) (lf 1044920335634071572) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 16509747270) (lf 99516339626131)) (node (lf 134702859460757) (lf 7084261376612771282968) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 8855337969871575646252) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 137999850012710) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1286299) (lf 878307492130979886) (lf 1062950674377605176) (lf 1286299)) (node (lf 16980123837) (lf 86871887822876) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 12885524544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 138004279394384) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 90169349013516) (lf 11208417415)) (node (lf 57728185999397) (lf 131954482479180) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296242312) (lf 8264916051025648255006) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823917) (lf 738675560435449868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879698046982) (lf 10200834072) (lf 8707836062781040951318) (lf 9961448981879698046982)) (node (lf 1071952929991475342) (lf 11678122030) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151174) (lf 7379562412976084877352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 11141341222) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 86866519416862) (lf 134155988795496) (lf 47830836387863)) (node (lf 4362543145) (lf 7379472332187444281368) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 9297969756748374245422) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 138001057890360) (lf 3293443) (lf 3293443))) (node (node (lf 34636696838159) (lf 900818886352863267) (lf 1071964470836330564) (lf 34636696838159)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 138552827412566) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 1130533264412213352) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 6124994647185017716744) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 14362001443) (lf 1062968266563715152) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 810733699934355484) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1135017065582264392) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001325701) (lf 89620802043934) (lf 1098955282677628940) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 900803498022076440) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15973728458) (lf 109961766567966) (lf 15973728458) (lf 15973728458)) (node (lf 16040943791) (lf 1130537656284774412) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 711654507528044572) (lf 129753513033766) (lf 6420178585566483398790)) (node (lf 11289920812058490978322) (lf 105562780565568) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510288921) (lf 783720898263105580) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 2097307) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 1080956280485314600) (lf 972867685371658276) (lf 31337759301641)) (node (lf 1548459) (lf 10201169944) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 8855401021365870575662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 1130533261996294212) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1153011673687425032) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 105558217064483) (lf 1153052362060709992) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8855301932278463594524) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 16845438984) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 109964250185800) (lf 1153056754067488782) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 756691608480841758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1990867) (lf 1080950779504328734) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 16845537300) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 13153992772) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 85772107743256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778315) (lf 117659287601196) (lf 778315) (lf 778315)) (node (lf 141304224719069) (lf 1130537657895387172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094446217) (lf 1008900885470511148) (lf 1062940778772955174) (lf 101715094446217)) (node (lf 4362575917) (lf 1008889885857775640) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 900818886621462580) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 138004547862598) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3244399) (lf 972852292208869384) (lf 4764803079)) (node (lf 22542605918217) (lf 109964249628744) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 6420223629252828135454) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1130534357481406472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743109) (lf 711652308504789016) (lf 101165136543766) (lf 95117487743109)) (node (lf 7449468971) (lf 1080956279210246184) (lf 7449468971) (lf 7449468971)) (node (lf 16443285653) (lf 7379481348182792060968) (lf 16443285653) (lf 16443285653)) (node (lf 16309182643) (lf 16845553686) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 810737553727979550) (lf 15838576720) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 8264852997332330070040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 1080958476085723180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569248) (lf 1130531060959739942) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1286173) (lf 107214061273134) (lf 8781623057767711047736) (lf 1286173)) (node (lf 12684992669) (lf 7895918118056491204636) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 138551351017536) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 134150821412944) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 9395896332) (lf 40133852209159)) (node (lf 7046766601) (lf 1008923977362178134) (lf 7046766601) (lf 7046766601)) (node (lf 5167996939) (lf 95668115193886) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368016167084) (lf 828747552983023628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 107763145932836) (lf 87420906365067)) (node (lf 4362461229) (lf 1080959577745129518) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415255) (lf 7896107275837910876200) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 13154607172) (lf 974951) (lf 974951))) (node (node (lf 118207768879251) (lf 1080971123556745246) (lf 135255768875116) (lf 118207768879251)) (node (lf 106115288703129) (lf 9297933715856727310360) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 117659421818926) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 1044936279022436408) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 98961147322420) (lf 8560262135479863541828) (lf 105014031999119)) (node (lf 141300197744825) (lf 7084324429206577840156) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 900825483691229248) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 1130537662458789992) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p38491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173435153bd89fa13ec2af53bba61a212a9dcc2e304894ede20885e7085114263f6880d0871141e283854d0a114ba629392e8a76b1b5c2fd85d6a767184c27a843aa7632144044878b906a1e2a9d7c1bb00de02ca9d6c04102424db29d5c5ef0c854bee10592faa74708349d153a98f9e1e5e4358796a74f0044006818aa74b00340c653a38c16019c12347a190c21e821b2c22f02de0d861b2839d06c14e860ea857f07e21d4492b81faa73f163c28045a78ade16242d3539d83061644282539b82c215dc27245ab8b1616aa0c9c3c3077a0efc69b418f832600640c75399a7324e6c883827522614e6e13c828121f94e66818902704ee408a81bd18922220ce4869501ba03640dc19c9022a72f084c025823897270dec1bb8b92a72b04d40b853938ade1a1e29785a68d071a1c2de8682a7231d5c2d5538f91021f6e43487daa71b129c24f80c5023d4e2e2ff8240a71315dc0f644cf899e157a9c3c64b0d454e1605e80e4a7071b5c37c53818dae17ec37c420787420e6c2c68206a6ff044c014537d8ade169a9bdc689093d095e1fb8256a6f304d40c653778b764dd62de86a283e3075c0f848538fda214a9b9c76d1095088e1058037057a088a0f8c57703e14dc605e811ea6df163c2af536d817a03a2385c72b0ec51c1e38385c70e1549fe0ec927f0abd4dae0ac9360a6d308543118256a6cf0fcc96353658a864d8e2a3849e8b5f15bc97e42058b2608122d6c5af0a8616b29b0c57724954d7e16882d90552039a960c3f725814d760eb81f0a6b70fcc35153598b1a169a9abc0bd01cd4d560ee81d701cd4d4e1a18170a6a3085c1548028a69f184c02f934d88724c94045532980be4ca29a5d253070605c29a4c3f308054d1e0848128900b1e143b6c76d100a10e29a2c4bf0dc14d0e00d85d6a683185c21cc41308714cfe02884e4a66700c4999533d882601ac21d533b842a18842eb5339848e4cde9328784a637113498d53358b161282999c20b089a097c02e82232663021c3e1c7c3265f21dc3c347df90d61f7a996c62f048a4c8e932884a8fbb21d43ee531ba6364c8c043532ba61a205a994c41308724c9e0439325900a4c8e43a8784a6433f843878fe4a63f11942258e50a63b0a9c179531b841a1f2c12353198bea1afc98bc73d0cf94c56234863ea6271864320531186f2375243dc20b255a089a3bdc87b0ef620e42cd530f87820ff2438c87f0e4a1df63be8870884f10442134435882610d2986c87510094c2e985911d04b6441a985c27304ce43ea984c20b04454c1e03780ae8997132c2af530580da1282981c6190c7d4c0678e8f0d0e2a3c4297fc4110bbe115c21352fd8b16169a97dc3330bc200ec11252f9854e030c08f40ef8dea1d22075c0eb001e03ba97bc6f10dd6175a3b8c7010e9d1d2e1e686690e7114f641e883f0fe912660ec82048927124c29e8498881b1cac3a4874b0dae17d42eb440b842601142fe8351051e08fa05bc40d0736102a05ac0b7001a02d23b7c00b0ee21dba97ac0c101d14bce2ce92f18ea64bbe44388368f4f21cc3d352ed842a0a2c12a52eb8bc2088a974c4bd0a094b9e30e8254a5cb04d40c852e38832084c02980289d730a9c167479b90ee1e6a42ec87510b93ade75c8eb70abd4b8696e884ca5bf17fc0298432900320d440052dd90ee1f0a959c6d70e111f2609b83b88ef31de43e440c783ba031a3dbd2b30f6d4b6e11580288f071efc2ce878310814b2e96587b6a5b31a2417c52d78c46095296ac21504ad4b4e09d818aa5a304d40c552cf823a0be2966c3df03dd4b2e4448836a59305ac0ac802882ab05540b28028a58f0a9c17c41ef8aee07ba962d2b50b394b0e1c19290a583164c0ec811d040d4afe1ea84088f2321ac3c852b987ae1022957c1d7255d1e76430879c8013002400085e3084e4ae4335485990d6216295ec72b0e954aee43b87fca573216443587fe904b222441252b78f5a20e295ad25d10714ace4448878905320fc41452b18efa209a952c1d725494abe1ea81f0a55b200441a87c6a5570f4c94452a58af24a92954c2a725014a9e3fe887710994a961f181f09b0f0fac1f78d86a5471ba41e48736a5430a9c17a529f8c3618fa8bbc5ef0df2171c31f516d8b761c12323c6470e361c748974647a2621c7c8b446458c8a16ec3235137a26e45b43909176a53b0c6419d529b8f02220a94cc0c90cae4a22433c61f0e091dfe3bf8866a4f30f2c93c5297910e21e294ac88b25274974943529187a6100a943c3c7250d4a3e1c18402a51b0dfc928528b842e08641dc5289854e0b52943c56d0dd21cda942d27107f94a0e3f887ad90fa1eb2940c22907b20b3a93fc13d040949f620d841d0abd49ee1a09274a4f315b43308738a4ef0f0c1e08c48a4eb0a9c1ec83b8a4e7074c2b681e2a4e349743f8526f87b6057c925526d87ce35ea935c56d0e6d49a60b381d0a4cf1f04932c8750f951fde3c187f690871db442185b8a4c704d4014526183b2081a92fc4bd09c9497643e887aa4b71fbc92cc8890f6d495e44887bd907e1ef2443c889110d495606482d4a4a70df4928c3d108051ece1ec82d08f031e043d9524fa1361aac84e524d87c615e40f7c1d702c207ba925c1d703dd49260e985670782078a923c1d50b020fa40fd45a1815607422cfc5a10a72167a922c481093d) (ReplayFast.packedGroup 6 0x49949da542988721ab4a145475909651ce9869340a8e3056c09f533980724ce2a37c6d7285d51b66f18177193d51ae9538422a8bf517c31747cf85c208322d9c20d0f9e499442f884b0b661a4aa34c28d01655166a2c80f8a3370b848cd54678c36190aa32c69d04a5518e1ea924aa8c300f49db545f8bb210ca8cbc321027d4636360863e911322248cb8267231951762d88426a8b7440422090fea8b31e5c3b95457a7820912a2ac81b0ffd514e21985fb09c9514605d876ea89f011c9e54f2f9e5e3cc42af544d8b26080aa25d2bb084951262458426a7ff4ffc213544780de0642a22d2a7276550469d985df007a502e42693e1a57610a29e5c5f108652ede288851f176d4ed603182e10c1608329d9c5df0c5d4cae30486b908724cac25b53a9856a4d4e19587d8a673122c97f532d89161092975c06525d5463e8c79340a63717dc21951a38d721adc8d153198a9a1554250531581ae00a2975d3410c2e0b848c7519f8eba02da8cec58d24c1466e07c93a90419463e40687d5041944de3608644911309f4131918e90fb1884129487790ee467c220919c90ef1154224919a90eb00f421448738ade16aa435c79d001521a630a931a90c3188c382484984d24ce2423c60b265920fe2ed9410907b192c98c46478c8e44da41ac6ab281520ce02e93ca906310649da482d80d64f82415c4132765208e09b93528ff3082c97540ef8e5603ba3b8c5830ee110ee2f8931483c7074c0f141fd83aa07f2110c20b0441089e1058226843f082c10f4225841608920f2c1d303c9079e0e981e683c3074c0f044238822108a212c411084910ae208842a83f707540fd41f983aa07e2122c413087508361068244887b104c21e47bf8ff21efa3dac7f90f69207641f881c902720fc41e47ed907e204a3d4c83f0f510c7e3f6831e8f1b1fb43c647e3906a1f8a3bbc8350eed202e41a880a902321a440847e590e61f923f5c87d0fd51f6643e87d8901f21f4407481f9112207a3f0c8610fc11f5e43087d6854b21ac152481b90d6206a3bac8770ee91e3e43b878e8ed721d43b545b9909216e2410c8470b7115064198540903f20ac2a0481d906215023f5c82d0a8112ee41184ba8fd3207425d47e3904212ea3f0c81f09750e663f583988fb31fa41cc431f8fc60c7a3ebc7e1063d0a963ec82a48eeb1f5c152400b8eea002a3b9c77300151dae3b5800a8eef1ddc005538983ae4e229efc06527bd510e2b993588b4f148c2d353cd80d64f329eec45127b9095e10a8256a717084c9c553458e5a4d12111c5e504454d060359340a5f709dc97d544187e64a4209fc1db027d1b8639686e08563085c1584253842a094a128c21504a107ae0eb81ea83db075c0f641f383ae07ca120c213048108fe109823e8477084c11d423d842608f2127c215049d195639786548e931cac3a447478e561d1a3a2c72b0e890c9e10c83268473084c11c420383b2080a104c1d9041108060ec82008e9b1cac3a6526b879e49aa219c41908654bb603b92eca5bf106496f543f80521724129543d897a140298bc17d00510b662fa931685a70b4c1cf82d8a877151c252532d84ce4cb2a1cc04708e150de2a1854709414fa62fb93e8a86b0a24a19c07104ab08543108254a86301c414492d68fab1fb43ea541184fa5042a17c61f0e054cb610682e30d5e4cb2991d3230c5d50b6023846b275d50ae32592448a13182428452f38afe4bcaa14d3bb0c5d509e2aa850aa83b08543118250a5af085496b52b38826507226ec6232565133e26e84ce885310442144247841a091a402c6091009509603b9368a847182421c45b38b6618baa10c02f034e0222a0fc11500515076278843aa77308349dc541b8822177c214482f89ee209e2a0882710e620baa0cc0c10abd505e2ef86050d5e18baa0ac64d0abd214e3c688530c5d504e429878ca8231ad4317540f825a06740bd5405837e5012a06d3370105215e266855e894f21dc42b44a38946153c253479390ea1e4a42fc86b10bd502e15d85e3091e4f9aa04c7cb06250d360de834ca807185c035820d05c6500a18ac20d0629501e0e09405808602caa01c649048a219634987d50fda21923f3c8890fce0e629e5c20d04ca4f2a3d1c7ed0f4550062f6864b0d7a1a029ffc5b108714ff63c687ed101a10de2098436a7f7070402180aea78f01ac9e393cca5cf06d405944eb842a4b9a273c4e70a8a13aa9e2c06b27894fe603593d1278f4f1c3ea53f78c364aca9fac43927e703e43cb8808a7e3186c32047dd8aaa153c2804315848a0c543e5c7dd0f954fbe30b806b0a114fb61cf82f2a7d7187414693cf88da4f3a9f4c419009a10ca1a6c4ff031d0d0e1a6834307714f169e293bf27a14f269e48088a7cf192433653e58dba1c129f1c4ed0e0d08161029370a7c3104c9d993cd277f4efc40553df8c1e10e29eec05f27894f6e2d89328908b21dc42285b8a7b3085412a53cf8be2190a046c20d00ba4f3a045c08b00020232972c1b725c94f5e30b9328a7a710449e953d5821e04a2997c7ad0f711ff699787fca7a700cc21453d1841a4f3e30a8246a79b083430b8246a5db18749765339841a067c99c808aa7970b8412253c98f1a4f1e3f6880d26814f16209861309de10ea9e1c4bd0a154f0695d88068a1314243ea53bf906a1f4a2e6c61f10ce)) (q (ReplayFast.packedGroup 6 0x58de0fe92cba596166ab1ac5272c3158ce443925907e257ec0fe868901e212a2b18c58f284e12a2b17c4bd0b1e14949d0d39f0a061bec0b993a0a09b110422c904cac5b0424251562b819203c40935629812204a2b13c3e30e91589626d92fcabb715e4aed56118af25842b11c0a5025558862fe8240ac2715e4b0942fb84920a5a17bc2fb074e0bdab0fc161271157d61ed95f4ac3b043c34e82f88e97158cac4874aac370db46d4561982c2138ab0bc185039d58563fb8540ac0b0294b02561382be58461f1924aabab15c4aea560f8ae6563aaf7c5712bdd58362b292a2ac17131409f528f87e64a3ab04c3d72579581e1ea81eeac0b14c4934560380ea093ab00c5710b5557fe3748724abfb1a3cafdc3f10b0e1d4aafcc3c5043a0dc419f55f78906031aafac15f03d557ce2fc823cab2f0504acb55f187e64a32af7c75b257957b62b48738abd715cc97e55e984920e22a9cc6dd2a71579e2b8875b0b554b6607892d8847717e411d55e58ae616aa2d4c56f0b51578e30f86a2abc31d6405b55df847617f42fc874cabbb15d43a455db87c64af2aecc5690e95575e34e810f094957563ab85aaab7f120cadf55d38cee19c42eb55d1813204aaae7c3eb2b63160cad855cd8e02572e1f58750ab93043c17955c784520c841ad55ab87be03840f5815102ba023c05293512b55562e1f0958aab83037cae055c58c3a18faae1c68f0ea5570606c8028ab7f040c06347ed84520a5a248c7ed092156f60b981c8867b0f2419e558b8ae2562aaddc5fb086556e63108250ab5f0f7cad755b78ae2563aadac69d05e9562e3ab958aab671d5c2d655b18e021d42ad7c5732aa556ae07095aaab5b21e495155ab83d60b54167815d2b4d56a616a82cf2b4f17e411f433d867a1f9443f8736ab4b0f3c2b686570e71568e11495a10e7a0b42ad0c22906b9567e1e99562ab3b12f4281559b81c24a92accc1672b2f1b8c1af559581c207aaac9c54525f956462b7958f8a624bf2ac6c075005156162b99584ab1719e495e55899106204c2cc5587821e4d9aac2c75d0b55560e1f783f1190556061eb9562aabb0fdcaae557f8a22167aabec3f10ea255ee92b81fcaaf3051c0f1557782ee37d2abad25d254555ce1b19571875a0b42ab7c403074e0b42ab6c53f092955ae0b6924aaad319a462e5567a52e1cdaab2c7250efa223240ec81d1121558e1f98408aac315cca31555f8a9a1382197c32f057d16a62c485a8aabb042c8ce555b870602da2d4c5230b51556608582f8905320a444847ed8fda220aaabc5fd0475555643f877d0e51554e070935caaa30b3caa7c2ab0cf955360278238a1df17cc11d50218ae64aba80fc57326b9019e877806700d601a480f4067a1de410c0339020a1df016c02e805f21dd4c9602e84510c2e02249928244aa9717aca6f5549836a4de2aa3c5f32a8b011411e554384de537aaa0c059010553760d294dd0f86022a931c07324c554fe30b820caa7b4cc4a6f553b826a1412a9cc137064d54de03a9494aa6b00c49989518aa67182c2f095318d7218baa97c5f30c8121f603a887caa4300bca90552d809608f2a95c333043d54a613885e90672020ca93c7c3044954060279500a94317aca5055258b224982a91c00d047d548622e8428aa3f1b64193551d80ee4f62a8dc04f0bfa0d6411f55198bc2537aa77d4ef010d545e3f883fcaa2b1f7c18955138c12114c01895118bc2214aa87c2b10771194e32982b0aa1b00cc044550b8bc2181435794c329bd542602c808690a7214c04354298c0a50a2a83c5eb26120acc9b655058bd2537a275c28709d54ee630893b8aa07206c3c45501852217cca7fc34f047d53f62f7863ea9f717ac21354498bd65122a7cc60f005a4ca23e8c79d0fa153de2f884690c8553d60439337041953cea778088a9e31a9432054efa7c21e1aa76c61d0c8553ae03b84eaa9d3183c02f802d08724c9404254e780e202caa72c6b9089618ba983c1bb260d538e2458cfca9c301b409081bb015d537e01b82b72611537601e94db86660892a6cc46f008a0a4c9d754d789da10f2a6ac5fd047d534e2dd823ca9a30f6494454cf82ce497aa66c17f027d532e03781b90165532603884eaa98f17cc11e54c587e6494aa61d2dd109a18ba9b7c4bd26dd530601f85eb27c152fe0358617277152f6a3987c0a97751d4317445b84e6116ca5a54b9898204fa8c6c619231952de02282d2a96b17ac98492ad085152ce2ff823ea9630f4c20194af874e0b52a56c5ff047952ae03781b9015952a60228238a94f011c23680b0a94b502c9d954a385664eb2a50c03f085151de3059476a93f182c136820ca93b16543b3549b80ba09b4a1054998c2e01ac171918ea92f00f4212545f8c12112c21c930d1096517aa4ac2f1288b188496a487d85e221f242bd4452671135626a8856a56701a495954858c9e5212a49c0390916523aa48c59b0fd620e2a47c4b51032205c95d930d27fd4fce03293df05ce4fca157c2af0bad03f62a68555094903ee07e800701f5523609f8028a917154c2ae84a0a7834f049ef54898b8a19f2a43c653290b02fc1585483a8ea4ecaa40c3f5081151fe30c85ed0d7a190297fc48925fd5156a2a84b48e8b15c43a2547d8f5a4922a3dc3f3080d51e62c593929547147c2888aa2a8ef177c35c862f1096) (q (ReplayFast.packedGroup 6 0x3d44b3f8eaaad1f00b40198e82ad171874b454b21ad1e5a44574830116415a4617f830715e15a3e5718aff061a2be2b46c60f26513c9e138827b1e4d5a2e1458640ad1317b434085c50c7d5a1e93393b8ad0700c40168e76ac8709c4aa553dd809e590a993c05f264e4f72b40c43f2d02111c9818fb8ad0310fc9818f989f6b3ed4b408e530896393ab40d6811f693cdeb41845f1e6d5a0e72984571c955a0623284531f6152560698ae2a817505c2ef940a9f6b38f413f8fb51d161ae4b404fb59c7a3ed4b4186b91e113ed671e8fb504fe15742a9854b0ab23cbca9a950b00ba01647e08f51292a3abab42cf8f2a263caab41c02d04fe189c0ed81dd25c611d4b41966b1f1d5a0e01696851f62182402f9682ad0b084c0ed81d703ba4ce424588571006297c67e8c430c121e34014822f0116013c6df81471d99032e065876aad03076c0ee8e872d02182402f92e31d0600ccb41d66f27653ed60168fb4ad0339dc743951380be544aa52c5df2949211e0358846acff02ec9f953f580ca4fd2a8cc2732a314e560289394acfb017c122567b8c964ceab3cc235059d59ce02f827503560222b38c5c50d0959860439465a8961e1a99fc80b08793f462f8846929d93ef62fe84e89f6b09fcb35422384463c527a2c0470086138a21dc0bb01a9088e1d083b305aa088c75b843b1c7a3d140238eff0086011415d85e3091e3ed47608ed10d6e357c576809b19b2096c761862128c93ed6b398fb5013a2bb27dacfb51aa601140eb8c03005633647de8b79028e10ac40187790c5a089c7994fbd81322bb27dac047008659c430c93ab03ae300c021804507420ebc04f829516f20d6c0a38d2e9e8b00ac1d083af1c6e011c02280431d063a5473b8f451d221864b388fbd1f6a11bc9d5809f052a2de473f835b06e634ba7dac54b0ab2138a7a2c2730ff21f1c40092ff1d1510ee21d8e7290a7017c35a85db04fe114c3048852887710ec7da82bb00f60e841d982d51fa110ee21d82bb00f6088c1d083b305aa3d147e8c12b15d93d1602f848d1f7a3f5402986b504fe544c881443b85763adc111802b07420ecc16a81d7075e3d1410d820b0bca09c4a6f87c10f8e1e2c7e8843b0826017ca9e8083088e11347c98fdf00a20d8c768833917f634bc06681430ed510ee7e8861900564cfc21d86c11f994cfe13885e529be1f143c882bb2a7a001c06a8fb5891a3ec221dc2710bca537c3e3880100563ed421d96611f1d3ed62a585591f6a117499f8f8e9fa309c42f294df0f8a1e4415d802b1fa20354003953d087e17bc8c68fe7089a3f327e8cfbd00a2123413885e529be1f1c3c584d71da23f440d3808b08a23ec27a2ceb705760e841d982d503b607747a292e31f7a34f2b38c54b0ab213a27a2c2bb07420ecc16a967122061adc6af86c11e8959de21387fd010d216e42d8801084d59d627a8d5aace7026c5765671891a440ab37d413010d59b62c09636acc70b9c1895661891e10aab2fc61d04a53cde2298f8e90cb2194106422384463ade2ae8553093d3a5675b965f1d293ade15b82bb1e6d396e72d82e705c23d9272dc55d0aa6152c2ac8eab05c63ada111c22329151db60ed81dd2cc508ce12c876c8447396c1d083b305aa5984111825904661db673d825b04ce39dca638e908467076c0ee82bb13723ef424692e31eaa096c881422383b6077411982bb13723ef4246841925c63d547d880292206185c03585c3044610cc3e0843f0ed908ce0ed81dd03b23a2c35b966d1cee0ae44dc8fbd083200a42ea85c30b9617444c389c108661a7411980a9023d59b67438e8b03b607740ec821325c600a47418fbd0882266453b8a5f0d3a18f408f80a908e959a6054863d08e9599e99b8086acc708f410985c100513f661f483fc9373076c0ee89b9137600a27decfbd091a12247414fbd9d16123c7c94f9d9f3a096c1388e449f3b3c8c1328e409ec33d8413982671e453d86799825b1eb9396e1d083b305aa59840ed81dd1ec23f6401482131e6e096cb318f9d1f7a185c74a82131e6e0adc4c380370b8610cc21f88a7265202a472d566387420ecc16a82131e6e3a5415b966313713fd6054829a9fb30e841d982d52cc23a5420c8f9d1fb2599c79b4fd99ec23ef430b84191f3a00e42e0823d04b23f647fa82931cb6111c9944fd984b23d847de806b0c2e10647ce84450bbe3f6440584389fb3185c42894e51fb14ede95d93b6acc3076c0ee8215005210642e096611d2a3e747de80392cd23cdc11e8259050a0a1c72d8ff508be59ae3049328acd310647ce9667856e26ecb31c48b1fb15986b319660accb09cca6187f8acc7106415c89bb2cc63a0c2448e8aacc71064b3156618b821064b3082bb1376598e247848d1f2559867418e871cee178c11e8259050a0a1c71b8e910066117c35a86092949597e15c8e76acbb05dc0fc40ef8aea0f74077565b81a60792b2cc16707020732119c63d0536084c01482330bad595e20e8502acab17dc2fa84e0aca7159494287388ca31cbc328855eaca3085c10a82f2ac9f15dc06280bd0abe0e8c9ae564d8ace55e2b25d2a500925842b24c187031200a2b23c57f03a6159c3f55645897a1494271564386b25882b20c2ad05f158fe33a866f0bad58f637686f30bad58ee2c88183040558e62c881830931153e2aa854f0a09) (ReplayFast.packedGroup 6 0x102c7f1870f1fbd1e3e0ed81d912a622944c980a708e2238c292818d133605dc775434d8ef208cc75b8e5701aa08544da82230c96152c1d983a10ab20b3c722910304e61e3c021834d0d0217d42744e5781aa08cc10a89b50ef23e4c2ef8e8b04463adc32583b303b60e840ee825905120a147bc82cf1c8a440caa192dd109a395c01485c11f621a0422286090d4a4eca72bd1031ef20e841d7804301363b441ad833315c91de606a8233042a26d47398e5704b20a3414287791f323ccc7dc848b00720adc2f593090882399e95684268ef315742a9854b0ab21ae47338e772672215c40186090ef254647974e779f1e3cac30495190bc2530a733c44b08ae3e3a730d4552671395e1198eb710fa522a727d5191c9754543e2476d808a1db2722ce8b056e440a003c48b000d339e361864096df3bcc1378efa936b076c0ee8419008e00a2119cf0504660e841d98b6f059e3c2406a822319ce3adc7228e4b136a112c2208f98936b3d840eb89b51c9e394c04d94e31dfd394e5928ab701a62baa727c0a3013a2aac56e80d315a526d67b081db03ba26d40144e4b9ec2076c0ee80470052392c4dac9b51de60adc3c780a9114d26d64da82b71de5392e1d083af089611247998feb09ae136415b8ffd1dae0d8c19c89aa9c8b088c1d083b316de0b3ca004ce79cf639dc12d8ce69c8351d4a994ce783b607746738e830bee011c2198029087e1744a4c86811d321afc7524ce78c2e1104a4c8e9928023a4435c948284670e841d98b6f059e3c241118419002a17042e786810d4a339c7418e7b0466110430b94991d325004a418e9099cf522c2e783a107662dbc16782230b821a0478480d5075256d42e785c10d0210642ae855303ba076408f849f28021afc7b08fad0916110452f80a913312dbe78480d51e0a39cc0ee81db0426011401492e31dfe152c2ac848b0882231452f80a913323bdc13382631e223bec237950109c51e3e0ed81dd130e2624014434d8d7e3f9a06ac34d1ca63ec402f8ce71d163ed472b855d0aa6127c250878f1c6e3d5443e80d504b25a64881478f9f6a395c111843f13710d361118fb51cae17b42ae83b303b60e842a981dd069a1e3c673849f09421af4a0082cf25c65a0406a8b6f09163e3c7a68e3784ca4f5a5b7ce871cf6185c5b74ce783b60774b4192e32d1d2dbe02f932908720994138827b101a39ec73b8e7f0f1a540497680851cda0664738478f869a3ed472b82230aba0ecc0ed83a10aa6077471b848b1c964b8c167944a869b088c7da8e570bda15740ed855303ba0d3471b8e4f16de39049718e4b0072110475b864b0d7a19f42508e670e7a39842f384270ff64c349a08e4501ab0a1c43e4007888200e425a94931032001c3c780d499b30e0414b4b6f8aba154c24f83a10766086c16782231f6a500472b49b98bda2dba1a6c2231f6a395c2f6834d087e11344dc8fc116df1af498149b98aba154c9bd434d84463ed472b85ed03b607741a68e8700be26e412c826504e239ec73b92e31d5a5a3c74186a5291d26e602f81db03ba26e473b92e32d1e3a0c043878725764f6c21349b980be088c1d983a1043600c416780870f12206cb4d94011d310d367da8e5704460ecc1d0802d069a086c1389449059e26e47c7940129f23e824dcd465069a0e841d9821b059e26e42178d52869b51947da8e57044615741d983a10aa6152c2ac834d059e3cbc5b782591f3a3c9c97692d71dc2142cb3a8f4096df53e4b48434da8ca00b47da8e5703b60774971834d1f1e2dbc12c82871ea20174b304b6f83ba076c971821303ae3b9466c8cfd17de26642398029009e08d47668ce7028e14cc5b74ee583ba076c9718f8f005a099413d8f511eea4bb4a808ee72c863b321a6c02d1f6a395c111805f069a20343c680870f23096421dc55d0aa651fc24f434d80be07740ed92e328ca00b47da8e5704460d3413d80870f0e4aec21d82871dc910ee56e81250aba154c9a084390b62127c213887d1e990d3602f81dd03b64b8c016969d08760d343c88ee5a68210e4a2e8f4c8f23540402f81dd03b64b8c2f692ed1d5a1a9435e94931f423b24772819929d10d36a80969d00be07740ed92e310061e34043808504ca0d3497692d70f223b944158fa8869b065c0ed81d91d8606640d38ee31eb20d340c68f6b09da184cb3e479180be5a742f6861d0f213ab630e86408f2353c4a47443b80be07740ed92e3005a3dc4b4f82651e924ffc40c96a10ffe1e4421d8ead10fa5a6c7c256a183ba076c97184251ee14ffe95d93fead3f07740ed92e32cc23dc2b4ec28705224d047a4569b8d6212d2a32c2231f6a519472b5691a8023ceaa32c2b30aba154ca25d401093d395e0ed81dd03b23a4472b8fd51f7200b4226805f2d3a519415b8f3304264b8c23a8f9914be00a40278ed728961e1c042819703325a42a32ce911cae3f547dc969d00be113401681db03ae0774b4d8f3304264b8c23a8f991886354c52f8029009e08d476b8dbf028e5192b4dc05f089a00b4b4d569d80be113401681db03ba122c7cc92e31e665a6e1389699a7b654f2b21c05b03325196a328084a8931164a249642ad2f0b3c341557d8b0e55f2b4ac087266e4ee2a06c05d281a4ee2a24d2ad28915a4e0ed81d7009e0d3c0e181709eff09ec7bf5691a74e3bba755ce7b1eca)))) (q (q (ReplayFast.packedGroup 6 0x1d49b447838f0607f274cc5f52cf53a4601985df29e6182401985df0a32515c214425784ae1262747c1372a3d3a2e02e949e9d0f01bc09a81b503213886290851f0a3238822d9c1db03ba16ca73fc04d01d9089619c82249cf700fc9f04e73a6460832736c383052d396e0368fa09c7b3bfc78684431e0926e69aa80d48abb02bc05881c50531032e0658e3d1ef23d844dc80d50aba154c250810f26a926e60ec855d0aa607742508fa1023d233e0358e72887700fc2f5930881973c54065843b087e26e475b479185c6274221dcf0501961e4421d802d005e39b4b4784d91d1e5a0ca808e7f09be1c7c74e4791887600c47798f15119e075c0ee87908b6f0a1c3b6443b919e16dc02f843b010e1e1c96e8f15265216c47a082b305964c247794b6f803a4d0a2dbcf15019603542db864b0d7a18645b745b780be10ec0438785261a499478a80cb0bda39ec72d861d265216c43078e992a7a16dc14386410d86403a72dceab1cb654fa73dc05f010e1e1493280d500ea3c649dc8ef696df15742a986a302361282467ceb701962dbc30e8f150aba154c4678e7185e212825b7cb6f001a0354025804d1e2a032c21d83b303ae0ea47a68f231ea2017c2238eb70c32233c179810f1dd60acc0754b6f80ba00ac78a80cb08762dbc75b8619119e0b6c7388e731f921854a7a4e738c2e463a738cf150876032c5b78eb70c32004c2f680150c96175c00680d5009a00ac36b805d010e38dc3c38f8f276e3f125b7c00d01aa01345b7844708b23ec25b7cf8f089a3e4a467c64b0d7a1a8a2acc5eb29b9032e03d8f150196156421f93e91e6e3c422d9c213009600a22accf11019601ec78a85b30ab200ac0198031005e075c0ee80ed05963cac76093e909b211e22accb6f087615643c3808700be3c122acc43b1e2a15740eb85530a9615640ee92dd01da0acc16587f9119e3cba5b7cf150c962dbc025800d08760acc06f8e7125ba1fe47794e719ce2201ca118f049ce307740ec805f00ba01647a88eaf05e2047a5b7c04b0092013421d81d916de1e1c043808b00be016c0cb93a71dcd2dbe21d8f1525ba20b476496851e561a942f082250d020ce42fa8fa4905b4aeca0d45b3819610ec2d98215105a233c7e086050d5e502c21d8f1503b607747c78419009a00a45b780572a21233e21d966a905b085421d8f1503b6075c0ee802b000600cc01888cf0d5e2dbc9f9882d00ea00a420c87912d092dbe2ae81d70aa6152c2ac81dd0f223cba467c1d703ba1e4479d482d83ae07747548791859603b22d9c7911e32182c02e843b05c61abc2d94791819610ec78a81d703ba3d447b286af2a263c8c1658789809603b2065c43b01aa522c03a80cb0f221e2473d8f5129f23d923c4c43b01aa522c03a80cb0f221e24416968f005a00bc7438e991cda211c2ee84df1d3920b606a80570876021c3c29265293e0b8c21d860b26523f023c4c0d500ae3a447ae8ff9005a5a52065c0d5291601d43c880cb1f723a447ae802d1c6d032ea45879101aa01cc02b843b01961f4c3c5880b010e5a3c016802f1d0e39c473684d90c124acc74740cb8876522c5b7879101963c5432580d500e601d400d801d0742152c3c4860926525a3c01685f7105a187c733840d0cf91e2621d948b01aa01cc03a8f5127463b9a065c0d500e601d402b82db020e032c7dc8f511ce6527a065c0d500ae104c0658e911eba00b430b94f48197035402b807b03ae3a2c739949f1cf63b8ca9a86b9005a3c8c56f88cf15762c9c043829d08f21e143c496930fbe3b0c189812d019539ce06a80570fa61e2c73980869d173a2c7aa802d2cce527a416ce911ce239ec750845310592dbe5b78e73805a39ca5b7c0d5291601d478a86bf1f9a3acc5b78e371eb93ace304845308764ca2419c6171065399e32586bf0d451e463c8845316df11347ea47919f7211947d845b79d524f7c79d44a9a58a1ce221dcf15075f09643c8843b16de1db406a8e6700ea10ec2ae85530952192c3c88259075e156473386211efe547413f82711f723acc7778f330826017c2fc876d01aa3a4400e800d005a02ec99d823f069e0d4476b86e1033204b4a0e82db01f21e543cb876f10121e242db8f49010a3e6421f92de9eff09fc7bf476d80961db2673c5ed19cd3dae02784e6887710ec71e4b6f9de609e4788476d8bf20b2c11e443b9ed63bdc038843b04b203543b68b6e9ed710ec1318efa887709647b581c51f0a3ea496b843b26013ea63c88e769f43048406a4f8584b201b40388e770aa615747c2476d85961db27c2d47f09513dae7b58f79801a010406a4f758e7a13a27b8c6f506c508ce0ed81dd04653dae7b08259015a0354090948a9ec315742a993048ffb1ff4a104f5987660e840eb81dd01ce03ac02582d09e93111c21c4f4183ae07740764f27809203b2775c5eb007e3b9699893089dc303c42504ed184be021a766c58703f93ab62b683cf0e713a9692d83fc9d07112c9954e779e22099c77b4e6784ca09fc7ae4e57a82620fa722c44d29f1238e1719409277121ae435814c8f1f068427893248ef31abc533434d807e17ac733954a846717042e180288447018c8cd40d581aa088c1198eb70ef20d347ea828d28fd0d3606a8233042a26d43bc8f9303b607743138e57069a01140148fb1088a1e3c13e8f7925ae) (q (ReplayFast.packedGroup 6 0x120ca614653adae3e62061c0c30ca55bde25e84e909ca14949f44829905213da3ddc7bb0f4e06ba539ca7114e600a2b7ad2972d3954b6b79952d06b55bce1ad85fd06bd5bc637d850aa9f70d742fc94faaddf0a6414f807125a95bb644887bd1dc55bae4438f2eadd301cc0c556e782b60d7ab72c61d25a93f262448fc8adc70fd493056e18dee1bbc9f9525187ea4942b6fc78111215b761fa928cad6f1ed4b5b56db8ab60314240950eadb3155c2a484e2ad3f5a7c813911304da44c2b6bc3532c214a0e94183fcadab4dc40069356ada70604a2656d18c621b22b67c6a127b20bca1a3c3ad068e0b42a2ac72b07b25154168854b06a21d32b5ac3d906825ad2b4cc3d9046a5a62b66c6210d455b2e1ec86f30cf61d1ab64c75901dd5a6e30d969b0e095b1e1319040ad8b1bec97456c3a6fe5132b60c7012af95afe1e79272ad7b574c32a85d6ad771d7c05b55ed87e2161caf695faad731c046f95049a092099c8395597879e565ab5bc8850e755ad616183b8ad6712640399260ad63010405647b7a6fe0802399c7b70e655abe724827d1cb15ab697c937105a95aae2c7849ead530eb416756a78ec645c2b29c58f2ca55a9630d8704ad47003c08f56a1a74e01bc056425d84ba09d413490fa84bb409412e9022ad3f5a7c135826920615a7e88e828120495a761f795b0ad3716fc320569980820b3a3aac6fb0ea95a5632b8f589d5308dc754543385f250cc179569380e24f6292bd257256551160389444ad23160c9595681854e4b3e1fb92cea89715dca2555b9ab725a02b47c569091a1ce2a0ed41d2b72093cb0180772c615a1698c8502ad07507412780770a0d5a06b0184a2acfb0c8409a835aaceb0eb41b1567387861cda967c69d259d59ae2ba874cacc31d9c89d565d874a3c8a16bc3d905ae0d6ab2dc22905a5594ea788502ac9f1d9c07756358aea0f74b1a564382c60d6ab1ac6f50e99589e02684e2ac3301b403981c8abdf06f424c414fa892224a0a5c1850a0d00160a78005029557b692b81faab870864a7952d9abf64b6476655ab891e4732ad0d29b1d41565e92e87ad0ada3a8439c80c90cae5342ac6c3a506b555e639782ab077155c634486c8a62f060498b556b80da02c29bfc11926fd554e1148298a737149c25e939aaa9715b439c541f8236507aaa4c1db064249d2aa1c56d079e550c0f141178a1a073a088c1170221551e11a816306c1550e94d926aaa7f059c1ad553d86ee33c2a9ac23526ad54ce92284a302260ac2a95c15702d200a29edc63d27b554a61bc8ba28e4b1b8c392551f86c23e94273551582ce0d82157c3ad073e0ecc1575513875a0e7c1ae4111822200a2a88c153005149fe24c927f0321542e5d18df302ee3292a7dc35d06be013c11e47a98f521fd26aec6611ab953e62b4856d189919562408654a9e70c8401454f18aaa127aa74c2f529ba0be2a61d24b29864d72157d28b055e0ee2a72c3e91949538e1f38d80a5af01d496b54dd80ea4f62a61c04901d152d619183b8a95b1064238549f8b7e16ec384549b85ae0d8aa49c8590f89522e1dc928b0556175aa41c41b093d51561ec9454a8ef08dc169546580e2093a93dc2a707b2032c93d82cea8bb12fc274545781860ac2a2ac2d1289f0d041dc544b82da07ca7a0c5771e8151263fb83fca853050437184e6a83714ccb0c540d84523abc1ad540b86f20ff27dac3db1f69502632f95eca8030a9c3d953ff8cc2460216bc3ad05ad4fce34a86990bad4f861ed924aa7b702ac9dbc229053d4ed62c784a4a7170a9c16846978d2e1a6c2eb537b9e2256aa9b4c03b2a514d5622094929d231114748534384ca5032998c1d72c9d4cae1e19652a64f1144b39532388a24c9a22dc03f08b54c0e2259428a6031824a7252c5850e53aa42bc45710ad4ae622b94769093017442452b387de570a112c5e904494ab625e9634a337041cb14518f8b0a5972807c3c72af13ff61ec95a088cf119ca4d4ff9807654aa7f5c2732a153f8e22694e89fbf09e4a894fd5807e52d27e6c13b03212ede28d8bb68f9f018c3e747e3882e1f8a3f4c4170fd11f8620b87e08977105c25d431f84220c7a3ebc2110fad0a9610782a48eeb083c3ba4f5d87963d72797c5871e5d3a861e78ea09f9300fca7d4e678c3e399a7e2c06b2a7d3f0603795489f730f7caa94fb58aee55aa26ec4ff09b93ec613393b4905701a44154fad87ea46727d4c6ab0c1e0b9c32486929d1f0d247474fa580a652b27d0c3d72bdd3e662bc96269f1f0a4caa34f8588da513a7bfc05327153d961f89259110e3d927bcc3f52c713d962c38f2f03f61bec0b985049ec3158c257859c9ebb15acb2d4f558ad60ff4941965a9ea3159c1e3851f0b364adcb264f4da5be4fa41674f49a6ba592c0744f41a4964d7405e92c89e7705ac0f94f378b0e21e492c888703fa3cce17395fa9e5f0fc43a84f2b879e15b43d6925d03c6565c9354f2387ba059c37a835e9e2b15fc2cd4f1181c257d2786c24b0d364a8277bc8370b353bbe2be85670b353bae1d3839b05a13b9e1ed81ee90d702ec01a886a9dc716140bb81fa9daf16042ce92f3106e1a2492c936701e207f2764c75925713b0e2c98ec1821a498275bc59b1d674bbc3a84eaf875a0e7411482d09d570bd417c80bd2b193aa61ec957106b93a862b681e49d3b) (ReplayFast.packedGroup 6 0x15942b38bf6b04f170c2e88684aa8b17e4aa254cd86425332b38c5bb2ce1056e190815b031e04fac12c6ef2ba54b2e2c092cb03f1608e1a884e8b02f4b7cc0b57eb869e5faac10c6f706b9607e2b285670ac63142c0ecac106122b22c0dc6ef268960662b28563165d605e271835909c1605623d842d0d095fce2a385550dee17c427057abaffa5fca269c00f001a047a265c4d309950d5e2a3855503b2138c270816f02b60d5cbd556e78dde5b9aa45c3d92915604e28f8b42ab5756ac8eb5511815204a29a7c0492a2143965db818f229e45048b490e522de40bc222946d269d604610a8296b01f1eb47ae557387b255cac06c0432a2202cac05c04306c560268b5911b220a453c12d9498b00f32741bb8c60a687444c8139135225200cc9a1580587820efc1e18c08b00706fc0dc948caad7160496581faa89f0114ab5434b8696513ac00c16302a64dfabffc4ab15b95ff628f851b16d95f8ebf18ac8aff70eb41cf8362aff345848ae907f1fd6440ab3ad35f05a60b440249674afef0c840a9813eafeb060c2968502afe7456c8b5911b05c62bec2558afcafe32bf417f8aecafdf15942b18cc0afdb1594b3957c78a362baa66ad7c719a95fae96f835109cd5fa62b285631c1d53ce94594f30771554e1c09552afaf0b9c1709120af87204c2ce4cd595f25f0cbeb8cd4afcf18b43944cd984523362bf2cac315920c0c55f57e395820bfc56157e18b0207f2befc58107d21e0a7e2c2671f895f761f497db9d4a07f2becc3ed2cd925664bc89592bb226128efd5d915a146ce8d982e323bd5f5e17e8ad8afab144465757d381c204aabe8c51116f55f3e2c083e92c6d5f361ba8ad6af97204c2cf57c7af8e2b8c1848ad4af930efc1e18af2af8f0bfc1818ad2af8b174c2e48708af870bf457457c1821a58eabdfc0a50251569e16a804f2b4d5ef61c480b69c5b37e471697bd2b3e0c146c057bd9c5a37e41858d409c5b38b467857758aea4bdc3a45375a62618649ba554b879e1eb492e8ea12a960324bba57bb8a3205dc3dd8ee29c5b38b46d657b7a5664a5ca0457818aee3ee2716c0b707062c5cbdc8df92f6e075c1ea84092ac60e9c1d58e2d0af23e64aed959b0bea5e043408d81031e542c325868f21d538b67168d8101c21a3c16a82cf230a192c116867caf6f5ee41c18ca517460fc4bdd810f2f6e5bb46f985870f56496444381fb2bf63cbc0b986890df658c2bddc5871b024acc44587ad2f6d5ee62c983f51d815ede6188ba31bda15ac80757b5a52e1ce2bd9c7ab201d5ec62fe86f8a55b15dc95647c381121f0c98457af86fa0c9abd0d7772f42175ab51c06d2d4602ba120c5f904815ba600c96e8af5b3ed41c357aba5164dfabd4c57709c55e9e071815d03d55e960dc8498af4701140564019803e006408f57a196de008c08f579f85320a5c055863eaf3b1b74193579b82360bdabccd6d726dd5e5e2a793b49e7715dc1ef80e31e755e5603b92d2af0317d4bc05793a58231da11dd1112aae08ec3a35791a0f64e5c87e57858cc25e12bc7c58f1ec95e361e18738af1717a498457898aee4dbab69d37f2da600a2bc3c3832bc15e1637487348e770f2439d57838b7617e4b775781a6de120434056ed87e25bb4ad84e2d8d0646046aecd5d1c5e35a43318e349abb38b432f8d5c9c5b38b46b3577f8a661682bbec3e107714a4e1e39292aef717e433e57798c524572bbbc0210036047abbac65705a55dce313807b05351b6636c86f8aee301240b846df8dbe1314193573182e65cc294cc3f307a64a62bb7cdad06da376aa1dc54328751b6e38386db0a055c2e1f5970aaedb131c370565187ee0474b28576b8ada5d72192c72d064a0ee2bb4c01f0022039a96cd259110e4b6225fc4bf09c95d9e08e9366aecb1d7cacf5763877a5d3abb0c6790eb25d1abafc4bd0a4e140a175c3cf05d55d761b59283201d5d6e115809f053d0bae445889305d65122bacc213042a0a62babc04101cd5d562dd86a2aea70fd4ba8c3d308115cae2b6972aad8b05ccb62574f87d649caba6c7ef110e56c236bc6d70e095d2e27881faae930fd476457478aea5822949d2930fe249ce1b683fc85d70f3c93940c385d6030aba2c6890df61d3ab9dc5f92e755d0e3448770ae83012cb9fc5f3047d5cf692c8eccae77011411f5299854e4a6444587b925b15ce63da888525455cde94392972b615cd62f982d2ae671aa439c57318b1e4ba2b95d72b250d49ce3d6925d24e60cdc9355299879e15b43d6925d25314b661f892d8a5333a8494c8738ae5f1eb40f154b380a652cab96c5ef0df15cae4418781201d5ade2b683cf2d6e3a82b94c2d505a2535602594d4ae4f008400980e6ae4b107420c84e0ae47012c024835aadd75bac3f7572187e63b22b8fc017001a03a2b21c22f2c855c762c383f103f53b361f88eccae3718c423a5719a71e01141ad571782be54b4afa5529aa52376ab8ac3d126915c4e3b297118d064602b87d4b50bad38b63348e2c90d70f3c939886b1d415a162c79684ae1b1a2407882f6ae17053c3a95709855a57dab83c217042a0bd2b82c4c503155c0e240936eae0357ec1f885872af54e3e1ad96f304790afe9c782beadff092c17b469f8d3e1a842eb56fd8d1257eab7dd6cf00ee0bcaa5ac72d29695be6024804b06c15b3eb6782f8adaf))) (q (ReplayFast.packedGroup 6 0xf64168953505a949461ec96748c8f15e43a640c38362127434a869909361a7436086bf018658d492884d30dee3f341e884032a6e0e941d483ab053a4e3c26a8646a4a34944a794fcd8b2a1d8a37bc6f70dde5e8274ac53308f1030e0d880c30d3a1b0435f96351f6a03acb0c83d106fe0ffc1be95372ce2134c7e685bf296a08f473b8e9515a559c6b0c837d07fe0dfc1e881b10d7e030cb1a8fb50d820764a5a8fccac3306c435f94f38b2a09e27e6c69d1f9a2294a794fcd88ea106421688b527e507fe1f592f2836306c42ca8fcd31021d8ca2081fea9f71b2427582d083ff3f340d881ff0d864edcb01969f15ad07fe7e681ff03621654c4087631f6a5b54a5854578aa2156c24f4fd58aca158c6864fcd9f6a3f340ff81b101e2165411797150ec661b4b1a850d0d863f527e6c1ff2c32515c26981b10d4a59c41fd83d10eb2100c1d296db271e53ec0b384db1f995b6e14e807530e159c67da81ff045e515c0d880f10b2a1d8cc36850d1fa9586636494578d8658d47da81ff01e25b6c2ca86c32c6a1d8c1fd8fb503fe06c407892692c3218f44529456aa6715942b38abca8bb15942b38c48a8af5db4c2e859ea8970f3c6a841ff8362494408e859303b206c42ca87630e160f74b1a86f50aea6204337927d28ae047445a8cd506ca07fa7ead8811f6a49a423c8fd5306912fe1ed944a84f358d43b141b183623ed4a99837f06fa1d6407884bf04f21434c0f911bb08a2b1a13cc4792fd609e45db97fd2e0a4c2a7e6d67129ba3f3488d44bfaa660df41ff837f0eb20f441fd859503623ed436197ab097e61e426996d52d5a4d7c16a823706a20d3c155936528ba14dc25e9822a8bb18c4234945d16dd12fe7da987909a65b54b56935f05aa0074bf5823706820d441a783b3076a4d9431884bf29155eae07896192db71434075981f30be2b9cc30986501a611a4841907f091241f2b0cd619114a5db48ad48a58a362292b0cc6a50c62537488d8aa30b1e12f4ace850126ca01cc96886d709c951c62609470aa6716540d88fb501e21d8cb1a86f50aea6204361822f30da14347ea81672c3213940e484bd098206527eac50d1f9b146c23c88a58a3e2a7a117c5670ac62ae20d8c595023a08bc1bf83810ec6620466a40818b3e20ec3d3889b114a2c4404081b086af0b4c9af82d100920ed42659572845f04742c981d90b2a520c11783d931021d8c1ff837d0932580c1ab8fd50d863f3429b84ff093e18942ad928b2ba64b96191981a9f9b19dc1ec81190a4a1c1c0c892e51f9a0094312864f2db53f561ab8595045e62043b1837d0b260ffc24c82b329063ed408981d90d9254cc9b2849f0a6e15542ad818730466134169804d1faa5db4816827122055db6c298b109fab5ffc816914d220644fc2238fd486af164c2ca822f31021d8c1ff849906fa3ed41ab86c308f25fac08e960326165eaab6dd82506c50d5e1ec859329061b24a9997eb093e0b4c9af855b009a0d5aa99c3d903b218c431b864f05a64d7c1688049075a0ed4ab986ef2915193e1ec811303b2084c11a834106a259249bf95790e0e5db2117c64f0a1a08bc08e837d07fe1d641e88fb52db61494a79cab315ce619456e986505fa2bf2327c22f023a0df4b01859307fe1d641e883fb2906046408981d90d4a54cc361864f22365ff428d97c705fa2bea327c47b302a10bc397864f29e554ce117811d06fa580c1ff83d107f61a9436495331546446aa99c593097a54cc24f85012fe6519aa99c6310b26076425e939f2a6652d4382422f8b26520c7da811d06ce16543b1870b07ba58d4361866f01d6515cc09850d071622d40ff9837045e5fc42b19869205a45748a684532ff107fe08c811303b24dfca7984c103fe51c2c09c479306a5fc428d98132f8e361c58e8f5587963d52c41c763310319e4b1a587f918a12ac45f56afad5e09ec13f8f80b0fb10742e985c90e0a1402c3dd52b249561461719850a20b15fc2ce4279a05e45a48ad910504f25ffac3cc3d9022a0a9ca6882d10096039aaa3c3d9046a551c1a3835ab0ef0324c3ac3c103c961ce10b82d0b03b607455f5871853a1b24b3892d4b0df195c065586d8afe166cc2ec837107249643d6985cb0d361a4c35857f0b3620e43d68f5d2fe161ae57684ab15d561a655c84ab156d619e28d8d52b0cb3d743d687b5107222142cf95d930c712ac5945861b08a2b32c2fd845155161767669838b0b7146c5f65859a9e2142ac2bc2b9056e426abffd7ff15b5477e8ef8ac0b0ab15e495280bd1e91614e2558b12afe35fc458f57058b1e01d496b941d0a02141c08e9704a2d7177c423511ba05e45ac88d805d05c60994c28c61106295b6e0ec8593023a046424c849f1f9a5b6ac27d2b50e6d61361ec811907ea4d44a79434787b20d1ac25c013002a61261ee963d0e99611e1d384989d6f15fc75b576daeda175ac22c3f12cd9610ec028fd8b0835674a128500b07f05ccab55823869e608abbfc38102ce5dfac1bc42f306d60f6816915d229a3f7c88154cd89825332c1cd8391581095e311942504ad60461099810b0774b7c1b0583995523d74566583782de08bc02a583581d640bc8ad908122d21194729583391560bfc4535831ae4603b2c17c51b1c01388e28d8e22b05b32b4c15cc6f1eba2f62c11d2df304551c61909470b053) (q (ReplayFast.packedGroup 6 0xff2ad1c51b0b3d54eebe587f4aa670ef455855238c661b22a83c59f0a7a5d3aa7dc3f12b6149ce1de9272a9f315f4288859aa91f0f1c0f1548b80ea597aa43c3ef1d6d0946128824f0b76548aa0dc57728353a4602f8e909d070194741532780624c9a95cc2672571512e1e0944aa90b1594a7c4225807608929d3c3c72c9946be08a9708a1cb0ecc065865707420b5276bc03122053aae1f88ed69cff00fca834b11ae0e3aaa434c5872c651e261ec95a28cab1104a47463780d621a2254c565095102067da808082b71704321408182b65f0c0404253885e51c40144081810252b4129454b878239fa129c59502b61d8c12982798d8658d2129c15b01021654094810f07f21d8c081812b04a61b2434c8695290e152c076425382b6094c13c838b04b202042ca8129021e0fe43b183dd0e16040c09586570cde19d4a4280cb01da52d4945834b002a01349d385d705365c6c31186370b1e4f0a31bc5950a6e43920adc25301020f44bdc837d07fe04ac09481090f122c44a7d850d04a609e404086c10d8653cc8d786310c6e195416883ad07660ed4c25850d2b82522c263815b273e5af436b92d12ae546bea79850d306e2edc8d785bf0b8216ec2f7858f0e0a5704ab984c52a7553ee28680810252043cb01812b04a609e4a9996f8864b076c1924655858258dc32a85510e5a520c2eb51afa8ae58da588c7590102094c0958789303e0df4094810f2c06042407883ff2f720f4458894fb308a54cc36094572c6e32a4aa58839235d58de1a082c10772154ca4185b2aa674c2c73b82c1069638fc13f8f128f130204129812901e20df4bdc87592a6660a43c48b10aa6754cc3c4c50d010204ac3c486c10252040cbdc827901da01349d384730a1a594c5db5533810204a408780f12f721d64c0f984518da0bf463f54fb97ae5f64606478984a60df40408129021e580c08180f102565ee43ac82790f124c2cc1497d084a70204b1b97d32c6e62041298fcca95b04340944253ac6e0204a7d86c107b21afca7986950d321a7413c812b268e036406f97b9276e0f64129969f2a661434c1297fd295a5704ae1842d2dce175aa99d3b704a65a7cc0f812901e22c42a7dc0812c6e5f4cb1b98810b2a1d8c040963729f6043c08498312a6618cc96a87ecaa670204b1b83d930621b0ca798ea929f6042413c953308060e94c1a850d306e18c4c1d984b883211cac1dc3d92b825b9cb3a58378a1a190c5db85c90c36163cb2995c1027a1402c1ad63730621b0c04094fb303e03c4bdc984517ae15fc2cd88392ffe32a2c18c08129f6043c07897b92c6e0f6413c86c9276e607ca9982cb080606c4b0183a52d3e0d6c26f8b11304b143423d97fc9d5317bc75457f987de257279bc3e71e6d4bc62bf92f10b355f46588850d2df311e4bfe5637810204ac09481032c6e3ed4b1a873d2df203b2b1bd6371f995c8e28f97d0ae1f147c5a75637810253ec08183d12a66100c1d29636adb70f3439b56379f6a60c2588c57f18c20fc4b1b46018796079213cc59516221afc300837f04f15b1e1f283b88c031804934553382560202a56d4ad0a36264a300cb110d8253ec30083812a6e0a72300cb110b2a54cc1bf96da8a970f7400a8013009a612c025963d0a961804b875533a9f62c4424e849b0d7e1654a99827907b24a341d583a9074a059cbfc5533962253ec04081030d7e165413c83d1251a04ac1d297173061512e1e5944aa9f704a4040543f802e00340765343842a50fa941cf5d1a7139fe94181e4962316545888763268602040959613025202f40b386f5310239fc27354cd82a65332a78c8872d394d7e30d9858a6870204095859516221d8c0b396350dea14cc2ba93e909d21534a784b1186fe2c4493451af8afe607c2cd4b119f6a2c42825d343235e0994825534384f65b1a588c081025604a405e83d106fe100c1d2972301da1d64c0f850d021203c41f283a72f72065c0b385332de60d6c21982cb045253ecb368c61268609ec131902481033ed40408689162214349af85952db61d64a99857f0b3620dc4439534b047135c1af581ba5365762c0ac7391106204c78a581387d23b8abffc7ad1d4203241ec82d5075a3caa92acf2b1d420eb492a57f989960d7a987c3e9261d5fce7ae8b12afd7576457457c78aa2156c25257c38b2a620abd5c6c109455af62c7850296235af493480810d8211e4452902f22b645a42328b10ae0b2b641bc8a92adc3120c9da56bdadc20dfc1be80810d8211e445296bc8103020425156e1810216549a256bda2d2456c817827f2ffd59d62eb82ab2d795866c1d84e8a6bf02042ca85932dc64d163b1927fac6a1afc25152518796078a88dc3dd0e993acebe188908def3acc2ce46db8cd2426a327c57f2b95134624184a083630e941cd835c8187007c00880e8810306c434e86990d2a127406180810d7e3ed4b1a83d92d5a01cc37b84d301e24e3cc0f935f075a08dcbd093450db6143488d4357891e41fa040c0c307b258641fa840303621274b0c83f5093205cc1be837f06ce030c35f83d91f6a04640ec869909361b049c783b509a249442868357046e193cc3f8080a4a30f64a7992512cea5b82268c47908ea1494268927eadb71afc13c5251afd64942b3ac02730fa0642b38c25b04e24112a9ad5fb158d53ce1099872a71f) (ReplayFast.packedGroup 6 0x501c0e2835e86b3188c7bb98851f75023678384dd0e1a3b547268ecb011a0a1c72c86090506392412c872d0e561c747318e692f620d649d18e3b0d4a504276ac08d0e5e156c3968551083217fc99d849e9d970234143870d09ba599c72c4e9189b2608a26ec4dd011a0a1c7894715a7fa022226ec08d09ba402c31187150e3a1c847f74715811a1374805862305061c547c544dd88a6182402f808d0506096426e8f731f4600ccb3744dd9f1a023414182591d963a4426e8ff11daa067c778871720223e9e27f8f689dab114c02f92e70d4a4e8c80944dd80be023412c8fa706b21374a8687871d7b4aeca0944dd9d2206940cf8ed51d7a137438b8edc9f4f1cb439597b09d973e347d38faf035606947658f969f5f114c304805f04b24d327c6c08d05063e3438e8f729f1b0964046828308a6182402f93731f193da63968f689f1b18249d9871d0d4a3e327b4c6230e0502360468ef88a133d5c7e78f690bba114c02f930110a21e2c043802f09b23b12046d31110964994386808d0a123ebc12c8fcf1cc61c3c732872d10ce3944a5f8e5ea6231c3404685091f5e182c12c93111c9a17fca988fcf1cc617743179667a63e3952a98c72f0e561a9435a867d1cb94c4638685091f5e4c44731870f1cca54c42228e50aa630964396941710ce397a988cfcf011914267d793112a62114c02e8508ac37202ca1154138bbe504aa98d31124ca212c7d7860b011a09647e794d70bba3f1aa6bcfb308ca54c2a09c45f27a53f3e396872b1f9d4fe6317941330994f8e3c2930d27c64cf2988cfaf04b2182c02e82469f9f0d44bd84faf811a0a447894faba9323fea122c6ab11c50236c448f1329ae3bf438683a30aa20eac2ab808d0c66186c31a8619048a3ebc28093a3080a149c7d54fafa746378c38090169f574c445ce4f89ac363752122c5510aae09147d58fcb30da3e242804fab889a4e8c7f44245a7463ebc7e7408d842617cca6b872f0e5a402c2eb82451f2200cc0468f4f88b23eca046c2590e5a1c147a9805d1f96599c0464245848a111cc468f4f04b24fe47d5863d14293eae9d18f6e9e9f09647b68a150c7a61f4a4c900c848b1cb412287051f5509167a7861704b202343e9880b00be1c04122844d1f29535ec44870d1cb23944a6b900b31163932a6bce470c2e01ac12c83b50756186c30c8e6505ea397c9e882e30fa65a9440594d6b11b1cb4382588b9ca2391c12c93c71ca2110472a58898e1a189c14e5887805a00bc7374f8989ae1c4c7e347158e1e1c5426b8f889f1b4e8c7c6587d8e5e1a8c16d88ceb0e7123c213550d88be5432c36c3b507560bd47a98fc305c65a963808d7e9f5f3ebc2238e68944b1c0451253a387460eac39584030ec13ba639696a49d97136c7654e679cce3e2c38e90109ccf1c5cc36470d8e1a3ba47334ff39fe6112c22b8f909fe73ecc2228f949efb3fcc7be4ee99e0e10fc22292df1e01399e1498f128e1b0a4c3868fbb0e1a0a4c733828528e63d7a386ce6724ca0964386987327464f347745873850a3be2386c28530e60a3c733987d310e6224986825924ca4ee4c45872d311a1c3430f93411f85623627684ff048a1c847db588b8e5a3e1c30f870d09da09147bb588984b2399c932930d27a24d047e55887b0fa0a14733930d08723d4ac3ec28530f9621638b8fcab0fb3c1c0358ef8b0f33d5c0358fb28e2b1c5c38a8f7c9ccf212c1478285052609647338f12a0171cbc3968213083217fc2eb4fa3a7661ae47bd4e679f46402cc398e6705b661e47a98f4f0bbe4c047ab5879919e3e449d986b91f65399ec398e671eee3dcc2ef93011ef561ce304860b1ea5399e397883f30e6187c35186a527663e7c7338faeb0e71c5c7d58fcb0bbe4c047f2500b8e5e1cb410984190bfe175c30f900b30e31c8438a8f8aa017402c7be8f8b09ae61b63878f88a0171c747f7cfef1fe71c5c7f94fef89ae1c5c8084fa39f463ddc7e194170e3a1c847c88fc709ae3eda7d1d86d1f0e1c7480598711f46135c3908feeb0e3177c9808fdcb0db182435794170c5e1774c3694991e9d61b6a4c8f4b1ed21c8426b8f5aa4cf185c12d87cf24ce10eab8dc3d72e3539ce133806b1ce561a615c9308a4bf17ec92f4b33895e197c2544b2db0d22ccc3348b2cb0d3198c3308b2eb0cb0f540f558618c32188414d585f888212242f184390002109a739c60b1ce558de1f585652c6d617634792f2b0b30f3433084a8a9ab16341fa849890f717ac43d47c3857209c43e153b186a25352973c033050218249d893b2a40b01bc02192e6a2271ac447147cba22648548f78455242d0c4603582e327721f2c1885113a22648142209224a2271124889585380da02ba768c0311da1613602e8265010d4cf630b933cb0770a4c3b6485b891e00e442d8834a22747f42219214a1fb43f4889825f204d60de01f8226b06b3accae558318ade1382c14c5810b3a4bbc797582587aa07c2bfecb2709562cb2be9c3d10362101237bc57f0ded21ee43d842aafa312c459257cb8a3e167ab8dc75b0e91497e2b7852324bd526e1ec8229293559562b68599256a49aaa0ad6550cfa1cbca0a5709a65e07eab7cd00f265e3b8ab5dc3d70eb61022b26c37f2d7558de1e18f151d6e20e4420925d0fee59ccb19c71307f921c64389672ab47204cad1553baa76))))) (q (q (q (ReplayFast.packedGroup 6 0x205a4cac4252016515c310881908d213747dd8f5f04ca4f1a415c42528ae17fc20c872d04264fca40cd2df0849205e7898ef91d7e176c017826c9007109429292de8cdb147cb1b426d84da182c35c93f88cb30b8c25a45b5838a02ca212c4251e0d12d6132805d29e9129e1338ef8884b3c2c780842509ba0234397872d0426515c25a85f30c322dbc2eb8015298e08fc2da9313002a0ed41d185490d4a1b0416a866d0912129c75d887d1daa1964734466d802a1524471887d1ec6099472e865982425ac493793568b6b1cbc39586bd0cf912d6780808d096a122424585b51fee1db474945b5a8ae3c0425a848b1cc112d6a2b8f01084a137404685b5132a12d47fb88e301e221f435b8f5f1c3a098c23884751f0201b40e297a302423b6474944b58b6a2654a2b8f0109ba0234471887d10564ce43fd87ff261a206c9a084b50d663d8a2dad457011a19642da876d1d26341c4158e6a8b6b196435294571e02109426e808d1dba3fdc74984a71d6a21f47af826504c639647c0806d02425e8c401944e894f178c03284b50caa206440b8003094e4aec986879330be03e42da82fd0cd93b76a2b86591cc3156c2a884a110571094046887d1cc2012c76e827f04fa391c4158f4a9dbb099c212482b80da048441597a29cc3099c73e4d078ab6154477046598cb23c043528d0728ae13740468e611db31cb47fb8eb50bc63fbc43e87fb1ebe4c3499e84ed0e0250bc8004659a8ae1afc2fc9457084a023432c8f6f04ca3dbc21282671cb2109426e808d04ce098c7c0840b009e3ffc7b98ed91f1a4002683c06526a919662ad85510cb12656397872b2ef520ae0588803838a11c2212c4251e011aa603294228cb321f425045fd8c32515a214c6c128ad109620984dd011a1cbc396872b0426109401e85fd0bc6341c2f98429091233f46868999132a109c2eb87fb0c06186430d86311a161aa432c900d0dfa210a214cd070be617f42f18425007a050426e808d1dba5b642148fcf0ff6200c7bd930d0f1a3da472a804508de4ebca338eed10563f927b4c05f1f353b760a08f8a9a0f10940a085490aae3ef46834ec7a5fe4a9c7cb4d078bfa178c212803d09ba0234397872d1a0e3b1c7eb84891332109c68587fb0d5249947fd933b279a3d7a763c6090bfa109426e86b52821341e21284dd0d4a341c35285fd0bc6109401e84dd011a1cb41098fd7091233f44cc842708ea1ffc0228859047a0acc9f393f31ff517f621284dd0e5e1cac2fe8fdb0bf219f43528fb71fae341e30494108bfb10940a096d9084a050426e85490aae13a42fe8fcf1a0e084c2a8872d0ab61cbc04684dd0bfa3b1c2928523132633f468085d7095e340c34c849e9d8f0234763870119dd3b4e99d94569d8f17f426e808d0e5e1cac763876d0cfa1a1435282b31da6001c7514ed38e5a4fdc7b487031ebe187c7d54ec79fee4fdc8bf4d078e5e1cac30494110d4a1ab433e90091f0640143af87170b4e51bc8bf442589ba02342a485571d8e546c2708f0b1da600e42458cfd1332109429292bb1a0e21343808ff1200640449808edca0071cbc396872b042617cc2eb861b0c6219f48bf4ff189ba3e5c7f88edd8e0e4002769cf0b011a3b1ca8d85570a92138426e872d0e563b748088ed30cae122467e84230a4a14bc95d8d07109a1c047cb900320021d7ca1786c89f2f182435993b29da70234a8d8edd20221374769804f0bf23fdc7cb93009da70234a8d90131dba405c3b68ed31d01405e7c1871d1fed404e04690070eda3a7a808c5df0bce3ffa76ec08d2a363fc48098edd20221db42f39006a0271374046846f19d5404626e808d1dba1db472e805f006653ba7f8c5f309ba0234397872d0e56084c2448cfd1332149429785d71a0e186c31887010ebe405a7cbc84d10964aec9868f969fdf00e4c394fb78d863fa27d7d49920093b762f984dd0e5e1cac71c8e97006619f435e968d1d353b4e38e8e929d8f3b4c7db84dd011a15242ab84e92db217f476e8fcf1db23ebc7634fb7811a12242458edb0eda39ba76eccfd0a4a341c9fb87011db93ebe397872b0c123ebc73788570d4a1acc33e8eda9f5f177c26e808d0eda3b6c244946b107d3e8e02f802f1f3706940444f9788520004a114f8d9f1a3e6a7c8c72d10c13e36a3087fb261a623431193411ebd3e2e2a4855709d1013e02794fe9ee7400c38790129e9f236432f88c49dab09947b744dd887e137496f8ed51de33bc422684471f293bc672a84411c993b5626e843f25be39447a78f909d974c7c72a84531f65137626e8e6380da238e2a8855b09411376022843f011a02cc47184190b82172411f843f07460ec476a8ff309ba4eac71dcfbb1f3611047eb48e3887e023402280b307460ec44718ef11c7652ca471c08d087e01140588e63003e02cc1d183b104263b54a0381c511c65704a96823891c70234022843f0166156c1da80b11cc63b540e294071fe61cbc39683a30e560ec410980c702023b2cb0197192de60acc16a85d70cfa1a944718f0108823c1a471cfd71ef63d5cc3c861904c6238c7ee4e63811a011421f83b10aae084c0148e631de310fc96f8ed59daa3bc47db84411fa53bc622a84431f653b567c88f9508923e5a765c08d076a0e8c11c823f0bf20b52731d3af280e04fa71dc4d709b91c363878e6289bb) (ReplayFast.packedGroup 6 0x1064b344e478b3a15ec20e859f0b3a55fc28f858114de242cbfa897898cf106489f41ad835a01f2437c5a50b4649f20d6c1ad10de14bc516499d8836164c4ce486f835a14342b6886f13b620e478a499d821a1282437c1ad0ada267441c886e933b06b42b6886f106e1494121888714de5d0c9b248cd87a2102244ad43701e204348c7897890df143478a41ad825e06b2391c3eb07f906b620c84711c8e18f444a8c6710de1e94313847300f626740d68911014e23320d6c37b0e460504b5f81ad03661ed40b98519110a29fc93596570dc6150cb9247238832107427384e30dc6150c39187290df614642808a7e9c8f225420c847108e617242e08641015204bc4664993891a451244ac4190afe22544c94b6f81521902531c4af1502234c28980a71229264e4c9856d0b36106423989fb8a22147c48780a71191276e1e787ad24ba5a3c7504993883212e4445841b083a4e7cba296aa80fb01f445f4895907212e63d6925d16dd01f603e8419083a319c3dc88950972138244ad43701e2043476689728fc3122c2448d068da74a6c756412f883210742b7812f0973138c207c6e30282550a097c419083a60c203ec8bf025e01f4298856f1206090c44596ed2d3a25ccaae89da8487106420e87ad24ba5afc93581410dc613a2097c07d09da143452f8e47112a15b40e9840f004e007400a802314c6166c41c87ad24ba5afc7508f5d24d63ab40a080350192121c06689b70dc6195c3f584b90a6e065c37489fb029a526cbff94d10f324d0c0e281bd00ce1daa03ec50d14be391c44a856d03a6103c013801d002a10640118a610a46298c2cd88390f5a4974b5f8ea11eba49ac7568141006a032424380cd136e1b8c32b848f0cca19743f586d3025e1f84410800b0a4e240c80789fb293653444c99343016601f412190409c8f160c53085230afe298a712c0c91a0f56847564c67a4ba1eb420c8b6fa4d650a4b5f49958832213e231845123c91f0e2f287c2909316ec2e28680905701c4a02408980b6022240cc05f00623b92401c5e10c5d0226018819f04ea0222386c3d52ac51ace1e686610aca1ce232cc3d51e810d36245834c8c5718ac8b4915b0896453a278c62d0c52319a277c4ef21c213cc8ab44ef89e213bc876463780e204849ec8621094518ae315915d089e4532315c46108924542311c0b708060f5c3af45fd84e63c4a284c5e104e64c0226ec617089a212225ac64b2eaa19f21acc3591a2618a468043598c5618b471242538ae25c6a046c2b904de4c22016c253005a3f4c212900b011a52cc25a8f7b06a23f8438d871106b112d638c872106b33f9430d8fd684a7094c046842529660e8c1d88e9084a700b4212900b011a52cc1a882530c464c84212900b04a618747894253805a109480582530bfa3f5a129c253005a02342128fe529660d443878fe084a7023421294b306a21094805861f0c3600b426e8fb31fc23d5c7eb8fdd0bba211a016c425005a094c23592de84a71094805899504a50c4e1e792851d59094e129831330e2094c7be8313805a10942ff808d0a92155c1894253805a109404685ff0a92155c40c846b04a60c4e205880284a700b4212881908da11ac7f68fbb201617fc20c84dd0e5e1cb47c082531da63d7a129c263278a5264800861f1ff500b621285ff011a1424016804f04a60c4c212900b0c0613747dd8ecf0c3218740178fc30cb23d4a189c253011a10942ff802d009e52cc1a885092016180c7d282b308321374397872d1f8e3b3c2ee802f04fe1ae413694d71ea6213c99d87df1f860c4cb3182db2c063ac2129c5091ca100b62848e510a121094805802d0c3a0d62016c509011a10947d282b3201600b47dd8f771ea6186413d805d22263f0a016c50904a61094805860309ba02347df876d1d123ddc7a9802d096a1c5c1718fcb0c3e3f0a284c72f084a106439685ff1da61422312c5950ebd142626e84252016142431282530c06023431b86190c3e3fdc7af876d04ca1c34994463784a6109404686371ebe3d8c7b386b30eda09ec73e8f4b1fc6540476281a71eb6201623492de8c6f094c212900b011a13741329499200a3fec3b6861b100a403401686368c4b17f472c450989ba14243128e471cbe099ca4c46258c4e1094805862504a6023426e805f04fe1acc9f18087005a20143b68fae900b526474d46b384a602347b18f670eda391473e45098c4e094c212900b011a187c359827f100a3d8c7b6876d0e1a4c8c7ad85090e2e3d2a402c4252016187c129882b00be1374402984c9057189c21285ff011a00bc386876d22fe3b6c38b804f1f05201626e88048e1b10942ff808d005a621c027882a8d671094805861f011a52cc73287171c920d443864253884a402c30184dd0ab615441298b6f1a0e396435985db1ca2127c3108e4704ce52ea683c08d084a3e9432b83b507460b54a2b842520160234a5980530832156c2a883b10aae084c25086a100da048405e811f015a4b8cc009317027d2dbe21285fd2015265630f945690573a4c40bcea30e2e3a02129c25300f6109480585fd08f22062122c05d04ca0912401c04f09c9094e4ca86b3084a402c301808d2966206423494570c4209fc26e85db0c5e21443c5882b1f4a195c1da83a305aa238c05e88030832084c56f808b021a04240cb825326f2)) (q (ReplayFast.packedGroup 6 0x21de39585c90b9e1a8c20d84a11d8e043c43b927d0ae240f45164eff8836106420e84d509963bfa828c3eb12dd41063af95629fdb3fb43958fb6a02f0f2c15d81e4a01720dc41c888724ba57ec4ac4a63805a0ed41d182d08fc31064805411d8836164c08e84a08e9f1a242e785c90d461f8480b92c10b5e28b420d84190afe1d3c44887bd102641042b1859b0b3a4004239810f14c6163c25050418b5e28b42bf8419083a25e41f881fb02e65af43b8ca6f1dc6506c485474f8b5e28b420e857f0e9e57ec37d939f0ee225f280bd2c10b5e28b40468a6712e615fcafd889110263d8452f47e18b9e172435192c10b5e28b43448a15202e1f8481ed0010b9e172435192c10d1240be50a92f307e22282800d00111a5405e2d78a2d011a299c4b98a5f07e212bc97950138aee5c92808c3d50805402e23990098b92170420c847101561902801c41908e9400625788c49fff0f0ca044fefb026496c7ec4ea39fde240a732cea3083244fc732914c9fe34fc49854fef8a2629827f6c561142a075c93e4fe3affa12bcbe84fd389b645c27e7c16d09d13f1e29e83fc9f87603c41c4f499e922482521c56314853ef6aba88389f6f15942b18a7c9f5f0fb4b7c4f4980fa261250ac5670ac6250a202d58d0809243e28f8511121d194e3ac8f992bb619e42bc83e3004658447a480b70ca6136c0468a151c92090c1c44fab8b82174c7da86f89f370a4c321474787c219e43a34f9783c61eb43f887229f1b189c3944f8b82ce3d6a19ec36d0dd20f0c951833d110a0e4ca244f818d0a45f27bed2972bf53dde33c938a9eeb49c47ec4f7386fa02da772c3eb1dc93db620c841d2f513da61f181f29ecf038425f4f5b88321074782c6f51dff15d42744eed888e40c2772c3bd2e9a5d3a770c701252a3cba76ed19304ca40f276dc7411ee93b661bf80b69dab1644bfa4ed3814e0742767c57509c53b1e39581d70af249f2757ceaf1ff93b168fe848f21413afe7ae8e91a56e167a73ec93f14be034c4db4e3d94be12bc5334a7f87de4bc24dcd03b04be449a4cac1730df6141a12ec25d21f924469778598848710641214877803a00544dc48658ae215cc535807d127d1f2e3e58a770cd2270a3e5c65f0cc226ea28bc7cb1222145c53f47cb8a1e1474487445587ea5492227c3d32add11261f9931c811b1f2c432844908aa023422748658832115489e44618bca61a2227c419089e47a423091e4889f113c22491f28f97219420c8e7d04b2453c71e828d10ee46e474887cb0d4a38f436086c3132a500c9004ebb856e5ada43bc419229e38f421f85c90b8218fc8a7844110ee487c20c8e3d0d861f2a43bd14f10ca39f420c8e3d051a11048de806b052621dc12c85c90ba63ad43e0926527a21c149114eb5857210ea758c2b924cd3a467488e6b22d13a468a784450832450273ed14f087e17242e086431cf921de20c8877220539f620c8e3d9c7a47c4222921c9c7b112c22091fe82b717240ad4995a44211049014865932a219243dc03f10f5225620e939e90df45048a78447205d219620c886520aa417c220906690cb1064432844d08b2479a432c41923e2111c90547e18b82172420c88948bfb0fdc930442580fa1cc42e785c1083204bc3f085fd10ca109443785a50ae619f44a18473129a197c8a2915f0916420c44e8121286d21be03e812f0fc217f443284250a5e4bf2212c12f127e15cc2128f0710de4bf2212c12f0b9e172420d8419083a162c2af84251dea515c25086a305e23be412d987c90cb04bc3f0841b083a3c842d6852f127e15cc43245fd8ade16ac2fe807d025e1f843ae8e911c7a39f2748c07d025e1f842fe886f083211c43608c669cfb21bc097841b083a24fc51e857328860fac2af89730af61624afd8a612f8a224438087bd22de5d2c8ab4e3d8d12319e2c594828bfb04bc20d84190aa210947808f211e0e3bd4785849f007e1b0435f8f130bfa3b1c78b48658b16157a3f0c1d7127e154c9c9412f88321f8463388651c7a3c14220812e98cf3c1c2228441011a3c4a432c8650fc2106c20e84550b4616942af445588aa023431548658fc2456473e8443025e45c23f0cc6708323c048a5913d1dfe1124437914080fb10643f0913f00fa1f8404688651ccb11148ae48658fc24532046d14d22ce319c223843f0b921704321863f231a09643619161205a457c14a8293051a178c8969103223200fc035968701191f8603e843f0b92170475187e10c85115622a8441229d1f8603e8ea31cfa106474886a50d821b0c43284590fc211048a9902b22aa178c14a82932256516c01f82b91cca0232432c2591d46106489e9147228a1134307864920520a3488a806b05c62192751c4191d4644f422591429d47110422b91509d2339ac03e4e7d8832452c22091589cd710fc734c5c90b8218fa4cac9950832391a732d49327cd39861b68fd89c8f391c828844920a5391e22a844320b9265622e89948da71b4cb5f4b6fb0363d72248c20f04221f620d6c56d09223ab2097cf091e1621bc8b3407d80fa06b4297812e835b06b45164243814e11ca0d6c2431cc206b441c87ad24ba3a842478eac835b06b42b69104912b11cc5b784708973147c48a4243835a01f42b68e4700fa106441b883924b212e412185330a4a242c5378895118939860d68c669c93) (q (ReplayFast.packedGroup 6 0x5401180ed18cd090e4ac8771145a0054011874b01da22545378a7d0eb21b0c6338015004603b421f82431cd6147c46e890b11d61b6c48d4e6b809e10648f8921f2442216c84b4a7d912a29bc4ac80150ee228b43a5802301da319c12180150b82392411e9103004603b4850922513f70adc28f88ea912b29bc44a87590e9600544ac85c10c7a08f48818015004603b485082b7115122563a589591129216e2f1885a8e97008c3a583d5009e4d94a61474b92b200542e08e49047a440c3b88a2d0ca6013c013801d0836008c24f93652d56128c087857b255e3f9c9a1874b275a59c24acc771145a013c20d849f2d56128c2c98a7d021e39ac4fd895d12fa25e432996f512b127ee02784a326ca39ac53e80f113f614343b88a2d07f63a447a798449d2314343b88a2d207a3edcc224e6b809e128c078841b093e164c4fd850d0ee228b400a802301da2854735984512f325e4257897e9cd729f44fd8a6f18cf11bc0954a7d809e128c078841b093e164c9b289fb0a1a1dc451685cf0b9217042e990012f42228400a802301d21dc451692af2e42607cc224a6f809e173c2e086cd0d921d6434249fb93f6106423984711f1e1dc4516804f0b9e17242e0841b0ba6127c251859314de4004b9097a093f7106423984711f1e1dc4516804f08363edc24f96ab0946164c0788a6f114227ecc224a6f809e106c25196ab083211cc21f8771145a009c00e80150046043c05493431fce60224e4c04f28ad25a615e89ba90cb00b415c910289970ed42654771809e319a212d671220504be94b95d881f71d74439404f809e28b407d8425025e21942d54425809e51e451640fb809e28b42d780fb0eae04bc212852f14d5145e1bc854a809f1a243b8804f0a2e231473588bc912b2274011801501ce236446285cf0b8222a434286db81a61b6a28bc0fb0d3a1dc43448517142a27249794517ac0e1dc42bf86890b92009c00e85d312d20fd428b85931fda12643828191112a14342cc8837110e1d4c4e4c3ef13a525a6027877101f61a2481786531f6e4bcc1f889688a2f1a7407d404f9d661dc42ca868913923edc0278a6f1d220fdc53e8fe90b223f9c28b8ea29d2307fc97983f112dd29be4e48fb70ee215fc3448a6e809f27247db87710afe1a240278a6f933a29ba027ce9101f6272475987710afe1a242e083f30e1a1afc027900b02163d22805cfb7201616727a4c3f3004e0074100845503213a46344877113923edc97983f1133a3d224e4ce91139203ec3ac877122cd272650a87710afe27242ce4e919d6603ec3298e9111fe3d3c28f8fe98ee215fc4e485989d231dc4344857f07d61d4c44888132f963a42759ceb31f6e493450a4f4f9f6e28543298a429d67267407d869d0ee215fc3448a6f9d6657ecbfc87528ee33d3c4ce86890ee23fa452f8979011a57ec1f8850d11224bc43de8fed1f6e28542c783e314de3b8c0f7890a9fd303ec3b8869d0afe1a242b184ab12e6560cafd92f1112214343de881303fa07ec07881732d0a53e453047719e9e03ec344869d0ee225e44ae856307de4bc428682430a3e23823b8cf4f0afe1a2420d8419083a57ec1f888910f7a07f407884a10b1e3f9c97885630ee228527f3c50d0486243a7a7c57f01f61a2400e841b004623142b1869d115a0fbc3a9889110263d3c08f84a10b1e53e44644f4f8d1215fc07d88c50d3a22b41f787531122204c2b18f1530fe007400a8419083a143423884730c7a02b476a89fa939303ec3448837110e2722748c90b1cd7158c0ff4a8d9d224e9a4ccd05b13324192543c0f12e0117f608585fc94fb042c93049d7af6a57ea4e4c75307d60fbc34e89d69347122c24490829333111483948bf8e9e457a43bc74f24611f2e4a6807d15191d3e3e58a8d1392198c53e474b931226643a589a2809f0f7c07081eb02560b4c808828f009d0d5e7cc834389b6584208ed13f06ae457a07dc5c90b9e1a8c08e874f083603ec1a1858b0942043c43b88bf0a6a14a42128985150e5bb448d48bf917e234c2e785c10cfa23147a784ad0c52489a43bc5c10b9214bc31f44cb805a0b421a1c0fb0b92173c351874f0d12132c3af8a2d068640048b34343823a106c08784a10af628b47db850d0b82166c1a1900b016e5a2c22444cb81f628b47db85c90b9e1a8c08e874f0a1a1a2420d84cb2002043c250857b10ee0d0c1f992bf1e920fc49784a77814e04a21a1ca2d1f6e0d0a43bc0fb0ebd132e43b80fb145a173c2e486a3023a0b6c3a786890ebe48549158a772472132c17791c304ce233a53bc5c90ba61c12265cfe71fd23edc28685c10836174c3878717246e477437c84cb068a15ec93a900b0b3121de07d8a2d093a39ac3af841923fa4854222922a893b12c42558a7681f7172407d843f0b8218fc73280fa8687166c41b888725e257ec82840fb8b9e172443b858b145a12742c785430d460b6c3a7850d0d12174c1a1903d142a417c85a8f1522b220dc03288870e06462c309843910121e5cafd80faa0bf173c2e488770b160d0c351849d20be04a43b38449286a510282fc8770e9e150c1a1903d093a0054011905581da049a81ec5cf0b820f8cacd96110d02136c3a643438b92173c35188770a86162c51685530e56009c2e98023200240f41f1961129860a9c8b3876707e651041dc8343064d) (ReplayFast.packedGroup 6 0x226c49c86a71f56005400e889b12721a9c52d8565117a20e492e92a313ea106420e85771f9d1a9e00a801d0afe1a9c521859a8d4f226c00a801d12721a9c763489d870e44b200ec89b003a2274b1b88d91d8e22b42c788c8915b58dc46c8ee5115a22c2353c83724b2163c2c986a6918b005428f88fe917b013c20d88c49137005400e88bd113623c628f88d386f214f62b38f150a7a008a462c59b0af6127a45fd47d107122b60b68f5a90ef0ef443b48a1a4b2221c92389952b951a9e00a88ff12de1a9c525487786d60ff2423c3f72ab11f2ebe782e725e117262588911256514a62c885fc831b1164220902a811b1dc4516401d803a00543b88a2d011a28f4481851f06f258dc1f58a6b14be158c78a88410fee0ff401183bf127e566c4db408d803a1dc4046853700fb013c20d96aa80470f04391401d8ee20074516802300fa28540548015009e106c42380f1133a5aac0878fe7308a25744b7830312a501f600a8763254a04844234023945a008c00e804f08365aac7f386cd08de45c2011c015003a02a402785c90b8219048c2917b0d5e2454529837922760e347da80ef0f9500763b8801d083201f40c6914b22b240ec2948771087e106401184748a5300cc02f804f230a10fc20c86a508ea459cb4693550caa09a413a90890912449c88885b72301063600e877100fa009c00a8a2d01021d9a03ec015083244a48959027227600cc02f87670d4a11d489686c32266122432a4027804e00541bc837313e9009e00a88ff06da23d2011c015009e17242e084190ece19048c2914b22b240ec12c807c803b00541c5899d04b2007421f804f083246148a5915900fa40ea00ed84b1c920054013801d0046063429487668047008c14590028047019c8018259087e013c20c8291004644548129117224201f6019968c8047013c011807d2056526481a407d809e00c4768878524ca4f5c9dc91548047013c88594992201005645f80150ee228b402788a1115a01f42bf859d106e4964443802310ee22544628ecd2fae274a462d2b312b9008e45688bf0ee228b4450857f0b3a20dc443807d0046005402788c52566561c4ae48c5915a22fc3b88a2d0afe167441b888700fa234c95988c491a722b445f8771145a3aac00a48c5a4b2106c47883f110d23b8c2c789e2917f008c00a8771145a15842b385631f72250a03ec8bf004601f400a8771145a15842b38fb9129922fe03e88a112fe0fc43b88a2d0b0222b400a804f0b3a4bcc41b925903fa03c49b382e713d522b64508015004601f43b88a2d009e106c9b2849f0946163c0788fb9115a25fc4a68a811d9a159c92c883729f122b63b88a2d095e008c02784a3021e03c420d849f0af6228403e897913be495c76648a1af72008e3b88a2d118a158c01188bf00fa234c00a804f0afe167441b888725665d9c45640238ee228b4462856300fa40044508015003a008c4858eab023d242e3b88a2d118a158c03e900111a600540279367115a0fb4c2e48eb906e167a45fc07d0ee2400451648b78afe4aca454c3ef30b921de00a83d3009e172443b85c9003a4b5244ac3f3254122261e9928e90ef0fcc153928f29d1216e0788847809e128a3bcc0e1059d1d3e2bf815a8e97013c20d8593093d01f645b80152f021d2c499807d14691d2ebb080148e7f0dcc39446db8b1e142a353c3f11dc5194e38098288b9f26e488844b9911209bc139825b2369127637496548487106431e80ab08e908f628f8a2c82b7147c2cd40158ee228b411e8243093a29bc1fd987f1e9e106c02784a301e2127c2c7810f133a0054011815b0972023429b96232c0e03b225cd58312e62984288966c893b127471e42438486457c2e785c10d0a1a04af087710b9e1704340868509721b0c36d823d0ca61a9c0468243019627241c185370b1e3bfa36dc23d02b612e2353c015004603b473e90a08973173c2e084b914de1a0225cc243047a013c20c920d245a47d4913844514de1de2121c4b9047a013c32b86a70db6399412146db8eb21b12353c4b914de1d3a25cc9af143a12e432b804f0d9619a43ac8a34897308f47344243936e297c3318a66847b173c2e080150832008c21f895904861a0425c84750db6440c11e828504b202a4074873f0e961a9c8f9885b21311d2e027909d0576211a353c6a711a51cfe0278419241a48b48fa922722d646fa36dc5cf0b82090c34089590e9621dc20c84b904862564027801500461b6c39f91f324520ae44e189bb0d1e123c4d390990946043c074473f8db6090c39f4847809e10648fb8015004626ec4c4848f015203a484e473f85721ad44e146db8832173c2e082430d0225648fa85eb0972489c027922d241a11d421f86db245e1d2c39f84b90b9e1704121868112b2489c027922d07ae1064238843f002a008c26d924b01da3fac84d46db8e3a1c3c8eb917f2862211c8df44b9848625643b88a2d0db610642398f8f2206173c2e08681087e013c2e480150046402432080a901d239ac25c89fb249d21de00a84190046576c91880ed1d8a25a485046db8db6173c2e082430d02256445f8015004603a41218959254a005401180e90b9e1704340804f118a22a444e88d301a6493a36dc2430db61d2c2bc903c8e97090c3a587710ebd1d2e2e785c104861a044ac88770b9e170434097468db7)))) (q (q (ReplayFast.packedGroup 6 0xb413b826b1e492196214831710c9226e9c084e290cb3c3c3908efc84c309dc1308f4a8b8317044328d2f0cbe34d2432c6690cc2371a2e0cdc91a6e198c6e944299e263c8418b83ab0746100c21485c090a717b43ef48358c3a0a34b4947df8d8619fa31bc05d1da114267f98e3a862f18dc284804726360c5a3e2c56d0a95132e4648f1b1e263fac73a43178c6e142402387c509960c5c144882b0166071445644cb808e15441d597a51d8202ba18bc317106a18dc46484cb076a0eac42982db05ea0bcc34480f10fbe219415c8ff71f7e3d8c2f086b91ce5214e18b87c50c6e142402384cb0ab6154424f84a10d1203c444d88550fbf5c0463847c59cc61422315c27304b63d7a18bc5090ab615449828f21106a18dc28488c9008e132c016855b0aa222c412c82890c56157445e88530f8a3fdc2f283168f8b3c8441a86370996142446488b104b20a243158047005a157445e88530ab615442f083178942135c0e28047005a0e8c1d8812110aa10cc2dd84d906c622843e287df021e215439786a30d4a0c5c1fd83869143537c1108e9f067239ba429c3b507561cac36482f50ec20fec46297c71142048442948c59fae3fdc7dd8ffb05721adc18848bd9ebe3d4c2258f569163011c05981c50c5522b62a4855728a5228635c86b51fb5226e2a883ab024222b2429c8551abe349417190051fba123474d45098c6e132c41a8f21005a226c45085092206468c79a8f391c863cc413f805f10a600aca2f4509805a22c4765827319ae0a6c284884d10964b7498687f9000200c4a118e508a1309cc2848fdb1f661ad430488028a1309cc35c850910061bfc7c88fca91633f5c7fb8e591f7617941388819889a2062450c4cb0e5e1cac2fb867f0d7e515a44dc4cb005a1cbc395889b0bee4fa433f86a50d7e22848818f351c863cc473c8f3d04fe3912450c2b71d2638e47ef8e88913700b4432889b11423ce47fb8fbf0d723f7a450c89b10aa013401682b90d6e3cd4798827f00be517a44dc02d1c860ae472e486590ca3f6a42ac02d10aa228479c485585720adc74b44cb805a0ed41d182cf27d2132a31bc8351e2618dc790802d1136440c7ca85eb04e622c47ee8ff310a922c67ca872b0d7e22f472a88b105661a0a458c6bf005a440c01f872f0e561fe43e084b50cfa499416d85f51d163f8438788b0917b22f4397872b118a170c33e48bd805a0ed41d1872b2d2d226e31b8f21005a0ed41d1872b0d723c0422b88bd11361afc5329697118b398c471801500820ec42ab8121017a600c057489b9e36232430284570d7209cc44d48bd9e4220d431b8f0108ae1cbc2ad8551117a23144678e5f0d7e39c4b6648cf805a390c13985df10a9231631b8f01118a23260168ef4918b3c8441a88bd08ae1ae439788c5164e515cb6682f10251231613f84570bbe1afc78d885590aa505a45ec02d05363be422b85df0d7200b41da83ab04ce340c35f82f519be0b8c79e8e5f007e09b2456c0af2f4a4dc242dc28905e518de780883510b600b41da83a305a222b431b86070c163fcc45884891aa60ae47a18f911e4922c67f28f911ead22b601683b507460b4441a8f351fae0ae42448d5308823eea31bc02d076a0e8c1688ff30d6a178c01688ad220612246a982bb1cf222c412c827f04ce390c59286371e4922c6a35862e915b1ad42f1803f0572599242dc02d1fb63ce47fb86b90bd609cc22b885b0c0e182c8bf8f911ec5226e2f5885ba766215673d884c906b0054790802d0e5e0ed439683a310b6085430e828b0bae191467393ab0be21b04168889b291620d47808f17005a3bd415c8cd71aa609c4244848f1caa4eb4746483580ea00b441a8f2d1f3e0ae4456802d1e5a156c2a88e4d04e2575c5694835802a1cb439782150bae17647c888b11fb63f847f286d11fba00b4881820b08221924306884310aa1f0441a8eb51d1a09c49d68e549163116403a8e3f115b15242ab940509d1228615d8e7891373c8442d828b0c8a1b04be3485b9e42216c214829504b23c1c397855b0aa2127c8c686190be21a8c77882db119e3be242dc4290c89211e021806f036a02ba3f0c36b1fdd1dc625e852309c11d2e00a82d505a202f496d46a7875a0e7c1ad45d384e60adc72745c18e561d822d9c01501ba4c522bdd0df204e0664862441d883a2dac1b68b66883b0dcc1bc8ce2883700542d980d488334fd40019328847b00449d2408d811a08f484b8489212508f6246848f23e1023690f90a30916480203ec07d2062099488e407d84fe099c812404f82e658c200ac07d002900761de9506802b013c3b88a2d0e96005400e808d12e625f428d8ee52c6e258c7c58984811b289442d957c809f013c25180f1047a5b0411e804f08365aac00a83eb0ee228b404684190487144475b423d809e08f4251841b2d560074121801513360c0c464810f13c508f62bd823c88331dc451685670e96007420c841d283624822bdc771145a007420c841d28362852046c74b011908f600a83eb0ee228b43a5801d0fc214342968eb710b65f3c046c70112f9009e1538846802b0054508401d811a226c00e80270a3e2372013c01d0a1a404c00e850d004e05b47b64027803a16542e085d3121e1be40138ec70af6164411e86a7003a143447a88e1077a3f6445087ee8d4f231400ec015003a) (q (ReplayFast.packedGroup 6 0x22bc529889694c3084c81b892c94bf0fec683891714a6281a52dc0c90255294e2e885c3042a084c80d81472186432c02e867f0d7a1a94c2890cc8e770f541e88923131a26842b68a530f6a2214374873a94a73d744cb4a4b842a084c7364a438ba202dc42985d50426420c8999109132a5cb44d5833522f928f6374894e946b085c10c83d329e661bc1dc4a2d940a1ba45454a2591aa1ba4457486f84e2096c8234317862e21ba50ec21d235128562e885c307be284633e94f293f7253c330892493eb0294c0847bb8b06572caa5888a8b0b16140bb87ba93d70f1cbae49e383ae1cac1f1928a93bf281c3308a0493a75f5c85a49c793561ba44e349c391e61ba448b49bb9356239c0a389249373263437489a0935f244c3308916932b0aec15b910892ff245c503836b14ad027e04f822b052d25be37a94ce92872cb45768af10cbe2bca41fc2f9107e0bca088c2f92e0e04423f0c017001a039a2c9c3f52d7507c675281fa83d307a44dd81e912de164c0f481f08b27164c6ee87e11b060f9c43b87f124ba0f8c1ef8dfd1a8657646f747e19632164c6ee92c1021e329c1f4894307360e7c1ed8daf0fc226e496c80a50fde26ba3f0c1e90fc225beb0f8ba49287250c4bf87e1932a37e458c92c1194e16042c98ddd07d233cc4e18daf06d20ef47ec87ef24b207ec0b987f51026043c3f08df512de2726286968492df26546fc92c1194e16044b7859a938707a425f494383d2250c4ddc4bf1b5d250e58c810f0b2637749608ca707d2250c0f489951bf2164c6ee89b900f602a40528de7174a14741b588770f521fd40a0881303e6158478a49b983d2048a4a1c1e90b2637741df83bd1a864aa46d74337821a5132163c3f7021608020f4c1e9194e250c2c98ddd05fe2c640708d4283d32c642c98ddd01c2350c17f89b907b636bc1ef8d4307c637f40f485931bba26546fc83e91bde1a0c33490cb26560cdc199917d058e44224dccd83163226546fc8def0ac6160408789b90b3614344d38df50a2625fa4dcc10f132a37e42c085931bba0fa441b88870ea626de34484a2935f21dc5d24995932a57aa4d3d685094605cc34495ec932b164c6ee85231bea3ed47728dae8b27581c2c9441f883e11ca2c9c577174a164c65383d5249605044ca8df91bde158c4d38d8307da147cb36956b01e205cc75b92f10df61a24b189576934f4d241b3851f0ac62c642c0859b106e20ec92c87a7036601ec76680f102512676289817713370fc4ab54995974a164c65396ed0b4e37d24c4c2e725e525ce1ea8573203e25cc925459387ea0f545178593130b4984b59886492ff07bc5d2497d8a263bba4bcc5671e2925cea6a891b1f5925be2b18dee822b0a9c06d81152bed25a61e08f9692c713949ca84e08f5306cc3d483fc92bb49649234959897a4e7a4a9c3bd2ed525362c6919d002a12624a1d2c11b051eee1f487bb03f524fe1bc83c31fdd24e61f58eb685931ba41b6887085870b0c16483b89267028404b8028924309949dc491b817a012400a4915a4c224461cd935c921f1bd4b7b9634902f187c95e864b08190d5640b864b0dd61a12163c04b058e0d54b10490b889a022a00ac01524c5240e00a987a91ff0054b3a48f5802a6122471c0152b85238600a977491bb00549a748d9802a6032467c0152a55232600a96d2918b005498b48bd802a5b0a34fc0150d3d22c600a93f28f6f00543db48ad802a507a450c01526fd044600a8110855f00541574865802a3d02427c015162120fe00a967a902f005474c47fd802a574a34bc0150d2d1cb600a964882ab00540aa470b802a58fa32cc0152c79175e00a92c88ba70054ae04509802a4dea265c01526a110a600a92f6881b00542064405802a175a014c01500510ede22c8fc887630f4420243a38ffa548218bce4708ba213a13bc75706ae56ca034cf21062e10a443280690746189c28484d70756100c3858e670b4e1c1a130c5650afe3adc2cd838f309d01a603484290c4e0c5c0168299062e10a4034826119d509ae2b29814840b005432c4069914222b403888a10ba63c8418b842910ca09dc1278259040a00b47838ef51e363c2c76f85e100d24c0a102c3ab0aa201c42e9855b076e12841358121040909ae00a802d076a0e8c790872f0ba65b3435f82d10e5a4cec4508317085221546a9826b1ce909de00a802d0e5e0ed42ad872d074615447d3827726765b3435f82d10942233c42a8d53102e09ae016826b1ef6440c7d98fdb2a321824970883e84d700b41d183b1091612341358f831e720d7480383351a5909de7d384cb04b222f413b88c50d5e22c442688c925ba233c7f58e8125f639bca6084d91d09233e02094e0918b403438b8f86917b09dc78d86af116222f478348b1805a200c45848bd90964c349ef8ea68997189c9d78041099522c679487171e85228645084288ba710a42e98ecb0ba622b62148627062e00b414f96af1e4221941d183ab08061c2c67b853116da0de477e45d39e420c5c432842927461a9401683a307560ec403888a108061c2c2e993fb06b614c4038802d076a0e8c05780411f120b3c7948e81056e34ea2e9c59505b600b47838ef51e16174c7418e7502423a9a450cf0708963c2a303c015285a011ca4642778c0e1814806426b8bf617d47cf4261805a09ac1308f2884d7) (ReplayFast.packedGroup 6 0x27a61ec89e893f761bca7949f9842a085c2a495c90e691e463c8983293d30864109835d081e0d6a4efc219042654fa3ddc5d50b961c0c49783eb042628cc51087012b621eec44589ad0f5a443c15b8ea0938f1bec9cf49c18fde49644438940937f15941e1836d1eea4a8a4ddd2b529f126e69be856f2abd26c64ca9083135f0aec4d7489787ce225c42989d0935f0ae483b445b856e116a4d5c3fd0fe61df410a82130a3e1ea4bb9872892bf147c29e494f878224924a0cecd2e1a57ea49dc9bf05fe279a492c5810ace0ff42a587ef019249640fe80f10249225e1f4896490df160428f85858aca166a28cc5190b09214e10a821707ee214a42ac8ef274e24a2427c941120e4e9c4fe47df88e60a542384791842a085cada473f8af23da239ac8b9114e0c34468454f93e228341b588f88a93062c4d289d5061a27a20c5c18b13620c1c4e0418b85fe0c0452840d5831603541cd8219042626b42a4898f06fa0d741ad86f502821b8c519816d2a8624ba2a4c3f305fa27420c5c0d507e6062c4d6873f13a1062e06a83f313a227c44d6854f03161cc42a485cb0b86175437c873507fe5d64c0887910c7e02a445a4791aeb21cd410986c30f220dcc47c87df11691e468cc82b923c11cd61e682150426472452982e31efa1cd239dc5652db5153e06a83f512c9062e06a83f512ca22d406a83f313a2161c06a83f507560ea41cd85cb003600942ea870514661e440c589f111f2579c5148f512dda24bc51085792c224dbc2a784db0e751e463c887df814a292a3c8c9ad0e7f0bf44c7473b8e761d32343c2e705c642da2a4c9ad0a921a1c06a473b8ba2170c7cc87590d011a1e371839b2bba0fcc3ac8a2f06022742315c6e912bd15263438a32894f1ba44fe40d58026008406a872b135a15240348a29094e18ac42a80ed01d2581c48b97b913025bb4b178a828c5703543959826894f035425385c30baa1cac37c89ad0c561a1e37489f08c571cac1098f3f0572609c803454981aa01a42a885490d0d129e92984a7131e03542e585c30c820854109862b1ede096c7a3462b8e5617442e18215042e084c36087df05ea18ac79e87911e4918ae10a825b1ec60ae44d644a78c56129c06a462b86fa5d62253c98f042a084c253862b1e6910062cd92b70c01035620089e30026008400d821704320f5c1dc80ed01a910062e185d50e7621bc39f89ad129e0f441ea8401109e1be449d8897124a195c36789af21b6277c0a389fb1295225e49d86571386225c3308a2d0d9e24962e585c3052a190c9e7846f09cd213e437873f129e0f541e8893b080226b439d85cb0b8608542ea8213038a0e0c37c884f1372139c9e7930a909f170c2ea86f90cae172c00982130042249407280a70c861b3c4d58661133e213c50249ab940e2684427c21d109d253e4d6873b042e08641dc821312930ae4779493b802600940df81708e7f26b4437840307aa0f4439d8215042e1754109873f097202dcb96893b0d820bd44a482fd13d925264a482fd139925261098215097209642e585c30c86004c0108949014e03943748924929308741098371137628f48cc493b8426085425c825911b7172c2e18640912f084c5038a43129d1cfe437873b0b86175410983bb07a20f544d5873f124626342b686f913724a1c44b89248e7f19842ea97592e5a1cfc2e585c30026084c0108a2d0c7e249405480e48e7f1754bac972d0c4e004c10980210c7a467c4e3892d129224ec51e851b0aca2494b6d80e510fe02943be873f11b5271e2b689c7140627e428d857f0576166c95b8ea0938f004c1098021137627d40728a25124926ee009802502e2084c52188f89357281c4a789a11356467c544857f1ea22354052891693572a2c3318a78924b0aec15c908a90df1cec49289bb016e0f541e889ab138e21ba521c147148521be2e182150baa084c37c886f130e294e15c91aa938f085410989c713720ae481f8265232926ae2e18013004a17541098a4b26961be44d589c7057244424d5c213235626ac86d4a43857243024ddc925081126ae15c89ba924b1cec10b8219124a0ee44928403042608547ce81d70b86004c01285d51de60ae44c3925314964d2c4e386f91376433a492c401124a084c10a825c924b1004c0889a1130e19a44cb48978192220c3c081e490df21bc76e485382160bca39dc0cb0e764a2a427c2150426469413391928e770f4439d82590b96170c10a821704264c2c32088531356213c88486bd05fa0bd44e6484f9356084c10a930b0026085c012825b056e0bf488f9079139a1af442748538426085498582590b96170c10b85d50df2190442986e9138e087488486bd05fa0bd44f64853842a084c891825b22191cee1ea83d10b861754109873b10a6248c4c689a1130e1be4374892490a70f541e885c3002600942ea885308024d2c44b86f914c1214e2e882150026085c2ea821300425d6405b8a432e5a214c07281212266442488f917d05e642bc19a82e11399225e1ea83d100260094200934b112e281c4d58d070426609c4ca49259d76443244bc5c30baa1be410990368e770f541e883fb0b86085400980250baa084c39d89ab130e249414b829b14964d2c37c8a5311cd1cee1ea83d107f6170c10a8013004a1754109873b052e0a6c525840126961be45308a5f14b6))) (q (ReplayFast.packedGroup 6 0x112c35449298bd660da492c58703f10abe1d382ae924707a4619491d8b1e5d7a489c1632a8d240e1ed890291ff22c447f48db878a5e12468c5ed2f0522be01696b48ab309d42ac48ab86465b9a451c5ed1d510d2e016834a876b0e04b2142af876a0aba42ac4bd0a4a5af22aec51b0039153e2b18cec865b55fc17ac837110e53ea16fcfc70b35086616f83e113f6086216fc3e114c10b769c9855c8433085c10c82de859b0e6c761418b935a085c10c818b059a0f4ca79865701960b7433c82df810623e216ec3d329e6085c10982cf05ba038416f42eb8a3e09aa16fc5d10b8619f44e8821505d60fd4bbb82df0d7e244a16fd12705c242d216ec3d329e6195c10b8213059e03245198d07125d0b360c589ad042e084c16694f305a61ecc1dd83e107be03244f882dd14ae0b7c49b42dd93e2032449787bb05ea0f9c181854f112e0d9c16e89a113ea25fa16ec1d3019208541098ea10f561ed4442926b065a0cd43f382dd21f5153e49788d50ada0db42a542f5925e27b416fc56d2e723a82166c18b135a2834166839b07ca236c10b8213059e032432b867905be22ac10a80130036084c18188d51186228c1e185690e720bd444287f707fa0d9c14b80af06da277c45742df842e084c3bc88d1125e1904683836713da0c0c4d089f50a9d0b3632b80cb042e086410988f911b624743bc88d1125e1eec2b582cd13da279c683954b1d5a032441c8883059e1e041ec89f110aa26fca7c895b2c722782166c219042e195c06588f904261de449783c107ce0c0c17582df13420f6416689f12eba588c48b491d8cae086410b80cb11f2236c45582eb11aa0f7c16f48f98e565df246dc9d1060e28ba16fc3e7125e0f040e98657042a084c756831310f2220c1b3878113d25afc4f8832b06661f9c16e82df232a1afc8c848d18426085c3bc87bb125e004c00d8025004229e44ee8a731a0e3ab41f3830326560324441899706ce1e0494089f5109d0bd618188d511460f0c2b4863d0e725d64442836728910bae32b80cb2516085477c8f2105c61afc501418b831626b410a8217042622d4175889514b60f4c224872b14c60b3c49486bf11b50bae10982170ef2214c49b896b05ea0bac52b42f5842e086410982f485d70854109954b11161ee44a0418b935a062c175454f86f2245a175c8b5042e084c3bc82eb125d0bd639583e11eee53cc32b80cb01060ee2175c215078223e44aa8853042e086410982eb0e560f84a7982cf12ea195c064856b01965b1c2a542eb8782084c429898107d6552ca8b418b935a085410982f5116a214c2a7818b14be0fac468836713ea26844a88987131a0bac4a048d18782084c10b877907fa1fc4aa58a2d1342260405289248a9f084c10b877910a60854491891d13ea0e041b3892d077a25520c5c8b505ea062c2a748978026006c01280210a9619042b38a728a9f225c10b82131466263c1f089f507020b3c50c8a210a9d062e1098217116a1de442982150e62552c49487bb0f720e6c17980f1112e062a17ac21704260c3c4c588d114be23541e182f5259e227a4c5c21704261de44c583c1125d262e42982f512c91de61ef877885eb0c3c10a821305ea25541cd836704c609bca7984b9145e1b0c8ca495593823f6217ac215042e0bd41798689150d252e7998ecc91b708548938213222204848b3903b11b645ec35e91810bca4ccc8ac48db8062178446d826c925317442e18a1091b711948b3418b92ca5f84514408391b628d445a808310a624a44a5818b03be0f941cd82170426152416780c9132229aa4a5c5d10b9622d442986a3146a08544ea8a432fae04348584929916a214c51a892912aa24da494c8b510a6262c49483071295262e45a8853146a2556acd85488317062c4c74913afae294a2a7c0c90c81062e1b38a668107020c46d83e5073628d445a85d10b96085410b82190426153c16d818b13161a8cacd82cf2fae03244aa8991060e0d9c4a58a7513ea1e242b5891313d628124aaca5112d6161cabd95fc8a9f28d45068083073628d445a85d10b86153c2bc96112b361a043a696250ecd153e04188db07ca28d445a8217043225541b3854f0a92262c49489dd13ea1e242b588ef13d627322a7c3670106236c1cd8a35116a0864109899529e61cf41ae898f13ea153a4cac10f0026008482a495587ca0e6c51a85d10b86085410b8213125e0f041fe87ef24b2221c4cf80c9059e1a042a48995128225524cfc3e50c8228624c8c3071296190453a498b9322267c183898a94d72774320c56b0a95020e45a8a3511b61904533808301de0e1a041c8db116a065c2e585c3042a084c89391110c82029414d903b0c7e01740188083087e1e14a3991588c83172c2e1899f0c8245ec35c916694cb096c13991c691b7084c10a825911b64c2a51ac5cb0b8608541098a6514d609643208a3507fe12e251ac72b146929ae3958a3514ca22d41ff898f14cf172c2e19759302202a431f4a35946a0352532ca2f2b0217442e586a3230a1a3c4e84a618cf253ca52fc3e11eed296e1f98a3494a7429c17190b09497159c2a5435386a60e1a479c37906da23ca521ca510d1e275251ec3c10ad6078a516c7bb151123e61bc88f894430db44f847bb8b4e1eea501c21704323c6478d83b893fb14c49be498daa961ee24c3c98d130e) (q (ReplayFast.packedGroup 6 0x461c0cf908727625284887419f80024cb48a4405fa99240e402990d1034a066489c92ed21d9014e30e80532d2640e2029d16500024524019845900a643b402d805f221e5404a8d9139230e067c2f380850f0e4aec2138489091645fc2db908680bf09c48b2805321da016c000914908b200cc30e80870f0e4aec1db917f19ce462a029d15700ee13ac88792ed227209ec000914922ca1164019805f010e00eea6087868003014c81c803b22f200049f591248003000401d917909b245bc029903908da09bc90284ef0a0e00dc88795012272098c677426f807645e40299039044b0a4c0d5c037221d014e000803b22f21364029910f2a0245bc89c84df03431c7c8c34053a2ae09c400084d922de114402f803100a643b427781a10e29014e01b9125000200ec8bc84d922de4bb489c80530ffd015e01b912480a717a40189327066a09d4a93403b8002137c8c3803b0e3645ba01dc4d90003455c02b917922ca1ae4225805722f200ec8878053044a0004859806d035611ac1aa84d7230e17748ab860904de18ba1aac25904fa16d2137c03b221e17fc11281ab08d60004859806d00a64344426884b0f3609bc11f80b3016250b41948197024243b4843812d006a0532137c2250076443c1aa91568357015c8bc822522de00ec88781ab081609ba0d5c1ab22f10d561429473224909be38d9186844b455c81c8225224a015c8bc90d1005e114c71b422584de08948c1426f84de45fc02b91790076443c00090b321a221f4141913922ae09fc22986091cae3e8a137c03b221e0004859805722f208948c1887d050644e438e918b107a461a112c05722f243448b2827f005e19aa01dc0012166015c8bc90d1007600dc139912504de40e421c917f0bee106442692dd0ff20894159918706aa45943359182883310648bc4439a07200dc892917904e600ec35a846125ba213421c88030c0a54dc8c1443988ca4592137d17904de4b74426841984e61784178d1652602455a137c2732a321fe4a5190868003015c8bc8001221e1784139915722ca1aa49dd9300849f1ae48b241a788c20ae4725400180ae45e486881a7000200d401790872072093c14280710eda4f648ab917f0c42460c7d492df10c610fcb0d41a780ae45e40d3903904de0a1403893d922ae1884032918325be10fca11967f1012421c42f876d1f5245fa137c05722f2093e8928fb10fa6202c8ab86a922c9069e2ff805300ae45e4868827f034e06940cc913921da093c8928fb10fa61e2cc26843f0865093e1418077049e4f648ab82db0c06114c20c41a7834e455a0d5c72122dd069e96f843f04fe55043c2930d00b2508a02bd15722ca015c85980650be243442f286190872069c0d59125006e3e6c88741ab8be213720d3d0d100ae42cc03284390bca186481c8129005e113471b9125034e118c89c827b03563e8c1788a9f0f0e16c40e392dd04dd118e14594f6834f015c094903921a245bc0d38463153e443c96281c8887310fc2368469207245bc0178e37034e449404287870f0a4b749868439086e16c4277826f80ee4bb42759139221e09bca6d45e580ae128a26ec28d29d90bc6226932880af4344178807300da01d4876903922ae449401b910f005e04b40cc8057001a09943c7916f09ba44e414894f72e7e18641949183029a1f449dc44dd89ba4592178c2f1221e1794402916e8b6b16d489c45e5a2ae0bc48878f85207213ac892826521a2069c017805d08a24f22178d165006e4494178916f27d640e47e8828b227206ac26b90d12072461c9b4805f22ad0bc68688037224a1794178846320720a3402380b088c7143403d827108c6069c56d8a9f05160742178c50d21a2179401d843f08da40e48ab8271034e017c485968d0f861e1c8c1917f25ba21f417886bd0516168489c8a97154a0c047fc45e58c3a085401d85f10bca45bc40c843f08da40e48ab8271034e017cb4687c326d2460c8bf91870c961af4214867c903317948b7881920720a34087948a903300ec03d827108c6069c095808b27d21e1c8bf92dd08c1179623493eb207204ac13893e922fe455c2f282b9103106ae0d581a522de13648684037806e455a136c45922c900de01b826d207211348b2426d806e09b442cd14908824592136cf8504d900de42c8037207121660188e3684db45e42f0885910ba40e4018826d22c9217642c8037806e459242cd1790896459201bc25b006e39048bc481ba8ea4c0201bc25b25d642cc0368037210e0104a3981210f8239fc8a4846d27d2529c8bf82950bca118415c91390076088486883350fff137c8c3403784b652648c1834d229211b4a5e80370c321184a82917f230e1af4a7e47fb8f8e2004a5046ad8a0e13bc67f4693a66e2482335c4652d1a455a259c71d2271108e24486ad0c0a115c2ef84230c921fec3ff930d10ba216440d84350d2619ac25983ef0aca090a390c72122712446234846f229240e424485e30066017cb3b48db86e61ba4aaa88da8c8f0f8c3234201840608042a18910931700440068190930f04b40cd817a92ff0114a7349758fee39824b7c36d05bd06761e087ef0fe249643d69247033a078a4a4c94901950b0e10c8a14805b00b4161495b8a4e25ba487c575121d25462bf95cc925b00f4215492180ba24823b8c56f0ee120ae144882a8d53) (ReplayFast.packedGroup 6 0x18cbeb861104aa0c5213cc2770c7a3ed4926961102820f8c2bc821901aa085432392bd0dc6136c36082f704aa27cc47e8a3913aa29341b9851d236509d67da924d01aa08541098387052d095612a833f134a279c1df83791355095647782ff11cd08fe0728fb501ca03542e585c30baa1be413c823f04aa18ac13a800107d60f0c381939b13863cbc44987f7281509e610a8a571302281c1de836d2ec6161c4aa87ef2e1627b492c86892fae3b3212ac0d50b86175437c823f04ea0fac12a42758dd227ca12ac18b079a58cc3f8925d2bb2129a11fc5d10b86084c886818b05720acc7c040e581ca035613e80d481cb24bc506898f050e039411f82750e56084c0c5894904aa0f74945808306aa09e47aa890712be29c213cc21504260d9c13c829884ab23cc0c583c107fa3d543f887ad04a909d6506828701ca08fc3b182132222062c15b82b91a0e28b448b85670a2d08fe13a85cb0baa169c11f8a4684eb1eec1a68219010627e2072c98f01ca09d41a2962311690d363ab8354868b1eec10c8013004203b213ac345126e263c1098a5704ea032475087b5110a4a1c93589f10dc60e04a8a427584ea0e044fa88b884eb295c2e185d5042627cc37c86e9221a421415b818a81cb28340728287131e172c2e18215042609d414c89f52f3e0d3449788d51196227c4df89f113be27a41cd8790869b24bc10982192e4e229c4d78355076e1b0c841427586ce24bc4b28a29116a02944a740e581ca283413a8a2e81cb0a1c4c78a0d125e0d3410c89ad076e08641d180e4876f032406996231185039600982130042039483b43a386aa08640098021056e0ae41d1908301cb03944fa885306ce292c49d43a38d86225c1b3975886ab08640098213004244440c582b701da42221a6c2130ec628cc888818b056e0ae4683434584320354506433f85fe062a143c27d07d6035414342f187d60a1e1f883ef12d659444ea427d8566062a139c58d04e509d6186818a84e715c49c8426f843a0cfa136c9a320f9097e08e89a3132509564278a70849f2994888423f8e06089638080008357559ca7d41a182e65bc20cfc53525f902267da8a24810b12f4291850480bf08b49c540579f4a3daa029c15525a100ee124979a806f018405d9458800300ec8bc8001229200dc22b9164806f00dc0008053007611d201cc3450db100de8b2805722fe00e48928037221e00ec8bc860b00be00048a486b910ae4ae484390b305964eb202bc03b22f200e4892860b00be00048a485df0d6a18bc425947322ad00e601d9179007218248ab4039807645e412780012292017c01d9179294a00ec8bc8001229200e401e803f210e434488782852a361db48c3917f00ae12ca02fc08500be40e2042c03b04fe45e202fc03b22f2022402f917f033e4494042918304b200ec8bc8f1d0eda17e40229545210e08fc13e913922ae22bcb3f946505da42ca0cfc03b04ce45e2042c03b22f209fc133827d20724494a1a913880bf00ec8bc827f04ce09f481c91252272015ea1a918322ae459401d91790002108c8a4405380a640e40009149007645e475e884d000245240299039007645e42ef827f05e1014e0009149007645e402b912500e20214029805f109a505c12a918280bf00048a4805f00ae44940388053280e434401e803b105a45e2029c05f00ae449401d9179050a443c14491390e3a461c02984db21a1017e01d917900ae44948b7805f05121c8202fd16f00be021401d91790d5a532c3904085807645e4042808984e6443a042c057224a01c401d91790002011413e83552272102c41584e680bf00ec8bc800122920104022908708b6443a02bc03b22f2099c8ab9165007645e400091490bbe206a029c03b22f200048a487fb25f500ee01d91250356015c02f8053207200048a485f3008a455c042916f08de067c8688089038a102c0598643230e01b430c946121664f048c1408980a640e4042916f08de015c02f803b011244920cfc053207202148b7846f00ae017c01d91252a02022689c826319d5021604490d12a020212044d16500a640e48ab80570076449400091492682201c95d94970912122c8bf983b210d021689c805f2a36068202fc053207200ec112912480af455c000885880a700048a4826d007644941328057227200048a4803b224a017c04490d1033e443c148805300ba0e8c2f18084833f01742f5825f0745022602b913900764494a8081aa810b51fc8bf405380764494132918300be015c89c803b224a0174029910f2a024344349942080bf015c89c916f007644948ab805f00a6443c2f9829104ca24848c1861928fe190c8bf891122c9017e8ab803b27de449202bc03b224a021402f87d31016015a042c00104da452202fd1570076449413493cc80af4d048ab405380ae00ee000914900a60a3481c826d000245240298287221e00ec02f90d100024524029828d207200cc1459139050e443c12c82152a12022485990ed123645941a6908680bf00048a48053051a40e41459139050e443c8b284590ab1014ea6490390002452402990d122ca116404291390ab2443c02f807509d5017e8b294c9010a44e481c827b00a64344000914908b21564887805f02522a4c96281c6810b532481c92ed21da016c000914908b2017c02990d1007a02143c392bb28c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc10185eb1229137ebc088e8882315942bf8417082610547819490872b3ef42cd43918aca4b34b0f80c9082226f20d7c395144613e449881af09be181c4b383911435137e49881af0bbe260c53d84f90723158c2f441af89be13e42bf81af14b2246453d8563072106be26f84f9126218ac32583eb0282164c48484bd02da27fc1b588770fde1fcc44387a70c9e06bc37d81730db519660eb936f2c5a120c07445938afe158c2c986591132184446f46598afe0e461bc83908c9713e44988a410ac617a44b685910bfe22ea315d6111261137e26f84f912620e5431581610afe105c20a961114b23de4a3189830a8e15840ea83f10fd6222c3a986892d55137e1fd8931072a18ac0b0961109be18be29396a68c57493454246118b2217fa305c52722e11826292939e82db05b4487873e8c0f164422a83f5254a584421484988bff15e40868203122a592c2f5c0d7042517a620b841503aa1604a4845df8b2210322e8c4c5030e055c8cb420181fe0802208c411082a17422eac411082a255c2e8897681ff041407f80288b27105c20a81d529210e562c989308723105c20a859b072a20dc1c8881e8b27164c2ea8a0e8ba715944dd92a2872b105c20a82df072a52422c9c3d526c21044209913d09b2453a2c4c0e9271113e626f8a2a89ef4a14aec440d87aa0fd420644df8b4e288c2c985e909f2137c2c494792c0e3ed42ef85eb0a2a105c20987010ba613dc1f8882511be258443683732bfd17ae4b896ed1201177e81094790822177c3ad8fa127d2452a2efca690bbe260a2f4c4f909be169ca3c893d128e247c2efc3f10ba513e626f85930b12169ca6a840502e6251c27c92b1111a4b04b4e892a8b27177c50745898b4e160c2c38947080a25ea26fc5df0bfe29042c985890bfe074c20985eb0a2a17a426f89768bd751e42ff8a5c8b2716242c181d329aa05cc2f584f90ada4ac4446859311ae5574b4e89ee8b1317fc2c44605af72231a2ffc1d30b4e15ac51185ff28f2105c20a85830bd217ac3f5851502e6222ca6a94fb12e117fe2d385df28f228ec52485150bd117ae20b84150b06209c27c45e9882e104c20a85830e0220ba2f2c8150f6a3d72042c6fb010916262d38a6c810b162404245418a82178e2798f2e8bbf177c2d745d38a2a174a2efc50d0a46175451142c382a20b0a2eec1831239175e21796448bab0fac2e9c41708261c04ad88583105110c6b5e96532d0a130c26286c108e209e421882728ba357643348881092f204424b45cb8b1a4e4a27cc41708261c0427c45c386f2008a2a0c1d5082e10542a087bf03f516de0fe957d0f7a1bec44896fd0b6b1f74b5545b387863f622d8d2590f7a1fbc4488fd90e32572a2acc0a70391152632f8eac8a770f0cb3987131fb1137e26f92b1111a53ea29cc5912b3908b61168639053d0b06160834a8a6b1bbc0314277a8e209da28ec51d240e111c90c451d88be114c8f745178aee03a42744505a4b2221c4a544ef882a105c3f544df8a7614e438084f689530f3c25444dd87be0384944426d8ae21d3212fc25f04d912ce0a88354894f186c36b446987d60f0cb1b856507fa1c6438f95670c9d118e1f1985488b758ac766443987be4d72142c2632085014e142897e8027004c02944298026246a213c0131265108e00988168833004c4a6440d80262612202c01312e50ede00986068747004c3a54355802616ca00ac01300290816009820486a7004c481434d802623fa1a2c01311e90cfe00988e0862b004c46e42f18026236216ec013119d0b0e00988c8856f004c4624287802622f213ec0130d3d09e600988b084ef004c3db4275802622b2139c013114109560098864847f004c3fe421780261a5a10ac0131369084e009872c82ab004c0aa418b80261c2a088c0130cb103a600985d681cb004c2e940d5802620c2044c0130851020e009840c80c7004c2024029802600a2010cb9b16e60bfc5c1401b8cae55c2009c0d50026062c1848a0c8027263c07280630042006c00980d5042e084c3bc88530a9208540c58a0d05fe27b44ec80258a3658da009c0e50036018c01080d5117203540c582b30026085c012983311aa0bc41fb857f02221a243a9888b24ba022439d401b80c6039406a801b1196085c109877910a603a200dc063131e020c00d8219821a5efa10ac215042618f47fa401b8036009419b85a70321020e4c780e500c615cc06a944303160acc39a823f01060e6c92581c3043108fe4c780e501aa062c1598735042a004c00d8213047e18f405797ad052d08fe4c780e500c61634a2182150026006c10982dd0535086610a801b04260a6414b863d27f6510a041c58d042a084c24c93592bde06ec14b402180c6263c072821913c6584404183e507ee050492680212bb6191c3ab86e301aa09545064021931e0394041924d00c6278c1fb80d504e60084bd6975881d324ec5264021843200849528013010603a492696110282278c1f280d5042a084c36186bd1f321b8c1a982970242274c12a89d480c7039406a85d10b86018c16180830cfe1d84109918122220ae40c540838106278a031c98f01ca035411f924d1f6a09d403183872eb1018e4c780e5249a58440a080d505e24a9410c86a5042a004c00d82950c7a02bc13b812104f21b0c35e8f99216a449c8c282f70dc6) (ReplayFast.packedGroup 6 0x44ea38fc52d0fe513465848b0709a22b1238dcab915522adc268c4ab10090da61f583690afe572c44987f707fa008ca994431a29a45742228453227e011c81641138b1e10c4109811309a111de2c784ed097a52744258527108a10fc9cf96bd02fe3c8478f917122b210d440392bb109e1c6c8c486d72706186c2ba855f0906109c3fd842f08ed1c6e0cb871f0e3644ec8bd81b9036e0e14145903b21a60964893802f2649213e21f85d9085a452c9e98875207606d4869484d808e4c6a425c595107910d621b9341086a0194893860f216a54dc8c248459fc6459a421cafb11522c9a22fc84308be1114776445fa2a2117c8154843a27a450c2299028907b0e1c1a1966090630e049ed482f961e2c0c563882d87d249ca415d56b07d211ae1f68af886d32b5c1b48b02844f413c13291b080630ca415985d9046e444411389290062452c235903a90530e1c1a1912e903b3f8c8ad481987be492a3c1c5810f051b6e98c850a8db322741a1c34306f20db45c8434397360dcc6d340e381c615e439581d7097a3cec1a1850d26de120cb5e88150ff6084c21cc51f15210eae28f8aa08687038c0b684bd161e16543fe83ab0b1e10e42b18acd0686205221cc3eb1e2a207442081730fee55acbb18ac483e70c9c2e393d881c7038c79d81f3067b10e495641f381c6052e45298190db5038e07183df0aee3cec292833d255a05849cd85fb03e6036c3fd881927021b640a5960b0f41206679d83df0aee05840f980db0ff64e6c29294cd10321bbc213814b10c201e219ec5250aee16543b1981907be45c47da924b0282147c54c8a9d067a2a9a40cc3df02be533440c46db8afe166c42087f7161e11a458d4439ab764e6a071c8290a1a03c4c0c84bd1f6a10e413080e30df61b6a130c93916460984582482987be20a40398254905312f4b5e40e382e6038c9658ac92c6e2b42413c3eb104b0fbc6bc40e381b6038a28ec51d13310986374826081c7038c10945478a8e031a410d3191039207e26186e0903b5af4285850d0df624e217dc0e304560b4a04ac3810452025417d481b90821fdc93947fb830a1fea40cc1f30f43036c3d048178cf24a22281c1850a0520562c793a0900b1674401c413106d1ffe29285b48ffb3e6432386790ecd1d1e1d396b309950d4676486790eb21d1c1d382d12ab602dc1a897288a0f57c4a2083f3054e075cb0888f9036e070ca9c85068ff705fc01447f98a5a00a421396168fe74e340c296528fa30b3c16985ed2a9d0eae1d583df023209521d5cf3b07551f0e114928105a61cf4a8945ad86ae16b23dfc37906da2e623ddc7ad0fe25d8a275c4eb05ed1edec408db68f43038c01442c3a582362a0aed61102ba0b0c952479f82f61e463d0800a8f1f159c2b18c4a8df301dc37c478b86721ca2339c67b0ce6018a3c3c5631c551dde1e381e48ee716344fe476f87be5e9a389c7130b711db62b2859d256a57623b5c7ad24a91d460ae80e330c90ec611483b08e9708a43d9473b827e00a20d7c7610b5500de0d780368e6b06bc435472d835e1dca005c1af00151c860d7876a8b7306bc2dc471d835e211238cc1af10411c560d788428e2706bc3bb425f835e1dba08ec25f02391c4631e86c88e172ccc70446f9aa920642362d2c11b411af62b38c568d5b0f5482046a98dd221ea161c0db05851a7e3718f8c8d2f0de416f401b8aca09ac00d92f08d271d1c33c96cb0dda09e41a686310d8919fe2ce88410fee5d8a335d2590c971fbc41b887907fa161438f97ec80af08e4aab80568c574b643f744f9ae3a13e476646058ada1eac43c90171d5917ae2ca964e8a833f0c7b044f9835e1ba4030972b250e550c441812d02921e040bd8ea128a21e7a26fc7ab106e21e4750968f0b39105e0528124882b108c28041af835e13e42b381d3082e10542bf949109be15045118417082a13e40d796471116137c79786fb0f725c740b995fb0afe159c76680f10d12074ca4885d58a1a5e5a26fc5d509be17ac7bc89668bd7137c27c81af0ace105c20a9647107253e4302897a8bab23ec27c857f035e159c20b841503a6147ca4844ef8df65e5a26fc4f90afe06bc2b38417082a591c0e994910fe2222c50783c107d6193c38c83fc899f0f5c19f4497892e1ec2209c4bd2f1d08263888736835f06bc27c41dd8b22084c10441af835e24c2009c4bd2d7a061476a858f0a0206d400984731d2a07742418ee9099d10467f1859c872317bc2f68646835f0e440d7850d0afe1044209851f123229ec2b1960714b24e6c95684bd082e10547da92cd14124e040c9836d273a260c0ea96151fb1104e92681af0a3e0e44208850d0826237c26f9610882706bc28f84bd0afe14340ea83f11212158c277888b08251046208851f0a22493448644118a222a121c8c1af08220e42166c2cd03dd0e4628883908a83105c20a81d5103a150221cc57708710e4628f890d072229b22a0c3f10a811046208857f0aca105c20a81ef259a587c9cd839b0776032437196390e6e21e440f81d50ba910460d7851f082117a644585b58ea21d4c37d86890b69137e2c884bd02d60eac99882130a710eae2c884bd0aee075c1019261122a084c1d594188827271c3a84411921222642bf8565082e104c20a8f03103e21e4aec84de835f13e420881ae8bbf0f7caca45938b22)) (q (ReplayFast.packedGroup 6 0x183c74e911884431c14002838304b222947f1881d205a12f443290ad00b213b427e84ff00024534309914d215a3c24a1b84a3087a194440687d50f9e5b3488c405d800a0fd41e9840308aa00141fa87c9000a0f4c22a859107ea12640c396b300ba0e8c0ec837d086a165411582cf0092013476d875e80bb164400283f50932061c3a386250c0e08bc02e80a3052a088202ec0050c4a181c117859107ea12640c387472d66017412b828b044212f430442219fc610c4421405d800a18943038f7908aa0eb41e9859107ea12640ec81870e8e08ac155837d0536017431d86350442018c3a082d3009a14943ef47418e7a1d0440f84ff12c5017627688a51fc62074816911909fe017400088b1229a185424d843d117a4582192c27f04ca471a124cf0d054e0a0c1248eb927161e84192823e8c1f183c21e88bda77e248245dc7fb043d17d62fa836290cf4be49b882ce90c322c425a41f387060a7208dc3d3251e5104af882a707e610d42c7811b0d3a225496b850b037a140208dc11b07a64a3c2c795f1054e0fcc21a875f0e5623e428382630e82157c24d889525ae07cc0bf850a84c70a9c1e982628dbb163c45d811b25a6142c36e886710c22252177c58f07e60a9c1e9869d2d564d9c44a82ef0aaa046c1dc92d310c21b7428548bb8b1e4d9c22486a12f2a4f942854861a5a621842854805897a20149cf48b982aa07421a5c34b059d22c639588b0916b5ba442a48b18aea4dba456c4bd1d9d229e2f6973491430eb409f84ca913f149442547dd8c361f7244ec52522b5226e2c783d31ef21c7c35f96ac91330fd47bc83890805225e2df916c911b1abc8b047058a4a217a01ec58f111a01d4039870510ba4d7c01e488d90c64e34310885c91031a9c94048758a4a12f443a848104560104023804305b20b4a43ec06f2b3921d6983886490db1944b66486b98324a8c60544c385aa130c33e48658b1e128c98c85cd0a15218e96a803c90bf163c25184a10fba1204af1403d853a00f414b485d853a0a5c2f9918c90b33a846d84311a29a4464188916085b30b6427448578536618496a48098b1e12842419756900b226c27247c98b1e12640c3827284f71314265843484c74aac40282d0844f089c13d82628f375b5426995a88e0b01d4036829c88ab115400246df8b765222363c0c1094118de2f092270d5e48b22f0c6ab0d6a48a20edc1db0f91156eaa882d28aaf08a4a8992808a7315942b18bc28a071a1c979426384c64112275c6510d45130e16a85f9059d10d62ab86df07710bbe2ad96aa84e315942b18d9c84a35a7c12893988443130c36f957900c5087e29696bc82970d0c1c390a8800b001458740e7a4b25c72071c4af115100c62ba895a801311c40238478800b001401880090a060a9c276869d01c610fc8ac86cd094610d431e88070c6e4b74a66821f04e9038e01880e300120014281869d01ce19e415383d91e9a052c293858f097a059c9b184e281cf0a9c1ec94d105a24e3c36387e109d500c6004850301de038c00480050a06211416d82a722b213b421f8f1f086a20243cb80e70062163c25e852526ca5052018c4ed087e3c7c8ac8435101a1e343ea880725ba0a9c16d83d9006252d4177912704423f14a3f917a80631a84276843f22b210d440392dd0e0a09f40188958843f0ca4159802b046a5a64888903b04e2087a073c3d905a20b549c7823501ce42d405c806501f1140e004859531065272002c0050a4e001429280090a0603bc0a545038b2a0024c418005293a14944224005801217840b3800512b212f437d879b1e3e038c11783d90b1e140c29c83f910ae1c7c34c88670dae52d427292f9286d215ebb683688f370014be18008800b17840cb8009065213b4a4e8845087e163c8ac84bd02ce03bcbbf959d1daa434c0b98435100e5f943cd858107d2491c00292590782192c58d45e1801217848b888a512b210fc25e96bd22b250948939341100e203496e878d044218de1c5913b2f9a2a6a2f0c0092f8612f400484ed0b2a1d9c422843f273e5af48ac8435284a201c406912725ba1e34110838b10ae44ea110c3290566096411491111252088431b914b0bc240ec7c2917a90af098cb82484b810250e4089482f87b2503229cc1830a710d169229365068920a62bf867e88ef15942b38c40875731f40a38b5086d315fcc1a403d8be618fa004c0e308ee0024007803d2c5e2b2201ec59508ee002429280e3001e12f4b5e803d0ec6163c28086fb0fe60da405582618c7a3a52007c525097a3b543f986d9070e0d0c41481130756003c217847308e244a4bab86c3134500f633c857507c21d3437886eb04c100260718009007a08bc5648b05156a214c2c08f510b362a7432ac8370c93149c209403d81c608bc01e80090afe166c42087f7105d00f601e84770cf20f842ba874d0de21bac286858f2b3a0024071826184f2163c251884b00e64e3201ec50d01c60024c0f857f09a2146c59489bf1595002642b84770d4a098439886790aea0f843a686f10dd609e42ee86d910520e1c1a184db09ae44ac8999135218a44a43248441091200f4004865484c3215c25e80e30b2a1d8cc0f87f30a4e4e7437d826090af14342c788a503065672429c51b1639213e31c86c890970f8433c869d14be4a24251880580964d5a3f9c3870686) (q (ReplayFast.packedGroup 6 0x214459097ab094644b489886bf2602176c899400f802e1654009807d015a1d8c231800e815b004c590407da89a005c2ca858f0ece5eac250848304261494004401780261654a4e801700fa02043b183dd015a22942bf822f0b3620dc563850515ed02b62bc964b26ba5c7c057407d802e004cbf1807d01e22294bf885632cda5f3c235407d802e0e1c1a1801300fa437cbf1814b03ee02b4452822f25e20b9c57b40ad8b2a0d0c1c380130ec63bec051c3e3013f15e4b25935d25ea22c203ed7e302e62294bf885631055005ea4e858f0b2a01f400b80810ec60f740518119015e0114021809f0931005e03e81d9293a004c1a18387002e1b0c7e680ad01d61b6483d9133091a5fc2056c58f0c8e22c42aa84a70a15005e056811900fa163c00980171d3a4f0a056c07d0147163c101407da93a16540c3807d04e6028c0408763108e011c45684fb1e09028ebb686d880fb0624a4e858f0b2a01f40408763015e211c02283dd24c2027e1d28f7080fb52740c4801300fa5eac00b407da5aa1a642514017870e335414c829d008a02ba009c0050026567c00280170026027c2ca807d0d3a046c9b3409f800a005c009807d2d020bba00bc017002600142ca875f0a0e0f4c947809f04c661bc08d409f800a004c9b384490d42547448e4017800a004c9608625002e01f6065969521c9005e39584bd07e60a9c1e986dd0771004e002807d013e3b6400b800507a601f42c796070a4e3de425e80ad043e4e7c38f81850026187c36b84e5286e4be43cd4017897a01f42938005002e027c05083832ea2028c0588167076102c61f284bd00fa149c0028017013e02847bc857f2ec2581c117976d04a2167407888390f06497408f409f8b1e001403e96070a4e005c04f80c506fe5334040887d012e02c4265802911362024afb40c5800a01f400b80ad0a4e5d8425e821f030a004c44d9437100902b6002807d1ef215fcb03822f0a4e02b42098ac6815b20dcbb6859c813f001400b807d0a4e12f41c180a1013e554c0b386c3105d027e03e8527097a001400b80a1013e028e055863d03e502862c79840813f001403e8f790afe149cb03822f09a2031404f80f1158e5db43c1409f800a01f41c1809f1ef215fcb03822f0a4e1c6c9618ac7074e104c3d58777291e03240a080a080fb001400b8257014601f47b99761097a507457b8b1b0aca02b42868815087102b606280ad158d095e03e9753000909462bf859d0a0620e492e825081ab0b8c8e1407d84ae028c25e8005002e0f4c2c7808100fa149442a939f10fa4e3435f86c10d321a54b568471286e035496884e480fb5a8c05a822906fa01f405780712f560a62110d25d0441095e0518005002e020412e852504ad09761fa80b504520df403e8277031202ba12bc4bd0102212c08986c104ad0946580960d15e9047e562960d15a1028e0518005002e5d8458d8565023e06d6452962f158d047e2bf859b10724974581960d1635028e00283d3113200141fa83d3080600142c8840d018a08bc08f92f10d1200142c896e307ea06d429280a2836b00141fa85912dc61f2411580170d4a0fecbb681b505160a24c1e41b584b21a941598310823f164400283f52dc6143445280a38f92028c2178472815b59b497880f10d0d025e022807d80861a9cb4c4017815a01f400b85272d06025c422912704ba099c8bd4097802e047a03ec0ad002e00142ca8527283a1d7c2ba895b023e025c42a825d00fa094425c81b5296622b203ec3d307fe0dfc03e40a1839657dc3fd40978c8a3f8c14d407d9cee01f404b80a1037209ec10f425d815a14b42c7801726ea0974b4d850084bb1554b55405d80320fc402e40ad802e507425e80ad002e00141e984ed023e449c422843f0a4a21549cf915922e24cf4403880d25761e34155834f080e09741fa96a0869f0e2411a8237069e52ac9f890d32076119c8bd42ab887e44442e78a65294211b48a540ad802e5074056429ba2ba099c88c40ad802e00142ca875f097a15d408f80ad07fe0a6c292939f071258d41d7867b115e3fc2056c4bd0b1e0aac292939f04ba21f4056425dad3e097430d952e8557191405a969e8537191405a807c84af4d947a240ad9e8a02b2110d5a50ed5047e56f8ad515ba038e2b180e2818b0fbc57b403d8d1e29fa00bc017000a556c01e405d8f06006201ec05d000a0f4c00b80c510aa00f2062d4812dd1017600b803d0b1e10fc12c84bd0a4a21542809425216a4564975912680b71cbcb81403d802e211200ccacf11522b0a00bc05d000a0f4c02d8221002e01d4b56811f10ce4b5420d88d1018a1714458867c802f005c002822100ba01b41e98867023e0314b56841b0b1e21849c6401780b60a7401e863500ba08842c7801909a6016c0028257002e1fe402e88b50441095e1e996ad270e4e3201ec05d0442016c01e42218442095ca2284a284af1c147f18256851f4b7c7a682d084af42b488c82e115ed0886002805b07a6100c11083a90946188412b4221800a0f4c02d84030752088414e863504af163c2519437263213aa110c58f00b63f8c7848221286e4c6443684a284432174251405b80ba00141e9805b051e088403688668443016c2c79437094221d442f405b800a0e0c02e82212dd221542c796e909da3f8c81690e300b64f0c8a685cd22c2) (ReplayFast.packedGroup 6 0x4cc2bf8407077e2b9a004c51f0a4a00240154467800a12bc255813308ce11546f3446780262bfc17f8af088ab043438242638ac6001425784ab0b1e04cc22a846708d62e1c5ac83e70b02098c5dd83c30c9612f47b2850d2c6d098e1f38b5908e2143420987ef04c649ccc408b9488e30f9c3e5446d910e16d2235c4552c5e2d52233cbb92c5e2d8222ac563000a12ac0998455086e2e7222ac013152a0bfc54b443787d6163c08684a309422084344848304264bc404e850d08e60134092440d8aca103221acb5b190a5fbc66083e7081910c61df840688370f0c1e08c50881b0f0c203c51f0d2d0ffe2b383c105bd0dd62c0888b0f7220e479795fb2e3a3b342cd86fb0d1205cc07885d486d316440868337286e24540c380dd0b250bae1e6866905d502862ca80a085df0fc417740a18ec6149420d402b8b1e04342508483263210fc90b96850142084c8e2802b013a38dc83841338266375a19fc3e30af2075c02d833f04ab0f8cb168255094509c62c786da8267001409984ab0ac609c21a7c51f04ad0bbe2c79259110e07f40fd80f102e6128c98c86890eaa142a138cdd50afe09c428f829d07de0fc4640429d8b3620dc44387fe84e358bc5ab4257acda07ce17792f08267375c587810d1736158c2518689104a044628f92f0815f0f740888748803b163c25193190846142a002c133069e007427680af04e2095c0f9829d07d216042ce88410fee21dc00284691aed0a6e2348d9c800b16042ce88410fee0fa400284690536349a002cf6700090aae32f978c853b09c46428c8d07d615fc1e1859d0eda20e44208c6924ba1fdc00280e12f1a21dc1fe865718fa0dd4b2d8c5e84af2e3c5a8857f06d2167441c884124ba1fdc29d41f384e207cc12b858107d2167441b883910820da492c87ad24ba1fdc0fd82ab0a76306212bc29d191907ce2038b50803b095c1a78133081a07cc2b1816d0a3e00746b841f3881a095c1a783ff07d21604099859d2fbe20ec42080f10f4e1fdc43b84310a3e0de40f983bf1a2e0014070873f028206cc03d8124886305b412b441b8a3e45c2206c257069e04cc5c48563105205b45c042578266095c2b385631825095e2768133069e0ffc1f484070b02167441b8839108249643d687f703f621dc1558c0b03e60efc12b8bf8880f0fa42c08b8911da2cec2b1859d2fbe20dc41c884124b21eb43fb81fb249261d4011812d00c2261c01a80cd0f210ffe1a78133015e32145a8856307d615fc2ce88410fee21dc63e85c302da2f4a1d8d26b0da23a8475680d1019a19743328712869f04cc0578c8107e215fc6c485630b3a20dc92c81fb02e60d3a1d4c57f0ac616741f8883724b20ea40fd43af9a3662046b743a982e60fc42b1834f8dee1bec97986890f0603c4b1842ab878249240cd8fd8826704cc05782ab069e0ebc1d497ee875f0ea42b1856717ba147c0b6801d19250ea628f850511d50d3e15580af0afe167441b834f0a0a15fc2ce88410fee11a4654434f85560f9c099857f0b3a0bfc41b834f0a0a02bc2bf859d10821fdc43b857f0b3a21043fb883b0efa07fc34485950a3e0de42e18bd7074605b463543a38cf21ff434f86c8869f15fc2ce88410fee22a41a2c5c312450aae09980af0afe0aac2b18cad07da147c2cf883724b2221c766875305df03c44db42ab85de0aaa19fc699067e022435f8646862309e425142ab815e3272099c13307ce02bc5aa83110ace158c29c8b4502da2e5c1559272862302bc5aa82ef8b0216740bdc505106d04ce05784ed0afe2eac5ab856307de4bcc37b81d50b3a1e0c3448837107203c407a9259276a07ec23e87eb0daa04cc0bd87a309750b9607884a2855716043f787f524b2204c0fd859f02e6146c42a8bb484cf034412ec12d006d07de0fb8ccc80171e74005422187b2552c133822083bb04a48b09445223102be0ee825d015e0aac58083c307d607cc54b42ab815e004c139825c853b0fac0fb426784520e2a057c25d021a0774057981f04cd09ee17381fe84bb35e458781dd2fd204341f789b725e507760ee825d04f6004c1f58ae3152e0a6e1df81f284f716442ff8b830a3e234c60641dd83ba0974009827385fe2b9a0eec10d0b2217fc12e81dd04e609ec14cc2ff17f909ce139827785fe2ce20eec10d0b2217fc12e827704f60a6433c83e703e60c0c1de8c1b17d2596c1148eeb01be03640ee4299860e248a13dc3e7078207ca13bcb3f04e7159c133c9b703fd098e17f8b7684bb35e458785910bfe098c12e851f0b3e20e43d6821f1bad098e12e8bab16ea158c2bf859d10721eb47ae8b410c222a7212ec005023e043412b8c29070e0d0c2b390b905ca262212bd8810bd5094600787f2843f4a0c6144201af02607a0fbc3c303e7147c1bc953a82d302c43f9414b8fc616e208fd59b0009046e093812b021202ca08cc0e52501044e0728126816316442e880b101ba035c07f8213040502c62c885d10162080410980ff002d0316344865881630f6c0b481ea8013043408997ab001102be7618337074e061c0c483552bee162203ec0ef0fe501967ae8ae2802f49841d385471229003e00b8065116a003c2ca93452939019600780170b1e1654a4e8763113e1b0436186310689003e00b8013001e22d466a8259070e0d0c895843f09da052c03284371016)))) (q (q (ReplayFast.packedGroup 6 0x44b438b915c83bb0f245ea41d985c207720d0d16105c644620bdcb6319362a345f240d596fa57645e640738cbe198c5bf40638cbe198c63d402b8cbe198c6a24019800a00643ac83d70e5600ac2868575257a1d2432b866f0cea1bac26780cb26de09e43ee86cc8057001400c802b00c612ac6bd875902f65d243ac85630afe0fbc2cd92f110721a243d686cb0d9a19e433784cf0c3a1a1c078966d18e23d745ed4063803200143ac817b000a00643ac83d70aea1d2437592bd0cde5b2403980630026167c41c87ad106e1cac2b194870df6163c02e93c3307207641fa818726de0c9c241950e80c71d641eb8575257a1d2433786750dd6018c2b183ef25e21a24366962d0c66597c06a4073800a00643ac807302f715e47cc8fd328c501ce00280190b3e01cc41b4169924e2a344e54073ae921d641eb92250aea5b243a484db21b201741d58bd2803300ac2b180190a1a12f4027807307de271c37b40738a3e146c5c3404f895612bc28f8bb8803300ac0398fe30b3e20dc002804f02d2158c303801882d3167c41c87ad00260a6a027c02b00e63f8c0098563000a22a40b485630c0e013a0b4c0eb02d241fa039c02b00e612ac2578de680e7158c00297b900e6360c0418ca6813f248c7ae8d42810715fc0bd859a80e7158cbdc88a9075231fa02dd377231900ae00283d700561d6402d850d0aea12f495e939f0cde108c04180658c621b3202dc05b0b1e158c032857f0b3620dc443953500ba1a2456184a32d564e34a43855500e65bc2032c0050ac600ac02d9761067e15fc2cd8837107201743d6806507de027a032c57f0539016e00297b90026016cbdc80130c0e158c2bf859b106e20e444387ad086e019204fcc691eba2f4a015c563000a00ac009857f013e12bc5528aff0a3e0fbc2cd825710722b3c3d686070535027e2b1857f0b3a20dc02e802b002600141eb81a1086a075c04f41a18056004c00282b100b7143402d405d910e49642c788692e3a3cbc2aa81a0809f15fc2ce88370033221c00c953530521a2437d857f0b3a20dc92c805d003203c4027971c856300ac00980050c0e03ac1a4816905610d260158013000a181c2b1857f0b3a20e43d688a905350ac6292908085372aec7ae8af080b712f49cf88550aea0f5c39581d907ea061c458805b09060ac410983b9085e0094bce834909c100ae00297b9053612bc235850d10be03c401583ef07e2322a015c50d0a3e00aa235c4af0afe5ee42b1859b106e221c1778c8b086f0fbc3ff429b8ac60a6a21ac5630afe167441c87ad086a22a4634854117a510d663c8f5d17c50a6e2bf859d106e0bbc00297b918fe15fc2ce883705de5ee44548ca680cb01945574169a92a2aba099c3ef16a100962ba85d6803b12bc5524005886e05a4099801d000a009428f857f086a0a6c2b28df085373c5442087f702f60a6a012cbc3004a2ed221bc169000a04cc00e857f2c5e10d20b4c133003a10dc00285950ec605a455084638a3e58dc5974455833622fa21bc437000a04cc00e88f10cda314221bc01d173d06762b3819c882b1adc2f043bb8cee213a1a5c3d92b8d0d161f0881683e3004c58a411f8bce24b2007d441054e0fcc87283d3069500261f481f0800b001408f872b003a04cc004800f03ae15e41f1833f2f12004cb6b400f8a3e003c1a2858111a6304c1dd80f103fa496417f87ef180621dcc408c1e8777147c469857504aa0e8c17f8c0287470f8433c874c84ab1bac37883108013001408f8133003a003c0048b89176a2d6c28d8aa104a20cfc5a242518ace1f2a08fc133003a076439582510af20f8c08f86112f3109465cf88f118590016002801d001202840998fe30b1e165412883a303ae15e41f184bd04aa016c3b393771f32576c340841509b6038439f43a3801e0e8c65f8c4f0b02159c1e08406874712c41838d9084a3001400e80090142147c7f181330c220de412884b10a7a313a128c8f1188502865da84b117810026099801d001202842c783a30af20f8c128801308c64a9436394c284a304cc00e80a10012094419f83a3ac5e0d164788bdc84c71a3c08842518b2a1d9c077883c801f0f9c1f48c8480130284131800904a2003c0774263803a115400997f081430074050962f16b50286099801d1712028400982ff16f1028630884370ace2d12015cb610b0216da00ec005095604cc131802b068a00742b1851f01420fac1d18581081a166c0bd8d94874758dc65c40a18a3e158c1f580a10b02101c2cd83bf074605ec68e43a386f2147c2c0859b10761df420383c10b2a04440bd868907463042050c3790a3e158c2ca88f117b615fc0888f15080e1a2441d83bf0efa0e8c638401d84c60284099802b07d6098c2b1851f003a004c2bf84070b360efc41b82ef15810076131813306f2147c1a2856308d61604b36956b080e166c0788173077620eca1b84a304e200743be86bf0df61c943a6446b84c604cc015856311e20444344825517ad0d160998005095e098c2b1851f1e2a21043fb834488cf0f9c1f48c8a8057098c00284ab02661654233802b0ec6129c0b4800924da12ac93b856308d5129e2b1801307d65f24235c57f080d00ae1318563000a12ac099802b08d6004c57588a507d615fc1bc83bf05bd11ae30888f1185500ae2338263026600241f580130ac6) (q (ReplayFast.packedGroup 6 0xf5400283f3106e4b6415680130aee530a0b6c04f02da06d62bf8563036a166a0b6c04f002620e43d69839009e004c253804f000a5c8414e404f809e158c3a7404f86a621043fb883924ba013c1fa828907d621dc647816d095e07a20b6c16d07d6158c0fb82ab19510d4e02783f50512001442087f707d621dc647810f0b1e1a74aeb943b2c5a120c1a9404f809e0fd464e446b8202041c01443f588d60a241fa81e888d70a24027846a868b03841a2446b8b2a06a419f876283533ed43f941a3861a2ff20cec3c1035206747ec87ab034625720d4d249078206740d48fd885130924027828908d6129c25c446b840a20e43d6982b06f211aa254cbfb061a3092144c04f0492001414485950ece20f426780ef0951133e41c82058afe158c10244a98b2a20f42b1925d195208845ec82ab17c50a262ca85630ece20f425c80ef051244ec41b92591d9a58ac254428985120e2a25cc5810ac6056a144c8371072496444387ad2e3a2504afd828b051245ec81d86af0332248cb5f8dfc840b3d84102859a894f20e43d6851f043e0de425344a9906e20e492c87ad2e3a066c0f083791851129e2c085630b3620e442087ad0fee087c0118723077e2ff2235c51f0afe158c2cd883910821eb43fb982b07d60ff429e83bf17a10dbe20e836f1725013e002804f08d611b61f9901102da0e248cd843688d71654002804f04921ab2197c3f3257e566c3af42498756001200dc2a7065e006c1f99011257e0f5426e82490d7e225221bc3d5304a4dac1aa432f81c2003a193c3d51f6a60949b5838923360d52027c32f000a0c9c0278bd70afe32a421a8ca70a8231b221ac72b0afe0fcc1e982a71ea210d4647404f809e0c9c1fa8922809f0c9c0278004886b5c54211d54928aa195c33d80cb24f652d40728107107d013e1f9804f106e20e496c87ad054e3d746a183f5895e0ea2027c5810ac6166c2ce962f009d0ec6b908be48757043c1ccc69d09450d5e1e7856309bd0a96b9583cf16de074c28f85630b0221bc41b88390f5a497475081e324d63ab4066848702861b9432e94910fd212ec152831f07e21f9a1a7c65f09510cbe39880050b2a0c9c3af959f2ac60f4439886832302197c33485c12e56301a193c00505d709c41f9810f0d3a5904174c12702520104076427187e60a9cb0e4263af722d4212bc6632ad104461f681fd03f603c40b984a3286e108c1384065879a19a47ae80d30f561ec4b5b87e70fb60cba00dc3d501c21de4ad39864803309e40324005800a00645894005803235f400297b90036006408885610ace095c65f8bdd1f720c0463942578036006412b8bc1116e58bc4488bb50142568a12bc01b003237bc45b889110265f2c0eec4b12c5e3782088c3ef000a5ee400d8019022232fc1318b5a8223006c00c8111178222dc44887bd10260772088c01b00320fbc1318dee818b0d9c394401b803235f400d800500320314088825522ce165c8b883571be109562b38c2c82231d646f840c5af7232845cf851f07de5f6497880f10d1250ec6f883d70eb209543a4401b800a00645cf97b9194215941f7801b2c5e15dc034851f28c60314978401b8aca0dd492e81d507de15fc276851f022221bcb0697d91d6e55ac34482e9102603c437e8175276a11f43f584bb063e0e641e78c2c8033006c12b8019064e2c041758a96864f006c12b801907de0c9c58d401b8036001412b80192f72158c63f83f1064e0d3a0eec58107da07f40fd859b01e205cc4e4401b800a095c00d84ab00325ee41f7856303ba0c9e2bf83cd2bb219a443c826b110e14342da425784ae004c5734257800a0c9c00d80192f72158c63f83f104ae0d3e1a78b8e84af158c1f8837513b60eacbc0825687570fc41a78b3a864f006c00c80050956158c19397b903bb0eac0ee962f0a3e2eea1d5c08319510c9e193856307de095ebdc82570a1a5c3c1a4c4bd1029095e12b8c6c864f5e0419397b90a1a0fbc2bf851f06920eac59a434989560d24b178b428757276c2f443498ac6276c1ba43278afe158c2cd883913b65ee42b1808317ad0ac634482e51d99077628f8b628037077400d8013003215fc68c83270eda147c5c741dd8ac60ac40ee43278562456a14ec01305390ac6158800507aa006c00981d70b1e15dc292924b298601a424184d48563006c0098019053b2c6c5598b6f15cd081628f8b608037001400d83a900a5006e2b1801b0a1a07762bf83ef0b3a11b441b401b913a006a0bdc2ef106d006e00d916682d319dca3b401b8ac6001400d857f0b3a20dc0b497b9064d05a628684128037001400c81690036014ebdc8c7e8037001400c829d02d2158ca4383ef25e21bec344805300360b94b1682052159014e17280812c5a163c1e881a1215a014ca0e810306fa026c9e1967d0051006e00d97b902f5006e2b183ef25e21a24bdc83ef03ba006cb1696e5034105a61a48d8502d23ed42cf883724b25c7476680610ac60fc49788eb70c1a20e492e87ad170605d44e783b1181905a66c2859f107249740b497812bb234620b4c59f106e4964b8e8ecd00c2158c1f892f11d6e183441c925d0f5a2e0c435816902ea0ec415843498ac60fb43c181d985ca1a2407881d883e7158c1f681f30f050c9e28d851f16b107761e781dc85632e3c5468d76853b459c00c86248537) (ReplayFast.packedGroup 6 0xd9c22a8b35079e1524683887f01921f94955800f059e10d45a94455a5322cfa21ac21b005a1ba494e44318ab60eb42fa43f5825a1cd2039c3f5086210d45e58aa7178656bc3418073087110d654d843107ea10d45d78bab2b5e197c3418438886b10c421a83f488731d848c04435861a2e8cad78b72886307a41fa4407ae3a097476643f595362e941fa8b9b17460c1caae8b8287eb2e7c203876107e9101e5aa8ba70ad22e845d288f7167e2e6c32f82ab1a0e21e479b80d124b25c747668179006d0fd62d48ba2876305dc65043af8aca5e321d4c57f0f561eb43da888710722214afd97330b390cbec408d5a854b0284715420984120a92161c2ad00510a96002801b1bd50a766a38f5d186d092608684a280330f5c2ba96090e9219d433786eb003202220eec4af03ba15020ffcd511666353a0eec6632ad9009e1b98b048037006c2b182c3004d06761d6839f06bd009e013801b000a158c15281dd1a7d009e124801b0ac6001414e82c3162a6204acd85631bea12bc0ff88a90d1235fc0138c2f033a328a14ec01b000a0a742b182c2853b0a7458a42a58fea204c3a7429d87d615fc478840d2f02315a124c01b0ac6001414e82c3054a2c542b188f1049230841df959b1a610a7600d8563000a0a74161c5130e0224e214ec3eb0afe0a74152c563077a092214ec40d1b9d09c65748f5d1569097e1a98b148067576455e401b803600cc104c00506a500ce0028b148037082400d8563000a15fc01982a503d212bc12f85130b3220dc443829c84bf0b0c18097811a9500ce104801b2f7215fc00281e91ec220dc41c883b24b2203c3d38353095e158c45483d5000a16546bf934906ce0cbc65184af0ac622a42bf8ecd2e3a287c69f806102ea198cc2c8df7254a58440648141092a124c28f847f036603e4019825f0f290826138820900365ee4289857d0ac6166c41b88871bba0a7645b92c11af109c6104801b0ac600142bf82711c2630ec25785410b3a22a46a588391b161eb41fb810b0bfa0b1c153900f0aa20bcc37c8db684e35ee4104c0050afe006c2b18271133a32742b1899d0a26166c41c925d0412329c2a08549095e22a46368ca9086a31fa138cdd90afe147c65185630b3620dc44383f12cda57ec6fa8c2f01e21a2425788a90a8235fc9b38d3e84ab080c7438122843f1a64366415b82165bec163401b843e4b04002815b043e0a9400d810b0bfa0b1c2a19463255e04d41aa806f0251006e1f98ec90036158c2bf82550a26166c41c925d0ac6267465495d918d909562bf829d107249741f98ec9003609c210fc005043e1c1c12a421f8ac6001410f857f0a3e166c41b88871bb22674b4e8c80843f056c00297b9043e0d4e3838224843f15fc10f829d8ac6166c5db843703ef04240fb421f843e20da138cdf72bb234fa10fc70700025a942828ca282b7056c002821f18525ee42bf856304e230bc289899d0b362f4441c925d2bb20ec210fc15b000a0a741a985630afe147c2cd88390f5a20dc443810b07ee376410f9743258d0d4ebdc829d82b6001414e82a58ac637644ce8c9c853b0a744be88390f5a3d742b1899d04e231b214ec0052e4215fc16d856304e2147c2cd88390f5a3d7463a82a51ac908264ce8bd682b7158c002829d02b6158c00282090afe147c2cd88371072221c3d68f5d0ac6403cba483532d3a0eba1a9cf5d0ac6403cba487b71a9508262b1857f0a3e3d442cd8837110e08246ec96c91b55056e2b1800502b60a762bf851f0b3620dc4438c0d2d3a30ba0adc0050e0e056c12ac2252f7237620adc57f0ac6147c2cd88371072221c0ad8209adda07ceb4e8c7e82b735fc6fb8ca313b607ca051c701290d0016002804f173d02861e183eb0afe58dc234864b0fe2221c92e82090c9d001605080050026056c0eb804f0146118a002c0050a52056c12a959b009e328402780a106f234f41df872300ba1fba12ac04f014215fc1f5840d1be10286050804f1bad06761e085670b020fa40ce859b05be1154ab541a9896237fa0adc04f014209542bf815b10821fdc0d441dd86f20efc39141a99bae170c61640a18352013c55081a9009e0a7400283f30b2a02841a98b448143013c0d480050a522d6c1f8857f053a241416d856701423aac2ce878316f220dc41c83cb24b21eb40f181e52e3a00d412e40a1809e2d6cb1780a083530014960804f19420a740ee851f075206a42cf43a9ac5e3f8a0eec595053a00140ee83f306a74afc236875e83bb0014027835319420a7402781dd1bdd0d4e65082db07e2147c2cf8c2d142e20e42b387ad1d5655acb368d3d0c0205d4067803685d74a1c43c925909f10a7614e804f16250a76002869d2c5a10dc17542898cc6386a027c0052582013a137c373078a09ba124c57f07d6101a102c6390d0905ee2ca9764809f013c0bd8b5483ef024c094417b83ee013c0bd801d075105ee2c0817b0b02158c002859b0a1a043c4d341f7809e092454d41b58d365bfa062cc790cd23332027c0c5009e12e4102404f8352013c56341a980ba20da0b6d7eb1645031602781b5009e004c2b181a9018a2b242bf8ac107d610c2062c1a910761df441c925d02da013c009800507aa10e48ef869d0eb21b347cc947b0c4e1b8c06241a9809e05b40eb8013014616540fb8763035205b20fbc16d009e))) (q (ReplayFast.packedGroup 6 0x5a3c8b342ab85fe359a12ec58709be13ec12e82aa89f703841ef81eb02a21dbc2848123099e054e0848028823304640a9834a8557316c60b83c32f6d09762b5858707d60c1c6d289e50cbe0aac68388791106034492c87812e3a09740fe44f9854e4a24167973b0245124e06c80e50ff6023c0e7426799f636341828e16812b376c04a82671bf10a0e68983031b45099e14184d12a7a4b0416d959b0926099c1878c6489b7043c53b4493861e2fca23fcec3066e0e9c0be8181056e0394adf42838506344c1848d6684cf07541334283861e0c3466d4095801e0a0c253809508434b04652409587c2566c395809481f3075416d8a271b5a043c07c80c9082d02563b38c31144e025218ecc8906370cdc086817d030201f2141cdf9060e3602133c3c107d6008c3f8849104cd03e62c383c10ad60fac0f287ab0f62496444388112e3a07f4afd80610d1a1a2c35586b10926125423f80f90f2a1e5c3ba87e7063a0c6c38e84210e59099e2c383c10ad60fac011854b001225a43f780d1025a496401b81fc812b15ac04a83c107d60d9c2a5895501920a0c75c4095821e0b6c13384db2ede0e94114809502320d6c00f84dc84cf161c1e0856b07d6152c85d896904ce0022275c53303a1056e16383f7021605f40c0815b01ca105a270c08f0051137e6ae971282330a9c08c4079821201e226ec15302c600a226dc2a72ede54f4aa48119812a0462269c22907022202268c30f060e3382267c2a92b7d12e66a083011b01129e6fc830d1a8111a6293943c85af0d8439e82d68423002c0a6420f841e08443f3413387e204ca207c6e9079206aa097c12f2b610eee07294b702550bb62b9858d1d860cdc086839b122a492c06e80d7026a084ca2394ac85bb0f3c2c197b684c712b431486ba84431a3c4eb40fb874e3b0a010c1092c51003e0078ba301f60082032c2a300c904563808b7a80771c045e340219746003c010822117362e7cb408b550d3a0a9cac58ba70ad200ec1e1811504c6128c1768954822b4b6417c87ef10f203c429d957c8077161c1e1869d054e0eec01d83430b6625543f787f10496221c96c925d069a572c1d282ed2ce61bec07e840e80771a7401d82a70e964a0432b80c92f1a341c4428b3f0fee04543d085b305ba0d9c1a54221973e2e6c54d8ba3001e0884010440f8dc61b82110d58b081e11a4ad784a704c60fac01183130c821fc432b848d2a9608841c694b32b55129e59d8303166d11a65c7830316e1118e1bb83da84430f0c1fe82210fe1103eac58ba7078615a41f58463081e032421a8d070c821ed432b8367110a1cdc3718eaf0685103eac58ba707d6118c207834308d21902207d65b081e195c1b3831288d30d0c1c38313091a44b2207c2292502155c20786a688c756bc59f44058a0a1eaa1edc56b07d6190406880cd004625a43f79259110e062eb4e840480432e8c007802115362e7c5cd8b7307b611a41ed955d16aa15c425384b907ba118c3a492bd01e21bcc3768ecd042e062c3dc86cd0c661eb47ae8309166d12e625383eb09720d0c7aa44b9967a3b942d48b46894f1d5c234cba716de2cfa231c3dd0e924af437986ed042e062c366861d05ed0f6e1df955d0ae657545d383eb2bb221e4442830924b2221c3fb83fd07b6055c1a143db820e466c0948b4d00e225020abc3db27c2055c1aa935c88ab0bfc54a414f8a0a1fba035c14f2b95003e5d1800f2bce01aa203c75b0b5901ae0358ba5080e2e6a21ac56b30e9101e1868b72880b5c74766812d01ea1e7a1a3c10d024d098e1bb8b6880d72a6c5d295af00d62e7a03ec0e5024901ae007807d28f201aa106c3e10e9a58d4b9440d58d6245d2042c3472e5101ce1f0867b0bde1d32035c0d5010a12b403982590c524574131861d0c06186c30c9119229a00040d0806b041a1f4c380933e84c70f8431f94fd0cf609b206ac3e1054e0a3c13180d5153e44fc314915d0c8a07648c6863f0c3a1b6417b914d25024d5c2239699205907661f081d884c7043c0948b9d095a1b6413184050c8a18fc14a88a2880b12b4bbc42638d42128a0ecc67b00bd03562568a9e80fb01f4007408597520c1c5c3407380e62d941878b8480e70c1c1828b6a801f01cc007875e80e7003c5df8bcb1792197cb88800f177e2f2c5e4865f00e602143868b8d0d1e0762042c00f00e65d4c5af8bcb177e2f245a492990869003e5cf8073001e2e9c1318b7d01aa2dbc43c8b4b24b2221c2028b612e3a53ec7978173010a2f12131cba7001e1a0c20382630ae640841ea8405298602fc22a8a9506022a5a22aca951522576443c83f325b1098e32f8262880f101c202865f16e6576443c888716aa57ec358915e880f2cfc32f854916de341c0688879110649643c096bf080e10d4bdc8b4e880f239416d955d080e2d3a131c0eb21062a3c0698a94801f003c54d41d9a30212d48c2400f974e56bc0078bc1168a07645c482632f722d6a131d5fd111622443d687bd08b63a820ecd5af168a557494c8b5a801f2e94ad78ba7001e076413197b91669098e2a48879110e098cb4897b90b4e2d720eccba7001e56bc2c3843516764acc448858b0f7a3b340ec84ad27262d0a21ac5870cbe0f3c2a48d072f6e21e444180d111da49643c0971d1d9a097612e96be801f197c06595af07a60fcc153955d2882) (q (ReplayFast.packedGroup 6 0x9de13982091f6a2cea139c2732f821152139c005041209dc1398b8a88ab1c1cb52800084ef147c2888b8a8493221c30240af815e0572100c09b025502be0578201020a0bfc07c8bfc84070294040420184021c1c000870105fe03e469f420189a6080cb1c818308aa058c1d2839b06d614341b3853c815f0fec2ca8201015e593a08ac7011be902be1009881041204540028201066e09dc2bc82492c221a5434c8e87010202ba281c10d0a0504560028115000a0bfcb9141158ace521c17f81148a0749fc07742018a060804104803b800a02845e3803b0a22521a281c2090a72028417f8b7e89a70f64101963901be08d41d382ce820b49bcafa80dd01ae041222ac20302c6080c0c18099039105760ae8af502ba11542699613045e00c42368b1489a7082454b445582ba102c58043afa02e0eba139c4d31ddd057613984550a06144c0ae82ff15c9144e11782ff15ca11b40f8450384e614061048a9889f3158c236c4d329f11156139840b161909ce236845504e6004c58a857d2c2608bc268859b09a720dc443895089a3144458a44559f6a08bc1f38455002607c455187011d6d11561048454893301049c2446d9f6a2c6c11780a0884753e458a440b8aca02821a8c52711710afe33480d3057e57620dfc099037e1cea1a2c75f1c590c46008800d03290bde8af844d22a50a0e8af917308ae4512126c09d012600a2106ce87066d025626780288113025404483e10e56083412682a72e2a0fcc211424d812a03bc044820d012a09343ac840a849b0df4141832104990a0e1be8789074e494a126d6350dea1f0c7fe80e506460244339824d0fd9099e13384d10505083610680ef012908363b380953102022207dc70f0001025607d97b91b5a025404480fb2b3630c410683f3054e37b4652856b25b25eca106c08901f65d846d6808901f6566c04a97b9186236046fc8ded194a15acafe96df201d03ee6ed808901f602541a8834507d636b461882191bd9053e087827d05ed03ee6ed8dad06a202242ba83a30de2112404a94e32b3603ec106810d062103ee04a808929c6566c0a780fa86a302540cb883c841b32f410c8be0829f02541f4814f10ed03ee6cc8c17043235d204ac089012a0f84007835101120254c4080950756376c044800f01f608346f640fb81f232c465e80fb192d098e33c857508920e8c3788262889315d437583a284c70d3413c9522812b0254007826308430dfc2694079a99a01e404780e480f30364a6687fb283a01e4072426381120f8404a800f04c60a9c1f9928f021e1124b6780710251098e6fc8089012a098cbdc80c92b36360465295fd11161eb46d68ded18620f1c2b581e4881737e42368d8084c702241f08095001e108404a800f04c60224a58838305a60f8416a82b702560f8404c808f081606e4a02874d0a8a2282131c65704c511b61828cf084c737e400780951b020adcbdc962304c60c1463242638d1e57f444783050efe34241318d0088434a3c08784f8856f029c0954203ac76533407f4105856e15142a1849904060e9408280ff062a04fa044c0891a81087e3ac8ed88113022410f96c90841087e6ed821f0a06065ca9483eb0a0211b40444503843e003cbe083e289d720d4094421f843e376a1b5c1c7067f0294b8c421f843e54a42818fb5011335040448421067e1d641eb95632ab6360417e8cf0867f022410fc197043d0aaea1f80ed02aa589a011d6eb0045087e6ed82ab1bd902266a0842106d636b46f6800f07ae1d6419f8c31028e3d743d787e50aea58243a4866f0dc60224afc8cf10c66087a19fc33f07c50dae6a08dad1bb613ac1b58ba28a0f0bfc60b436b86d60fac2804503a9ca14066188f551bd913ae6d684211746140428184eb1961140eb76833f1be5140630883e289fb0c2417f8ce089d73b9419f8cc2884310846fc44df94ee1912269c3d72cba100a25cc0a709d5129e0879510886b042421b4421886a5ee42104435ac9e10d2236c0b107c510d6210846d086a3de41f14435886a11b621097b9070e129c5d78db906e65982210cd41084212e421a83d7251e0c2c6784435832e0252210cd41194a108425c8ba3086a37b46188f5d2dda1eac02e8df2886b2e8cb76846d1be510862538dda87b70de428c42198ad627aa106c095055603ec106800f1b0208642028a27147a10d40a080c909a654f41ed421994025dbc1ed420dab36620461140fb86525dbc00782ab2b36025421085750cf2329410c80fb041910866188a2707b6360218ec5750dc60e8a18dc7012aca5a72155cd41001e0aac18e831b08410f8e38396b900010c6e007831b1b5a3d743d58887001e3cbc01896b8863b3504194976f063a0f8c926830917e50f8e618857907c6492c952919b096511fe1b6831c85570aac6c0431d87d63d5218dcc312c2636b2155c2ff1a8109760aa81c88233087467840f988fe043406f8099024502566f68ddb001e03e404a8df9023232940adc2a702b504661869792812b03e400780951992368c15581190606344a08cc0a50635025607c800f012a134405283070639025604a84de81f30254007825d1bf2137c07c830f19e103e607c8381023103e627e82b301f230c227ec3df0ede03840f5841702a211aa12ec0950eca003c12e8e351b460f0c2b482ab2f0231642028f3703ca) (ReplayFast.packedGroup 6 0x6c0718bc4806700ec19f804f045a00cc76c8079009e0dfc1e8840d080500ce00e8493065e5b24214801315ce163c1f68581009e00cc92c888703f65b1479740338f5621e47ae8032865f013c1bf83d108da3b6494683a5065e01e6a6680810132023c0528078865f0cbc027446dad92004c2148aa915822dbc5684429ac0e013a20fd25d06e9106e5e8830117c50a6e7f1829a881b0e94197433f807600141bf94cd07a20cfc94683a50a4e059c197926903960264236433f845a00140cb8493067e0fb401d96c92c0e607c55c8b2f118214ec28d962f164908b601d822d00090d56a66815f2bea035c06e83550ff6023c0e3440b87ea07ea1d4c3a903c504c61e68130867f0074650432f8a4e059c19f42a581321382116c59500625932041c429039d00ee04180ad0926007411682a500760cbc2c0856308163b9c206841b083e14141ab441f87ce158c18187cb1a2220c4711441b8142315a206c40b0ac60bfc0508d648817620417f8d3e865f158c19780a1198d0cbe17f988118e900ee2b1801b05fe2decc40803a854b020c6ec422d810602b42498e09045a1e3c15282ff065d08b6773809584122ef203cc0790129020e206808309260014116841f0062102c0f8856308e2143428d8563014212846f4440b800a106c205850d0ac6146c25082ff0142356220dc5630b2a03ac238851b0ec64224b178e528817158c238422d881a020c24983ed0b020014056841f0a26106c293840b03e2104c0b387ef07fa0c0c1b3853d045220bc05293b7045a545433886330a6914f63258d0c88170014293841b09260fb42c0841305fe192c6b04083800a00c4bf48527081a1604249841f0a7a14fc20584a10106151420983568a8b146c61b440b806214fc29384a108161604401859a8a7f004c55a8b2316de2ba229ec00500625fa429383ed032e383c51f8c39163e14ec28d84a11bfd14ee1e785812cda55ac2cd92b707e914e624883f48a53020434945259e2207c228cc51b094231c2206c01d081a146428997ef014114662898ca8883f3b9c002440d803a32b400285131592149c2ca84a10ec632ac28d84ab244904c615183ed0b0207542cd956b1d6e4bc413588370dfe1bf434886670fce1c6409887d68817146c703434f8aca159c5f2425184122d72110c5650d7906b633083cd044102b60568df509263ed40d680ad060e16047098c3b0bd638541e7870a815b124c0d680ad1f6a144c1a7830704a21434205851b0b0200142508e1d1c4e0d5c18192591a06491c05281732cb1102e28683ed0b023174206851b16961284623425187da09442058c5c869f124c1a78e1b187e107c286851f0a362ec42508e04883f0f3c2b28a4f07da1604ab5966d0b3620e43d683f5032e08221a7c581083e143428c80050a3612840d48e07069e37fa250c4bd0b1e029c239842f1176120c08184a08a33146cb178c36883f16543b4860b000906a625781a8835b007424981ad198a0c1c65741ad803a124c0568fb50a2606b41838be3199a159c05041ad99662f6465a83cf000a1464286851b1956029c65684af0cbe2ccc29f841f0359146665985670079144e0188004815b02b458a450390063d82269c4130f55124e0998d6c88db1fec24984ce87ff159435984b12b11080e94683a506fe02dc1e882032e2d04ce099846d06fe0f441ff8565003a31fc2c084d302ce140c94683a507ca0d6c1af8455046a1b8ca6685270926072ca5881730cae1ccc0fd450386fe059c1e8928d08aa0e94293833f867e49a2269c01d07fe31fc2b284d303e2140617a94f889a704cc1ff846d2c0e34645578b6f15f911b61ff8565014235e21fac06107ea078a1ffc1331b0a00c422a41f3906e221c0f94211806a08421dbcc8707d605742b18c8484e714446c5413387fe007410481331f6a2cec2b3815d000a2e2a057c4f500010076057801d04e65ee46bc4273803a02bc1398af91ef21152139c01d04122e0a00ec2732f7200740578da684e709cc0f8801306a509ce00e83b704e62c2a1dbc3b7003a02bc5828f79162a2b941f7960715621c042368b0d0eb22c2407580d30e0e4292236cae51ef22c540978b08876f007428043198cc209aa139c30115c9028e1189820803b02bc00e80a32f7209ca143c511305d09cebe0816d8e0e00043808dd8820b30fc1808bfe81470074057810502da3de40518b1482db04142b383ef02da004c0c1c15d162905b61f7810503a62ba41e582a303062c54b4e888b24ba1f6418c8cd507023c8c0b68b1e830753340c19639050e0e941cd83b519a9090e2b3815d8e02090a082d6dd1dce2ad200ec0af003a0414bdc82091f6a2d02082c01d04123ed4547401d803a0414bdc85030bd5041600e80af04120fbc2bf80050ace1654bdc876317662eac5d6810d025e0f3cad887010a222dd4445889124ba204ca5681270e7216647618337288e036432b8489074a0e9c383806f1d0e04f43a59209076e48ea00ec0af0412007408296c9153904162bf8005162a2a8455394f106ad00762b38aa51152007455040a38a22159c05140af815e04146b8856308da0574be0827288db11b46b943ff84122e0213bc51b07fd0416057815d020a09ce05782091721044e28880a2820b043419b97bf02fa060408982ff06063342057c15d015e09cc13b81051819))))) (q (q (q (ReplayFast.packedGroup 6 0x65c293803101ce601410b8231061a0604125830917e9092e2b283e90b0218140e6895c830300140b387ad0f6a1fc444298432fda0d9c0c04231861a0c2468a42179a860c3c66941c5861e301a0dacd6b061e3372073c0051dce57c40188581036a07141e680e710f2220c3c08ddd06520014af884770b0249640cb8b3318720fc40ffc1fb039b49640ea81fd041e0fd20e2cc411c36150470741b58b022ffc6a883cf03fe352201dc329000a01dc77395f10b02059c2ca8381014a00ec05781b507d260140e282170462161428681cd02e619ac9234231861a37f210bc8390f5a49741868dfd0aca5e3480b8280838b0fa42c0819707ee02549238173039a14346a281c517f906d623b8d39032a53e46ec419da9f238520cac83924ba377c073c6b31bb902beaf8964e8077001403b80a507023b9c2c081670a4e00c40e6817300760fa4c02924724b20254186864b1bf9025692c98050c96351201dc00500ee57c47738031012a149c2c0816708ee1674057803b079a039ca8a84e709424b7a073c6e30e6e039c43c403b8a4e128401d40af9a9e3d846a44095906e20e492c925d248e37746ef8c2924f234e203bc27500ee2c540ce94f90aca158c6f84077812a12fc0028077032a149c25e92ad273601349b681b50dae4e7a04ac275303e01dc13a8095015e496441b85810b3660142d840af800a0fec1c081670b2a491c0b981cb0a4e2c543b18707015e456204ac275303e085c58a809529f1085e04a800500ee09d42c0821708ee5dfc429859a842f09d4c0f83d1000a149c04a827d00ee06541c0858102ce16742cd82f9079a092c43c96db0e721b8c32b951506be139c118832325be085c38842f9800a01dc293838104ea16040b383f105f21ef4448851b0ffe37a217cd71d02e607340559863165d092e3248004812b20dc5878077000a0e040b383f307a2221c92c92d91282092c04a427d84ea0fdc0ce842304ea0fdc2c0819d0b36146cb178d3a833b20dc443819d29f62c520cec655000906565738195061a2c620cac005032a581c5874195800a01dc13a8581032a5dfcc0f8410832b001403b838104ea059c41b9259032a0fec1f4924702e6072c2938b1506a605720cac195107209d492e819d163649e458c419d986a1acc4914095812a1bbc0ce4195832a34e213ac6f5000a059c03b838106ca3c8ca8a819d074a0c8c190823104fa09d417c41d183a2071c286983e875314046a54363a58225e441c87ad1eba3282061c005018615fc2cd88390f5a3d7465643619eba1eb441c8978862312bc75f40c387ba0dfc0614281861a248a0e2c3e9079e16040ea859b2f9e55ac41c87ad0a7105f62c0859b107207541e784910a7501de002807702fa0f740b396350dea55141b097fb06c607141d2832109ce50cc023827484d35c7401b8ecc82fb3ed41408077000a103458a94cd02fa146c1888b2882fb00140b3817d0502103458a83a906fe1434a8f86e325820ebc134822f2db6104c43c426995a209a4554440d8a220a0214dc29b19690ebe140817d00ee06541d743f78aca159c60443af800a144428d8b151a8e5334188c42701d646ba140cfb502fa4b041408195045e16042cd88390f5a09c2140cad115522b04134cb6f15990656af8800482fb3ed40be826909a206545558309155906561f4850d032a2b845698b6f15b909a611792c101422b420c0c6e32a3d05f6117817d0b0206042cd88390f5a49741bb8ae115560ebc569417d87f64b04c0e4077800a05f40188fb504d214340be800500ee0dfc1b382810b02059c0e4817306220ea629f8b1e86236014004429b96de32b2140c00525820a0403b426982fa001403b837f0b2a18ba0bec07725822c54288800506fe2c541b3828102fa09a4587417d82fa2b62140c37f303909a61848ae682fb15f42a783e902fa0b7a0cac5810612104cbe4864b15e506062c083e92f920b7a0bec3bf19a5057e9ec861d08f1030e3ac947a80ef001493492c1000a01dc01881672c6a1bd40e38361062257ca03bc17d2582001403b815f2bea5c7c06181c7032a13fc29680010c8a0a6a03bc17d0a1a4b0400281670a4e14cc0e38b150c8a01dc2be8fd50b3620e492e8cf519e6334c93c8be882fb1434960971502fa0204077417d800a16543b1903b2276601c0be81c702e606041348281224e53ac8bd41819faa266a0bec167000901de9cc969f00ee06549ec801129a5028e163818102fa042c1fb8099014a028a1a9c837110e254423b427184e22c7a19fc00121c613d48a6432f87d20572192c565079e0ea218ac41f0d65082661480791a71001610480050587080c5d042afa86604a2128d72f107108b6125814e84430114c05421f864a4122101c4ed06a5028e16196ce812b0eb405182ae80f30f2c2b381e2809f0a9c1ec96788077381c2588e1a8067006c019803b07a2007402781f12d9201e41bf8525044215fc2018df7074a0f946518c2f1e561ee441c81fb03fa166c0b980f10a1a073c09381cb011e036418a4079806608245d0404f803600cc01d804f043e2c546fb8d3f040630bc5b78dea809f00ec019801b2d9201e404a8209009e2dea03cc493007600cc00d801d2d923ed41288221168e30144a28c570a3e04c2027cb6f178d006e249803b0066165400d837f016e10843af401b812a) (ReplayFast.packedGroup 6 0x1284bea4105801604cc0538533094206040b38563020a05342028124829b124c0a68ee51a41053623f8492820b14cc250803b020a0bfc0a68bfa82cf060429984a102ce159c0ca847105fe14446ad419589263b946cb41818a661284032803b076e0bfc6358ee518e904ce005819502660a040c082ff0ac61014c3a80c9082e09ec255830319ad06061f5849303023474255855c830306042494281981a0bfc2b18c01095609ee13d97de8267059c2b3813308e20bfcc33427d8a3636fa099c58107d6124c0998d90832b002c032803b049609d413b819505fe31ac638857f095619fa0cac49318d2320c2bf84ab032909de1258bdb17a22f4c2558077220909d6032824b190a32dc63980770afe02ba134c51b093908c6c0f80a118a1085e10b8bd4832b167441c88410fee065210bcc6b19262dbc64d41958f5a61d492481d30329002e1cc800a83cb26fc6ac41dd8a3630720d4c173001104ce1b68276820b085c249400b801604cc2c08105187e353c70685671eba1eb441c859b0b3a1434134410583ba04cc0058105046206a46a480e31a3506a628685670b0215046c488a9035212840f242318ace00f40f98d1a820b041460741f38b02159c2cd803d019d07760998581001607742b381f30a1a08c46a78e0d1eba1eb441c859d04d312ac70284a10a22384a118c1f303ba04cc005850d0ace16041188d49095e3d84c14883724b2104cb8e84f31a9508c62b382db0b021504067859d035258bc0f2c5111c1104b601a814503ca21e2067c83724b25c7441c87ad0ace0f2c03c8601019e04b20f9c00b026607742b385810b3620e43d6883705b600ec11881f31a5508c641c87ad106e49642b382db079601e430080352e3a04b609681e483e70f1c3bb948f029205140f2d25903aa0fc4107826883bb002c6144133801601945ec8c6f0ace32b42f281dc813f00f4640400b83ca04cc00585110a1a37bc6fa84d3013d068e70e8b6f1c4d002e0f28133032e068c2b3830d00160c341f485810a1a144428d81f31aa6206c7b041f3814e12846ad85670b023d840f988388017160401d8d2f095e3d84bef8837107249643d6800b248d07960328ca70266019412581e5061a0194639850d0462146463a423180ca15f42878f6118e220e405381f38f5a0496c3b8124826704cc2b38563189e0c34601413383e60fa42c0859b107221043d687f70462068c939803b026634d2118c1f30b02166c42087f710721eb41f4956b2f9e065c1869273001507ce03281f3046231e41b08cbe8497159c2b18bdc846301941868c6c845b149c25042179dca30520a6cee51809002e030803b095226a49249875006a04b40a680bb001508461778db683bb31bc6598cad01a60772104d259110e080e2f1971c83ff16044b741fb87d2206a0f9c06517c60796032830d17a107361de857f07d625ba0d1c1a3124506d621784e72aae0152032c20300ca177458a419d9dca2ba20cac3c507d64ea4391417995762ab41808aae80cb5f041668179032a4b0400e8deb1a7e30bc6bf81d307de01920cad2c1003a174c0bcd7c102f206549608df71bb234fc6bf9749060237d20cac2cd2f8205e401d8deb1b5634fc23f8c2e83030db47aa417982f20604960801d0ace065428897b9078e074c4138d391af256c406982a311161f643d681e706620cac18d4195af72375a0c0c179059a4b046068c3517fa30a41809749124505e61f58243059a4b0414c8c0c82cf300c17f8c1282670c347ae8dc6826333341868cb481eb059c25c40f38c7e171c11640c38ebe556a03bc8390f5a0bfcc16403b800a3b9c06185630ace01dc194803b003a2f72061c329007600cc28883290076007403b80330afa07cc2cd4077865200ec0198511000a3b9c07980c300ee0ca401d813308ee0bfc1fb40f3800a3b9c194803b006615f42cd88390f5a04cc1f6956b02f220dcb3680f501e6030c03b8005032e060417f8195188224d40984195a8960734928860114aa08420c0c3ed065200140cb8181181258dc5ff4181a89607340f181e5138a0842061c329007600cc28880052c0e01dcc0f8329000a0dfc1e8803b02660fb40b3956b02e6030c1b583a50805030e194803b02660014b038077032e0fb458d8ab3116614ea03bc329007600cc061851100ed030e19480051dce030c01d81330ace0a6461440778652001477380c3007604cc1f680330afa065cb36859b01e620dc41c92590f5a01dc17f8c290412180406781fa80ef0014773807717f9030e00285952d920dfc79183a50c4501de194803b006604cc1f68242807700ec9608077000a3b9c5eb4077818601dc01d92c10ace039e0508ca881874b0401d8005006231b41b18511194501de01d8005258257c47738c6f17b201dc14d40af8a36166a03bc0052be23b9c5ec85670b2a00c46578511018602ba01dc077075600ea04ac879110649643c081fe8077065401d824b032a0ca40028ee7042e60141f480e7007616040cb83f7036a02540ce8231248e14340c0827529f2301213ac3e90b020734325424b861a0c2467942318b0206742cd81c58ace2ff20cec8410fee334c0e28377261d065607380051dce57c469c8c290ace085c0ca819d16de53e470442178b2a02bc00241fb83fa07ec030812d029a1e64505872081cf00ec19480051dce)) (q (ReplayFast.packedGroup 6 0x1de28d862d22d2149c03b40dd8c8a0f5cb03808301562fd418080dc8157581c10e830b188e18b4055851b0a4e4682055cc550e021c1c8d34083984a0c2c5f34075832a14cc03a800b0076020c1c1863d01560a7c7bf847a8107020c0ce815f078a002cb038065069e06b40da86e9254621fc3f28abf06e2087419d8397057e2b320dac083033a019456841ad8016581c0328bd682bf002cb0380650076085a041c00b00ca0654053853314ee04ac041838318c200ec0ca8533014e002c53b812b01060e0c0da815f033a581c0328273042d06560328c9f0016581c032819d007606b428d800b2c0e01940ce834f007615fc2cd88390f5a49747ae8195042d08e63be8286835b2f545f283c50a3607fc5ee419d801601d403287592e42556c0ce407580ca329c0328075035a15fc2a08acc835b01940059607155201d603a8065194d01d600596070076165414d955b070606b429985a102ca1d7c31183d70aea0fcc1208074835b0a6c052800b0706556c12c960700ca00ec2ca875f0c460f5c1f980751efe092c0d683170a1a149c13b84550622106a0dac239272e55340da429b8016581c032830b179e15fc2a08c6280eb029414f82970c3a4b5403a943f024509069ee82410e990a662bf85c918fd0a2694b88b6850f0dc4bf34281a4ba0dd458a4277997e318c01e928f190909d656280d3161106fe2bf81be84e70874811826521f5020e05380831da509c60538a77025602f4076804d08e506b665b80e3190501e62b3858103a2073c0a081732e1201e2096c6610d660c940d6812d1a0d033e45480ce84a30c5462441ff8cd209aa0afc07502bd07962c082510b35072696c8ef6837f2fd45fb83ff17d9067663f82fd18c103765f4928f1819034e2c0856301a6100203bc5670b02166c41b888729f607cc6e6400b801601dc69c400b80ee0374005819d10a614440d4d62f1629067606e807700ca2b22005c00b0ac6037403b8065159216042cd8837110e53ec0b0c6491629002e005803b00ca01dc92681c881bb01dc005803b0b2a06a40b0924d271203740ce81ff03ca06fc14341ff8d061da40989180833b144428d8e09033a37fa0d4c00b02c24e2406e81a903cb067419e41a98076019403b800b249a0724bf481a90b3620e492e95d91bbd0726bf48cad1b6a383c2c08394837f029c0b084b904c20e120d4c57d0b0232ba098c669051101de03b813115cd01de0df8131001600ec03b81c903fe158c01d81930b0209c43fa88130b3a166c255850d03520792138c82d03ff00ec69441c99a5e26fc6b041a9814e058425c81c906ce06a20dfc131039906760b092ad037e4e2421780d70ff504c6139858104e2158c09881ff00762c0c1df819d105a0fa43f7925903fa03c49238173110e14341b6970b0c9e1a24277427383fe04c4032803b158a5d8c3f788870afe149c1f585b4837f058429384bd03de4e240e581c9073a035c04781be826715fc09942718262002c032803b00ee09c42c081ff27364ab49c08273137e2c22139c3bf1b920db4b98800883ff04c40ff800a84e32b340ffc1610a4e4ab49c4804d01ae0cf43fd8558829b15f40a641fb87ce32320cec3bf07d207fa098c03b02622c540ce82f503f63b9458441fb8ac653e20cec06509f22b32098c00b249a04c413880a1249a37da098c065001649340f7839b073e04c401d832f0aca158c7728dc8829b14444b7413180760534098819c829b5fbc0a64131afde16543b1803b0d064604098866903f509c62b28786833b0c34662414d833a09c417f814c84e307ec1f5812e83f7324c38085110591067617f961d19190536b0e8c8682670fac16f4077a49a002e00580f1026601dc0328ac904e20496b9e87aa80ef01dc00580f1024a159c0998ecd0f721eb41f887830b0202bc7ae84ab075258bc14e40778016043c0998076824b04cc55a81330016043c0924133801603c401d813303a6159c1e0819d029a16041f481fd0f7249643d687ef249261d498781fb1eba0ad49a98b0883f705342c0800b01e20fa40fe92590fde067401d927315c90536032814d033b04cc005819d0b0203c41f481fd0ace5f3c1e085810b6106760ce81cd80ca31b20cec0650266002c087819d07d649cc3f787f1110e1eb47ae82750afe3b943ff8cba833b00ec63582ff092506569518cc083034a8c6544167993222dc2494133801603c4032803b02662aa42c083e903fa49643f78167155904ce00580f103021604099418180ca2f74125803b17aa002c0e6850d021e3b9413b84a117bd059e1df8fd906da2ac2099c3e903fa49643f7803b021e04cc9398bfa82670bfcbb1849280170194005816702662b242c0856704e21eac3d688871072166c28694fb134e2c520b3c1330ace002c0b385810076060457281fb0b3614344d3819d1629060600581670266159cbf985810f561eb492c888710720dd4923864f0b3613cc58a416780ca002c0a6c03b158a1eecc1c413380162aca082d60d0a361dea005c1050afe002c03b81250ace02bc09983a90a4e0d22099c5671eba1eac3d69259110e20e41ba8ecd2bf6166c1738272815f0fc40ae8e090a4e12842098dff106e02ba092c0770afe303c61c83ed0ac6057461d85270942104c2a28ef680ef01942bf8c6f1902092c65680770b3a166c255850d1956) (q (ReplayFast.packedGroup 6 0x30341f7857f0956158c00580f90a3616645eb88370ca6496444387530d1230bc172892502e6247203bc92300ee002c1e980850a1203840f5875102460544067c03b02a50216067808501a6303461a82892c19034e067808500ee1654249875f2ab602dc1bf830517cd033e042800b02f601da042c9230016566c04280cf01c63032042c00b00ee566c15383f3010a160496c88371ec230b2067c00b2b3630b2061c4c5117502ae2888032810b566cbdc8bd680ef002c9668c29124601dc0428581077a30b47b0897510810216042800b060e03e45e940858016056c5eb407780ee248a03cc15d006501de03b8079010a16047b0883924ba3ffc61a4085846201e62f58c1a80ef002c00c8bd680eb0adc0fb80e480cb0eb4042404f81be013a019c329006500ee06c84ce804b161c2d8401d81f2002a00cc15b0039002e01d801900160194b0381c5004a01d403b8af31582160403c835724b2221c572928711064974409859b06ea033a03cc0190016581c03a8aac80ef019400c800b2c0e01d401281c50076358469780ab18e501d6005960700ee006400580652c0e009403a81c500f200ec0cb80c301a634b44d98c01081e0baa069c5810956167441c925d254600ec06e8bfa818700640128d4480eb01d46384079807635846978c731aa616040824075807631ac5e88c7b18e612ac2bf8268804b00640059607038a019403a8ac107e201e4012986a80f3006403a800b2c0e01945608581038a01e42ce407580160064b0381c5007601d406180d3014e14cc25093d50a02045c6ad40c387ae15d43ac97210e92556c37586f1018656e413c9127230a096c096c2e3199d034e03a858100160064b0381c50a0204b46aa8d5301a6355a096c0750032002cb0381c50a02160428d859b106e192469f41179ac6038c69040d38a4e140a03bc53304e101d600c81cc80af19148a8401980ae01d400c80770ace0fc4012d62f0305006603b8075001600ec02b80192c0e0092055c40f05024a8a012c5651562103c0d4401980ae002cb038abd00ee009400587590031020eb608c2080af01dc299800b2c0e09c2012c0250e6216543af80770a66002cb03803b2ab6015c34193ff184a313c5fa82571439009600596070b2a009462e875f2c0e556c1858bf6804b002cb0380831576002cb03807500ee020c075822f157205e425791af0ca62c5425e88bb02ca0092041c00b00ee14cc03a9607014e128404193d51246158c25783010ca63052041c00b2c0e30b203bc07500ee020c0558b2501a63d7428685110f56104c58a40cf84062c52055c075010602ac2c08567032e033c06ec5670a360fc40be40cf8a361dec94340ab80ea020c03b80ab019e037408b40cf80ea020c03b80cf022f146c0698b2e819f02ac03a85810106159c03b800b00ca00ec1eb87590aea1d24371851b01a609d42cd8add047220ea055c0771632020c0558074810701dc0059607156e020c2b2807700ea160400596070076033c41c925d25462ac2067c59d09562ae2041c0830016581c0678c3501bb5e1c00540cf801601dcb038abd010601dc005803b2c0e2ac408b8aaa812b615c88140838016581c615807700ea248c28d84b10b3e01e641b832d02c101de03a85810016020c2b3807707060294b1180792f7d01de03a80830796159c2c080cf00ee025406e87b91072166c28692870dd221fc44195430fca1e040a086010192049c07881f903fa05cc1c981cb06ce065419d4095810601dc5b780cf007636fa03bc0cf001601dc01d8095025a057c8888195843a33aa0afc7591bd104b60678075010601dc005803b0436015c0618e1f0a1a034a04acdc3012a339208bc21d0185033e067808281bb0f2c3d6925d0c020aec39c40cf80ea159c2c0851b0b3620dc41c92590f5a116c3004095ae420bf424940838016581c615800b00ea1604b0380950106159428d960d1106204c2cc84ab1859020e03b800b0106556c3ac80a5070601d4b03981f18a212ac329802118ae588cbdf80bd06a1025603b800b0106556c3ac960700760252041c00b2c0e020c61540c387ae1d6411d40838a36002c04180c3019e159403a85812c0e1ba4b06887f11061df4409859909560a1c5f740cf8016581c61a40c38016581c01d8083012b309c1e681dd03fe307a041c00b00ee581cb908be905fa303203cc0c901e218043d587ad24b220e40fc859b02e6045a03bc00b0b2a01dc0618077014a002c1c180752c0e16541eb862326920f940418567079601e40e8850d02820792041c9230602303203bc075007601dc0418567079602540678ce51a0604b468240cf815634545b78d0a8157159c2c084b1019e167204ac075010601dc0cb803b0b2a02ac04a821d0ebe444402b850d03e6068a04ac3cb0ace16046e18dc10d660fc404a40ab80ee1654322875f0c5a45ea041c077001601d4b03803b01060f1406e80ab30b606fa06ecc4718925174359831904a221e41048c44815701dc01d859501563dfc87794a90ebe1472055c03b0016581c0418645015501de00580750b0200ec1eb85750c8a577c06e83cb00ee057c0ca8d030a8233f20cac5670b02146c0f2859b10761df40ca862919e5065688383330f15057e10e830b220e18b46f3407781ba19140af851b00ee07cc674415f8b0237042a0827d03e5) (ReplayFast.packedGroup 6 0x23c0aa40198036136c00c401d803e034a00cc01b004a006424983ed00ee159c005815d006600ec03a8011018636aa00cc00b004a006400d803b00ea0044061801d00663252012c01b004a160403b856707e229dc15b80f1019207f49978776804b00c40058025003600ecbdc80750022030c651403180ee0f1c00d80a70ace13b4288801d03ca11540a083ed0a6656f4ab5401d804a00741f78052803b0094288857d00ee00742b395b11122204c2cc97b9194e12bc6504025803a006c03b800b0b2a1d9c01b8031092600f40198025045a36da012c567078216040508471060e374c0128dcd07c20442018c01d006e0fc402e8031003600d403080e30b0201dc2b380ae80c308b47094035ac5e362a018c077078e16040cb882d06da00c43f787f100121eb401a405d806e00f61f8803c806f007400580370926017405683ef0079017600c8c99060e324201ec24300ed007600d80a700ee159c005801d0b0200f4bb0812b02520324078805d09260fb40fe966d0f7214443d6803310b101760928776807b00742c0807707e2017401e8061048600cc1088dbd06ae36d2030c01d00ba00f41f88077048600cc03b801b0ace02841168dce807b017400e83f100ee006c053803d0ace0574b178e15148a0baa02ec01b001619e42ba844907461bc41a682792da100f61b6894e803b006c00580a700ee018401e812b0192007400c8081191d00762b387770f5a1ed441c888529f24a1c00e403d80c201dc2b3800b00f20064249805d007a028464d407980c2002c00d807701f208b42b380791902044c6574079878e159c1f59293029a331a030c00b2ec2002c00d80a700ee159c01b801900ba0fac294815d045a325202ec493192200f61f78078806f002c00d80770ace03e401b8c8107de08b40ae8cae806f002c07c8077078e159c1f5814d045a328a018c58107d2020a00ecdf71ef232a200dc0610036002c00e815b00ee379c64f85671bc212bc1f8815d0afe167441b86491bc5007600d801d1af6038c6f0401d803601846f3401b8036018400e800b054e51041b3888907e615fc0ad80770ace146c01884f1194e12c42cc883b0efa1c9c37d87011946043c2c796fb25d100c62bf8567039100762bf800b0036056c03080770ace065c28d801d096218a42cc883710722104443925d0fee00c4042803707e253ec0be805d1bed00de2b380ab001500c603085950ece002c8bd864503b203ca00ec51b0afe002c0ad80770ace065c2cd8839108249743fb801d010a00c41f8817d1bf900c665980a11999007603b85670afe002c0ad859b10721eb441b888724b2065c65383f12e3a53ec76680351bea00c46d7401b8036018403b81970a365ee400e857f0ace0fc4ab5966d0b36057441b883900661eb401a8493007a36ba00ec51b00ee159c14c8ca6803715fc03080770ace065c28d801d0b3620dc41c88870f5a006c1f8956b2cda53ec01980350926041401e8dba806b221c92c856703a60f1c3bb948f041e02ec01a8145006d006e2bf859b10821fdc41b8887011a5d8c4a8801b02cd023604f8cb280c30eac06e800b00c25d84046958300ee159c0ae80331b5201dcac1856702ba327c6f48a1305d50236bdc806181ba007404680771b0e159c0ae8033019a01846d980a11b8501862b3815d00c2381c51b82ea80c3159c05080611c3d033665580a11971023606e801d00ee361c0058567032e05740198c9f011a36cc24989f71b7e118c1318ce4811b002c33c8c9f1b0e159c0ae808d0a1a03340308de0819b0d2470040618ace05741e0857f03a60db4bb1854b12d20024bed81330fde0334068814500c2503c107879081bb0eac00580f901ba5d840738077032e146c249856707de05740198db102fa323a073c00b01f201dc0cb851b0ace15fc2cd88371072496444387ad24ba1ddca479287030205246c28a31022e37c206ec0dd0b2a039c3b1800b01f201dc28d84930ace15fc1f78a7f0b360574344883900661b2c92e86571d5a36f40828c9a81bb039c00580f900ee065c28d80dd0cae0f1c2b3857f04d6166c41b88391082496444387ad0fee1ddca4797630292363c65a8e0f14aa045e066818a820b124c2b3827b08e212ac287803304f9039e073851b0926002c07c80770ace15fc1f7859b02ba20dc0198505191d039e005867901f2037603b851b011b0f1c2b381d30016065c2bf859b106e20e44209259110e1eb43fb8777291e5d8c0648035028a0b4c96f808d07e23b34b8e8491017600de0c58036811b3204656969d011a149c65740ab81ce32d4acb8c90810b01dc94397631bbd01de00584fb00ed020e1b697da80ef021400580a70256037c06c8075018603e453b80f100ee2f74b608c4a80ef158c042800b00ee029c09580df01b201d406181f7075603e453b80f1010602ac249810501ba020460d40dd98765a7444887bd124a05cc06e410597aa2f64040c0811db102ae03b8085014e158c1308077010a029c0058a7701e203e41d5812b01be036403a80c301062f5c0558c2f081e5d8461a40ab981e30ec5f58511081e0dc4620831d0635020e005811701062f54418810481075f3c0558082822f0fac2bf83bd06da5f6c5ef81050a221c04164826317c904165e98303179d0376299825c81a70e0426e834a810b30ac61680770756)))) (q (q (ReplayFast.packedGroup 6 0x5ea017c03d06d200bc058803d2f7200dc00285dd0292003c4a980f2816300f4bdc80a187d600da017c005006a1774007803d2f7200dc1f5821906d2016200ec0890079001601e801d0bba003c01e97b9005e00f4bdc803707d602c400280890142030c07c81b50625028601e810d024e00f406397b9006e02c404480c90756034c0508182818f00f4bdc803705fe0462042c3bf09ed01f61c396ee800b0014bdc92c101c5001696080f52f7205dc0028167018d001600280f502ee5214bdc92c10036003c0b38153028a03dc2a483c9028e220c3c081e71d860cdc064810d00760e6c1d3821302460b3c042809b2e750016002801d807604347618337074e061c0c482132d3201f2002d7b901ea4b040bb80c70d4a0014064801d01a2341a063c0cd02a6057416e80f6800b5ee435292c1066e02240638163045200120b1c3d905a610c416740c787b2022409a80c7001a058c0c840c781fe031c091806f005105de1b48fb90a8603842ef810d04a9034618380d082cf0c1c0b340f5a5825ee404480f481df03bc1c582d682e715c40394155a39e475c245909082a314bc96f412587b6315a06cc5fb04d9031e15480d9018e121426140fd9dc20baa07cc08902f901ae1f5806a81c7038c0888307032903d60aa83070305038e180830d0199037635b9234818b2334bde40b982821b4a056c0ad1a4a19a46cd40ad8cc2197c68f40a7a1ea47540cd90d68133300c3308c5080c7018c6398661198102360628cbe810f301c12b8c4e8107250c7d08173024a198c0c0408182ee329a03bd13320660694865402f832e06b2016c5f10bee1b3a00ec0d3060e030a00dc077003613ec0178081005a021c04693b719b2228c30e863f010604a4010801d019d023604383d9010201dc016803b025204ac087810901be1374471835b25be56e40468105044e412c220904d08b20a12046c15101720c0c0714087805a03d2040c0770112029c05280810ed206f2040c0a7014a023c01d80770a12006c01782f107b200b404c88e306b65bcc1529471115613040dd827926ca605a00dc02d0076006c016803b030a1fec04c835080ef00ec03b8087030a1fec0bf8080810f00ec03b802d003501de1e9802d08060e9405b84fb2f7202243af815b0112058405681a3290a0f3c20781ab2b3200d2016c07701f213ec016837f011205840ad8035011a068a029d05720d21104830402d81ba014c27d8077005e0e04adc80f901120fe43b180250e0e04148e5901504ca096c83a91ad014e0d04160802d010d03761d5805380ee03f4044805301b906e620a86370d621ae491e40ddaf0200ba068c0d10cbe037207ec08907020dfc3b4810501fa06e410f84df021e00120dcc0fd07020dfc04481050ed200ec05382a503721914bfb824f098e08dc0a7800481fb0dfc1c080770076072c15281b928ca5a4cbfb810f0c4203f20e5c10503961874a6e8128839702243b480250e0e490413f907480ef24740c281b902fe01da0dec645037a45ea0e4c8a1073a0b4200dc527003507161ce96a8800b001413341bf800a13f2044c0050111003e002800e837b00141ac41b7800a542a0dac0051ab906b600295288353001474141a3800a37ca0cec005144d06560028d22831700146444183800a36920c0c005166105f60028e3482f700147174179800a316a0b9c005165505a600284b682cf00146c04165800a37b20b0c0051bf5057e0028e2882bb0014708415b800a32920aac0051c31054e0028e0a82a30014701414d800a34ca0a4c0051b8905160028db8826700146e8412f800a2f2a092c00515dd04660028d40822f00146b44113800a31da088c0051a99042e0028cda820b001467840f7800a30f2079c0051899039e0028c2281c7001468040dd800a3662069c005182d03460028da2819b00146c640c3800a316205dc0051bf102e60028d92815f225c94f40ad800a02e461483c3015a30bc61883eb2b9e224c3fb80af0a62502c59f40b9800a30c43ae800510e630c2057c005015e4bf461840af800a15bc61840ad800a169c61840ab8ec255843af40a3817a0484bab40a187d61f1204fc6cd0d961204102408782d2596c36586cf0d32190a042c39b295d020e1ec83812eb6244c1da8633064608fa03ac00507c501660028c30805f00dc011c005004656446f94023800a5644044807505661d8c01181f501060db404282db058e042c2fe80a3004a1c1c85f81230a9a150c83a91e300b20c240de81b72476437428a802f010e1e143c980f701720aaa042c0050112021400294e305fe5cdc6d24083800a02246e883eb025e3712011c0050112020c0118c5b17c20236a42840e80470fac002836d0e02008a042c0050a0d020e00283eb1ba2308c12495b08103026403b40798bda463203ac0752b2201e400283eb1dca314c9498e3080475cdc0118cca80f300141f581971b9628046e88d3318461c042c195b1111622443d687bd00f203e464b4079879e15b41f5840b2af901de072812a80eb0014adb808880c300146f2405d87be132c3d082ce80a700141a2403d800a2c5a01bc0051bb500d60028dac802700140094025800a5ae200cc6610cbe3522009c1191a81002e7168005804a001400580130e0e0894005801903e100ce1f481fa80631c0461740258032001200dc1cb039e) (q (ReplayFast.packedGroup 6 0x490ca4f929e828f36bc3318db4826304c4908906d01ee47e2099c1e9005637c43308d3c807f440c76b803f20a504c609891ed02164162098c16702f102660a3902c80a705540298132810f021c5fe8663013100666ef80191a9e19840988dee81df03bc0b1914301be45420b1c16301fa44f20c1c0e10fa103be8a6913f01de45720c0c39b27d905fe8fd921301ee41ba0bcd06301be41b2089c5270a6201d2088c11305fe062a011c00f0a56008a082c04701f10336a4f9466813b041404e811105fa03320b4c43f02d1022e21f808a80c3117403041778a4201820b3c45900c1058e22b806080ff01fc030415d8a2a01820a3c45300c104de22880608217113403040fd8896018207bc44700c103be222806081cb110c03040df8882018206cc46500c1035631480608107195c041405b8d82016a017c3d1005d033e0cb836e80470fec01140c782421262061c163223502a6180830d1b1502760df81950606042a04bc01d0ec5023602c815b033a03f401a4077854e0f4c1f983b880c7018c046402786f2009a02bc09b012200a202ac04701b101460e3800f068615ea003c00701be080400380df00ae015404495d1001e579c1b7823500a1015e02a8367000e022406f95d1001e579c04b836e80ab001c06f8055008604aa02ac00701be0154023812a80ab02241f0800701be562caf395d100ee0b4c0e280c700aa027402b838d04421cf42d5407781be030a02bc0610c8a015a028c07700a203ba03bc16f00a9015e894912d08ae44c201dc4ad00c1001e01d8127019e022401d834721ca059c2c595e72b16031c39592fd2c0204ac286807b00ae1cf403b8141027204dc0e0855f001e126c003836703661e943d680f701aa05dc05440d581ca035207bc46f0189001e09582b301ee41ec894912d225644d4358800681ef4bf40e081090b1603dc9c9940681ef3ff41a140e58d722232054cdef124615ac51e81e31966384c1c797ba80ef0224b0080e500af022401d812b018e4bf40b3958b05a6015c032c04f0526191202bc12b08de013a029c48d2b55013e08e8def009e457c35c9172809f1ad40bf403b8112162c9c9803b0242013c0b380610112031c1f092bd04da562c159812f00a601cc8c694fd0c3a057403b902d048a446201dc05701120f84027826d0076031c97e812901520a9405281bb00ca4c6409f40a98112015c02781670b16562c0bc80a92726003c0308645028d02a60bc800f0252015c04480c707c2013c95e81672b1602a403080f7028f051c0bf828281ef031c03980f6828f189c14186b5028e432422b90c6828f36bc0a3892282ff450c8ae86b7091237ba0bcc08907c2013c37a826c82e344ac85481a92259015e04480c707c2013cb12826c809f0224ad7867b009e015c0b880a3011251e407b808928f201840b3862922864544220915c81ab03548ae4171811205c416295e707c21caca568129021e033c1fc81da82bb06340ae41718112031c2d580e5818e059c39e80e481ef463425140e589d203940679318811f023c9a3404f8112031c2d580f7019e013c0b380c70e7a4c6427440f7809e059c06380570e7a039626084e880af5804044404f8e560224063958b02ce19ec1658657019603dc0078179028237bc064858b2bce00ecad783e125fa58040be850d0e7a248c2b581e10f621ebc40887a702fe01ec0518fc103660dec0c0806109aa11f40b8849508ae110402780e50122015a027d471009d06061b39511049a107409b835c82ff05042b581e10f622044065858b0252033c09c855f08fa05c424a818d2726018207bc19f25fa070c0e080f70c8a04ba0bec20d295905e60b3808902ef1dc439e85a882e315ac24b81e082cf0f84044947901b34c6c06c843282c7031c2b8803c80a70bdc029415da052113489e41538e022c520a2c4c10a2d04ce0aa908d0912423a097c47508be0182091c4e90a2e3c9a083d7692ee1040616682ec81eb14c4007406180c2169c07a408587d6021207cd25f086503d638380010e02378a073c01b0079004e0098034816f00740b0407982b600160028074809f0dcc6d7403987ae59aa00fc3f3003e0a9ca208039087e01a42d7853100f20e24aa4804f08d60aba03cc01f28820a9c1f980f48073007c15383f300724b0c0734039803e5104ad782a707a602dc3ae83f32d7600e42d38078807315bc29793932b2615442a983b90072138c74789b8807310b421788230072139203cd55d031e0b0ca368de721c61adc35c86b121d2439c03c90ea803f03e4ac883f3003e0e7c193840281f3007c15680f8818b0a543224077a2c245542269034803f15bcac780c52ac201dc00f80f9821e0ba203bc5a7018a0fccb5d80b70eba039ca6280f52aba063c007868301f201dc2bd83730b8103e68cd809b08d600a409380c1266903768bf86ab01b903de14f95c5052d0316068856f07e60124062843701da007c08096cf298a563c0b840c587e6041ca1f82f31f6a0f5480881ef2bd102de05b83f3081203141cf838301cd03161f980c507e610241cf80b701eb043c42d93d481cf0fcc08782ae81c70ec46f540d38e02373a068c10f024d031e2b88088817306d405c40c3808a04aa058c133029a039c5b78148805f0df41ad4005800a177400e803d2f7200dc058802f025e04cc1b481790432) (ReplayFast.packedGroup 6 0x1dc23087c124ca01a414580851f26414c8db91e5124220cc02f90bd0b16126c26a40858be6000c8818259052a17c401f863b0bda01dc23087c71002176402e842a80ef03548fa406ba36e03dc8dd405f82c647da02ec003005618ec14a85ed0c72035424780c700ba03ac1c8894280bb096431d8003052a0a2c2f99103056610ec3e09265006600ac2f680d5091e031c31c85bd0b7601743f083df00be1a8a02ec63b00060a542f985ed01aa123c06385ef0be201ac17d805d01b60512035c2590c76000c14a828b0be6440c159843b0f82499401981730bda298c01580d5091e031c7ac85ef0be204c431c85bd0b7616fcbb4808500d65ebc03b86a2810b5da4ab987b302de132a035c06b20ba03948338531070d01ae24780c700c203dc9058531020e02e458c865f161900ce019905d208a52fc835403381ee058c49091ba805718ec035800301520e04007837d0bda021414a8367295a00ac1ec805f01a6229c06485ef0bda030c32f8ddf0066035a015c63b00d6000c2f785ed0186021401580d281af17bc2f680c31bbe17cc2f888a72ae603840a0864117ca1dc4092406b80d602a60018085052a17b431d808901aa197c0b0406b815201aa05cc179067203dc80e406b810a0a2c14a80030bda18ec12c806b0172034e14a80d4817316ec2df87030be2198c32d817f0bde17b4044826d0e8a17cc2f886ab0172440c30a85d9041610ec3e087150da204c205cd1c100b6043c0c0406b810a000c2f6863901721d84918865f1bbe16ec2df87030c721d841458367000618ec31386ab060e035c91c80d3077a1c044aa806a81af16f42dd86a302aa368206ad20d01ee41a2063d01901ee425205fd02d01ee453205cc6390c765ee41c1800f031e02e429b8e21036e1d7c87c40b9810a18ec1458295000617cc2f885ed0bde18e412c801f0b7e16ec38485bd0bb21a8c098910301ba082c368915f0cc6196c21d87c10e2a185430691c0815317c42f78770810b18e405d863b052a000c2f885ef112e05fc3b8811480130b8c0d340038bda18e431d80091bde000c24480df22a5000e31d85f100060a5403940038c7617c4001828d00e5000e00486391bde17cc2f685f1000617c42f6811c8007451488a8b19052e048412c913d21fe42ac30b82e10446000c0d34073a052042c89e40098c7600ec0b28009010a01cc31d803b0be217b435b80a91a7a02e400780a5006102e601d862702ee236c1868db50042055c1808c391b12389406840a98d6e01cc31d803b0be617c42f685ef056644248be86a92289002631d803b0be217bc004877102c9024e0d8925280130214bdc80730e6218ec01d85f30be217b431c80a9001203cc0af80bf07aa060c0ae800f0a6e038c0c781b521ed002605480850c7600ec2f685bb0b7e1c0c439809301721c0400440b98e02312a054c63b007637ac03980850e6218ec01d85f10bda17bc31c80a9017e003c29b972b0292139c1be88a3017102fe07380a5036a00c2054c0850bda18ec2dd85bf0e0621cc380809381ba007c02d408580e617c42f78639010a024c58a85ed0c7216f42dd85bf0e061c048bf808307a6017c35180dc81271dc401e4085807a15bc39881ae80e718ec01d85ef00e6021401e8253165d021631d803b010a18ec01d80730bde094c6f8408f8b1618e42de85bb01360a3406380ed017e030425286a326b60bca039c63b007601cc01e8085811205ea039c63b0076021458f8b2f0ae201cc1868aec810b17b431d803b0bde18e435b80851bbe001c1368d4907360e7c1808d89021e13ac1794085861a34f4003843880f71adc018c03101be042c82b4031a3d6059c8304017887a185c82280f7236d002600b84350ae6002435280172bd6518c09480310042024c26c864501dd00c621b80178062005c2b98fb91a96002408780a8806326dc00b8031195e161c1f880091c1215cc7dc8d4b0cc61d4c447877f00f600eca88830b19f101ee180830b0d76362c67c84a701a900c62b9810d040e05f4925401787f6002435295e50ec2005c007837907f6002435295e50ec258441f581412bd614342b98fb900620c1c690810f025201ec3d483bd1f6a34c2018c30d0011005eb0892a5011e12ca004c009002e56140b640098012005e0188e33080e384c00b80d72c2203a42b98fb91ac63ed46d783c502fa04240808cc4806337bc0a58fb51b5e0dcc2b98fb91ac61ba4aec808510fe384c3f29463086e050413780211a1d005e7da8daf0ae6408480f81ed1c260e6c1cf815902d6005c66280310c565d8a00bd01f073615cc0f6858d01fe005c20c4085810a37ba0a5d60f001d00c62b98fb91ac60bfc6cf400983be21cc00480312f021d5c7da81930b0e0404078960f0f7e5f72080c5871f6a162c4fe87bf136e5c2a018c03102020eac643406b8d8a331a018d78102020bfc63a400990e61d5c2b78c57030a00245ef92c126b2172c3b98c150a1a312c2b482ff17fa05f4a568ec3066e0e6c1d39447027a0a3c27486e3006221c2004c8730b0e07543ab8c57078606144a2858b13fa2d1c7ec806b00125c2c3f787f10dfa1bfc0ba868924b249747668c4b01e215a425296732f1a11f4373865d02961faa0c2c36706ee0de41b68bf1168e58146104179a1aa0ce4908416381ee059c90741578ae6055a0aac701247e))) (q (ReplayFast.packedGroup 6 0x19609780030c3a02bc22a8001034201ec08a40598d56002a028c027021200cc0088025020600a403b80590112127c09785550c8a04fc1148291074a4a44028405989820724a5c403382420b4c0448064802300441dd402582120434081803d004e0054014813d0066016432293cb00ce00941a54067a2ee13a202cc12f011a044c0c7403382420b4ca6c808901dd009e0348657003a00f403b80670142029498d8027012a032c097806f0066120c014813501460164241849b05d2001c036876080b3019c0508027012a029498d801d025e01a401e80770cae032c01984830c9a1554251801505b100ce0dd855f277a04f4a234027814a019c00e93070142004c98d812f00465a2400186450c3a0acc36f825900b21cf409880330f9a4b7404f829104520184013808e806701ac02f80331242414a052c01d00ce044c00d898a8147584440c86828143007400d86c301de005c033898b2635019e05080670d8603ba050c01d012e027600d825e80cf0074033884d012e004c04e90e280cf019c04a80ee80db001c00f84b480cf019cb4480ee80cf019c251802301dd019e00e80670c8a04bc08980b480cf004c00e807700ce17e4115806d025e4a7c011817f093e509c0a9406d8226614a033c0670e861b7c00180ee80cf0acc12c8067003a00f403693fb1032028c03b80ef1d72008c9c69847059d019e00e801300ee50ac09785ed0006187433e860300ce01ac39e8131013e1f049328246813f00fcbc59102813b02fc816913f09b243240cc808e812f00c498d40958d8600dc001401d80ba007201cc2d3023a26c469e401780ea00e2002c0170009024e0828004811f03d4002405580aa0012046c0f90009022e99a8004803f007c002408982a20012042c8730009020e2d3800480f34e4c00240778b46001203ac58b000901762b7800480b71d7400240598eb6001201ec5a5000900e64fe8004806f212400386de806b00c4097402586fa1d82010c52f0009007697e80048037148c002401380722c4a001c645000618fa002c01b016e00f400280e700ea01e400983d1251a0dfc1d2835500b23cac44587b92bf63b3434480f12dc20ba2009c079000a02dc00980590ada01d4073801d0162149c20995ac8027581c00d400580f2003c00d803d000a01647da8437304a5e0401a80210192004c1c49790800b006c05b800503be02341e883290b0e0fc40ea80b72dda05945b78119004a222c3dc82b12bf500962b683cf0f5a4974b5f8ea124d63ab40a180c9090e1b9432b87eb05aa12ec150831f0fb1006e04b801b004a02ec05b800502ca15a40ad80b7003600dc1e181ad01420ff43f787f1110e497439c86572dfa1b2a012c165006e06b405080b707864a147ff401b807a006c01280bb006e0c3408c4025807a006c03b80250b1e00743b180b7007a006c02e805b0df600dc0b281192bb221e44438f2f000a044202dc05b0049017601e801d0d3a027caeb405b8b1e11a2012c01d0ec600f400d80250e0e016c352923900ba01de01e83ab013901760cb803d04b2029483a805d0216486a02ec1692a06022a02dc025007a0074383801b0d0606d48bf4031808e00c2026c09b006100eea4584a2806b0dcc01a403980762c62018c04d0255008e89b80032319005e2b7852f09b2132426b9618801700c403b40038006008c43940038be6000c8818023002e17b42f78639007a48c491b91dd01120ae400581ad0036017408b400bafa6002a011c5ed0006457c00b80030be617c42f685ef0c72031c881803900b61d841c881730106030c0758023015244b2011c085004644b2042c1471a55008e1bc80228107025408e8d3c80b7021431c83d30106023c31c85ed0be6005c31d8003007217bc129808507a2034c88180b901a2016a047c6390bda17cc00b863b000600e42f78253010a0f4406983d307aa440c05c80eb011e4f5402dc05b0d560352042c5ed0be6005c31c80390bde09b43b0956f026618e42f685ef0c76000c01c826d0ec2005c2f985bb010a024c075808f287e4d2443140858bda17bc31c8003007209b43b085f3220602e400b85bd0b760af4042840301a60fcc9ad80d50d1e02b469340d5a4660cd48ec40938ec2440c84f908f066a024c06940398bde17b401c40c7818e17b42f7863900731d7c01c876681a71d8422785c0817302e400b80032259031e2f885ef137102e631c85ef0bda17cc0018017220602146d780a9866a458a042c0c30362494c3b0407f817e44fa02fc05f20d501ae035904480c347348e880f7209d017631c80bb002e17cc2f786610dd20534a8a81ad0ebe5f4a015c1bb047a4c1a00bc28b052a000c2f985f10bda18ec12c9103007e01dc23087c124ca01fc03082590c7617c40018295051617cc881805d002e17bc098803f0bda01dc23087c124ca01fc3e3880101ee4354015811e80ff46dc9e691e480c3017400b85f300060a5488185ed0bde41a4836901d05720ce4015887a80bb000c14a85f10c760182015c02b00ba00f2030c06123e2414c09b91e480c301fc03080f7241501fe82e80e520cd005e2f98003052a17c401f9103051617b431d85d904b2070c007807708c21f1c40080850a6e13b400b842b005600f200bc07708c21f04986905323ca01fc00b40858be6000c8818259052a17c401f863b0bda) (q (ReplayFast.packedGroup 5 0x1e0028021010a009c08980070256046c0228038800f00140038009006a04ba004c021010a00bc0038023093d001e042805b000a001c01080270226003c00f800900925d041c680cf024201040169103239a475c8d890b91d624742004c01b0042017400f80cd010a008c0608555000a001c01392e50012003400880410096048c019805f220617bc9d582b90c3a053c0358425025900267da808500460304352802701da010c88194012f5600ec0908033007e017c03584250011010e0608fb501da0acc0428023004e17cc321861d2f560484019805f00d60914816401f800a00840774005800e0084042802700d2044c007802f0036017426b84c909b24b7c01893cb0866046c00a855f0182015c002805b071a033ca4f91db01f644c2002c021010a009c08980310236135c26c92df00d2017401784c9086600542af80c100ae4f2c003800f000a04a4251942d003e0e340678171014d001604280210009001e0108085004e01a4017811300360174027805309ae132426c92df00624f2c21980150abe030402b804300aa0016090849b000e0012021c05b0085015e7da957301d9010e007838d019e010a02ac113004202140298129006202cc03884330b7a128c2dd801f0ec21a8c0c08054803f16f42dd801f0d45014e0278021010a014c09080ef2f561912029c02100a301cc06f81672055013e0108113023600c40958045010a009c01c4049871a033c030404380624f2c219949f000244c407e870f23a500d6090808a8067454c819810b22bd00be03b8084805b01c4a3440258c32000a00ac1d707420ecc11982d1287d002e0168432800f001c26c812e800f04ac09480bd000e584401a80ec800b128c0848103021e043401280150226002c0778031000a02ac0764005801e04ac00280b28017002c00cc0312795002e00a80ab000618743228103021e009403b849f0aaa043401e80270016021c01780c9024203b402c8067009637bc14b836706fa00642338640805f04ac08e8f8f1bde26c435b81a11a3d002e00a86450206009403b849f0aaa044c0868027001604847c78057009204ec322803d09d245dc0178760800b4e2401381b901de024c0028029a2e6457c07e9152800b02246f78063010e15ac4d88d631a4a35ac7d7893f0b8200641be8004802b133426c8025021a040c0848077004e00cc0218121038200a400a804f0093003c05780c50a1651c4024811d01c6438c35b90f301be43c2024cdef1b5e0dcc0294033820604240958049005205640764025821e040c0848027002200a4012803300a2009c26c8077027204bc057850b00c9016603d805900bd) (ReplayFast.packedGroup 4 0x808304bd000600d80050012000c01b80250046000425180070526048401c4009800203ba002c00101de008c00080850d860014016812a800b021400280078002007a002c1212f5500060028009003a1364018808d000210ca002c005003a136400c8031012e023421981b90b7616f435192c1000d0026002801d09b200c40468114800b005c96f801900ea0074002803d014201a4018812b02521b2421984c9093600542af4005803a00640058004800f001c0778005009a044c007931b005200340c780110011003635a86b722b9001e08980ef162a001c015804730a6004c219833f0b7e50bc2514001a93e0002005d2df0d9a002c34e800d10ad005e0108f85003a0014010809b2636017400e802f000a0244010821509921b3c034855f00b6136426b80168043009c01080ee804f128c00e80050242021401380ef0d8600b61498038804f0214034801d005e396c02e84c90abe02847c2849b0d91005e04d801701423e1421992df0d9216ec24d812701820eac02b807c8047001400e40218d82021200dc07500f1001e003801a803f014403f4007800e042c06c91508037453404c915c802302046fa4009a1c2439c07e90e2800b001404e4007a06203f481540058042001c322800501dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38491 : (runProg 6 (evenMask 217) (s38491,get4 s38491 0) p38491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h27 h60 h63 h64 h80 h88 h91 h99 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z6668,(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4449,Z7749,(R Z771 u80 80)⟩,⟨Z1645,Z5092,Z1645,Z1645⟩,⟨Z2574,Z5711,Z2574,Z2574⟩⟩,⟨⟨Z161,Z3877,(R (R Z6939 u16 16) u80 80),Z161⟩,⟨Z1009,Z4680,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5224,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u102 102),Z6060,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z329,Z4083,(R (R (R Z7402 u16 16) u80 80) u99 99),Z329⟩,⟨(R u24 Z1205 24),(R Z4824 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2236 u99 99),Z5377,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6312 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z543,Z4246,(R (R (R Z7482 u16 16) u64 64) u80 80),Z543⟩,⟨Z1453,Z4966,Z1453,Z1453⟩,⟨(R u45 Z2386 45),(R (R Z5527 u27 27) u91 91),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z6512,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z6770 u99 99),(R u65 Z29 65)⟩,⟨Z905,(R (R Z4490 u27 27) u91 91),(R Z7799 u104 104),Z905⟩,⟨Z1731,Z5121,Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z5774,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,(R Z3984 u8 8),(R (R Z7015 u64 64) u104 104),Z182⟩,⟨Z1042,(R (R Z4742 u8 8) u102 102),Z1042,Z1042⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R (R Z5249 u27 27) u91 91) u102 102),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6094,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z380,Z4124,(R (R Z7419 u16 16) u80 80),Z380⟩,⟨(R u93 Z1286 93),(R Z4855 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2262 60),Z5425,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z574,Z4306,Z7546,Z574⟩,⟨(R u93 Z1487 93),(R (R Z4996 u27 27) u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5575,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3427,Z6554,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z6808,(R u65 Z62 65)⟩,⟨Z934,(R Z4519 u102 102),(R Z7842 u64 64),Z934⟩,⟨Z1819,Z5146,Z1819,Z1819⟩,⟨(R Z2676 u124 124),Z5974,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4013 u8 8) u102 102),(R (R Z7188 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1127,(R Z4769 u8 8),Z1127,Z1127⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5283 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2871,Z6178,Z2871,Z2871⟩⟩,⟨⟨Z459,(R Z4154 u102 102),(R (R Z7446 u16 16) u80 80),Z459⟩,⟨Z1335,Z4910,Z1335,Z1335⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5449 u27 27) u91 91),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3198,Z6394,Z3198,Z3198⟩⟩,⟨⟨Z606,Z4354,(R Z7608 u104 104),Z606⟩,⟨(R u29 Z1503 29),(R Z5025 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z5613,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z6586 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R Z6851 u99 99),(R u1 Z99 1)⟩,⟨Z993,Z4568,Z993,Z993⟩,⟨Z1835,(R (R Z5196 u27 27) u91 91),Z1835,Z1835⟩,⟨Z2749,Z6018,Z2749,Z2749⟩⟩,⟨⟨Z287,Z4056,(R (R (R Z7298 u16 16) u80 80) u99 99),Z287⟩,⟨(R u24 Z1154 24),(R Z4797 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 Z2183 106),Z5335,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2942,Z6238,Z2942,Z2942⟩⟩,⟨⟨(R u106 Z498 106),Z4203,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u106 Z498 106)⟩,⟨Z1357,Z4933,Z1357,Z1357⟩,⟨Z2329,(R Z5479 u102 102),Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u127 127),Z6430,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4398,Z7724,(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z5068,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z5663 u27 27) u91 91) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,(R Z6620 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z6688 u64 64),(R u1 Z11 1)⟩,⟨Z776,Z4463,(R Z7768 u64 64),Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z5100,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z5719 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z165,Z3881,(R (R (R Z6945 u16 16) u64 64) u80 80),Z165⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1936,Z5230,Z1936,Z1936⟩,⟨Z2787,(R Z6068 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),(R Z4087 u102 102),(R (R Z7406 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1212 24),(R (R Z4829 u8 8) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2240 u99 99),(R Z5385 u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z556,Z4256,(R (R (R Z7487 u16 16) u64 64) u80 80),Z556⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z4970 u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2409 109),(R Z5533 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z6783 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z920,(R (R Z4494 u27 27) u91 91),(R Z7804 u104 104),Z920⟩,⟨(R Z1736 u42 42),(R (R Z5127 u27 27) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2645 60),(R Z5802 u102 102),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z186,(R Z3992 u8 8),(R (R Z7071 u16 16) u80 80),Z186⟩,⟨(R u93 Z1076 93),(R Z4751 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5256 u27 27) u91 91),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2843,Z6114,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4134,(R (R Z7434 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1307,(R Z4866 u8 8),Z1307,Z1307⟩,⟨Z2273,(R (R Z5431 u27 27) u91 91),Z2273,Z2273⟩,⟨(R (R u60 Z3078 60) u64 64),Z6360,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z581,Z4317,(R Z7560 u64 64),Z581⟩,⟨(R u93 Z1491 93),Z5002,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),(R (R Z5588 u27 27) u91 91),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3437,Z6562,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z6817 u64 64),(R u65 Z66 65)⟩,⟨Z968,Z4531,Z968,Z968⟩,⟨Z1823,Z5155,Z1823,Z1823⟩,⟨(R u49 Z2682 49),Z5988,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R Z4028 u8 8),(R (R (R Z7194 u16 16) u80 80) u104 104),Z247⟩,⟨Z1139,(R Z4773 u8 8),Z1139,Z1139⟩,⟨(R u106 Z2164 106),Z5303,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6194,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z4170,(R (R Z7451 u16 16) u80 80),Z476⟩,⟨Z1343,Z4916,Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R Z5455 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z6406,Z3207,Z3207⟩⟩,⟨⟨(R Z613 u80 80),Z4364,(R Z7631 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),Z5047,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R Z5623 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z6594 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z6858 u104 104),(R u1 Z103 1)⟩,⟨Z997,Z4583,Z997,Z997⟩,⟨Z1858,Z5208,Z1858,Z1858⟩,⟨Z2754,(R Z6028 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u102 102),Z4063,(R (R Z7302 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1164,(R Z4802 u8 8),Z1164,Z1164⟩,⟨(R u106 Z2187 106),Z5348,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z2959 60),(R Z6260 u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z502,(R (R Z4208 u27 27) u91 91),(R (R Z7468 u16 16) u80 80),Z502⟩,⟨Z1424,(R (R Z4940 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z5501,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3316 u124 124),Z6440,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z714,Z4406,(R Z7735 u99 99),Z714⟩,⟨(R u29 Z1556 29),(R (R Z5076 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R (R Z5670 u27 27) u91 91),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,(R (R Z6628 u64 64) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z6704,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4472 u27 27) u91 91),(R (R Z7773 u99 99) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5105,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z5738,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z3885,Z6987,Z173⟩,⟨Z1030,(R Z4734 u8 8),Z1030,Z1030⟩,⟨Z1945,Z5236,Z1945,Z1945⟩,⟨(R u63 Z2802 63),Z6078,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z340,Z4104,(R (R (R Z7410 u16 16) u64 64) u80 80),Z340⟩,⟨(R u24 Z1223 24),(R (R (R Z4839 u8 8) u27 27) u91 91),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u60 Z2248 60),Z5406,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R (R Z6326 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z562 u91 91),Z4270,Z7497,(R Z562 u91 91)⟩,⟨(R u29 Z1471 29),(R (R Z4979 u27 27) u91 91),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R Z5542 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R Z6536 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z6787 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z924,(R (R Z4505 u27 27) u91 91),(R (R Z7811 u64 64) u104 104),Z924⟩,⟨Z1754,(R (R Z5133 u27 27) u91 91),Z1754,Z1754⟩,⟨Z2660,Z5855,Z2660,Z2660⟩⟩,⟨⟨Z190,(R Z4000 u8 8),(R (R Z7078 u16 16) u80 80),Z190⟩,⟨Z1091,(R Z4755 u8 8),Z1091,Z1091⟩,⟨Z2047,Z5263,Z2047,Z2047⟩,⟨(R u24 Z2850 24),(R Z6136 u99 99),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4143 u27 27) u91 91),(R (R Z7438 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1317,(R Z4894 u8 8),Z1317,Z1317⟩,⟨(R u106 Z2281 106),Z5437,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3158,(R Z6368 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R Z590 u16 16),Z4326,(R Z7580 u104 104),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),Z5008,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z5596 u27 27) u91 91),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R (R Z6570 u99 99) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z6839 u99 99),(R u65 Z70 65)⟩,⟨(R Z984 u91 91),Z4538,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1827,(R Z5163 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z5996 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z265,(R Z4034 u8 8),(R (R Z7200 u16 16) u80 80),Z265⟩,⟨(R Z1143 u88 88),(R Z4782 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2173 106),Z5314,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2895 49),(R Z6202 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4190,(R (R (R Z7455 u16 16) u80 80) u99 99),Z486⟩,⟨Z1348,Z4923,Z1348,Z1348⟩,⟨(R u109 Z2320 109),Z5462,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6414 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4374 u27 27) u91 91),(R (R Z7697 u99 99) u104 104),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5058,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z5645,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R Z6602 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z6868 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1001 24),(R Z4602 u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5212,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2764,Z6038,Z2764,Z2764⟩⟩,⟨⟨Z300,Z4068,Z7357,Z300⟩,⟨Z1193,(R Z4809 u8 8),Z1193,Z1193⟩,⟨Z2198,(R (R Z5358 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u106 Z2989 106),Z6284,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z506,Z4215,(R (R (R Z7473 u16 16) u64 64) u80 80),Z506⟩,⟨(R u60 Z1428 60),Z4950,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2358 109),(R Z5512 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z6494,Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4422 u27 27) u91 91),(R Z7741 u104 104),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5082,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R (R (R Z5678 u27 27) u91 91) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,Z6644,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z6723 u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4478 u27 27) u91 91) u102 102),(R (R Z7786 u64 64) u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5113,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z5745,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,(R Z3975 u8 8),(R Z7010 u104 104),Z178⟩,⟨(R Z1037 u88 88),(R Z4738 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1950,Z5243,Z1950,Z1950⟩,⟨(R u103 Z2819 103),Z6086,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4115,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u103 Z344 103)⟩,⟨Z1254,(R (R (R Z4845 u8 8) u27 27) u91 91),Z1254,Z1254⟩,⟨(R u60 Z2252 60),(R (R Z5419 u27 27) u91 91),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R (R Z6334 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,(R Z4280 u102 102),Z7519,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),Z4985,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2456 u64 64),(R Z5554 u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,Z6546,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z6791 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z930,Z4514,(R (R Z7817 u64 64) u104 104),Z930⟩,⟨(R Z1788 u39 39),(R Z5139 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,Z5956,Z2667,Z2667⟩⟩,⟨⟨Z194,(R Z4006 u8 8),(R Z7120 u104 104),Z194⟩,⟨(R u24 Z1108 24),(R (R Z4759 u8 8) u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2096 45),Z5275,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u24 Z2859 24),Z6156,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R (R Z7442 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1327,Z4906,Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R (R Z5443 u27 27) u91 91),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6384,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4334 u102 102),Z7590,Z599⟩,⟨(R u93 Z1499 93),Z5017,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z5603,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R Z6578 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,Z6845,(R u1 Z89 1)⟩,⟨Z989,Z4547,Z989,Z989⟩,⟨Z1831,Z5183,Z1831,Z1831⟩,⟨Z2736,Z6008,Z2736,Z2736⟩⟩,⟨⟨Z276,(R Z4044 u8 8),(R (R Z7271 u64 64) u104 104),Z276⟩,⟨(R Z1147 u88 88),(R Z4788 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2177 106),(R Z5318 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2928 113),Z6212,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4196,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),(R u106 Z492 106)⟩,⟨Z1353,Z4927,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z5471,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3305,Z6422,Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4382,(R Z7708 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R (R Z5657 u27 27) u91 91),Z2522,Z2522⟩,⟨Z3521,(R Z6610 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3873,(R (R Z6933 u16 16) u80 80),(R Z139 u99 99)⟩,⟨Z1005,(R Z4614 u102 102),Z1005,Z1005⟩,⟨(R (R Z1869 u99 99) u104 104),Z5218,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2775,Z6048,Z2775,Z2775⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4074 u27 27) u91 91),(R Z7382 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1198 u88 88),(R Z4815 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z5367,Z2215,Z2215⟩,⟨(R Z2994 u124 124),(R (R Z6300 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z525,(R Z4220 u102 102),(R (R Z7477 u16 16) u80 80),Z525⟩,⟨(R u60 Z1432 60),(R Z4957 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2365 109),(R (R Z5521 u27 27) u91 91),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z6502 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z746 u16 16),Z4430,(R Z7745 u104 104),(R Z746 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5088,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2555 113),(R (R Z5698 u27 27) u91 91),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z6658,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z6672 u64 64),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),Z4450,Z7750,(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5093 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z5712,Z2575,Z2575⟩⟩,⟨⟨(R Z162 u8 8),Z3878,(R (R Z6941 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1017,Z4686,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5225,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2784 u102 102),Z6062,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u103 Z330 103),Z4084,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u103 Z330 103)⟩,⟨(R u24 Z1206 24),(R (R (R Z4826 u8 8) u27 27) u91 91),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2237 u99 99),Z5378,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6313 u16 16) u80 80) u99 99),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z545,Z4247,(R (R Z7484 u16 16) u80 80),Z545⟩,⟨Z1456,(R (R Z4967 u27 27) u91 91),Z1456,Z1456⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5528 u27 27) u91 91),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,Z6516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R (R Z6779 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z906,(R (R Z4491 u27 27) u91 91),(R Z7801 u104 104),Z906⟩,⟨(R Z1733 u42 42),Z5122,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2616 113),Z5777,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,(R Z3986 u8 8),Z7017,Z183⟩,⟨(R u29 Z1044 29),(R Z4745 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5252 u27 27) u91 91),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R Z2835 u127 127),Z6096,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4126,(R (R Z7420 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R Z4857 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2269 106),Z5426,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6350,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z575,Z4308,Z7552,Z575⟩,⟨(R u93 Z1488 93),(R (R Z4997 u27 27) u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,Z5577,Z2467,Z2467⟩,⟨Z3430,Z6556,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z6809 u99 99),(R u65 Z63 65)⟩,⟨Z946,(R Z4520 u102 102),(R Z7851 u64 64),Z946⟩,⟨Z1820,(R Z5148 u102 102),Z1820,Z1820⟩,⟨(R Z2678 u124 124),Z5976,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4014 u8 8) u102 102),(R (R Z7189 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1128,(R Z4770 u8 8),Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z5298,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,Z6182,Z2877,Z2877⟩⟩,⟨⟨Z460,(R Z4156 u102 102),(R (R Z7447 u16 16) u80 80),Z460⟩,⟨Z1336,Z4911,Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R (R Z5450 u27 27) u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3199,Z6396,Z3199,Z3199⟩⟩,⟨⟨Z607,Z4356,(R (R Z7611 u64 64) u104 104),Z607⟩,⟨(R u29 Z1504 29),(R Z5027 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z5615,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,(R Z6588 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R Z6853 u99 99),(R u1 Z100 1)⟩,⟨(R u24 Z994 24),Z4572,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1836,(R Z5199 u102 102),Z1836,Z1836⟩,⟨Z2750,Z6020,Z2750,Z2750⟩⟩,⟨⟨Z290,Z4060,(R (R (R Z7299 u16 16) u80 80) u104 104),Z290⟩,⟨(R u24 Z1155 24),(R Z4799 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 Z2184 106),Z5341,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,Z6242,Z2946,Z2946⟩⟩,⟨⟨Z499,Z4204,(R (R (R Z7465 u16 16) u80 80) u104 104),Z499⟩,⟨Z1358,Z4935,Z1358,Z1358⟩,⟨(R u45 Z2331 45),Z5495,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6432,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4400,(R Z7732 u64 64),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z5069,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),(R (R Z5666 u27 27) u91 91),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3561,(R Z6622 u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6692,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4469 u27 27) u91 91),(R (R Z7769 u99 99) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5102,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z5720 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3882,Z6956,(R Z166 u8 8)⟩,⟨Z1024,Z4714,Z1024,Z1024⟩,⟨Z1937,Z5231,Z1937,Z1937⟩,⟨(R u63 Z2789 63),(R Z6070 u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z334,(R Z4088 u102 102),(R (R Z7407 u16 16) u80 80),Z334⟩,⟨(R u24 Z1214 24),(R Z4834 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2241 u99 99),(R Z5386 u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u91 91),Z4258,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z559 u91 91)⟩,⟨(R (R Z1464 u91 91) u124 124),Z4973,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5536,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z6528,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R (R Z6784 u16 16) u80 80) u99 99),Z35⟩,⟨Z921,(R (R Z4495 u27 27) u91 91),(R (R Z7807 u64 64) u104 104),Z921⟩,⟨(R Z1737 u42 42),(R (R Z5128 u27 27) u91 91),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u60 Z2646 60),(R Z5805 u102 102),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z187,(R Z3994 u8 8),(R (R Z7072 u16 16) u80 80),Z187⟩,⟨(R u93 Z1077 93),(R Z4752 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,Z5258,Z2041,Z2041⟩,⟨(R u24 Z2844 24),Z6118,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4135,(R (R (R Z7435 u16 16) u80 80) u99 99),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1310,(R (R Z4871 u8 8) u102 102),Z1310,Z1310⟩,⟨Z2275,Z5432,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6362,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,Z4318,(R Z7565 u64 64),Z585⟩,⟨(R u93 Z1492 93),(R Z5003 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5592 u27 27) u91 91),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3451,Z6564,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z6829,(R u65 Z67 65)⟩,⟨Z969,Z4532,Z969,Z969⟩,⟨Z1824,(R Z5159 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z5990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z255,(R Z4030 u8 8),(R (R Z7197 u16 16) u80 80),Z255⟩,⟨Z1140,(R Z4774 u8 8),Z1140,Z1140⟩,⟨(R u106 Z2165 106),Z5305,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6196,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z482 u42 42),Z4174,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z482 u42 42)⟩,⟨Z1344,Z4917,Z1344,Z1344⟩,⟨(R u109 Z2317 109),Z5458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z6408,Z3208,Z3208⟩⟩,⟨⟨(R Z614 u80 80),Z4369,(R Z7632 u64 64),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z5049,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z5638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z6596 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z6859 u104 104),(R u1 Z104 1)⟩,⟨Z998,Z4584,Z998,Z998⟩,⟨Z1859,Z5209,Z1859,Z1859⟩,⟨Z2755,Z6032,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u102 102),Z4064,(R (R Z7303 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1190,(R Z4803 u8 8),Z1190,Z1190⟩,⟨(R u106 Z2188 106),(R (R Z5353 u27 27) u91 91),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2978 106),(R Z6262 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4210,(R (R Z7470 u16 16) u80 80),(R u106 Z503 106)⟩,⟨Z1425,Z4941,Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z5504,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,Z6442,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),Z4408,(R Z7736 u99 99),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5077,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2532 49),(R (R (R Z5674 u27 27) u91 91) u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z6630,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z6708 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4473 u27 27) u91 91),(R (R Z7774 u99 99) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5106 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z5739,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z174,Z3886,Z6994,Z174⟩,⟨Z1031,(R Z4735 u8 8),Z1031,Z1031⟩,⟨Z1947,(R Z5238 u102 102),Z1947,Z1947⟩,⟨(R Z2810 u39 39),Z6080,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z341 103),Z4106,(R (R Z7412 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R (R (R Z4840 u8 8) u27 27) u91 91) u102 102),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2249,Z5408,Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R (R Z6328 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z563 u91 91),Z4276,Z7498,(R Z563 u91 91)⟩,⟨(R u29 Z1473 29),Z4980,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5546,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3382,(R Z6538 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R (R Z6788 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z925,(R (R Z4506 u27 27) u91 91),(R Z7812 u104 104),Z925⟩,⟨(R Z1761 u102 102),(R (R Z5134 u27 27) u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2661,Z5858,Z2661,Z2661⟩⟩,⟨⟨Z191,(R (R (R Z4001 u8 8) u27 27) u91 91),(R (R Z7080 u16 16) u80 80),Z191⟩,⟨Z1095,(R (R (R Z4756 u8 8) u27 27) u91 91),Z1095,Z1095⟩,⟨(R Z2051 u39 39),Z5264,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,Z6146,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4144 u27 27) u91 91),(R (R Z7439 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1321,(R Z4899 u8 8),Z1321,Z1321⟩,⟨(R u106 Z2283 106),Z5438,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6378,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4329,Z7581,(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),Z5010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z5598,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R (R Z6572 u99 99) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z6840 u104 104),(R u65 Z71 65)⟩,⟨Z985,Z4540,Z985,Z985⟩,⟨Z1828,Z5178,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z5998 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,(R Z4036 u8 8),(R (R (R Z7201 u16 16) u64 64) u80 80),Z267⟩,⟨(R Z1144 u88 88),(R Z4784 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2174 106),(R (R Z5315 u27 27) u91 91),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2901 49),(R Z6204 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z488,Z4192,(R (R (R Z7456 u16 16) u80 80) u99 99),Z488⟩,⟨Z1349,Z4924,Z1349,Z1349⟩,⟨(R u109 Z2321 109),(R Z5464 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6416 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4376 u27 27) u91 91),(R Z7702 u99 99),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5059,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z5648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R Z6604 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z6873 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1002 24),(R Z4604 u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5213 u102 102),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2769,(R (R Z6042 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z314,Z4070,(R Z7365 u99 99),Z314⟩,⟨(R Z1195 u88 88),(R Z4811 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,(R (R Z5359 u27 27) u91 91),Z2199,Z2199⟩,⟨Z2990,(R (R Z6294 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4216,(R (R Z7474 u16 16) u80 80),Z512⟩,⟨(R u60 Z1429 60),(R (R Z4954 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2359 109),Z5515,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3321,Z6496,Z3321,Z3321⟩⟩,⟨⟨Z722,Z4426,(R Z7742 u104 104),Z722⟩,⟨(R u93 Z1581 93),Z5083,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R (R Z5693 u27 27) u91 91),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3616,Z6648,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R Z6749 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z883,(R (R (R Z4479 u27 27) u91 91) u102 102),(R (R Z7796 u64 64) u99 99),Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5115 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z5748,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,(R Z3976 u8 8),(R Z7011 u104 104),Z179⟩,⟨(R Z1038 u88 88),(R (R (R Z4739 u8 8) u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2019 103),Z5245,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,Z6088,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z345 103),Z4116,(R (R Z7416 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u29 Z1260 29),(R (R (R Z4847 u8 8) u27 27) u91 91),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 Z2259 60),Z5420,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),(R (R Z6336 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,Z4292,(R Z7522 u99 99),Z568⟩,⟨(R u93 Z1484 93),(R (R Z4991 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5555 u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3413,Z6548,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z931,Z4515,(R Z7832 u64 64),Z931⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨Z2670,Z5964,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z195 1),(R Z4007 u8 8),(R Z7127 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),(R Z4764 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2107 u42 42),(R Z5279 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2861 u64 64),(R Z6168 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4150,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1329,Z4907,Z1329,Z1329⟩,⟨(R u45 Z2298 45),(R (R Z5444 u27 27) u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3183 u61 61),Z6386,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z600,(R Z4336 u102 102),(R (R Z7597 u99 99) u104 104),Z600⟩,⟨Z1500,Z5019,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z5604,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z6580 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R Z6847 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z990 24),Z4548,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1832,Z5185,Z1832,Z1832⟩,⟨Z2737,Z6010,Z2737,Z2737⟩⟩,⟨⟨Z281,Z4050,(R Z7291 u64 64),Z281⟩,⟨Z1148,(R Z4789 u8 8),Z1148,Z1148⟩,⟨(R u106 Z2178 106),Z5322,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2933 113),Z6216,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4198,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u106 Z495 106)⟩,⟨Z1354,(R Z4928 u102 102),Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R Z5475 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,Z6424,Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R Z7709 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5063,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),(R (R Z5658 u27 27) u91 91),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z6612 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z6935 u16 16) u80 80),Z141⟩,⟨(R u24 Z1006 24),(R Z4615 u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1870 u104 104),Z5220,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2778,Z6050,Z2778,Z2778⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4075 u27 27) u91 91),(R (R Z7398 u16 16) u80 80),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1199 u88 88),(R Z4816 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,Z5368,Z2219,Z2219⟩,⟨Z2999,(R (R Z6306 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z536 u27 27),Z4231,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z536 u27 27)⟩,⟨(R u60 Z1433 60),Z4960,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2382,(R (R Z5522 u27 27) u91 91),Z2382,Z2382⟩,⟨Z3331,(R Z6504 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z747 u16 16),Z4432,(R Z7746 u104 104),(R Z747 u16 16)⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R (R Z5700 u27 27) u91 91),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z6660,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6676,(R u1 Z5 1)⟩,⟨(R Z773 u80 80),Z4454,(R Z7753 u64 64),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z5096,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z5713,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3879,(R (R Z6943 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1018,Z4687,Z1018,Z1018⟩,⟨(R u109 Z1917 109),(R Z5226 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2785 u102 102),Z6064,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z331,(R Z4085 u102 102),(R (R Z7404 u16 16) u80 80),Z331⟩,⟨(R u24 Z1208 24),(R Z4827 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2238,Z5380,Z2238,Z2238⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z6314 u16 16) u80 80) u99 99),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z547,Z4248,(R (R (R Z7485 u16 16) u64 64) u80 80),Z547⟩,⟨(R (R Z1461 u91 91) u124 124),Z4968,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z5530 u27 27) u91 91),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,Z6518,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R (R Z6780 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z907,(R (R Z4492 u27 27) u91 91),(R (R Z7802 u64 64) u104 104),Z907⟩,⟨(R Z1734 u42 42),Z5123,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2626 u99 99),Z5779,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z184,(R Z3988 u8 8),(R Z7036 u64 64),Z184⟩,⟨Z1065,(R Z4747 u8 8),Z1065,Z1065⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5253 u27 27) u91 91),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z6098 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4130,(R (R Z7421 u16 16) u80 80),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z4859 u8 8) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2270 106),Z5427,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6352,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z579,Z4314,Z7554,Z579⟩,⟨(R u93 Z1489 93),(R (R Z4998 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,Z5579,Z2473,Z2473⟩,⟨Z3433,Z6558,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R Z6810 u104 104),(R u65 Z64 65)⟩,⟨Z959,Z4529,Z959,Z959⟩,⟨Z1821,Z5151,Z1821,Z1821⟩,⟨(R Z2679 u124 124),Z5978,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4016 u8 8) u102 102),(R (R Z7191 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1131,(R Z4771 u8 8),Z1131,Z1131⟩,⟨(R u109 Z2122 109),Z5299,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u104 104),Z6184,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z465,Z4165,(R (R Z7448 u16 16) u80 80),Z465⟩,⟨Z1337,(R Z4912 u102 102),Z1337,Z1337⟩,⟨(R u109 Z2314 109),(R (R Z5452 u27 27) u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z6398 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z611,Z4361,(R Z7617 u64 64),Z611⟩,⟨(R u29 Z1505 29),Z5043,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R Z5620 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,(R Z6590 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R (R Z6855 u64 64) u99 99),(R u1 Z101 1)⟩,⟨(R u24 Z995 24),Z4574,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1837,Z5203,Z1837,Z1837⟩,⟨Z2751,Z6024,Z2751,Z2751⟩⟩,⟨⟨Z294,Z4061,(R (R Z7300 u16 16) u80 80),Z294⟩,⟨(R u24 Z1156 24),(R Z4800 u8 8),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u106 Z2185 106),Z5342,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2947 60),Z6254,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4206 u27 27) u91 91),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u106 Z500 106)⟩,⟨Z1359,Z4938,Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z5497,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),Z6434,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4401,(R (R Z7733 u99 99) u104 104),(R Z695 u16 16)⟩,⟨Z1553,Z5071,Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R (R Z5667 u27 27) u91 91),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R Z6624 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z6696,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4470 u27 27) u91 91),(R (R Z7771 u99 99) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5103 u27 27) u91 91),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z5721 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3883,Z6982,(R Z167 u8 8)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z1940,Z5233,Z1940,Z1940⟩,⟨(R u63 Z2792 63),(R Z6072 u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u103 Z335 103),Z4099,(R (R Z7408 u16 16) u80 80),(R u103 Z335 103)⟩,⟨(R u24 Z1216 24),(R Z4836 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2242,(R Z5388 u102 102),Z2242,Z2242⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6322 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z560,Z4262,Z7490,Z560⟩,⟨(R Z1465 u124 124),Z4974,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2412 109),Z5537,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z6532 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z6785 u16 16) u80 80) u104 104),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4496 u27 27) u91 91),(R Z7808 u104 104),Z922⟩,⟨(R u106 Z1752 106),(R (R (R Z5129 u27 27) u91 91) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u60 Z2648 60),(R Z5807 u102 102),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z188,(R Z3996 u8 8),(R (R (R Z7074 u16 16) u80 80) u104 104),Z188⟩,⟨(R u93 Z1082 93),(R Z4753 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2042,(R Z5259 u102 102),Z2042,Z2042⟩,⟨Z2846,Z6126,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z408 1)⟩,⟨Z1311,(R (R Z4872 u8 8) u102 102),Z1311,Z1311⟩,⟨Z2277,Z5433,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4322 u27 27) u91 91),(R Z7566 u64 64),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),Z5006,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5593 u27 27) u91 91),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3452,(R Z6566 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z6830 u99 99),(R u65 Z68 65)⟩,⟨Z972,Z4534,Z972,Z972⟩,⟨Z1825,(R Z5160 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z5992,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z256,(R Z4032 u8 8),(R (R Z7198 u16 16) u80 80),Z256⟩,⟨Z1141,(R (R Z4775 u8 8) u102 102),Z1141,Z1141⟩,⟨(R u106 Z2166 106),Z5308,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6198 u99 99),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u42 42),Z4176,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),(R Z483 u42 42)⟩,⟨Z1345,Z4921,Z1345,Z1345⟩,⟨(R u109 Z2318 109),Z5459,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6410,Z3209,Z3209⟩⟩,⟨⟨Z615,Z4370,(R Z7689 u104 104),Z615⟩,⟨(R u29 Z1509 29),Z5052,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z5639,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R (R Z6598 u64 64) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R Z6860 u104 104),(R u65 Z115 65)⟩,⟨Z999,(R Z4599 u102 102),Z999,Z999⟩,⟨Z1860,(R (R Z5210 u27 27) u91 91),Z1860,Z1860⟩,⟨Z2757,Z6034,Z2757,Z2757⟩⟩,⟨⟨(R Z298 u102 102),Z4065,(R (R Z7305 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1191,(R (R Z4804 u8 8) u102 102),Z1191,Z1191⟩,⟨Z2189,(R (R (R Z5354 u27 27) u91 91) u102 102),Z2189,Z2189⟩,⟨Z2979,(R Z6264 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u106 Z504 106),Z4211,(R (R Z7471 u16 16) u80 80),(R u106 Z504 106)⟩,⟨(R u60 Z1426 60),Z4942,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2339 45),(R (R Z5509 u27 27) u91 91),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6444,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),Z4414,(R Z7738 u99 99),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z5078,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z6632,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R Z6710 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4476 u27 27) u91 91),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5109,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z5741,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z175,Z3934,(R (R Z7001 u99 99) u104 104),Z175⟩,⟨Z1035,(R Z4736 u8 8),Z1035,Z1035⟩,⟨Z1948,Z5241,Z1948,Z1948⟩,⟨(R u103 Z2816 103),Z6082,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4108,(R (R Z7413 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R (R Z4843 u8 8) u27 27) u91 91),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u60 Z2250 60),Z5413,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R (R Z6330 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4277 u102 102),(R Z7500 u64 64),(R Z564 u91 91)⟩,⟨(R u29 Z1475 29),Z4981,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,Z5549,Z2435,Z2435⟩,⟨Z3384,(R Z6540 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R (R Z6789 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z926,(R (R Z4508 u27 27) u91 91),(R Z7813 u104 104),Z926⟩,⟨(R Z1786 u39 39),(R (R Z5136 u27 27) u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2664,Z5864,Z2664,Z2664⟩⟩,⟨⟨Z192,(R (R (R Z4002 u8 8) u27 27) u91 91),(R (R (R Z7081 u16 16) u64 64) u80 80),Z192⟩,⟨(R u24 Z1098 24),(R Z4757 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5266,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2853 24),Z6148,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4145,(R (R Z7440 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1322,Z4904,Z1322,Z1322⟩,⟨Z2286,Z5439,Z2286,Z2286⟩,⟨(R (R Z3180 u61 61) u64 64),Z6380,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4330,Z7582,Z593⟩,⟨(R u93 Z1497 93),(R Z5012 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2495 49),(R Z5599 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3458,(R Z6574 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3810,Z6841,Z87⟩,⟨(R Z986 u91 91),Z4545,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1829,Z5179,Z1829,Z1829⟩,⟨Z2731,(R Z6000 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),(R Z4042 u8 8),(R (R Z7257 u99 99) u104 104),(R Z270 u8 8)⟩,⟨(R Z1145 u88 88),(R Z4785 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2175 106),Z5316,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u49 Z2907 49),Z6208,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4194,(R (R (R Z7457 u16 16) u80 80) u99 99),(R u106 Z489 106)⟩,⟨Z1351,(R (R Z4925 u27 27) u91 91),Z1351,Z1351⟩,⟨(R u109 Z2322 109),Z5467,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6418 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R Z7706 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5060,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R (R Z5653 u27 27) u91 91),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z6606 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z6883 u64 64),(R u65 Z126 65)⟩,⟨Z1003,(R Z4606 u102 102),Z1003,Z1003⟩,⟨(R (R Z1867 u99 99) u104 104),Z5216,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2771,(R (R Z6044 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z317,Z4072,(R Z7371 u104 104),Z317⟩,⟨(R Z1196 u88 88),(R Z4813 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,(R (R Z5361 u27 27) u91 91),Z2209,Z2209⟩,⟨(R u106 Z2991 106),(R (R Z6296 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z513,(R Z4218 u102 102),(R (R Z7475 u16 16) u80 80),Z513⟩,⟨Z1430,Z4955,Z1430,Z1430⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5516,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3323,(R Z6498 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4428,(R Z7743 u104 104),Z724⟩,⟨(R u93 Z1582 93),Z5084,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R (R Z5694 u27 27) u91 91),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,Z6654,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z6756 u104 104),(R u65 Z27 65)⟩,⟨Z894,(R (R (R Z4480 u27 27) u91 91) u102 102),(R Z7797 u104 104),Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5117,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z5757 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,(R Z3980 u8 8),(R Z7012 u104 104),Z180⟩,⟨(R Z1040 u88 88),(R Z4740 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5247 u27 27) u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2823 103),Z6090,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4122,(R (R Z7417 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u29 Z1261 29),(R Z4849 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2260,Z5421,Z2260,Z2260⟩,⟨(R u60 Z3067 60),(R (R Z6342 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,Z4296,Z7524,Z569⟩,⟨(R u93 Z1485 93),(R (R Z4992 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5557 u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,Z6550,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6803,(R u1 Z44 1)⟩,⟨Z932,Z4516,Z7833,Z932⟩,⟨(R Z1791 u39 39),Z5143,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2673,(R (R Z5970 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u8 8),(R Z7129 u104 104),(R u65 Z221 65)⟩,⟨Z1114,(R Z4766 u8 8),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5280 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2867,Z6172,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4151,(R (R (R Z7444 u16 16) u80 80) u99 99),(R u65 Z447 65)⟩,⟨Z1330,Z4908,Z1330,Z1330⟩,⟨(R u45 Z2299 45),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,Z6388,Z3195,Z3195⟩⟩,⟨⟨Z601,Z4347,(R Z7605 u104 104),Z601⟩,⟨(R u29 Z1501 29),(R Z5023 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z5606,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z6582 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R (R Z6848 u99 99) u104 104),(R u1 Z91 1)⟩,⟨Z991,(R Z4555 u102 102),Z991,Z991⟩,⟨Z1833,Z5188,Z1833,Z1833⟩,⟨Z2742,Z6012,Z2742,Z2742⟩⟩,⟨⟨Z284,Z4052,(R Z7292 u64 64),Z284⟩,⟨(R u24 Z1149 24),(R (R Z4790 u8 8) u102 102),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 Z2180 106),Z5325,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2934 113),Z6228,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z496,Z4200,(R (R (R Z7462 u16 16) u80 80) u104 104),Z496⟩,⟨Z1355,Z4931,Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z5476 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,Z6426,Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4386 u102 102),(R (R Z7711 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5064 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R (R Z5659 u27 27) u91 91),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R Z6616 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z149,Z3875,(R (R Z6936 u16 16) u80 80),Z149⟩,⟨(R u24 Z1007 24),(R Z4616 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1871,Z5222,Z1871,Z1871⟩,⟨(R Z2781 u102 102),Z6052,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4078,(R (R Z7400 u16 16) u80 80),(R (R Z325 u8 8) u39 39)⟩,⟨(R u24 Z1202 24),(R (R Z4817 u8 8) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2222,(R Z5373 u102 102),Z2222,Z2222⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6308 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z539,Z4232,(R (R Z7480 u16 16) u80 80),Z539⟩,⟨Z1450,Z4962,Z1450,Z1450⟩,⟨(R u45 Z2383 45),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z6508,Z3333,Z3333⟩⟩,⟨⟨(R Z748 u16 16),(R Z4434 u102 102),(R (R Z7747 u64 64) u104 104),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5090 u27 27) u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z5703 u27 27) u91 91),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z6662,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z6680,(R u1 Z8 1)⟩,⟨(R Z774 u80 80),Z4462,(R Z7758 u64 64),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z5098,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z5715,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3880,(R (R Z6944 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1019,Z4688,Z1019,Z1019⟩,⟨Z1934,Z5229,Z1934,Z1934⟩,⟨(R Z2786 u102 102),(R Z6066 u99 99),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z332,(R Z4086 u102 102),(R (R Z7405 u16 16) u80 80),Z332⟩,⟨(R u24 Z1210 24),(R Z4828 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2239 u99 99),(R Z5384 u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z6316 u16 16) u80 80) u99 99),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4254,(R (R Z7486 u16 16) u80 80),Z551⟩,⟨(R (R Z1462 u91 91) u124 124),Z4969,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5532,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3352,Z6520,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z6782 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4493 u27 27) u91 91),(R Z7803 u104 104),Z908⟩,⟨Z1735,Z5125,Z1735,Z1735⟩,⟨Z2628,Z5784,Z2628,Z2628⟩⟩,⟨⟨Z185,(R Z3990 u8 8),(R (R Z7069 u16 16) u80 80),Z185⟩,⟨(R u93 Z1070 93),(R Z4749 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5254 u27 27) u91 91),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2841,(R (R Z6112 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4133,(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1304 u91 91),(R Z4864 u8 8),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u106 Z2272 106),Z5429,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6358,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z580,Z4316,Z7555,Z580⟩,⟨(R u93 Z1490 93),(R (R Z5000 u27 27) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5587 u27 27) u91 91),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3434,Z6560,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,Z6815,(R u65 Z65 65)⟩,⟨(R Z960 u27 27),Z4530,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1822,Z5153,Z1822,Z1822⟩,⟨(R Z2680 u124 124),Z5980,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z244,(R Z4027 u8 8),(R (R Z7192 u16 16) u80 80),Z244⟩,⟨Z1138,(R (R (R Z4772 u8 8) u27 27) u91 91),Z1138,Z1138⟩,⟨(R u109 Z2128 109),Z5301,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2888 u88 88),Z6192,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z471,Z4167,(R (R Z7449 u16 16) u80 80),Z471⟩,⟨Z1342,Z4915,Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z5454,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R Z6400 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z612 u80 80),Z4362,(R Z7622 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5045,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R Z5621 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z6592 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z6856 u104 104),(R u1 Z102 1)⟩,⟨(R u24 Z996 24),Z4576,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,Z5204,Z1838,Z1838⟩,⟨Z2752,(R Z6026 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R Z295 u102 102),Z4062,(R (R Z7301 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u24 Z1158 24),(R (R (R Z4801 u8 8) u27 27) u91 91),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2186 106),(R Z5343 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z2957 60),(R Z6258 u99 99),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4207 u27 27) u91 91),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u106 Z501 106)⟩,⟨Z1413,Z4939,Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z5499,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6436,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4402,(R Z7734 u99 99),Z696⟩,⟨(R u29 Z1555 29),Z5075,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R (R Z5668 u27 27) u91 91),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R (R Z6626 u64 64) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z6698 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4471 u27 27) u91 91),(R (R Z7772 u99 99) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z5104,Z1659,Z1659⟩,⟨(R u49 Z2587 49),(R Z5723 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z172,Z3884,(R Z6984 u104 104),Z172⟩,⟨Z1029,(R Z4733 u8 8),Z1029,Z1029⟩,⟨Z1943,(R (R Z5235 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u63 Z2796 63),Z6074,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z336 103),Z4100,(R (R Z7409 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R u24 Z1219 24),(R (R (R Z4838 u8 8) u27 27) u91 91),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2247,Z5404,Z2247,Z2247⟩,⟨(R u60 Z3054 60),(R (R Z6324 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4266 u27 27) u91 91),Z7495,(R Z561 u91 91)⟩,⟨(R u29 Z1468 29),Z4977,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5540,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,(R Z6534 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R (R Z6786 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z923,(R (R Z4498 u27 27) u91 91),(R Z7809 u104 104),Z923⟩,⟨(R u106 Z1753 106),(R (R Z5132 u27 27) u91 91),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2651,(R Z5809 u102 102),Z2651,Z2651⟩⟩,⟨⟨Z189,(R Z3998 u8 8),(R (R Z7077 u16 16) u80 80),Z189⟩,⟨(R u93 Z1083 93),(R Z4754 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2044,Z5262,Z2044,Z2044⟩,⟨(R u24 Z2847 24),(R Z6134 u99 99),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4142 u27 27) u91 91),(R (R Z7437 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1316,(R (R Z4874 u8 8) u102 102),Z1316,Z1316⟩,⟨(R u106 Z2279 106),(R Z5434 u102 102),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6366 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4324 u27 27) u91 91),Z7578,(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),Z5007,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5594 u27 27) u91 91),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3454,(R Z6568 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z6831 u104 104),(R u65 Z69 65)⟩,⟨(R Z983 u91 91),Z4537,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1826,(R Z5161 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z5994 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z264,(R Z4033 u8 8),(R (R Z7199 u16 16) u80 80),Z264⟩,⟨(R Z1142 u88 88),(R Z4780 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2171 106),Z5313,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6200 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z485 u42 42),Z4182,(R (R (R Z7454 u16 16) u80 80) u99 99),(R Z485 u42 42)⟩,⟨Z1347,Z4922,Z1347,Z1347⟩,⟨(R u109 Z2319 109),Z5460,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6412,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4373 u27 27) u91 91),Z7692,(R Z616 u80 80)⟩,⟨(R u29 Z1510 29),Z5057,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),Z5641,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,(R (R Z6600 u64 64) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z6861 u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1000 24),(R Z4600 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1864,Z5211,Z1864,Z1864⟩,⟨Z2762,Z6036,Z2762,Z2762⟩⟩,⟨⟨(R Z299 u102 102),Z4066,(R Z7323 u99 99),(R Z299 u102 102)⟩,⟨Z1192,(R Z4808 u8 8),Z1192,Z1192⟩,⟨Z2197,(R (R Z5357 u27 27) u91 91),Z2197,Z2197⟩,⟨(R u106 Z2982 106),Z6270,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4212,(R (R Z7472 u16 16) u80 80),(R u106 Z505 106)⟩,⟨Z1427,(R Z4943 u102 102),Z1427,Z1427⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5510,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3319,(R Z6448 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),Z4415,(R (R Z7740 u64 64) u99 99),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5079 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),(R (R (R Z5676 u27 27) u91 91) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,Z6640,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z6712 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4477 u27 27) u91 91) u102 102),(R (R Z7781 u64 64) u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z5743,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,(R Z3974 u8 8),(R Z7009 u104 104),Z176⟩,⟨(R Z1036 u88 88),(R Z4737 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1949,Z5242,Z1949,Z1949⟩,⟨Z2817,Z6084,Z2817,Z2817⟩⟩,⟨⟨Z343,Z4114,(R (R (R Z7414 u16 16) u80 80) u99 99),Z343⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R (R Z4844 u8 8) u27 27) u91 91),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2251,Z5418,Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R (R Z6332 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,(R Z4278 u102 102),Z7516,Z565⟩,⟨(R u29 Z1477 29),(R Z4982 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2446,(R Z5553 u102 102),Z2446,Z2446⟩,⟨Z3385,Z6544,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z6790 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z927,Z4513,(R (R Z7816 u64 64) u104 104),Z927⟩,⟨(R Z1787 u39 39),Z5138,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,Z5954,Z2666,Z2666⟩⟩,⟨⟨Z193,(R (R (R Z4004 u8 8) u27 27) u91 91),(R Z7106 u64 64),Z193⟩,⟨(R u24 Z1107 24),(R Z4758 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5268 u102 102),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u24 Z2856 24),Z6154,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R (R Z7441 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1323,Z4905,Z1323,Z1323⟩,⟨(R Z2293 u124 124),Z5441,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6382,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4332,(R Z7589 u104 104),Z594⟩,⟨(R u93 Z1498 93),Z5015,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),Z5602,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3460,(R Z6576 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z6843,Z88⟩,⟨(R Z988 u91 91),Z4546,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1830,Z5181,Z1830,Z1830⟩,⟨Z2734,Z6006,Z2734,Z2734⟩⟩,⟨⟨Z275,(R Z4043 u8 8),(R Z7266 u104 104),Z275⟩,⟨Z1146,(R (R (R Z4787 u8 8) u27 27) u91 91),Z1146,Z1146⟩,⟨(R u106 Z2176 106),Z5317,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2921 113),Z6210,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,Z4195,(R (R (R Z7459 u16 16) u80 80) u99 99),Z491⟩,⟨Z1352,Z4926,Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z5469,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,(R Z6420 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R Z7707 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5061 u27 27) u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z5654 u27 27) u91 91) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,(R Z6608 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R (R Z6932 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1004,(R Z4608 u102 102),Z1004,Z1004⟩,⟨(R Z1868 u99 99),Z5217,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2773,Z6046,Z2773,Z2773⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4073 u27 27) u91 91),Z7378,(R Z321 u8 8)⟩,⟨(R Z1197 u88 88),(R (R (R Z4814 u8 8) u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2210,Z5363,Z2210,Z2210⟩,⟨(R u106 Z2992 106),(R (R Z6298 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z519,(R Z4219 u102 102),(R (R Z7476 u16 16) u80 80),Z519⟩,⟨(R u60 Z1431 60),Z4956,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5519,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3325,(R Z6500 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z741,Z4429,(R Z7744 u104 104),Z741⟩,⟨(R u93 Z1593 93),Z5086,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z5696 u27 27) u91 91),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z6656,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z6766,(R u65 Z28 65)⟩,⟨Z904,(R (R Z4489 u27 27) u91 91),(R Z7798 u104 104),Z904⟩,⟨Z1712,(R Z5118 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R Z5759 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z181,(R Z3982 u8 8),(R Z7013 u104 104),Z181⟩,⟨(R Z1041 u88 88),(R Z4741 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5248 u27 27) u91 91),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6092,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z347,Z4123,(R (R Z7418 u16 16) u80 80),Z347⟩,⟨(R Z1278 u27 27),(R (R Z4850 u8 8) u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 Z2261 60),(R Z5422 u102 102),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z573,Z4298,(R Z7532 u99 99),Z573⟩,⟨(R u93 Z1486 93),(R (R (R Z4993 u27 27) u91 91) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5573,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3424,Z6552,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z6805 u64 64),(R u1 Z45 1)⟩,⟨Z933,(R Z4517 u102 102),(R Z7839 u64 64),Z933⟩,⟨Z1818,Z5144,Z1818,Z1818⟩,⟨(R Z2675 u124 124),(R (R Z5972 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4012 u8 8),(R Z7172 u64 64),(R u65 Z226 65)⟩,⟨Z1120,(R Z4768 u8 8),Z1120,Z1120⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5281 u102 102),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2868,(R (R Z6176 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z455,Z4152,(R (R (R Z7445 u16 16) u80 80) u104 104),Z455⟩,⟨Z1333,(R (R Z4909 u27 27) u91 91),Z1333,Z1333⟩,⟨(R u45 Z2303 45),(R (R Z5448 u27 27) u91 91),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3196,Z6392,Z3196,Z3196⟩⟩,⟨⟨Z605,Z4350,(R Z7607 u104 104),Z605⟩,⟨(R u29 Z1502 29),(R Z5024 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z5608 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z6584 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R Z6849 u99 99),(R u1 Z92 1)⟩,⟨Z992,(R Z4556 u102 102),Z992,Z992⟩,⟨Z1834,Z5194,Z1834,Z1834⟩,⟨Z2748,Z6016,Z2748,Z2748⟩⟩,⟨⟨Z285,Z4055,(R (R Z7296 u16 16) u80 80),Z285⟩,⟨(R u24 Z1152 24),(R Z4795 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 Z2182 106),Z5330,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2939 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z497,Z4202,(R (R (R Z7463 u16 16) u80 80) u104 104),Z497⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R Z5477 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6428,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z671,(R Z4388 u102 102),Z7714,Z671⟩,⟨(R u93 Z1534 93),Z5067,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z5661 u27 27) u91 91),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3547,(R Z6618 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z150,Z3876,(R (R (R Z6938 u16 16) u80 80) u104 104),Z150⟩,⟨(R u24 Z1008 24),Z4676,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1880 45),(R (R Z5223 u27 27) u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2782,Z6058,Z2782,Z2782⟩⟩,⟨⟨Z328,Z4080,(R (R Z7401 u16 16) u80 80),Z328⟩,⟨(R u24 Z1203 24),(R Z4822 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2225,Z5376,Z2225,Z2225⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6310 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z542,Z4240,(R (R Z7481 u16 16) u80 80),Z542⟩,⟨Z1451,Z4964,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5526 u27 27) u91 91),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,Z6510,Z3335,Z3335⟩⟩,⟨⟨Z767,(R Z4435 u102 102),Z7748,Z767⟩,⟨Z1639,Z5091,Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R Z5708 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z6664,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38491 ok38491)
