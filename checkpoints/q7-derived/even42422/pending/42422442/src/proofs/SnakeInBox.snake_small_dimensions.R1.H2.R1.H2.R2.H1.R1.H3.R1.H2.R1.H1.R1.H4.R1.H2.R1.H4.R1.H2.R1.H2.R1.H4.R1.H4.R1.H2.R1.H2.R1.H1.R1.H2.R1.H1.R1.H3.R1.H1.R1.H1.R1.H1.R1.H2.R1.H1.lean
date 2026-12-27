import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19785 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135030259721961512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916265447573) (lf 9003056061838852423768) (lf 103916265447573) (lf 103916265447573)) (lf 1826911) (lf 3408249)) (node (node (lf 112711552868493) (lf 7969660047360073564168) (lf 112711552868493) (lf 112711552868493)) (lf 1548349) (lf 7584161833) (lf 1080969474624847936)) (node (node (lf 100066162565254) (lf 9076626827968315326484) (lf 100066162565254) (lf 100066162565254)) (lf 1646665) (lf 16175194345) (lf 95669054717996)) (node (node (lf 57727112241161) (lf 1900648) (lf 57727112241161) (lf 57727112241161)) (lf 119311307530389) (lf 16980517057) (lf 16107044942))) (node (node (node (lf 9463472261) (lf 8855301942174068244526) (lf 9463472261) (lf 9463472261)) (lf 93696104703966975552176150) (lf 123709958095064) (lf 3539327)) (node (node (lf 96216999387275) (lf 127552476479496) (lf 96216999387275) (lf 96216999387275)) (lf 4228309039) (lf 1941613) (lf 109960827043856)) (node (node (lf 729145) (lf 7305739397988488773654) (lf 729145) (lf 729145)) (lf 128106595147913) (lf 139104664461525) (lf 112161863598126)) (node (node (lf 11068532865973856059428) (lf 7969885253729721565240) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 47834326425623) (lf 3162407) (lf 1134993975837786142))) (node (node (node (lf 10134610055) (lf 1135006070466068532) (lf 10134610055) (lf 10134610055)) (lf 3825655861) (lf 8929278100447367282850) (lf 13422362691)) (node (node (lf 79724190736521) (lf 9076770936559321677832) (lf 79724190736521) (lf 79724190736521)) (lf 106115624304824) (lf 132507057627309) (lf 9297969740255699828752)) (node (node (lf 794689) (lf 9076870023447705403414) (lf 794689) (lf 794689)) (lf 59928551661581) (lf 16577872054) (lf 138550545711156)) (node (node (lf 11142328850567594852366) (lf 118760409858116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 6510288969) (lf 3342661) (lf 1008900880973791272))) (node (node (node (lf 109960827576454) (lf 9298167931624653324364) (lf 109960827576454) (lf 109960827576454)) (lf 105565532897460) (lf 7047274535) (lf 16912449603)) (node (node (lf 117110136283283) (lf 82473304375316) (lf 117110136283283) (lf 117110136283283)) (lf 117111478853765) (lf 132507192090799) (lf 123155906297886)) (node (node (lf 8412526040113556504708) (lf 134151559610406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12322920488879339946054) (lf 2072701) (lf 131954281152576)) (node (node (lf 12282405043) (lf 9076843028238220197958) (lf 12282405043) (lf 12282405043)) (lf 1827019) (lf 3473755) (lf 1080963973643681832)))) (node (node (node (node (lf 1597573) (lf 8855247897879028072492) (lf 1597573) (lf 1597573)) (node (lf 134702859460757) (lf 9076870068527682142312) (lf 134702859460757) (lf 134702859460757)) (lf 6376054863) (lf 3375485)) (node (node (lf 7527046280383705464964) (lf 82472499068936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094074925) (lf 132506789388489) (lf 1080976073842098252)) (node (node (lf 188425) (lf 127553281785876) (lf 188425) (lf 188425)) (lf 57730333745223) (lf 16577896691) (lf 109962706092076)) (node (node (lf 57728185999369) (lf 2015350) (lf 57728185999369) (lf 57728185999369)) (lf 119311307415701) (lf 16913400000) (lf 131955623329876))) (node (node (node (lf 10000375941) (lf 1008901980485763118) (lf 10000375941) (lf 10000375941)) (lf 105015777091751) (lf 1990885) (lf 10603749406)) (node (node (lf 96217938911371) (lf 7969822176946659196936) (lf 96217938911371) (lf 96217938911371)) (lf 516143) (lf 68726792233005) (lf 9664380944)) (node (node (lf 10551960982613777367054) (lf 9076626829067826954262) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 128107668906121) (lf 1135041812513980628) (lf 123156980039726)) (node (node (lf 103915460010125) (lf 130854232637496) (lf 103915460010125) (lf 103915460010125)) (lf 103367511432038939215151126) (lf 3457327) (lf 7822230222052832739358))) (node (node (node (lf 13355901063) (lf 900819986804178998) (lf 13355901063) (lf 13355901063)) (lf 3825655849) (lf 6778560549) (lf 1597518)) (node (node (lf 9731932296) (lf 118756651761676) (lf 9731932296) (lf 9731932296)) (lf 680003) (lf 139104127393965) (lf 9298113855443775946768)) (node (node (lf 1368227) (lf 118758262374436) (lf 1368227) (lf 1368227)) (lf 130305886871693) (lf 7986913337) (lf 12214452278)) (node (node (lf 105015105872015) (lf 134153572876356) (lf 105015105872015) (lf 105015105872015)) (lf 15034163412) (lf 3408207) (lf 95662746484776))) (node (node (node (lf 13624254603) (lf 1080987063388209230) (lf 13624254603) (lf 13624254603)) (lf 516157) (lf 15638257863) (lf 783715955963707422)) (node (node (lf 954862087049461892) (lf 9076473705580984451092) (lf 954862087049461892) (lf 954862087049461892)) (lf 7822338331541218279556) (lf 1080995317913796782) (lf 11677319208)) (node (node (lf 100617059360903) (lf 127554489745446) (lf 100617059360903) (lf 100617059360903)) (lf 1728595) (lf 1711436585662906428) (lf 13422477384)) (node (node (lf 16308953267) (lf 135254426697816) (lf 16308953267) (lf 16308953267)) (lf 6510321749) (lf 3473761) (lf 1135012667535654952)))) (node (node (node (node (lf 1597575) (lf 1135001672419491884) (lf 1597575) (lf 1597575)) (lf 9002857885867424759956) (lf 6375989279) (lf 3473789)) (node (node (lf 1171471) (lf 8781325793804024987656) (lf 1171471) (lf 1171471)) (lf 12953559213) (lf 131957033582792) (lf 1135039060579942512)) (node (node (lf 5972877321) (lf 9003056024455457079316) (lf 5972877321) (lf 5972877321)) (lf 48933166948361) (lf 8389566549) (lf 11543429164)) (node (node (lf 11611234443) (lf 129757942218856) (lf 11611234443) (lf 11611234443)) (lf 9003002018649834406036) (lf 3416479) (lf 16912449622))) (node (node (node (lf 13221666949) (lf 8264961099116549947444) (lf 13221666949) (lf 13221666949)) (lf 135802102669463) (lf 1990887) (lf 11544059948)) (node (node (lf 783705509597364358) (lf 107761266884616) (lf 783705509597364358) (lf 783705509597364358)) (lf 12953575583) (lf 132507057873069) (lf 6715326490739862650896)) (node (node (lf 122058542669974) (lf 118757322850326) (lf 122058542669974) (lf 122058542669974)) (lf 8560262138234951729288) (lf 1135041811574325428) (lf 105565196386356)) (node (node (lf 846771849111306380) (lf 8781623057767711047736) (lf 846771849111306380) (lf 846771849111306380)) (lf 53332287348821) (lf 3424567) (lf 9297978755151535980574))) (node (node (node (lf 4899086345) (lf 1080963973643943990) (lf 4899086345) (lf 4899086345)) (lf 3825639465) (lf 15638241445) (lf 704579)) (node (node (lf 14161191059) (lf 91268994875406) (lf 14161191059) (lf 14161191059)) (lf 1728707) (lf 9298240007368015970476) (lf 98966650126366)) (node (node (lf 29140078370853) (lf 134151425392676) (lf 29140078370853) (lf 29140078370853)) (lf 1062970472097464516) (lf 7852597337) (lf 131953610063926)) (node (node (lf 1071961176664260774) (lf 129755660517446) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 761939) (lf 3424597) (lf 819754091852234792))) (node (node (node (lf 909820592747806859) (lf 1080987063388209238) (lf 909820592747806859) (lf 909820592747806859)) (lf 417835) (lf 16040911015) (lf 1080950779504255006)) (node (node (lf 5838725143) (lf 130851816718356) (lf 5838725143) (lf 5838725143)) (lf 1630279) (lf 1974385) (lf 13422362664)) (node (node (lf 1035923583015338118) (lf 127555697705016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16309182611) (lf 16980484285) (lf 13690847308)) (node (node (lf 64324987297813) (lf 135255500439656) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3309933) (lf 1135019264605519912)))) (node (node (node (node (lf 1597587) (lf 8264961095818015064110) (lf 1597587) (lf 1597587)) (lf 1499191) (lf 6510321753) (lf 3408255)) (node (node (lf 43433863536651) (lf 91268592222216) (lf 43433863536651) (lf 43433863536651)) (lf 16980091053) (lf 15906726059) (lf 95667175669776)) (node (node (lf 729109) (lf 7969741119849947774998) (lf 729109) (lf 729109)) (lf 128106595147973) (lf 112434676543674628493180980) (lf 98967723868206)) (node (node (lf 8633859947400709554314) (lf 135255903092846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 65426915254343) (lf 3383707) (lf 783713199668396062))) (node (node (node (lf 9597689991) (lf 8855355988668131672116) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925158) (lf 1925315) (lf 12215148598)) (node (node (lf 1187857) (lf 129751499767816) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 132507057823949) (lf 8855220860888101011472)) (node (node (lf 532511) (lf 8560262110191096102934) (lf 532511) (lf 532511)) (lf 5302231115) (lf 7986667575) (lf 116560312827956)) (node (node (lf 1062952877763625100) (lf 9076843020541638803512) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288983) (lf 3522881) (lf 8855392005370522796062))) (node (node (node (lf 79174032212100) (lf 1008916274136924232) (lf 79174032212100) (lf 79174032212100)) (lf 4362543145) (lf 16443547845) (lf 15033983072)) (node (node (lf 945853788350218387) (lf 108861181181966) (lf 945853788350218387) (lf 945853788350218387)) (lf 97926681115943859833552900) (lf 7584211023) (lf 112160789856286)) (node (node (lf 810742502000967812) (lf 118758396592166) (lf 810742502000967812) (lf 810742502000967812)) (lf 8707854107422429315212) (lf 1693418338862825528) (lf 12885540928)) (node (node (lf 1466419) (lf 8560262136579375169606) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3473751) (lf 1135006070465789992))) (node (node (node (lf 112709673787531) (lf 5534689829625983565832) (lf 112709673787531) (lf 112709673787531)) (lf 1564851) (lf 9076870068535266164902) (lf 1080971124496269356)) (node (node (lf 819742003734659206) (lf 7969822183543728963604) (lf 819742003734659206) (lf 819742003734659206)) (lf 126457260597442) (lf 202317723713640) (lf 704552)) (node (node (lf 22542605918217) (lf 1605700) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632900) (lf 210014640521278) (lf 138552156323916)) (node (node (lf 101716973740181) (lf 134156391448686) (lf 101716973740181) (lf 101716973740181)) (lf 16980386013) (lf 3457393) (lf 1080980466318344232))))) (node (node (node (node (node (lf 1106053) (lf 1135039055815114792) (lf 1106053) (lf 1106053)) (node (lf 101716973625493) (lf 9076843038133824847960) (lf 101716973625493) (lf 101716973625493)) (lf 6510338135) (lf 3424633)) (node (node (lf 112711552835717) (lf 8707529810309797806088) (lf 112711552835717) (lf 112711552835717)) (lf 4362575925) (lf 7047028777) (lf 1135012670153392192)) (node (node (lf 188437) (lf 107762072190996) (lf 188437) (lf 188437)) (lf 48933166964805) (lf 16175177961) (lf 98967589650476)) (node (node (lf 31338833158153) (lf 1933420) (lf 31338833158153) (lf 31338833158153)) (lf 134705007239381) (lf 16980385985) (lf 16912449614))) (node (node (node (lf 10000343173) (lf 95663283617838) (lf 10000343173) (lf 10000343173)) (lf 93696104730989123407757334) (lf 876645) (lf 10939924496)) (node (node (lf 87420906365063) (lf 130851011411976) (lf 87420906365063) (lf 87420906365063)) (lf 4228309023) (lf 68727060930637) (lf 112159850332176)) (node (node (lf 5973155849) (lf 101165136543766) (lf 5973155849) (lf 5973155849)) (lf 128107668906181) (lf 139104664461493) (lf 11677581358)) (node (node (lf 95119232770189) (lf 9076689898154307928120) (lf 95119232770189) (lf 95119232770189)) (lf 65426780905495) (lf 3260711) (lf 6715389548831227346974))) (node (node (node (lf 11208351879) (lf 9298239976024551850036) (lf 11208351879) (lf 11208351879)) (lf 3825655861) (lf 7315693637) (lf 13423370312)) (node (node (lf 79724123619464) (lf 81373255860236) (lf 79724123619464) (lf 79724123619464)) (lf 565315) (lf 139104127590605) (lf 864770298527350800)) (node (node (lf 303139) (lf 91270471270436) (lf 303139) (lf 303139)) (lf 12249124504285601153036) (lf 16577773750) (lf 105565330604086)) (node (node (lf 96218744414351) (lf 127556503011396) (lf 96218744414351) (lf 96218744414351)) (lf 794713) (lf 3457357) (lf 1080958476085461032))) (node (node (node (lf 109960827576452) (lf 116554004594766) (lf 109960827576452) (lf 109960827576452)) (lf 12416630964) (lf 6912794663) (lf 16913031292)) (node (node (lf 117110136283269) (lf 6789077440436839301140) (lf 117110136283269) (lf 117110136283269)) (lf 125908377247941) (lf 132507192058031) (lf 131951999451166)) (node (node (lf 1368103) (lf 135251071254566) (lf 1368103) (lf 1368103)) (lf 12322848423038629232654) (lf 68727329366077) (lf 138551351017536)) (node (node (lf 12148170899) (lf 127557845188696) (lf 12148170899) (lf 12148170899)) (lf 1728715) (lf 3318163) (lf 954868679756480552)))) (node (node (node (node (lf 1138823) (lf 9297969755648862617644) (lf 1138823) (lf 1138823)) (node (lf 134702322458773) (lf 9076897090125446414440) (lf 134702322458773) (lf 134702322458773)) (lf 778327) (lf 3391869)) (node (node (lf 918828891648401546) (lf 6789077433839769534472) (lf 918828891648401546) (lf 918828891648401546)) (lf 8389107765) (lf 1080992019110461640) (lf 1135019269370642508)) (node (node (lf 466967) (lf 129752305074196) (lf 466967) (lf 466967)) (lf 48933166964745) (lf 16443662547) (lf 112161729380396)) (node (node (lf 1400875) (lf 127557845188696) (lf 1400875) (lf 1400875)) (lf 134704470204565) (lf 16913268928) (lf 138552693194836))) (node (node (node (lf 11074117765) (lf 1080959575597432878) (lf 11074117765) (lf 11074117765)) (lf 105015777091735) (lf 1876163) (lf 13087522846)) (node (node (lf 96217938911367) (lf 8707691939896383438856) (lf 96217938911367) (lf 96217938911367)) (lf 516127) (lf 110016824881924623630434348) (lf 123154966773776)) (node (node (lf 105014031999119) (lf 107762206408726) (lf 105014031999119) (lf 105014031999119)) (lf 1044953874296258756) (lf 1135041812513980596) (lf 131953073193006)) (node (node (lf 130304812884133) (lf 134152767569976) (lf 130304812884133) (lf 130304812884133)) (lf 103367511432038939215052822) (lf 3391797) (lf 9297969747952281223198))) (node (node (node (lf 13356032135) (lf 8265042165009354391606) (lf 13356032135) (lf 13356032135)) (lf 466999) (lf 15906709733) (lf 14227767363)) (node (node (lf 10109185075051545919507) (lf 118756651761676) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 1614019) (lf 9298240007368016167116) (lf 10603528222)) (node (node (lf 1400995) (lf 127554355527716) (lf 1400995) (lf 1400995)) (lf 130306960629957) (lf 7986815065) (lf 116560447045686)) (node (node (lf 131404458746023) (lf 135253084520516) (lf 131404458746023) (lf 131404458746023)) (lf 14564360392) (lf 3457359) (lf 95663283355688))) (node (node (node (lf 11476787339) (lf 1008922871206690900) (lf 11476787339) (lf 11476787339)) (lf 499763) (lf 15638257831) (lf 878307491057238046)) (node (node (lf 116560313360516) (lf 108861583835156) (lf 116560313360516) (lf 116560313360516)) (lf 8412634141899923931268) (lf 131957436268718) (lf 12080021544)) (node (node (lf 127005875364007) (lf 135251071254566) (lf 127005875364007) (lf 127005875364007)) (lf 5839167571) (lf 1711436585126035516) (lf 123158724870216)) (node (node (lf 16308920467) (lf 129757942218856) (lf 16308920467) (lf 16308920467)) (lf 6510321741) (lf 3490145) (lf 109956934729768)))) (node (node (node (node (lf 1204363) (lf 1008900880974135340) (lf 1204363) (lf 1204363)) (lf 9002839869819446395028) (lf 778271) (lf 3506557)) (node (node (lf 25840603766799) (lf 9002686722688942260232) (lf 25840603766799) (lf 25840603766799)) (lf 16980123837) (lf 131957033566408) (lf 86871082516496)) (node (node (lf 5973155863) (lf 9076870022348193775636) (lf 5973155863) (lf 5973155863)) (lf 57729259970569) (lf 8389566517) (lf 123156845821996)) (node (node (lf 15772000427) (lf 130857453863016) (lf 15772000427) (lf 15772000427)) (lf 9002984002601856041108) (lf 3449251) (lf 131956428636256))) (node (node (node (lf 13221798021) (lf 7822284277342989189172) (lf 13221798021) (lf 13221798021)) (lf 100617327796375) (lf 1892547) (lf 13087637548)) (node (node (lf 783713206245908618) (lf 108860778528776) (lf 783713206245908618) (lf 783713206245908618)) (lf 12819292335) (lf 139104127639757) (lf 7084261372214724771856)) (node (node (lf 122058542669966) (lf 127553416003606) (lf 122058542669966) (lf 122058542669966)) (lf 1044953874296258696) (lf 2023543) (lf 109963242962996)) (node (node (lf 1062952877763674276) (lf 9002983986652628320312) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5973401685) (lf 3350935) (lf 86867190595614))) (node (node (node (lf 4899282953) (lf 8855446061760190873654) (lf 4899282953) (lf 4899282953)) (lf 3825639465) (lf 16443613413) (lf 1597526)) (node (node (lf 12013723795) (lf 1163278) (lf 12013723795) (lf 12013723795)) (lf 46734412161093) (lf 9298226494919463764140) (lf 100066161770526)) (node (node (lf 99517413499013) (lf 9002839860469435924516) (lf 99517413499013) (lf 99517413499013)) (lf 990904631520952460) (lf 7852597305) (lf 138550679928886)) (node (node (lf 1071952929991475342) (lf 130855172161606) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761931) (lf 3359063) (lf 864790088797028392))) (node (node (node (lf 1155085) (lf 9298240000213807661152) (lf 1155085) (lf 1155085)) (lf 1564861) (lf 16577781959) (lf 864785697394393132)) (node (node (lf 5838921751) (lf 134150351650836) (lf 5838921751) (lf 5838921751)) (lf 47834058006599) (lf 62129856946281) (lf 13690830888)) (node (node (lf 1035927981061849222) (lf 129754720993336) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1089987672217763986) (lf 1139544861982818492) (lf 13690912844)) (node (node (lf 93091568025198314593337380) (lf 130857722298476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369933) (lf 3285391) (lf 123151745400872)))) (node (node (node (node (lf 7158066364012550996100) (lf 7379562416274619760686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424633159703) (lf 1585320401457348696) (lf 3441023)) (node (node (lf 43433863536647) (lf 101164197019656) (lf 43433863536647) (lf 43433863536647)) (lf 1564735) (lf 16040943819) (lf 98965710602256)) (node (node (lf 5973155861) (lf 1228822) (lf 5973155861) (lf 5973155861)) (lf 110514274869385) (lf 139104664576213) (lf 100067235512366)) (node (node (lf 1417261) (lf 107764488110136) (lf 1417261) (lf 1417261)) (lf 48934106488855) (lf 3391763) (lf 810734797835272222))) (node (node (node (lf 10134560903) (lf 9298077846437966217268) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651925142) (lf 1925283) (lf 12886237248)) (node (node (lf 9346855575561) (lf 130851011411976) (lf 9346855575561) (lf 9346855575561)) (lf 1441187619047702584) (lf 132507057823917) (lf 7084360451406527102992)) (node (node (lf 794655) (lf 8781623039076013375510) (lf 794655) (lf 794655)) (lf 15772262603) (lf 7986667575) (lf 12080300084)) (node (node (lf 1433647) (lf 9076870042139403075640) (lf 1433647) (lf 1433647)) (lf 5973401673) (lf 3178821) (lf 9298113863140357341214))) (node (node (node (lf 900799099506311300) (lf 112155958034508) (lf 900799099506311300) (lf 900799099506311300)) (lf 532537) (lf 16443547813) (lf 16107044931)) (node (node (lf 1220629) (lf 118756785979406) (lf 1220629) (lf 1220629)) (lf 117111747322053) (lf 7584210991) (lf 10603839518)) (node (node (lf 1026919682631049378) (lf 127554489745446) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1062970472097415308) (lf 1693418338862694456) (lf 116561118134336)) (node (node (lf 3691421747) (lf 8781623065464292442182) (lf 3691421747) (lf 3691421747)) (lf 1810643) (lf 3490135) (lf 864791188308672552))) (node (node (node (lf 112711552835723) (lf 81372987424776) (lf 112711552835723) (lf 112711552835723)) (lf 1564843) (lf 1908841) (lf 1135014320024813612)) (node (node (lf 86871553228934) (lf 8707691946493453205524) (lf 86871553228934) (lf 86871553228934)) (lf 109964519030918) (lf 202317723697256) (lf 15033172008)) (node (node (lf 57727112241189) (lf 1622086) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632852) (lf 210014103650366) (lf 14227767374)) (node (node (lf 134702322573477) (lf 135255903092846) (lf 134702322573477) (lf 134702322573477)) (lf 14832804045) (lf 3482023) (lf 1135023662652096552))))) (node (node (node (node (node (lf 1138821) (lf 8264925065921484406828) (lf 1138821) (lf 1138821)) (node (lf 134702591025317) (lf 9076870059731589120088) (lf 134702591025317) (lf 134702591025317)) (lf 6510338127) (lf 3449251)) (node (node (lf 774698310208405636) (lf 9002677715489687502856) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362575917) (lf 108807456308923179341512744) (lf 918844288233209928)) (node (node (lf 3825393685) (lf 7969876226739257507860) (lf 3825393685) (lf 3825393685)) (lf 57729259987013) (lf 132507124990184) (lf 100067101294636)) (node (node (lf 57728185999397) (lf 1949806) (lf 57728185999397) (lf 57728185999397)) (lf 121510599237781) (lf 16175079617) (lf 14227783764))) (node (node (node (lf 11074084997) (lf 1008901980485697582) (lf 11074084997) (lf 11074084997)) (lf 101717107957927) (lf 1892581) (lf 13087408144)) (node (node (lf 96216999387271) (lf 134149546344456) (lf 96216999387271) (lf 96216999387271)) (lf 516151) (lf 68727060930605) (lf 9664315408)) (node (node (lf 1302559) (lf 7969822184643240591382) (lf 1302559) (lf 1302559)) (lf 119310502109321) (lf 139104664330421) (lf 116559910174766)) (node (node (lf 130303739125925) (lf 118759604551736) (lf 130303739125925) (lf 130303739125925)) (lf 103367511432038939215151174) (lf 3391789) (lf 783713201815928862))) (node (node (node (lf 13355835527) (lf 864791189785149494) (lf 13355835527) (lf 13355835527)) (lf 4362543159) (lf 7852564549) (lf 13691805772)) (node (node (lf 9731948684) (lf 101164465455116) (lf 9731948684) (lf 9731948684)) (lf 581699) (lf 139104127590573) (lf 7822284257551779889168)) (node (node (lf 319523) (lf 101166076067876) (lf 319523) (lf 319523)) (lf 130305886871749) (lf 7986913385) (lf 109963377180726)) (node (node (lf 131403384971431) (lf 129755526299716) (lf 131403384971431) (lf 131403384971431)) (lf 729161) (lf 3490125) (lf 1135001672419213352))) (node (node (node (lf 9597722763) (lf 131948912230478) (lf 9597722763) (lf 9597722763)) (lf 12886417590) (lf 16040927463) (lf 89620801191966)) (node (node (lf 116558232961156) (lf 7969669061156398088212) (lf 116558232961156) (lf 116558232961156)) (lf 117111747289221) (lf 131957436268774) (lf 138549069316126)) (node (node (lf 30239724216359) (lf 101166210285606) (lf 30239724216359) (lf 30239724216359)) (lf 12322920488879339945998) (lf 1711436585663037532) (lf 112163608428616)) (node (node (lf 16308936883) (lf 129756868477016) (lf 16308936883) (lf 16308936883)) (lf 122060556353738) (lf 3375457) (lf 105558888153128)))) (node (node (node (node (lf 1204359) (lf 8265060173910305767468) (lf 1204359) (lf 1204359)) (lf 6936804533563976614036) (lf 6376054815) (lf 3416479)) (node (node (lf 918828891447050372) (lf 82472499068936) (lf 918828891447050372) (lf 918828891447050372)) (lf 8389107757) (lf 131957033582820) (lf 131954482479182)) (node (node (lf 729111) (lf 134150351650836) (lf 729111) (lf 729111)) (lf 57729259986953) (lf 1108019665060905138) (lf 11543363628)) (node (node (lf 3154485291) (lf 129756868477016) (lf 3154485291) (lf 3154485291)) (lf 9003002018649834406084) (lf 16107962560) (lf 15033172054))) (node (node (node (lf 13221601413) (lf 8855446057362144362542) (lf 13221601413) (lf 13221601413)) (lf 101717107859607) (lf 1876131) (lf 1335336)) (node (node (lf 6420178585566483398790) (lf 9002839845076273135624) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12953575607) (lf 110016824881924623227781164) (lf 131951059927056)) (node (node (lf 104464276177038) (lf 108861718052886) (lf 104464276177038) (lf 104464276177038)) (lf 972888033719779464) (lf 1135041812513849524) (lf 138550143057966)) (node (node (lf 130303739076749) (lf 135252279214136) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038389123694614) (lf 3424565) (lf 7822239229252087496734))) (node (node (node (lf 1122313) (lf 100061330128950) (lf 1122313) (lf 1122313)) (lf 4362543157) (lf 16443580645) (lf 14228676692)) (node (node (lf 10134659219) (lf 127552744914956) (lf 10134659219) (lf 10134659219)) (lf 1630403) (lf 9298240007368016167084) (lf 94568603549726)) (node (node (lf 1466531) (lf 129753378816036) (lf 1466531) (lf 1466531)) (lf 121509793800333) (lf 7986815033) (lf 12214517814)) (node (node (lf 131403384938639) (lf 118760544075846) (lf 131403384938639) (lf 131403384938639)) (lf 15034163400) (lf 3490127) (lf 1008901980485435432))) (node (node (node (lf 13624270987) (lf 1135023662652112980) (lf 13624270987) (lf 13624270987)) (lf 499755) (lf 16577847527) (lf 86866653634590)) (node (node (lf 1237015) (lf 1212436) (lf 1237015) (lf 1237015)) (lf 8412670170696942895236) (lf 131957436235950) (lf 12214255656)) (node (node (lf 819750800901554310) (lf 1507384) (lf 819750800901554310) (lf 819750800901554310)) (lf 16309199059) (lf 16980549869) (lf 131954818023496)) (node (node (lf 8929043885775664726162) (lf 130857453863016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8389402717) (lf 3514795) (lf 954875276826345512)))) (node (node (node (node (lf 1597579) (lf 8855446056262632734764) (lf 1597579) (lf 1597579)) (lf 9002857884217955877012) (lf 15101321375) (lf 3359103)) (node (node (lf 43432789811215) (lf 9076473698983914684424) (lf 43432789811215) (lf 43432789811215)) (lf 12685058221) (lf 16040960235) (lf 9664004112)) (node (node (lf 172041) (lf 9076897043945958047764) (lf 172041) (lf 172041)) (lf 57730333745161) (lf 7852433461) (lf 131952938975276)) (node (node (lf 11745452171) (lf 134155988795496) (lf 11745452171) (lf 11745452171)) (lf 9003002017000365523092) (lf 3482023) (lf 138553498501216))) (node (node (node (lf 7231862348606289805445) (lf 864790090273521716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 135801968320663) (lf 1892515) (lf 13087653934)) (node (node (lf 783713206245908614) (lf 118756383326216) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819292319) (lf 139104127639725) (lf 864770297587630096)) (node (node (lf 999903581552427150) (lf 130851950936086) (lf 999903581552427150) (lf 999903581552427150)) (lf 1044953874296242312) (lf 974935) (lf 112162266251316)) (node (node (lf 1062944631225090188) (lf 9076770962947600744504) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401685) (lf 3375425) (lf 1008893184392675358))) (node (node (node (lf 110510650499207) (lf 1080969471202017344) (lf 110510650499207) (lf 110510650499207)) (lf 466997) (lf 15906676933) (lf 15033720928)) (node (node (lf 14161207443) (lf 127552879132686) (lf 14161207443) (lf 14161207443)) (lf 97926681115943860034904130) (lf 9298240007367613317292) (lf 105563719991326)) (node (node (lf 125906229502117) (lf 101166210285606) (lf 125906229502117) (lf 125906229502117)) (lf 1062962225558880396) (lf 7852466233) (lf 109964048269376)) (node (node (lf 1071961176664260750) (lf 134153707094086) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 680011) (lf 3408215) (lf 98961281417256))) (node (node (node (lf 42334217707533) (lf 76974940848136) (lf 42334217707533) (lf 42334217707533)) (lf 1548467) (lf 16577781927) (lf 900827139401121836)) (node (node (lf 100615985488019) (lf 135249863294996) (lf 100615985488019) (lf 100615985488019)) (lf 47834057990151) (lf 1657386792662171752) (lf 639016)) (node (node (lf 8486322024707295297670) (lf 130854232637496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1744981) (lf 210014640652382) (lf 123158993305676)) (node (node (lf 93091568025198314593337364) (lf 134156257230956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101305045) (lf 3375473) (lf 131948912164904)))) (node (node (node (node (lf 4630585349) (lf 864786791201767470) (lf 4630585349) (lf 4630585349)) (lf 93696104730989123407855654) (lf 15101321433) (lf 3473791)) (node (node (lf 43433863667727) (lf 1114120) (lf 43433863667727) (lf 43433863667727)) (lf 4362592303) (lf 15772246187) (lf 100065222246416)) (node (node (lf 466953) (lf 118757322850326) (lf 466953) (lf 466953)) (lf 128107668906183) (lf 139104664576181) (lf 105564793733166)) (node (node (lf 59926403915789) (lf 7969876246530466807864) (lf 59926403915789) (lf 59926403915789)) (lf 65426915254295) (lf 3359007) (lf 86867190284318))) (node (node (node (lf 11208302727) (lf 954862082821095476) (lf 11208302727) (lf 11208302727)) (lf 9076653868811560468630) (lf 1990851) (lf 12885450816)) (node (node (lf 1140973581) (lf 135249057988616) (lf 1140973581) (lf 1140973581)) (lf 12953575609) (lf 139104396091597) (lf 810727102998806544)) (node (node (lf 532497) (lf 9076770944255903072278) (lf 532497) (lf 532497)) (lf 13758980235) (lf 16577872102) (lf 123157382692916)) (node (node (lf 61026049777679) (lf 9076897063737167347768) (lf 61026049777679) (lf 61026049777679)) (lf 729175) (lf 3260741) (lf 1080950779504410654))) (node (node (node (lf 900799099506311300) (lf 1008918473160179788) (lf 900799099506311300) (lf 900799099506311300)) (lf 466985) (lf 15369543845) (lf 16107724912)) (node (node (lf 3556941843) (lf 127552879132686) (lf 3556941843) (lf 3556941843)) (lf 125907840344261) (lf 62129856700463) (lf 116558836432926)) (node (node (lf 1026915284114751620) (lf 129753513033766) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 61028197556295) (lf 1693418338057388088) (lf 12885606464)) (node (node (lf 3557187603) (lf 8707908146763358076998) (lf 3557187603) (lf 3557187603)) (lf 1810635) (lf 3359067) (lf 100061329932328))) (node (node (node (lf 95117487743109) (lf 6789068426640514777096) (lf 95117487743109) (lf 95117487743109)) (lf 1466539) (lf 7584161893) (lf 107214061289518)) (node (node (lf 100066162565266) (lf 8781478922788425629716) (lf 100066162565266) (lf 100066162565266)) (lf 1035937878814244998) (lf 132507192107241) (lf 16107044904)) (node (node (lf 31338833174537) (lf 118760544075846) (lf 31338833174537) (lf 31338833174537)) (lf 119311307530437) (lf 1720439936224313406) (lf 704590)) (node (node (lf 134702322573461) (lf 135256305746036) (lf 134702322573461) (lf 134702322573461)) (lf 16980353237) (lf 3277173) (lf 123151745466408))))) (node (node (node (node (node (lf 1204357) (lf 7527082324569524437036) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 9076897081329353392216) (lf 134702591025301) (lf 134702591025301)) (lf 794719) (lf 3187075)) (node (node (lf 918813498284261508) (lf 9076464691784659927048) (lf 918813498284261508) (lf 918813498284261508)) (lf 8389140541) (lf 132506789404873) (lf 1080973874818842696)) (node (node (lf 5972877333) (lf 108861583835156) (lf 5972877333) (lf 5972877333)) (lf 40136939708425) (lf 1990771) (lf 105564659515436)) (node (node (lf 57727112224777) (lf 1998964) (lf 57727112224777) (lf 57727112224777)) (lf 134704738771141) (lf 16913400032) (lf 123159530176596))) (node (node (node (lf 13221568645) (lf 1080959575597367342) (lf 13221568645) (lf 13221568645)) (lf 101717107957911) (lf 1925349) (lf 10940039198)) (node (node (lf 96217938927759) (lf 101164197019656) (lf 96217938927759) (lf 96217938927759)) (lf 4228243487) (lf 62129722466349) (lf 116557896908816)) (node (node (lf 2080563215) (lf 8781478923887937257494) (lf 2080563215) (lf 2080563215)) (lf 128106595131529) (lf 134705544077493) (lf 11677646894)) (node (node (lf 130303739125901) (lf 127555697705016) (lf 130303739125901) (lf 130303739125901)) (lf 103366625961301253300994070) (lf 3457325) (lf 8855220868584682405918))) (node (node (node (lf 11208417415) (lf 7822320307239519846454) (lf 11208417415) (lf 11208417415)) (lf 3825655849) (lf 7852564517) (lf 639043)) (node (node (lf 9731948680) (lf 1146892) (lf 9731948680) (lf 9731948680)) (lf 614467) (lf 130307497500845) (lf 1080943082922950672)) (node (node (lf 1351843) (lf 1343524) (lf 1351843) (lf 1351843)) (lf 112713566560397) (lf 7986913369) (lf 112162400469046)) (node (node (lf 131403384971407) (lf 130855037943876) (lf 131403384971407) (lf 131403384971407)) (lf 123709622493385) (lf 3359055) (lf 864786790262095912))) (node (node (node (lf 11476770955) (lf 138546787303502) (lf 11476770955) (lf 11476770955)) (lf 12886417588) (lf 16577798375) (lf 107212987236382)) (node (node (lf 116560313360530) (lf 9002686729286012026900) (lf 116560313360530) (lf 116560313360530)) (lf 8412670172896167502018) (lf 1080995317913796782) (lf 11543085096)) (node (node (lf 88859811084653856798556166) (lf 8560181054193896308774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100949364644899552838074382) (lf 1711436585663037500) (lf 13422411848)) (node (node (lf 12282388627) (lf 130856380121176) (lf 12282388627) (lf 12282388627)) (lf 1810525) (lf 3408225) (lf 1008911876090232872)))) (node (node (node (node (lf 1335431) (lf 1008900880974069804) (lf 1335431) (lf 1335431)) (lf 9002857885867424759972) (lf 778319) (lf 3441021)) (node (node (lf 918828891648401540) (lf 7969669054559328321544) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953559221) (lf 128108541542600) (lf 116554004594755)) (node (node (lf 3825393673) (lf 9002983966861419020308) (lf 3825393673) (lf 3825393673)) (lf 57730333745221) (lf 2007157) (lf 116559775957036)) (node (node (lf 11745468587) (lf 135254426697816) (lf 11745468587) (lf 11745468587)) (lf 8117540287063797563540) (lf 3326211) (lf 16107044950))) (node (node (node (lf 11074183301) (lf 7084369478396991160372) (lf 11074183301) (lf 11074183301)) (lf 135802102669479) (lf 1925351) (lf 1597480)) (node (node (lf 711647915559436422) (lf 9076626821371245559816) (lf 711647915559436422) (lf 711647915559436422)) (lf 12953575599) (lf 132507057873101) (lf 138548129792016)) (node (node (lf 122056462221454) (lf 8560181045397803286550) (lf 122056462221454) (lf 122056462221454)) (lf 1044945627757707400) (lf 1103514964915290292) (lf 100067638165556)) (node (node (lf 130304812884109) (lf 8560262128882793775160) (lf 130304812884109) (lf 130304812884109)) (lf 1777753) (lf 3359031) (lf 8855256897381701435422))) (node (node (node (lf 2751602697) (lf 1008906378532208694) (lf 2751602697) (lf 2751602697)) (lf 4362543157) (lf 15638241477) (lf 1335382)) (node (node (lf 12013707411) (lf 9003074034455920082956) (lf 12013707411) (lf 12013707411)) (lf 1663171) (lf 8855504637150434525356) (lf 95668115193886)) (node (node (lf 1351717) (lf 130852890460196) (lf 1351717) (lf 1351717)) (lf 130305886822541) (lf 7986683961) (lf 123157516910646)) (node (node (lf 855780147877691534) (lf 127556637229126) (lf 855780147877691534) (lf 855780147877691534)) (lf 778333) (lf 3375445) (lf 1080959575597105192))) (node (node (node (lf 13624500363) (lf 9298239993616737894484) (lf 13624500363) (lf 13624500363)) (lf 516147) (lf 16040911047) (lf 107212987613214)) (node (node (lf 3691241495) (lf 118757188632596) (lf 3691241495) (lf 3691241495)) (lf 8412670172895966150788) (lf 131407344877742) (lf 12885426216)) (node (node (lf 1035927981531652258) (lf 118759604551736) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14295916691) (lf 16980484317) (lf 138551887888456)) (node (node (lf 1482805) (lf 134155988795496) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 3178857) (lf 1008918473160097832)))) (node (node (node (node (lf 1335443) (lf 9298167914032467279916) (lf 1335443) (lf 1335443)) (lf 9002857885867424645268) (lf 1843297) (lf 3383707)) (node (node (lf 43433863553039) (lf 91268592222216) (lf 43433863553039) (lf 43433863553039)) (lf 16980091061) (lf 15906726091) (lf 94567664025616)) (node (node (lf 466965) (lf 7969732112650693017622) (lf 466965) (lf 466965)) (lf 119310502125765) (lf 68727329169461) (lf 138550008840236)) (node (node (lf 15772016811) (lf 135255500439656) (lf 15772016811) (lf 15772016811)) (lf 9003002018649834291348) (lf 3547567) (lf 138554572243056))) (node (node (node (lf 4765048839) (lf 9298023803242437673012) (lf 4765048839) (lf 4765048839)) (lf 7010591510958326464662) (lf 1990891) (lf 12080930868)) (node (node (lf 783713206178758790) (lf 127552476479496) (lf 783713206178758790) (lf 783713206178758790)) (lf 12819226783) (lf 130307900154029) (lf 783705505234534416)) (node (node (lf 253969) (lf 135249997512726) (lf 253969) (lf 253969)) (lf 1663051) (lf 974903) (lf 12080234548)) (node (node (lf 1062952877763674252) (lf 9003056044246666379320) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510288983) (lf 3408193) (lf 1080950779504345118))) (node (node (node (lf 110510650499205) (lf 9298113881832055013440) (lf 110510650499205) (lf 110510650499205)) (lf 4362543145) (lf 15906676901) (lf 15033172035)) (node (node (lf 14161436819) (lf 101164599672846) (lf 14161436819) (lf 14161436819)) (lf 97926681115941660810297348) (lf 1957999) (lf 109961766567966)) (node (node (lf 125906229436549) (lf 1359910) (lf 125906229436549) (lf 125906229436549)) (lf 1062970472097464460) (lf 7047159865) (lf 112163071557696)) (node (node (lf 1071961176664227982) (lf 135253218738246) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1558297154291384394) (lf 3424599) (lf 954862082686615592))) (node (node (node (lf 95117487743115) (lf 78074452492296) (lf 95117487743115) (lf 95117487743115)) (lf 1548459) (lf 15503777959) (lf 918841537910636588)) (node (node (lf 100615985488007) (lf 101165002326036) (lf 100615985488007) (lf 100615985488007)) (lf 127007083520135) (lf 202317723713644) (lf 14227767336)) (node (node (lf 31338833174565) (lf 135252279214136) (lf 31338833174565) (lf 31338833174565)) (lf 64327135043605) (lf 210014640652350) (lf 131955086458956)) (node (node (lf 101716973740197) (lf 135255768875116) (lf 101716973740197) (lf 101716973740197)) (lf 15101305037) (lf 3408241) (lf 138546787237928)))) (node (node (node (node (lf 4630814725) (lf 864786791738638382) (lf 4630814725) (lf 4630814725)) (lf 93696104730989123407855638) (lf 15101305049) (lf 3506559)) (node (node (lf 87420906365067) (lf 118756383326216) (lf 87420906365067) (lf 87420906365067)) (lf 532543) (lf 1071986469458493610) (lf 105562780467216)) (node (node (lf 729097) (lf 135249997512726) (lf 729097) (lf 729097)) (lf 119310502125705) (lf 134706483601589) (lf 109962840309806)) (node (node (lf 11068316684945203691532) (lf 108863999754296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426781003847) (lf 3490079) (lf 1080950779504033822))) (node (node (node (lf 13355786375) (lf 9298113875234985246772) (lf 13355786375) (lf 13355786375)) (lf 1515577) (lf 1990819) (lf 13087801408)) (node (node (lf 1140957193) (lf 8781623031379431981064) (lf 1140957193) (lf 1140957193)) (lf 12953559225) (lf 139104396091565) (lf 7822230214356251344912)) (node (node (lf 794641) (lf 9076843001849941131286) (lf 794641) (lf 794641)) (lf 1053954476615417994) (lf 135805928259766) (lf 131953475846196)) (node (node (lf 11142328850567594852390) (lf 108864805060676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 729173) (lf 3293509) (lf 918828887084204072))) (node (node (node (lf 109960357789828) (lf 8855446073854818779212) (lf 109960357789828) (lf 109960357789828)) (lf 106115288719541) (lf 9003074085041038983332) (lf 16912769148)) (node (node (lf 5704687637) (lf 8560262105793049591822) (lf 5704687637) (lf 5704687637)) (lf 112713432342661) (lf 7449731119) (lf 10603905054)) (node (node (lf 1026919682161262724) (lf 130853024677926) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 61028197523471) (lf 1693417238545760312) (lf 123158187999296)) (node (node (lf 7717969971) (lf 8781695123058330501190) (lf 7717969971) (lf 7717969971)) (lf 1827027) (lf 3391835) (lf 1008906378532012072))) (node (node (node (lf 112709673787525) (lf 81372987424776) (lf 112709673787525) (lf 112709673787525)) (lf 104466222563498) (lf 7584161865) (lf 107215269314624)) (node (node (lf 100065692762246) (lf 9002839851673342902292) (lf 100065692762246) (lf 100065692762246)) (lf 126457193447558) (lf 16175194349) (lf 16912449576)) (node (node (lf 57728185999399) (lf 1769560) (lf 57728185999399) (lf 57728185999399)) (lf 134704738771155) (lf 16980517089) (lf 15033172046)) (node (node (lf 103916265447589) (lf 8781695132953935151192) (lf 103916265447589) (lf 103916265447589)) (lf 16980353229) (lf 3375481) (lf 131948912230440))))))
set_option maxRecDepth 524288 in
private def p19785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb461688ab8953f0b2c54f4b3f855e2912544c2cb15112a6e1658a9a8333052c0cc4171829205c20b7c14902dd0cfe167833e82c3051c0b0415f828e057a0adc14702b505760a3815c82db05240b642e985960ba2177c2cb05dd07b60a681ec86e70b441b94159828e0562175c2cb05d50b9e16582e6967b11cc5184aef808e2bba536c04b14d9178e16585e2947f0ffc51f4b3b84fa09ec11c4b3984c60a3c13241fd829203f4053816c837307f413f41b5836a09dc0dc4b37807e0bfa59ac31f166700fc17d4b31892a132a568c27904e62b42581c059004e0caa517c4551605072e1598a2e82e700f40a486bf08e207140e5817295fb00f457e4b2f8046023a596c33d06ad05ce0b98b2b844a09fa275c46d0a79121627584849653016400280b095fb052457e4b278a162ae41f24a6f809629ba592c0d107c90b5e16182d696470a5c13f4b21808a0bfa57ec47515f92c7e23a853c87030e041f24a31859a28c258ec3fb07212c6e013805e9633008c02f4aed889e2bb258bc01b013e2b3a576c38915d92c5614a8214952f052454b4397804601621c9c39307b60e5a176c2cb05d92c4e2268b1188ce1232587c27d039d2c3613b81ce9617123c214853c96130ab411b827505812c0e165802d16050806103826683f308040fc827e960f0dbc1f24b05844e09fa581c34f05d50d361a6834707c92c060a4817295ff113c2474af988962be257ec22f02e513f627e846509d12bee27e8a7c95db0b2c5764af98a061232571cae309952bde2b6852895eb065c13f4af388d20bfa578c5090a792bb60188aec95df11ac54c4235846a1502576c32305d92b4615a8ad095d7000c0088459070e0bb2574c3e106a12b9e21b84ee95cb1334571c4370a512b862b8827e94f3012c53c4ab188b20e1c5584adf8076017a044c0210182022217ec00301f50be616682f8842f0ca40304213808a0bf2080c21704ea084a07ec101001a03f2298c14700560562296c3f5078e108226ac531085214b2268c4d5084e13422d3c5fb0b4d215e289851510ad2b7622e816095b701940424ad989de141256bc27315ab10540994ad387f21622568c21504c105d615a82b702e92b3e06680fa89cf109c2734acd88aa0d3c26a4a618242046447b454388aa298205ec0bd11a5022603280888a83150421885429597260c4c284f313012b262648586946f28dc1f24ac7855e29d2561c13f15852b1610f861b0b6318142d84ac3826e1b82075c13f01d52b0620a8420940f04f409b86d4817b02f446345fd80ca021a1b6c36d0a19155e0a581910035154e15782c08aa3155c2a985511369155e4de8557140d17ce2f985fc935f078413f45498a92151c4d74abf8062039255ec14908e2110255dc2bd0b112ae606a83728d7f11c401e81708c2b185436085110d7d185628985150d9117be1be8ab089d713ac2f745cf8c2a185c2e74ab7801a004c0574ab5831e073a1bcc3791567183c2e8c6050ba12ac61658325004e0bb2557c46509192ab614e82ba8c07183c2ad85938b26180a555c75502721b5a02dc03b00b51ad612d86b4817f02fc46348e3822a042408e88e295530a2c2b3450b8a160f92047c0cd01c9022e0458005011d146e290851b08812a9e29a8574954b0a34254856a943f0fcc2518a1e954704dc37140eb827a1d7a073c0e7000e03aa031c147004a116c102815e80c3018c0018060954300ec0304a9f80620ba254eca150bc92a6e22782e6953305241168172952f11ac0b94a95889a1232549c1e904fd2a460f08238951f004c07d4a8d819a03fa545c0d501fd2a2622a834b05dd2a1e0c781b08bc7117401982ea8b7f178c2df4a8588d22a02541c0cf04fd0bee16682fa95030b3417e4a7f88de11dc0e84a79859a29e2515c1c304fd172e51585ca94fb12542724a7b86c6171c3044a7988ee0bf253bc4370a5529d60c781d494e70fec1c74a7188e60bfe16682fe94df0b3423b82fe94db052423b81748b8f185c2e34a6b87ee0d4a2e9c6170ba516562ca85ca8b4b18342d245db8bda176a2ebc5930bad0d661ff835894d30a442dd4a678a260a2c2b44a65890205444a54a6394a6298624a84cc94bf08fc1604a5d949613da52dc46d09c929660c781d0892712043784491892210942494a578902293252ac431086e1392529c425084e1392528c40f1445293e236853e949b136452384f989f2292e30a86170be917e62ca85f8949328543044a47881e13642ba4a4585220b02521c26b043d181e0a5814d04fd16ee0c781b68b43168430385ba94830cf41f24a3f853213242b94a3d890213e22d7c041015d16662cc85af043d28ee2db82ba947302ac0994a3781aa04c22d5c60d0b5528d616782d107c928ce0fb85f69463012417e4a2f83c217da305c2870edd17de0c7829504fd16de50d85b68b230a3425284f70bea17dc2cc85910b8e182c2b583cf142513b609e86a089d7181c2d040b589d610bc27640b38166002c05a45b98c420aec2cbc5970b7115de26d85370aed28b626c840f0a6e15d2515c5fb0c3928a62bd8a27838218742d4c5fb0b512896209857a944713642bd4a21819a006a50fc4f70ad628762fb8a1b8c1a182a50cc039015d167630b859c942f187c2cfc5ed0b3d285630b861494270f4c1b24a11851e0b02507c6150c2e16d2506c33b06a1) (ReplayFast.packedGroup 6 0x2b3a5e5c45102bd06a601581a88aa30ac456a454d8aa215142a6854b136500c622c803096d700cc5b54b4b864e2d2a55cc0331571067e60d819e977f0aac2bc4b5d88162efa46ac03903a511260e881d500ca2f8a1a5c2871795088e1a2834b07c90886111826f044105d60ba8130806300c45ae42d7803e112416b48d180762a3243bc87711aa06044684ae388a62b8a62ac13b0d5512160018a80828b12140a24c53808202da628c50315c9313e06f869a989700ac6254c4d82761dfa625c457035a0572624c0290109311e023822d02d92e0600180b68cab18ec0a086548097012c5c044fd892a13f2622c46b091929de53b84cc988710dc2694c4188e2139261fc4ff08da29f255ec495157930f60a981b0987710bc2694c3988d605c261bc4770096072a61ac4af09721102619c19503a930c628e8523088130be21884250a5d2bce19a8af3065930b615484df145130ae15a80f7025930764e188b7060e273a555c425085e134c28247658eca2aaa50bc497067d075e1558a1683a7075c13d81d2954b0fac3098aa4980b10346024beb96760742308c579178a093c5f545ad8a6a304a2d3c513051a12942b3860f0c2216b42d38c1c9853116c0ae4c2787da299a608cc110c1d28961558a24984b115c0ae4c1f87e615aa3b2cc250dae1d9460f8709184e160c3b74c2788260a342528c270c32186c50d85d70ad60f443b480f1077a14d41d44c2788221d9a612c76d0dae161460f4c238ab62f142bc4a17942e04a2610c45702b5307e09d876a983b05440d08c1b84e207ca60cc15b08b6115c2b94c1787e62a9260ac26f03e90d0e19c834298270dac1d983a894bb13642078a5c982317441bd44b1897612c42204c0f853e2fc62058bf0981b0a7c2bc47658eca1b5a605c5db075130262038bba980f14dc2ad45cf86d60ecc29a837b0b9e15e2602c2ab17e130061fb8420944701f4600441188220aac5114c0389b615ea600c07700352ffe04084c917c92ff61f08356947728ec2b44bfb87e2156c5d985688b6f0aec2db856a97f302040644bf78902157210ec1630439156629b8579178a15625fac36f01b12fce0b480a5039d2fc629a857897df104404e812897db183c2b444fb890213ea5f5c5150ab52fa60b2821c909314d429b884897cf0ce41b24be594720d5a5f1c04300352f8626d8a5c974710a45d14bdb807202da309c6130b9a106a5ecc537178e2eea3b2c13b17b22f6c55587650b0a1daa5efc4c117bb02040db47658eca02043b682ab08262f7406280910af6187c2cf812901e21da2521c3f114cd1d963b2876b0eda2f7420982ab0af6186430d8a1b0b622f7c1608583055a1dbc3a283f3094603bc1258537148615aa5efc2ab047e160c3b783f30946299c2b5873304d62e843a280ef0a6e087a5eec4d90ecd297652e857a97b704dc3504bd985222aaa5dbc2b7176d2f5e23982f897ab0ce45e74bd3894206da5e8c4df0af52f265e487808feb1fd426f87ce979f15ec2e58364979b085413e81b297970fc428885689793137c3954bc78ab62f162c9861a97870abc0ea437f86fe0f925e0c2f307552efe29d8578977b14dc079821e97770a9429b857897730f7c1c64bb7814e2b525dac0a703a905be235816e9767164c3074bb1804a017a5d7c4a90f2d176e2ed861e8b6716cc3094bad88b6056a5d5c33f07c92ea60d8819309952e9e1c8838d174b00c430b4ba3886e132a5d0c2ad04be28425cfc45102b52e7602482fa973711445ccc02502b928860208a2088c7118c0a24b238a5e14a40f08b22972f1144246438580860e125b8c45d16e12e2e0178b8a972b114455741cb88ba00cc0e54a99808e2a625c9c02f08b6082c0af4b9188ba00cc1774b8f833209fa5c6c437084e14ba5b8c03305d92a7e1c48a9e8b8700cc5b843d78686170c1eb4b8b88a22e26101815e970f0cec24f4b8583c208ea5c1c04716e12e0623b8170835307fc0d44b7f88b6057a5bec2950b752dee040835496f311440ae4b7787ea0e3c5bac3df084106a60d4815896e700940da4b7188d611440e5cb0102e2057c0e5815c96df11740af4b6d85220b0413d81b696d711740ae4b69807601621adc02502b10d561aa83dd06b52c5e26085048bc3033458b4385839a17821c0c38507012d9e0d3849916b12d960f0820c96c711d40b84b61832e11023d9c12707461eca5afc57109a12d761c582ee96b710bc2654b5980ce06625abca53155d2bee2328afa96ab112c2464b5388aa0bba113c22701fd2d4623782fe969f0fdc1a84b4d81c203625a5c027089e0baa5a4c03d00bd2d1e158812c968b01a40434b0b88ce2c2a5a1c46715e12d060f380d88bd717ac4a24b2787c60d4a553c3f706a628e61f08420929710540974943867a01c230bc45505d518362c284908c0b140424845fb94aa13aa2f6c2b515a917ae4a5817f1285178623881708bbf28d459341fd808e07f22a4c5450a910b662058aa685ab0b0c16a416785860b620a2c14502cd177615b8a388b9b17b42f545c58bda17322d9c5ed0b8900062d980008b8717ec2e145ad8c0a16b22c7c60d0b1d032e30680ca8b37185c2cd43d78bc20f5a2cdc5dd07ad163e2ef83d68197166c06540018b1e0002572c56d08a62b9256ec4370999084e166821282eb05240ba4ab9828e2b7235fc1490d7d)) (q (ReplayFast.packedGroup 6 0x67a2e7c40b0b9d178602085e08c230a7c3084d8f827618aa6c6c13b0d95362e6c3808c9b130a342b44d8780260392005c00b000602326c2c89d02f2255a6c1c64d0a22198a6c0c45905dd35fe0058003010931ae1a78c6a92d3061c0bc89689afb0a5c2b94d7b84f209cc1074d7981a20392648c295036632440db4ce399c617f26bbc06b04fd35d61f686ae9ae709f40f08c76977f105c5df4b4d86de2d326b8c3eb0d450db60f2836c9adf0c4c4e04d6d897e341a0bec89d02fa255a6b5c44d08a2083a6b4cb91041d2efe5df841715861a4a6b3c5370e9907ee14a81fa9acb0a5c61885729ac725244ac8179113d35861ff8350988710a46214d5f871e0e4429382ea9abb01fc00d4b4d83c62d326adc457173130ee2128c3a8a3f0fb41f5877886db147c1b6438396d60e3c105838c86ff0e0c1bf4d598202084414a815c9aaf0fb41f4878a9aab27344f1830d11692f3614a8bcc9aa704ec0a086d49aa311541734c6b88aa31aa6a7c27904e608526a6c0230429352e14282870e2d3526139820c98bb07fc62e4d47882e0504075869e92b71164294489784fa09dc10a417f82fe25544ad8189112d05fe6a388a102fe226a6a3c18102fa25c263cc60718f209fa6a2c03f018d334e21884250a512326464819d129132266698c889a870f0c2ae4c69801631a26a0c29f0b722fc267eccfd14cd33be677861c837f06340df4c2196d63084298835489cf2abc23284e69a7f29242b54cc984fe08940e7495382a2254a0b0c45702c12ae655c816108ae0d42056c0ad199102fe05f889c99b7001466d4d3d800a000c0574be99a3232aa40bc02500b102b6009800d015909c62078097102d09260b2824904e22fa25eac40f09b22f5264fc3bd193e14d42408bc5978a157269dc535149934e60bd88b690d30a944344861894a218269bc2870ad5326e2d8853710bd2b9e1f98a6690c3144c2b3485f83b6090464d481789be2f9a40ac43115cd20364068861102e129c439480d902a128c406481590be205269ac29904fd34ce009800d016134c614c84c91a2e28fa697c40f0f6933a60f482388a1b0dc428640878026001c0434869881633a2416c869105a34b626c882490d3136c4344d2b8042021a562c0f3158934a604881ce9a4f09dc1604ac5854a14ec562846294ef114c53b4d1f88ae347a692c1e704fd348e0c785bb036600ac5e54d21830e25c268fc02502bd31ce226848d086214aa0fac46b18e5041e0ed86190c3616ac2d8859303ea087c083855a9a3b109429541ed81a607b268dc03316dd3466003800d00b1345e0db81b300562dfa68acccb0b19344e01580290419344614f8a509a1f0a140d04c41892a3102686c00301c9342e108802f041d342600a80090109341e14b85251a0b0ff42b94d03804e0d52680cced004a083267fc28f0aa5217e254885e99fb0f441d44cfb88a211340804cf9807a2a5a67bc2db072933d622984cc99e7011c0e94cf1829605240e84cef8bf213d2462c973128a06744624ced841a334c0ae4ceb88ae1332674c53b0af9339e21784cc81ef03dc07a801a99cb337c02381ce99c700a4015810099c314dc3a74cdf83aa073c66ec4711601336e00180b099b332cc010800b010902ee44e88d30176231a435c3bf10d5335e2ed83a499ab102c29d8463076a0dac0798c0a99a7083422d821099a3012407f4c5983c23162667cc7504fd333601180e499970ffc25e85729993010407c4cc780720162662c4db0552289c60141c18552136c0e04cc387f60d42508c2b1142133060c2895a994332cc0108ca0997f121c2824bcf881e2f3a65ec039007a073a0fdc27d03f606ca3f3c25b04ba1f9a2bbc2a10aed32de14a81f7196d32ee219843909c932b62338cad0a7d32e618288b2996f069413f4cb5826201040994cb380420162658c27d036132be1548bf0995b10a4246486989be21a2594c039165132ae01d80fe995316c41104ca7807a2d8a652c1d5039e11c4651c03d160132860058086993f102c6014c9d856e17da62ac4bb18a9326e077821e993303cc29d8220992f0a1c2b444ad850a1c4a255c40f0efd108e25684230955325626081b497a3103c5e84c93829a31e25fec3d917f9320e0c9827e80bb00e402e436385e60d8a5fdc1e30bed16ce0558c82897314441df8bfa8687305c2d9834288bf12e422f4c9182a617f2647c13300ca31b2646c23b1917011c0b84c898a520842632c3fb18c90d0e1f984a90685321e13e827716c1321613e8277041d320e054801a990304c451b80fe98ff065c63b4c7d83ca1432406c4a5101931ee1f9877498f3078c00d48d5807a235263bc1d118e6075263ac33b067a06625b0c60716c209fa5bcc02b16f12b6e0158ada98e7010c5804c7183ca09fa637c2cb059a0caa62fc29518bd31b60988133008202c2635c02d05dd31a600980fe966f0cd459b832a98cf00f40b64a33831e0a5451981b084e309c40df4c6585b60d42631c06b033131860a981b498bf06cc62ec1f704fd0d0e03a834298b7064c5c34c59856a09fa62bc3e306a1307e2518c1e88bf0b7422f4c55852a055460dc18f0365138627084e308812f861548be08ab30a942ac4bff87f22ffa601c2a918052efe09b8c548b4f094c2d3422781a6089a5aec413177d118e1528b5c806f00dc2314be38076) (q (ReplayFast.packedGroup 6 0x14441f885ce8033029c15b8a7480230adc5da400980321964326800900321964203808880130044004801906a22b1c0538d7081130d6400c80890cb1134e2408a0886b3004400480190cb20fb41f5864506b2198a166c2ad0599123e12f8a908873101c6014433855e2962215c62f18110226044861f0b9a0b3e1e1841a859b097c5c242cb8a6a28120bbc5eb12aa05dc66040098c660024008c01917121962004c0190cb2363c166800906a2197433e89848013002400c86591b1e0b3c16585810cc60a3416683ed0112285430480110d2215a2166c2b106a210cc05381d5168e074c13b8a34811319242868634802b14d44fd40118ad60a343194009802a10cc215848f087210ac00484d3099d00264c182cd002a13cc2c0808912a60044004805e89e70b342698676859b005469440898cea1a142538686802b10ac004801502ba251a00ac68913020d444c28a99059a0b2c344832f002a13cc33c819d118e25ec044868d11a52a6621c842b002a133c4c14689802a1a22312c19d1305005600c865900120054046862509a62a641e1897e8c4b31243128009002a023405f4b2b83862caa54cc3290191134e1a88439085614142c084d2946b2a641604019946a0062524c08106a519f626d84d90cf918fe6c289468c57292460b44ef856a04c21a8ccbb06a219642c2863f198618ac1a88659087210cc5db84ee92ab25540bd8970998704f4312435197120d4421c8433001200540a0863f1b1e13bc05380c5018e02340b9c29102e531be20385748d2312846618d8286a332ec27f82cf05960d441aa869101022e22348c3d9087210cc68484ef1b1e1a2e0538d308cf734fc51246778cee1a4433d84a70d1505ce55a8173167d2e2609f862492a70b341658953183a0c1451dc30d1161254e16682cb137e32e44e7467f94ce0f0c3094667851e199a335c5110cd519be129895286b30b3c16584c901020d62335c2871475199e0f0825f0421194e0f0825f055a08da326c1410c7d18be54e841a803300641fa8b890afe161431f86530cc618bc32682870a6a096425c464384b23502315c62b027218fa00ccb890c86161423d8ac1003219bc3358667053e096421ec53517e2186c2c983bd0ab90066560843d1712161400c801101f619fc29a80f1077a24f25c4c6430d1310ac219848c8c8731bc32146778cee1a2425486788cef128c252867692fb2e244be46439ac2190a55ac2af156935866c883011ac234a46ba4d919ac20c3c1818301086610ac166848f139d35d616682cb137e0c244e1468d86be1a3233fc67f027219ba6b8cd8f0cb1358616689cd060210cc215848f0596270418289e29a630adc0994d29886610ac2474cb9862632e2686ca150a19325e15b8130887b10cc21e853c946b107c20e8a3498930044004805898370f8c6614b89931e0e8c48e4b2b84522caa24ac495093207525b0c425085e133a593c0df0ded237614684a507da15aa46dc48308fe1e7a46cc5e301022daa093cb27024e237446d830911b12c9e499892d061224c2561c3f50841290e16082930b0d27e64c0818512d927ce18d8b3292d70304659435d86ba166a074cd1901d11f160178b888d432b0c5df86aa8be703ac6a386aa8a8b15144fb41d78826075a2d1c5f30b45188e6a986e102721d7a2f8c4250a7905d6116817488c30fec5938394828b11840a245bf882a0ac409845bd86760d5a0f8c947135607c447b45a182ee2262290c15104a2251228dc3fb0719141e01e8170888b00346864443810206d21f3c4a70f890f060ed8ac485ab180c64b401d8d4a007435683e90d4e35d41f68d7107d60f9c221869f07820c0416d84450a0e119405a846f08da11c40dd86a90a6a27c44eb89cb12d611f424082d50b4200da283c01d0d5a1364283841913cd141e00e86ad09b20f441e783d3075e1aa429a82d913f6186c30e85410bae165415683a906ca03b4048812d177d111635382db06021ab435284d90526148431186250a3612cc264856d09ca11044fc89c70a0e111416a85bd0be614640f785be87831a9400e86ad08861a7c6ba84d907d21a9c1f38d710526148431186250d420f0423f849113c627b405a8a55055e17c42208b610936125452183871ac117c600e86ad09b211fc4f6846f139e0bcc35445bf8d361a5c34a8c210b7305444a344438d4a007415c8423882e16320b3c46905f100761f486a71aea35c425e8d070d36007434b82890b021a7c14f824f0b722fc4354401d878635d46b885810d3e0fa435384bd1a0e1a6c1278a3f0a1e00740b38699189214320b3c299097a306a00ec3e90d4e35d46b884bd1a0e1a6c2c0869f049e28fc0cd84f107da0fac694801d09be1a640c78d30803b27cc4f389a908460e1c03185f1138e22ec2df8443003a059a694cd751ae2160434f829f07d21a9c25e8d070d36093c51f850f079e135c2bd8c498c36164c2ad8c118a6a1aa228dcd6106aa28341f1833d0a360e5451f8c48970f12cc5c34a439aea35c413a83e70ae612cc1f486a70a4218943118441147e1a5c66586ad09ae2af423286a514860a9434e81e10d361a540ad8a6494870f4c13e82791a522f3a290c4c30a4215ca28bca430a2e3042094c2ab025131ee29a83aa8957101c2554bd187da31ea286c2a917a107ae0f5850c889333c4224419f8512) (ReplayFast.packedGroup 6 0x2eb41c942c3859204ca04bc2c3012e0edc32845d9831a28a22e4c5950c3a1432151c2a30b6219b21bcc4051549025e04b86508593028c04f801a858b028c61540978586231c31e82c5012e21942eb861b05910d8e29a867085930fb433085810cb614d4523864685870b0c32b42c782ca0882161c2c705861904328862905561722163c379059215442df809101da194441385d90b2a19441618641058e0d8c323467184aa156a336c61b16b90b262058650812f0b2416282c70816025a1bcc63d06f20a7c2e486508c97149451f463987ee2b022e5c2f905f6109400182ea8b930eec32543798c820b0e2e483790586198431c866d0b9615fc33845cb853e172a31cc2c30d1e18e433048c7853e192a347c5c9053e0ebc328864b85920b1446342c38b920b24162864b075e0f1c14f82c30d1e231e29a8bf10816335a161c5c9075e0b0a2e5ca510b96254a325c64b07ea2b045e7464b8b92194432583b3058517264a6863d0cc20de42e483f10c521054296864a8b93191c20788c70b92254c2c2865a979f0de43144953881e0b1416384d906c125362c1863c904f0b2416285350759202e26c8bce86f3194416283bd104e0b24163840d077a163c2ea880a85870b0c164851107e20de41a54827904e219204bc58f012d209e2eb861b1809202e16482c501e20e9a04bc5d51015024e413809701261eda413c827012a1e9a492c1a318b924862d981349197063c13a81e7036616ec015801a918f0b1c164858e90cb0f441e7880b8a6a0e92259c4b302951a361fc85728d131054343c0f702611a0e5c38ade8d030e741cc89208ce7029c0e944f989f2294232ac92112520e64492464588a6125c0a5400f801e231a31dc00f10c918c600788ca8c5b003c4a94627801e1912004c00f00111786007880a81ef003c07b45b3801e16ca258c00f0961138600784e08883003c346443b801e1a22216c00f0d0d06f600785e08297003c220401b801e006a0a4c1ab02b9051e0198b7e801f18b461a800f028e05243184147986a003c3168147029315fc31d4147986a003c13381490296051c62c8626828f30d40078267087610b414a8297037a133433986810d0612940a3462d986a003c32a4149986a003c13241478c5a05240a38991129a05ec4ae4c358c5a0af612e896c801f0af40074a29855228a2618c3810795289e0c6829d0a1a137c513466b831a070212cc2590cd5305e1a58609142a303a5f2c2b71a690e4e5b5802f07252f761ff8572977b054c40445fd805617f2571c56d15c52ed621b84ce815b01045da80ac977311743e24bb5816204ac6bb4b8987da144c3018a6696ff08145bf4b87800e000c07f4b6f845a089406c4b699a360d525b1c6cb02721bba471c9f9128d231e159818f039e05a414c88c71a4a1a1a463c2990566063c54988e28c4b18944634963881631ea1e0c241078125860118b68891f0ab42474129882604a23e9c27b0fa520ae1a4882a848712dc62d41078486041a4a8ccb51901247e1598cc884930a8412448e584f235ca430c28910c1217e1258bbc86c710241b142a38546217a447c29909922f72334c081192918ee0de863a8ccb0fcc69b46278c7604e4313400f911e003a32fc29718b1193e159823c8c730fe4560443f99de289221ac415026106f632f828704b63504327414d95860fd45dc40f9877a14e42ad4017837a255a007c43f029a0ab421a853f0c720abc158800f002e03e433285370292258c48f816501de19a2332c6650a6e03bc48f4639829a0ab431c460786fa0d320a6c14b029a181c149827e8c6310d4216848c8c0f18c430348a592a225840bc88a48c6f029c0e74631887e10b4147852b0c6218b431b88e5028e05444a84637851e18da472c5130cbd223e0a5814d11030a4413f487d9102046408f812110f9220644788a9022e2202447c11d022a23e243cc879111e042408a88e4911f21e44408103111d21e608c811f021a21e2593c11d02122492507c50d141e2ab255ec3f717c92a6643f8907060e240a548c469164128d60ea8691039d288e0ea8cf10b6528861fa82db14d60f1c1f1838e93f70adc56a4955832e2e1a1d8c2b7014e04b21a8c3b106a1254e2df88650aa115ae0c7856a91c7063c53a856b839e16ec2b581b08bbb10542ee48cb882a2b540048130911708b463341ab834a06ac13f486580ca00a4004484396d6356c1aa483b808a0bea41cc02d18d60bbc22c85729057125c411c069067d00260048a20901700246b248098012324a403c00918f103de00480f68b6700242d947d38012321a224c00908911a460048abc8963002425844e180121382346c00918691a260048c308d0f002451145e1801217822abc0090aad110600484408037002400d44ed89da1d5228bc3f10a2d1a1601382e88cfb2d8c11d816c8cf319e433e88070946202233ec4a9094a20e233cc83b1016129c421467784b612e233ac44b0a061332331c7af094a1ec232ec35d0e25196632c84df09b220aa32cc82309b62192326c27d04ee0832324c03316d62df45b74645801201e46ae463591c621f4081888a8c67095412d87d28bd72c9c375456b8012115c55e42fd800e0bf22b4c50919d113ce4f288cb068227021aec13b0d990d6629a861086a314d4205836b07d2106c2f28a150ba615d41ae83a48113)))) (q (q (ReplayFast.packedGroup 6 0x13160f0821487a70a641e941fb83f6345a226c299098a11342b94b019386278c18888b6935f2a041098d448a3f099c4d7826486cb20ec1b243d39a0e2f921d4c18f05662f4a1b2c46f14f2074a0b9c173158d025e04b836502821d5a1b2cb650a3e025c58083b90562101c3bb85350ee2136452385750c3618741e983d10bae16541d4836501da02440964baf89b214d42ba43eb88c603cc1f547478c36175c60946478772191a28fc141012e1d1c605851e8e8f2c0404b8baf0eae2e843a34baf975e302e2c08756975f0ee43bc86470e692d9604b8c869603025c3b946c78052362a35dc0f30a76304a358c29518b1190612f8b648bd303cc07886b08b8f1cec06f8784873f095435d40978282025c1cf8d4689ef0ab448f8a4287d714ec605439f812e13dc320813f080e0ee41f5841b0bca171c50a85e70d5a0e7c35244f78c820ee420383eb083617942f38a151436118c09f85810d3a1abc5d084f68b3705ac21944f7984e1a6a1bcc0f30a720ea204bc0970772100c2cd837907d613dc3b0841b0bca179c50a85c7073e1d6227bc3b908060fac27b85e9083617942f38a150b8e118c1cf87488bd3100c1f587510c5e118a27bc40307d61b1c20d85e50bce17a450a85c70bf210e41cf87230762164438684a709ed0e7e19c84d9148e0d841cf858e8d8f0ac420183eb0f021b1c20d872b0bca0ec450a8591191e1e5c14982c1045a0b6426b867289ef13ec37a40978eba166c1bc83eb012e10ac3a640978f1e1df420383eb012e0ec42c88711094e0b3c26c85e90bf213da53ac2b1031e184a2cdc379080e0fac4ac83b90276106c2f28a150b8e1b8c36d8a4709b20ce42cd495982761b7a323c5350c8d0de61bc84070eba0ee46a983eb0a6a256438e82b7014e106c2ba85e509ae29d4619495987720fac58041a1831a0682309c0a719ca0ec21bcc13b0c2616041bc83b912b2029c27183b1175e31be6348c92975f14d41f58baf09ae15d25d7c3b1002219cc13b822d0aa525661dc858102760fac37285350c8e1b445d08bae86f31b7c3c884e307861df41bc87108c27025c2c083b908060fac3098959174218bc6374cc982ca3262637c463195e1c6a309c40307d6184a4acc40307d62564580c62f195d088611081651b19025e1f587270786101c317809694eb171c50a80a7056e0fac53a875909ae0ce4637859b86c20e7c2cd44e38762029c15b8ab514ea164402384e31601237650d88dc9987065464941a182a206823a3c42b0e8d33062c98d42997710ac34e4cb996c22be24d7c2b3135d32a605080a5003518ce12e8632992b171c5f34a3397f6317c2628a3318e210b40528a34986730cc649c0c5018e00840464c8f8f020de438a42a1854205940df4c8782761b62640c13b0d9d15d6203862f0ae92ebe21586d2858f129c5d74247848e0b1a00bc985002e234a63ccc79067d31ee00580c2841f06ac1074c79893a09fa3d2c4d90f49052622b81488fa309743e84689856a1a224b5c03912d5313e59f818f055e0a4462740f9849603e2636c299097e15ca62dc07d0191064e0c88193067d2eae26e84a709ed283e1438a0e8d8f0fac2bdc2a909be18bc2bd442b878610aa35bc6c709b61ada42ac4db10a907a60c781e8940315345004ac99102251a4abc2df065d155e2ab81b09103255c0bd89808bfb0ab454941e982d207a413f4225956a0894440456f831e0a442fe44b58ade12d45d54881855e063c440462989822b220f4c1e902d618a262bc16915691eee28a87ba989f31740d8410f821e24c2574c3d915d131260bf804b06652d6e13e80d90aad2abe199832d089e2aba4c5c06d142d259613182c08313062444e47d1849609543e8438f804e008c1c749598e5a299c38c45fd94d217f40d94949929225640bd898a82fb05f44b645a1928e1684453817912c916860c185a0911310945ad4113913e044c4444ba9975206d261ac315061e22c2615c3db18ad0b8e29382e2983b0ffc2f04be59a2e15ca5f0c3e90eb52f660c78be49797009c30b4a3b989e1a9a0dbc1b7036a00bc2ab485780da0cfa417c25b04960954417483790ae20dc28888328fb7092c3ed44c783c208f225bc4c7096e052a198cbcb1a360cc21bdc51106f5248660e8cb9147626fa28dc2b712410b8e171851a97a7079c69a4bcf84f632d42ab42498a6e09225dac511175b092c5ec45c9960a01ac2c185c8971f10a45da4a9d953a10e2074c02301d12e2600980cf171d21ae1e1886a960b1aa409e875c8c9f05ac3274add85b60f1c19643938726073a552c4c5096a052a422c5371089288e29b885092a714dc3ee442b880e10aa4a6cca90c35232e2148adc918f144c288883c90cb0b7c1aa48278902094c2af468f8e4e1d340b286f880d701ac3c8467182721b7a035c06b027a1aa2336ca15012f14343be4001812e0002330c09101da252a035c06b0eb916461578291031e2c1459f406b8b92161435486570b921e3c20a82b10aa216fc04880410efa13642c88711052201ac0c78b3f0cb7089c13f406b85221df420782b10e4e31b46478be100d62f4a32bc1370dbd194615b84c1052a063c62a8b7d18e2020c2708bfb14451726320878c84e31724138464784aa2e22320c13f0d5118f615a868900ca2b52314c4b1119508ce119839381a6011c07f415982b2) (ReplayFast.packedGroup 6 0x8fc0b284df0a1a18742d485a30aee1bfc38b82a10ea5168e1478bdf0102062c0628599812228a22bbc50d0c3616c415882c1047e101c2bb87110dce332438245778a1a18742d484df055206fc1dc85a30a19156628886f6837f1a3c0df41658aee1bd43a4861b02ca16c464c877c8963025c20b84b1052e0a9c3ad858d080e332c28787590a1a186c2eb875d12e2042c2d64351828216641a88581080e04fc35683c3153a15621a8c599082e025c1538b05027e1b141a886c28ba7092c60345a387da18ba2ccc40700d60ee42cc850d0c3e17342ac4599827e1a922bbcbbb0e91156e21c87808ab3106c28cc13f0039110e51f84c90a32110a28dcb4d01c2035458e44bf8a6a288a258c4170b1512b605182c90c4e21920c8c1911285104e39183510e490a9e14b85251a290a8e04084c116d219a2120c5130ab617fc30085d3143633f211bc2a717dd087e0c684b0843b0ad4343420f83da22d20fdc8ab022a23ea0f6cc351601076e0208a8f18a503de45b8d55061222ca031c04901f500de0028b808067015c02a801a801f00dc0078063001e0ffc01b8a3f09920204019888f036a09f413d819103b6341c11b820504161f9c5fe835707c6090407b821c83b700dc0078081099206d468d8b7a806700dc007858d0532020426485bb147e19a45ef827d04f606445bd803316fe346c0ed80c9018a2dc402a80b6801f00dc14c800f03da083c0c78011014e0adc5ec8c710ad6073c5fd807d085a11c40238aa50a3607ec1ec8d7c841f003c1078581016a2e84151882d043d0a8e40c88530fbe213c142c4db0a7d092614285db10d1090606c82c9026908de03e8c60841f1f9c01b800f0b1a35b41078265043b1d3c2a08537079221ac4da420f83da003c01b829903c20ad462c8c830322083c21d821d02a62dfc07b8b8508ea08da10ec00f03da0ad401b829903c2320c107843b0a3a31640c884bf036a01f407b821d098e13ac5a18504843b11ac2388504841f0a6462c8191056a07846b684bf18da0f6c1ec820f02a603dc09a80a316b6080c33e8236841f06d45e6807d011e04c20f6c00f006e0a6431181ed031e33fc1578a3283db07b4311858104921e4a0f6c00f1742188a0edc2990a4a083c683400f806e12b42ac858103b6063c00880a717b20ec452a800f03d9076e39e8577095a156401b858104821d3c3ba81db054a14dc20982a30f6a29445ea861b012216c410e8ab48aef12b42ac85810eea00dc3c986e1055615da2acc73d0ab21d3c1e0878c8ab312b42c08037095a0a6415682c1047e1e4c39486fb193e1e3229fca4b147912b63af80370b1a12fc14c873d0f1a102c1de8535095a18442878d050f0d14661028a4280c7132404081b5147e2db403180c889ef10945298c7687a70ff41e944ad853e1e3429a83bd0959139e03f80c8895b2fc430d859304b6156a01bc0370e250a1620586ba806f00dc2c0875f050a302a255c3fd097a129e3138c1c88fb0ad41628599025900de01b879288270f0443844018a620d6c06141df8902094c4a24037895a0a4c2b084ab03de104c27381bb0aa61a2c1d88ba1047e10042a080ed094e00dc6708481132d00de3ef87f30ffa33841528a2d077a2b141f5843d0c36077c1b5847d0b62175c2c98c9912c6156c01b85a30a31129e5ab8aef0ce5104e25584ad0526139c2a98ba1047e129c37d84810e9e14dc20984f717ba2c4c4c444f789862c444c444138e9e14dc4cb84f717ba143c2ac84131a5d13de61f85f51325129e32e87750df61d3c25384810a6e13dc65c8cad13ed13de4c8899716c22e3c29f44e7849212b45d084aa891f097c0f08d6b091a3114233848e895712ac27b865c895712b427382930aa6098c27383b1014e12ac162859981ea189c06244f7895a12ac39e83ff0526306437d8a6516ae17d433d44e789ce1f3210fc537043d0906120883089cf12b425583ff0526306427344f584ba10f2273c73d0df6054453284e70b32253a255c4ad095613d41498553047e1f042408813101e0ef429a8bc5148d13d625584f5014e0ec463784ab09ea029c256829309ed13d627a873d0bea1b841558a250e9e326c30d44f5895a12ac14986fb0eea129c24084f7012213d42fac4d9189a1ed227ac43f09ea1ed42fa840f192913de66184f6895712ac3e6c805055230ca255c4ab104a1f3441484811a7512ae25582a9180618742fc8bab0fde30bc42e4bab97561dfa083c1070af12f061dd8bc09867204c61787c08bb3103c2ec4c2f84ba30b6240843c92e30ef45b9494592e22e7c4a2483184aa20c22ccc4db1a5912b6256875e84d709ac2cc486b877a21aa52dc19714b530761aa835705ca0cf400d44ad895a302e3c68be584b635025e3c4c318392c3e587823c96e714d45e38cae83cb09e413e81e51469213e286884e8cf705444a74577801e02445ea877e84931bec394874f09b609242bb466181222f521d0cc2f15290d9e1d083668c570fcc33d437b86d60dea2fec62b17e1166e0c68c2c8adf10b45b980c88963104c25842458b2a187416c8b04843f15044cc41c1848a15dc31085970c3a16a430d85b10a6e2ab4136826b0382198410f44b189be02745144225831e0a4411285fd0ade13fc2cd84b0849318742d4861b0b6209225e9c3f507210d961b282f896cb14d42058747195d)) (q (ReplayFast.packedGroup 6 0x2a4c27082b303d229620eec0010e4506fe41084d91039050e2f388dd0e0504b609d86d081bb11041ab40cb8a6a359a04dc03b01f5026617d8b9d008a04b200fc0df0eb500561ea83608003051405a81a102ca105c00a80010b0d00562a0801f09ba005200fc3c10e35000604b83fb06ea051405a81a102ca08841dc8403082e0b1414484dd05ea0a4c1c9830105b6271c1258c19128e050c16b801f0b8206fc2bd86190c3e0f441508091013602645a3800101da077406e80ca87270f3417d849113b627fc179849285eb0514211428989b2095429a82d90dd2186c2408cc0849713245bd41a1828a05943c0864702ca051404b81410f2e1d8439582930a1a18642d286fd04aa25c42878a3f17ba1c542508289034106ee04b856b054d063604084c9053216ea0bdc0a708f905160c68145027605ec1f68157812e105c31186d102ae08820bdc41707fa16043114145812e06340b28669054e029c0dd83b909e2100c34583b108fa0e4c39b83d907c203b45c3872f0c362ae429d85b10bae164c4a3874b0756092c5d68c99088e0bd46a1817b02890636323818c87fb04ec372418d812e04ec0c683fd0b021b94255c3c1014e11f43a943fd8282025c6a980a7078211f43a1418d827607bc04b840307fa160415186e50e5a1c5c1e0818d0ea61e0c23e84df0b310ff60a0876302820ee404b8403097a354c38e825512e232bc1e0851507fa187c3a1875b04e60b143ac84ab09be03d409680910541055e0ab87a78102313a2fcc0a3168e00ec06345cd8bf217343d347fd8a6a254a334c4c10cd2149c0408b7c87fb143c28a857307fa1d6a3efc53b0ff90d661d983588f6f04ec3714379877a0de23d2c3fb1839129e1fd84a68e9710245e046b985662faa247cd8d0df50fae147848e86f70fc41bd438388160faa0acc38302b116b620585ac83db0ebc0f6452785463082071c52701c510ae03e842a844307bc110419180f6064227cc4d909f1189631289468d6f30642dc45318a620d6c064461197e21c422e6c5f90f491676464898c86ef26744d9837711f1163626c87368aef031c31d80c88a371674094419f84a605440cf434193d6270c1a088cc8a3307540b587d28877285420cc4110ef91016202841a876f236c36b401d803a1ab435283b7175d0f7e49b89e90736275a1e7c6b709be136435c439388c61cba153c3df012e0a9c1c983cf027617321e7c4170c4636345d08d070b02128409d86d30dc6302452584fa872704ec2bb42a787be14640f78221054e0a3c21d83df08320fb41e883cf082e2e841c9879107d61d4a1c9c0a707620adc2928393018e146c65542a787be0fb415381410ec50a9e21d8417054d10ee1ef841907d20f441e7814117c22e843c283eb0e950f7e0ab8d47012e07bc1108157082e188c21d841702ae16321e1c7d3093d055e0f782210fbe18445d083b1055e029c5c385410c2631a4076828f0aa608fc34583e107b20f7c20387b70b02031c56f88d119260f0c4028535102631940ab84ff112e074c28781630ffa203c3a948138a6a105c1e4898e901f180c38248058e221e446b3874d176a180c3c2850f19ed1ff64a684628f6f07bc11087df17420abc30883b10a82029c14784170b0e0e4c1e187b70a6a263a3dbc5411ace263a1c9c393170e31a41e483cd0a4a341c0a4821501c2234454687b718f51f7e5d0813f1975184614781ef04421f7c2c08bbf0aa608fc5d0813b1b1a1b4c20385371776186c2c9895901fa0edc308855d169a120c3b280970fe701c43db46118c221b923efc1ef04420a3c2a9823f174204ec6c686e30da62564231853b0c36164c1db8bf68c07180c6c44209808233ca0dcc209037106260c489808f9b0acc0b484c680e30654050833d00f201c23dbc0330f6b031c06480a50c4d1e1e65e805e8e93329406346e7884a109c5e344e5941a13920abcc290dcd038e0718157112d1c6616d832a8dcf0fec0fb820302922dac60d83948d7729fc590468f869e0312343c96b1a0519f60128d4c8cf709f413b8d0a8ce724c41d189cc8c5f00f402c443b814e10ec2c5452394de18bc0e9439384fa0e4a21dc297097a332c291851d09c225540e9850508d610ea317c1cf14aa294c23787d28ad7029c15b818f052a00640408c710ad510ae0c7829518790886317842b02ca354c5d0813b0da60aa45f8853501e6092c30d85b1044118be0b289588bcb179450a81be8c23101c36e8bb50da517e626f84db0f6d17d6032801a8b9b0fb437245c58192031401c805e8b4703145ed80c88aef0fa436e442b82ca32020d2c1a503460d520b2c16508561cac39186e90902293429a8726885705942bb87190b021cb45d0871b07da10aa2bbc16502821c722bac4311a3905960b285750e6e137c286861d0bf21cfc51e86ea8aeb15dc2c081650e6e1cec3a084df076e14d41f685748aef05940a0873080bb336c02e455b82ee0d6c0bf44b1827e1a6a221c4df10a90d4629a8844859f189c06442a18b9a1714509841a837f14342ad416582820d4404b84b1080e0ac420b81650b02110c5d085810aee137c286861d0b5217e42d182a9037e0b3c1508a3d0ea10b3e1dc85810aee143430f85cd0dda0fac1e882ce8b471c5451e86e68aef0aa43c086f504ba120421e877c82cb105c2c38407012e0ac41478ba10582) (q (ReplayFast.packedGroup 6 0x25421bcc28f057e1f442e388fc869715041588a37199e0a3c15f87d10a6a26ea14dcaf304d700b406441a1866e154404f80a3012216fc07685830562026420a8291058208fc0d08421044e0ebc14d8081019200cc02b832501ea03341aa827f04c605240c588970a1e0d2c5b9886710c609ac426429b85620a442df855101460b041138c83082a027c19f829b06b328dc216429b819228dc01941a185620a445db84f1016a0cdc2a8809f0122160c2df809907ee107c0d0896b0066015c06980f504fe15040c58359053622245448af9166d0a6e0da8b9105350d6626d82cb10b60d2e2078cc4853713cc1df83bd07aa218a0d0c41f07ee0ac414882c1066e154405185bf176e0324216807d0c5a034c07a827f15e6098c5b381a31b022f3204cc09903420cdc2df8bb70e461c9c1a5871e83432edc39381a1176e1c9210cc325019102665db82190e4a026419b8bb70e4e0a7c12d843d08fe1c7a04ccbb7066e206c40f84f1016a05ec40e835907a20a6c04c434b89e2136405a8b9d06b10cde20a852c843308640d0c1a1082a0d2c19b813086972edc15a84d904921c6a19bc0ed050714d42d685db148d09061b5838284332edc39341a1976e1c8a07cc0f9080615ac36680970e0e160c38b85bf01da09543888171881614d41de8240812f03e414f8283049a025c38a82bb0b6a2854528870c812f0a7c04b80f9080615ac36684150afe300438b870b07e6299c3048a150c21025e07c8171012e1c3a0b8c403075e03e42b586cd082a0f1c388870908160f0412a85350e0a0ad409880ed04821c5c2c1857f0e0e1c5414f847f0879025e06f8711081603e420181a1012e1c1c2c1871681f303e40b887170e1a1c1c201856b0d9a105410c8697176e1c0428686190c36286c2eb834b0e1e14b438487110a6a1d2c07680f302620ad438241718e1a03e4383829f0e06100c2b586cd082a0fe42bf871502e20adc4fd81310122297440584a1066e111a0b8c70101f21c1c14f8703080615ac3668415052e15fc38a81c10e0a0ad462c817118c604ca16ac51107e20b5210cc0f9027a1c1a0ecc40b0e8e303207cc70301f22e8438240f9880615ac36687030e2214d420585510b7e010407682a508c6186c2d885d70b26304c38783f504320a3c1bc885f01f203fc1b481d90a1e038410a8b6b072909ae29b82a50a22174c25c826b0bfd15ae201856b0af20f1c388870f0afb03c4602857b8bb616b22bcc1390e0e155438a8711077a14d438684d913ce17ec4f4456b82721c1c2aa871505561c24386871107a314d41e845558b0a100a2a7c151037d0b6667782d88a9b31941f0852c86c70ef41b14549884a339a29fc933134e041448444e594fa139229dc70b094a1de228bc0f101e61eba26ec541115d12f645d810912690b2e1de82ca83f707ec08e8117110512c614a827f100e2ef403e84ab84ea32c224ec2870b6d126604084c106a9123e193802705d9111e6be8d070bbd05c614b8c59056a10541fc8437085e126424e853d1afa341c1f285df06e6131c0068170801f03f42a089368003000400744438002203221cc0010fcd108e000887288370004425441780022162209c0010f19103600086e0880f00043e0440580022002201c0010e250ffe000876a87fb00043ba43fb80021aaa1f6c0010df50fa600087ee87b300043bf43d585522f521e8c4d905e60eec16b43cd809200ec19743b986660e4c19743ab8ec20e9609c86e287270f1c5c8437580ca030469543678ec604e43724361897607a21aec005000610ac05b435985e6274a17ac2ab09b214d416bc4090afa186c30e85d70b2a00541d242a789c20a863e981d4851300043a7428580021e5211bc0010f2508860008728841f00043af409d87e6103419c850d0c32187430f858f0b2a167c04e41ed808a2d420eec3f7149106fe000873c813b102c11b84df013a0d9a0ddc42d019106861ac8710831b06343d485110f55063628987ba82cb198c3d1415782ae28042a689b70a9e282a0abc50f0a9215345018555137105161f886028287083c0f68d6f160105060a087fb0a261f5a0a0c5110a2a1f6204ac2ab012a2f5209fc3b306962acc1bd413b971e0dca096c00119c1025e1b583b30a2d00060a0800107da063409d813f02ae025c09687370e7605141dc82890e7e050c2024097812e1e9c1534157880e0fb433f413f82760abc20b813f09620a9c0c78b3f18be18a404b413b87da04ec0d081bb02ca055a0ddc6470e4e309c336860883430884258813f8ac204fa0c6c001082e351c31181bb0e62191c3ae413f8c8e01aa000c13f000105ee22181be800300040bd86af028a1e420bdc0010b02000434f81450eb900761b185ff0c0228542d58c150af1000600e86af012e0ff40dd8741000212ac3c840018f061cb43c883fd080e0ee40008d570af50076211801d0342007404b818d054e0a4c2a9826303ba05ec04b41dd812e06341ae82a7025a0a4c1ff84170d6e123a0d0c28503421e3c39386f90cb214fc21c41a18342077420941a18772101c15485e5083606840b283e90542094461642a18dee000437a4285882e1edc2478c81050a10e20ddc1bb044106c60c78295193a2ef40d842898762164453a401d803a1aa2041c2b3031e0a44534827f010601ec0f385b318ae006a0f4c18f0566) (ReplayFast.packedGroup 6 0x2ba42a6838b0922055a061c2af081a10440528cbd0185104620682af0b0616141fa8011018a032435d8541004632a402f80e101a20f1c131841107162d2c0ab4411871a31cc195440d855e0044014800b011a028466f4407804e1e1a202c54108010b1e2788541019603e44fb82c70a7510063b282938196166211ac51303bf14543c5412991ce04244424099885217c2008c0990252161459f823503be160c0088ba10a620f9c14985130f2d0f9e2ba8af0852703e433786fc848f144c28a886e847703e437e82470cdd04a6149823f013208d45db8ba1025208ea149c099046a160c149423589e202642c1801107ce08bc2fd8433046a119c2a48aca846b13c411a43e9839e296c0e943e7855e02641608277167e13c42c180110bf607440b582358a7a10a4465848d1595077e5d080990b061d045d086eb174202645db86d102521cfc24081df167e03e4252858d087d077e5d0812901322edc11f81de8253161404ccba1037e2e8404c81290546149c2aa85b907d904a61fe858f02522b9a0a8c09900220abc0a88d27046904a60088533055e0f9c13b82350c1228540944235876208d431b43e78c12285404c80110a660abc160815102532d7420640118022000409482848023160c0948011052716143cb40118252160c37f8583025200445db823f0525075e0eb884085271b940eb879082e30fe40004151814e0544271847d1985054615980a7168e08b431b41299742004411f8151176e16140ef81511742004411f8bb70b0a08ec15f851302e21b7c37c84810b4e03e40c782930abe106448f861f0122167c086812885272edc36f843b0bfd05c61de829302e21b2a149c5130902169c41380f90c02063c50d8aa90942345c6918535141508ee39f86e30f1e05c6078817083bf1cfc37586d10e76075e1558c2c839b17ac486415182a203b41d8840d01e2104a0a8c011047e2e840df8171082500465d082b3039a154c59f827504ee0a4c11d8011178603b404880f902a2075c20681290b3e187c602841283af16140ef83e70da2075c39b43e790c2169c304851b0d95077e37181290b3e187c602878e82a30a143a085850f2e054426c81d70f42094c4ba415190221fdc0a881de83af075c20841cd880e16cc1598ba10aa609d41498291047205ac0e683e707d20fb4200847d128e153c32e43e98b0a0fdc06380c50042017c52a8a5316ae1394295832502ad0f9e2a9829105260a0426b840507d216141f385b509ae154c13a828105260a441598239039a0fa42c283e71742100433c852101f10f9e22184a90b6e0f9c3f845b7894a128c3df44a98eee1f0c254880288872edc2218777100618ac3cf4443976e1b2c512861914361bfc60f86f287d30fb42a9829105260fa420284430b690fa62a982930522101415982750472073428083e907da16d612e897287d30fa45d0840111c516ce1598bf2880f071459d440589fe13421f4c405080e12a41f445b185662c3a2d6c469155516a603a8756803f007c398459b92da045c476459993ae27c418289ca898713540738a3b0c2a23fa03ac07501f112ce26184b28b1f0004142457b89e20262088c923114e04444d2449b89360d5a2bcc94712d234e444c40f781ee355418a830b139d15ae0c68139106d14de24083aa87830f0436c44c58db604e43ac417b96c604840bd8891021a22fa0bdc109023e245c0bc8187123224e42278c44819f033c090c5cd027205ea067c0cf0242042c49d40cf9362043449340318062033c5a68d6889730e445a9868c87b70f6c5ba449384b61f6a231c267088f0a54262429d842a07841324259853a0962211c6811345100e191849087bb2ac451f43d587320e6c49f43d1870e36021c9c3930bc50f0609c8756841b0994106425987e209621d2c2c912950e0e1ee8a3883b31d840ec878e82e705cc3c742478f1214443cb4173826e1ab409c877701321d8407885830f2e0aac29a8c050bfa186c30f856b0b62167c0948ba10dfa02443a88247018e05cc39541d9817207621bcc57b17e1041614f8bf10c36175c2d683b3081614d42e78105184507660ec83a484db1cfc06f878883b31ab40ec823706f20ad421a826d01da0a7c1de8bf10bb6258a1bcc6ad046e07643a8829f01e614d43c48bf1066e186c3b685d70e961e02136c7810f120bcc19b876c83b30ed460b853503b209040768751056a10d40008422849b09540b840998002161a04bc3ff06f2025c04c81c10e89025e1bc876707fe0ad456a80910132344420786210b3633142cb818b04da2ab404b86b1049a1cca1bcc3ff03321d520fdcad30841070614e81c0833302640cc834b09b607ea1a5c47f092507ee5db819909e202d424889ec834311fc24087ea833302642c181a109e216fc1a580f50aa2027c344838301220cdc5db80b500660de43bd84db01460ac41e0819901922e8431681fb057e196a0fdc4d103f619e412a80df11f90f062788427085e1234590826b065d0e0e2a8809f0066028c2c183f7095a189c16f854906a62c8419d8675065d0de6286861d0b5219ac07c434b83420cdc2a880910b7e03b404c834b06f20e0c1548bd5050630bc3f6438381220aa45ea877286f31dec5b2877c8697154404f82b10b7e2e1c31880a301fe2edc27880b5013210541fb84db01a60ac41a58379199e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f603e8077019105ee248824680fb01f46298335000215fc067c0b5024212f203ec031049600040b882990b06105404f80a3019210b403e8689019e05ec13c812b040a15cc0d684b501a20854130820b905e18d2102c171053215b40d9845b03260f9428580d10a5e06f610281590c69064e1f1833f01b2082c5c6417b800234d40698434819f09ec0c98a36806300c41ea8387019d00c619a80c70062033e06481710532020441c4031800205c456081bd06ba06f4000817b0c9605c4560857f0532032443e863b006232a405a80ce837b00040bd817115820a6468d803710fa18cc0de8110806f01f401b417b82f6032201bca87006d05ee0b883c9147e0a6441c807d07aa00042c180c707b612e40bd8ca907520384130417b818e0f2414c83d5147e01f40b8800107b612e431d8573035a2b042c180010afe02d40bd43d582e20a642b98a3f00021074064807710720df425a43c982e20a6406480811072149413383358b0600020a1c143066a025a1e2c0970922050a1d8c17912bd0e5612e8b62871722741b6c11511d90d4e451811511e10cce1b7839483f7025c0fd8a85153109060008240860305c41fc8240839f29bc59081ce85e70bcc04b40838982020a171c8ff022a22b2163c2c705f50b862808b5101ed0b4e26a85eb028223fa0cbc541032d0b1e5a88cbf05fd0aee29a8988854b31a45c380848527150429a89ac84eb231407c41638c9206d20acc25d0925014e029809681ef0ccc07b809682a301245a840a7976e09d40a8812d0a82029c1e4886b13d1029e05380c702b208fc5db857b04ea0544053823709c60adc09983e1076203b463486831926319427f81d302c60a243ef841282b32edc13a8151056e0b0413b815884eb2edc000858a848f0cbc4908096848309042b080eb05120a941f6848109f20f62120cba10be508ee16980968437102c29a83bd184507f61e28096820f0a94083401d84aa0ef429a840b003901d634d80750e6907ee43f890306262422092c0f101de1f7204bc76507fe04943b780970b0613b204bc1250ede0ffc04b857f0ed904960fd8755024a1b5c15883ff03fa1ccc3b4821b174216143a286f10eda0a94616421b851e297a0fec1fb0eaa0ffc09286d70b7e03b41268768824b04943b241fb857213b42b0860b07fe0a7c3b28bb70ece1c7c28686210b2e1bc412b82ba838f04e4349401994de2bbc116816301da08fc0e380190666086c0fe8aef00320ccc0e3822d008e08ec04b81fb0aa20ac415f80ff044e28ac69941fb882a13c40fd423b95de006419981c70ec907f657780190666071c116816301da08fc0fe821b8436105a0fec1c715de006419981fd0ec9086e3ef841a83fb105457780190666071c116816301da08fc56188490eda161410d854103fa27a210dcb05176e311a0fec3b30fbe211a00ccaef045a011c6558ca3111603f468c8cdd0d0607f400c8bb7065615ec00082370a0a1a3c61d41c795de08b4180868301ed065e096898882e70a3c3204165848e1cfa0acc2af0c2503ae142816502b203aa037c06f04fd059600083fa82b308dc2c08284824f0ad462c813101ea2f3a071c07f0b06038c0618585002214c413184d5024e08ec39f412789a20b1a071c0c300fe16142c1801101c60ebc2688bb7058e05cc3dc87bd04821eba071c28f19fe030c15785830b0a032403f8bb70022031405080a501c600cc02b81e307b6134440381c301fa036410182c702b22d2c093859d12921f0a0acc77709e6049e0b983bf0f71038e248805f004e15041b2840081870abc008818f0b0a13dc59f858304c62fec2158c4f010211245988c5e80ff0044157807f031e2cfc1318bfb085632a43a4407f976e030c1e3876501860f1c0938b330b0a0abc03f82770582030c1e38127092210740088541032a038c0628c9300422d240e98a53052617bc1a640e3878e12440e381c30a82065c13e8bb708f20564654826306da038c0a5415981fa15045fa83890525049e06183c700222edc07e807f04fa031c06483650c1a24841c4802d17ea32a2061c07f032a16145db80c3018e0324052812706ca1d9424880f6824f2bcc17082db0119030e1ed83f500222edc157807f04ee0b040ca81970b0a160c1c780fd04c605645a68ca9003600cc6498523007a124417184cd0eca150409388db018609d44b389e113ba24bc10d816484eb0f54564879c818715044ec89391292280c46f87b305e6254a03fc0c3055e2edc00880fd00fe2d3413a407f80222edc15785850a8201fc06480c501421aec6548033004e1244200407f80222edc07e807f055e1614061800b19be1aec0608ca910f200b41e38491081901fe0088541018616141578583176e0e2c1b680fd169a0d4c03f8627195232f406343538fe60fd40648cbd080e129c1a984610a9219121c5c0c30b0a0abc2c1838b0fe61ed465e84070c4e129c53b8460871700445db80fd01860abc13acbf504ea2592061c3f50b0a0abc2c18bb70022030c038838b004632f400d80e101a210442a48a7708320e3420e83c715020e0419d8675080910662a4854318ed10461578cbd0046153402f438b8716031c1e382af07121aec5db860d081b24843b2438b8186031c05280c90c4e034407082af07ea16142c1801118022a0c15f838b159a29dc1c6438b8a82) (ReplayFast.packedGroup 6 0x31a232c63308c3099c4b6445b800211c41fb86910936052a109c46914f2084c0e9444d91a625ec4c0835f0c0a2612224c00107ee119427e8a0d09d1110e00083f708ca1392189c9cb117a0c4c4f8443f84d6091a1fec3fd079d0e6647788f5073223aa21dc92b125a0c144994439807e2d421cdcb0501fa15041cd442b95ba0002147c28f0429108e0bb8d1f02fd05be0b7842284d7009c135442394da319c07b441b8216229a209c0f301e21ec404487ac880f1e6c3d0828b0a26007208fc11f164d0ff609b85cc87f72b1c6208ab487db01b420343d9817604821e9c4b303250b3e15a82c508fa10d404f80f500660b3a0a6c1ed0b5a2c82037c06f02990f1662384ef02d90e7e09e87568687095439842d985b225e2183c59d01f10c062a88ad70d1a162204bc097138222c418589be812f0c0404b830713990c06459830311690aae15589c485b32274183897a8557274418388b885470aac21e429d8ce21d72144c3bf032d0a1614e826684df266c4538313134d096612c86ce84a70b6c1e38aa6846f136416c4221862622e2107c56d174d077e0ef874080df01bc1f241f3803e039c41b88fe833f067c20a8c01056a0b1409883cb01ea129a0dfc71d0dde1d643ae84df078a0c041798535012228244ef8b3d1295041637786ff0dee1be42ac83f10209067e20a82b515aa04c407a84ac81bf037c368419b953624120cbc6dd02721d6a096c139050e19dc36e408386960d642ae40018106188c1ec812d014e08842868001050a020c10782870c42165c21c8aac825b17cc041c197025a000404186a0825b020c142812d0b0d02e619e85a281070fb4041800100220a145d08221082606fc129819a81070f641f680830b0208dc2408a4d0a6a104a041c2850b0e02e42098ba1037e144c14583ed04a2066c1b1821b0442180413780830b4a16ac50d81f301f2067c0ce8566844b0934081801c81730fec5d081bf05160f641fe80b907a608da0cdc51312e104b6350819b01f22e84096419b8d4200441108ba1037e0a8c5e88a67073e1822096c1bf03360fb429885b8820f076c06340eb84e62c3205cc0b90be603ac1fd83ed07fa013c1a1841b020e313c650889c81d713c4075410787f60ff42c08285020e0d0c112841a820f04b41ec8289037e144c207828b020d106e1ec8271044108961128b3e86870f641fe834301f11066159818f1979058e0b1835485a7039c16941e9852a31540f44417849a1cc21efc265082d0e761ef8673073a0e64496441781720a4e5828159052510463f185110fd110364e589d7060e22f2203c06514d510160ca818f0109100605980b1008216fa1ffc00305d90f76599883b018d0f561e3830109e90f4e26c8a1e873719541cd89a1074626d21cdc39b08450f261e4893d021223021e4c11f021a22521e2c4df0bb10eee5b58b4f189629aa10cc21916f50ece278849105e60d2c4e743a9809605bc6338246851b0a3407c439f9a1a0f6217ac35905e60bd216bc4d905ad0e0618d8b768343068418087fe86f70d2c3564379860a27221aec4810d290c46180834b0df9025e188809686270c4c04b430f861e025a1acc3bb012d0c36186809686170c2c04b43098612025a183c307012d0c16182809686070c0c04b4315862a025a180c483012d02261d98088806f00dc69e41cf94fe073a14cc29f06f1092e2358b9684830c042f042118afe0002102c57f0481071e227848e833306642bd4193860235f20b8c103022e248a088cb3302ce050a03ec07d0221053663c83e480a3014404b408981120dec28883f104d217445f641218a0a2b2c356411384b60e7a087ca07038e1a7a07dc03b195617b407d403183260004018857f0532043c19a8113031e0f4c2b68121029a2d2c1084121821e044c19a8299000215fc1e384910421044e000857f021e081408983c7012e124423f8980822700042bf80b5066a05c45608120821f00042c18031000205c414c810f1582044c0c7851f072a25fc530810d17c6248a089c1130002043c0b88ac10afe04860908984822700042bf810f16ae00040b88ac10225043e00080310afe0a640874127800e003402f410f8796015c19482110496043c20a8359024e25b2125c24b082a0d644d3812782b2049c319435984ce049c132424b816a04844f64211814e063c28f8b63072a083629b89a6840b00042bf81bd866a07620d9c42d0aad064e018800117fe0f74125412380da0312089c0010afe160c0ec8b6309022602087c53716c5033e24089fe80fb044c091810e806301f40b8803102861134000857f019e11a424640cf806201f4000857f065a0f1203ec07d018d028623b846b048d01f662d80cf00fa029405080010186029c00d83a90326098407e820a832701f405280a100360ea406780010532030c053880901fa099410681bd0421033e10280cf00fa0294050818f014e00c4125800102e20a64073835d1012006c0048d7907ca0cfc24b868d032606ca102c41d0001033e03e8001006215fc1e3836502f501f6018824b000215fc0b8807d078e20ec123844d091610bc067804103b6105404f812b01920cfc1ac40cf8002160c0b88031048e1134000807d078e15fc245842f049608140678415013e04c4064833f04f210b41c08bf4840b00042bf80a3019d06b62e680f10cb1)) (q (ReplayFast.packedGroup 6 0x9401c80370a4d0be610783c700e6083c1e382f900420b6217cc3c7041e122c23d82a3024e030456f83a5089a1312151c3c705b1083e1e3826b0b8a0fd420e837d05d6109c41183e483bf14d414e41d7878e077c0eb848308c9075e26a89870282075c12884610332063412884810a2a144c151886c83af0504240825d09e216240cc818d03ae0a8c46341df93060f1c107848f09161354133863305f226ac41b814103be20fc41e85630c85077e28881de85f318cc13384d51356144c0ef420f878e076424184d501ce083a161c115121105c60b888a6857f042408a88e08557045408e88f6822f0b8c08b888484f30f1c073838a84df18cc4b6422184f222e418589e504420aac1378aed022a242a13cc22113a109be11088b913d60c344e8422182ce09bc11089ea84df09bc0b389ea84df22e44e2831513ca09bc1c389f517ae1512137c2fb05f210941ff41fd83fa25fa079c0f30e9907ee15983e88367099c263826483570dbc1a641a787ee29cc1c780cd0035042e0858117123a2cbc477417b86ce14440cb40f381e603bc36f411181e603c4369405d853a0bcc262405b853e10f201bc0070add00d6088841f083a00dc02e80350c2e016c23f82e914620afc123405b806e2e7401a803700b6017430b817a806b017401b8111006a120c26888890522124451881a71542091c1c98455145e2ea20d3c03700ba00d42418889146212441f6807384f2260201ac05d006e01cc01a847f05d228c421f403580e6017401b8035174a2e740bd403580e6000c02e80370222107420f81b3006a069c137811703f5069e088841f083a00146a8837d0a5500d6003810f034e00d400180070726091c5188cd116c2089c15a81aa806b00d46a88455070e0df41f28b87092e118c26741a7945e022c0d3824719a21ac413341b380ba12420b8c11710fd01ce02e803702220f2c5c380610046009420e812306fe11940f0844716be19f202ec05d09fe123c281848b006e044420e841f00e6091c097817103660afe0df80d502460f920dfc0fb0592026a0d9c3cb049a128400382fd170e009407d812301220dfc0808447047e029c07c81bf03661e0c513872c83670a7c0d98771141e1c820d9c3f3093905c6123824d079605c4091837f03661e44289873a849b2f8c468802303e105c6123803b01da082c091817107ca07c45454171848e00940b8420b86ce105c09c824d0da107c615a80f5058505c61e580ed04ce18cc091837f02e20a7c0f883d50dd505c620b8762825f140c02e807300c2091a039c1110796107420f817080bb2e7401bc05d041600dc281807307ba091a039c05d07ba044420e8037083e122c281848f04160174039812f0876040c1f88908825f00e458c407389420314097807310560f941b483c1053a0d9c26283f3067210241eb405d806e140c1058111083a122c08784ad02620adc1e1805d048d0a0608a81031125082e01b848b0222107454f83931aa22f2c1f68387021e04c414082b51a9e082a140cad1026109e64bd830512f106ce4f7837913a900de2488111083a00dc291841f00c2091c6a881718c2e0df4002852a802f2b2400b86e8806f0444091841d186200da091c82b0246285a01bc2e90a4604441f68247083a107c01b84d1090615b42b88171098a0eac1d9829c82e312b4098827907960ccc164867d08c900de01880370972162201bc0310a5e0ba4291811107da091c20e841f079605c42998bb1018a12ac0488bf5006e0a0415f8367098a0eac1e0829d183e0ce420482f314f500de01b81b28a6720ac583842c8a5f0ba429183ed048e11fc0068003007200f41d280c51896002c5648b6307f629f400b87c90f321f2c17a87ce8a47148c5eb85c90b962ccc0b3853506250f0e41d84ac860724cc0818908841f0594136890c82230c0c248820f02210c0e107850302230444181439f873e1a8a107c5e308aa28bc5e5852f0786083c24182bf17521342107cbcb078635441fa858907b6083a1e1c503078514be5d28bcb10f9121634c813d0e390f0e1e180f682e314fc0b883f1920e0c1448143ed84d6185a174c50309210b9e54d82e70d0a0ba4212848501ed0c0e18183ec8787172c088430f87e21592049c0930d590c260a584e107850c1e0da830686070c244e18303139d0c261f68309061e26fa296c3f7148114ae50b83e48a4f189407c452580620a5c676452388fe26ba1f6c9c1139a0c144f1400187da00020cfc19f00010c06180800084a7094c00041bf837e0002167c2cf00010e061c0800087770eec00043d587aa0002200c401000103ee07d80008a432d3c000451b97a60002061c0c30001038e071800080ff01fc0004393872600021d2c3a500011436553800087b70f6c00043838706000219bc337000110d621a800087730ee4000450b8c7200020eec1dd000107060e0800089fb18f400044f98d12000227bcc01000113d655e800089db288400044e38c5a000226fc5dd0001135e4fd8000897b2b0c00044b98b7e000225ac551000112b64a5800089532b5c00044a79582000224dc52d0001124e5358000883b107400043c7878e00021fac3f50001123e2bf8000882b1054000448b8b0a0002241c583000110862108000883f107c00043f987f200021fbc3f7000111fe5b08031111111f659a81ed83da) (q (ReplayFast.packedGroup 6 0x5ac0a7896b02a20a9c22f8441091e13546158505038a06e45b788e282a3053c4b5816b07ee139400882b305b2006c06e832b006a07543e985890dce12cc0f9414f82d600441aa8441096616220a2cafd11c5037606e8143864e071c01a81fc81bb050c06e814503a633e423582b3054105164b5835509260f8410582e88287112c574835512d6050c01e81d30c0a122422141438042082c02f40dd89c2110a05dc3cf18222662059c001143102c60e982b303a209f40ca85af0c9d00fe1fb814b0676037200dc01b007e251c537888081271b143b185110a6a051203dc3b5032d012e1fb804a807f0b6418c846907ee00fc025c14b141a12bc246403f863a0c64012c44b15d213da00dc02516d6006c0d1834f05b20bac01f81471a3607fc5dc82df05ba0c5c4f9804b0486054443c404b80f628fc23782f70a0a2aec403401b804a2dac16c82dd00960bdc00d404b87ee052c25b85bc8037009416c82eb007e0c5c4f98c3716a213d45b581471772346c0fb82df05b60d1465b84c10036004c0c883730a5a105406480b30866043a00dca3f0036012c156858880970fdc02580d501fa10541f2404b87b60362012c2d905d600fc025842505ee1f140af8c4b09260f8c19e80930286009402c8b990066347c28581e301b232dc11580fc8127109417b815f18961f1423b847308de058c0a782f1063e024c61081ff0162120c2458cea8163124c1f084ed094209940588257040a0ebc06480bf0d4e01ac08780f906d6102415a813118b203b40c583a70baa1694687869e8163032458280bf0d5a120429a89968127312c249833d07c62c5c264809304ce09940a98cb704562d0400d409397f210cc03580b110ee12d405d8093079e14d4269415f8f8a0d542908c2b00560cf40af815d003607dc49280d902ab08ac0b3826480970b640b182eb007e0fdc0a5845706aa2ba40d48421063e0bfc590804b14de05540d28ab50a3d055622b82ef06a9012e16c83f705d600fc0b1814b08ae0d54574842116420bfc18f804b02aa0bbe0638d7e82ab115c1aa816301020554133848b096a21dc2748acb0125058e1fb816285d70fdc234831908a2052c0b1c33b141a312c249403f85b20bac01f82e50102058c624831b0a190b961c183ba82c700fc17582d90102058c25b847702fe0e0c172403f85de00fc40b42ef85d6050c61b817e85d70b6418f8a6f02fd0b961dd803f0636077440b42438296090c0ae42d9806e07f2140c31b163506161408947030606144504281928e348444d414d829a03da0e6c483025e2292094c0e70399045609782810251018e08a8062812f0cb404b42258e6a120c3bc82250ee50b0e26a8541097e05944fe423781f20d6c34a85b90d7a1b042528481046d0a2e5e484d909b61c8a135c6db026e1a9212bc25709161df41358c170eb10896289828b044909ae135877a85471d6409e86a484d7122c2628415006a12f212bc48f0f0509460868922846b0efc3c2420b865213da0f9c1d70795042e1288257021620d41da8832822b0424081888680c7225408a88e88017002c63583c7145d002e01a81f3005a0f2c031845905ba002c31d80c6801703f4223808d00162a3a0f9c02d082a031c032863b059203541a6808d07a22f32083c247020e105406480c7087e0b2406a834d05d60f1c1774107848e032401b806385fa0f1c177841d020e1fcc06a834c809300d406483cb05fa01240f983b8809303f40f082fd0092018c567801303e6023401881a3096208ac6ac8cd305fd07ce040815c833f10540cf80c7025625420f8c48f03e218cc13381f3078e25bc14e810d041507ce26a856b135507c613384150936123c11a811389aa07cc089813d03e107ce26a81f3027a130a11ac41504ce032402b80c50c66027c10e8541019625da107c35f11ad07360a081cc83f3096c2d441f1868607ca0d6c3f307de1b220d5c1f901cd06862208308830f22740c3898081e7044407940ef8a2e214407787bc805f0334017801a833b10542774171856a07c40984167856203f2097c2350e7214443a040af9ac6151c4524043808602ba090c2ab02e1014e05f8120806f0f2c01ac3c700a600dc01a8061025e059c5eb8312825f00dc1e3803500c2091c585840c80e7097435a405d882a12e409882b504ca056426e4053806a014629a85c8806f0f1c1be8053006a0184028848b083a0b942968037021e13e4132815901961372029c3c7006a00dc01a841d00a600d41c483c700c2014409782210bc6122c1c3894702e221d41338265033a111c07c4053805a014a028c035078e0174039805106f501ce02e8389078e1244161405d806a0f1c2488061116e0f1c188405386fa0fd41f28607168900de02980510d2900d620e8035078e01cc0628607006e068406280c70042049c07d83a500ba25ea0d0c0c5018e008409380fb074a01fc24580b5092210ec0d081ad13d901ce01a83c7006e06ac248820f0b8a09ac039420f883a03043038246835706ac01a83c7006e083c06080390b8a1e94135850300e5083e01a841d0192181c01b82a2835700dc1e38035083a001c09385c503560b6201bc3c707b900d61e383dd078e0be4248820f048e00d401b8adf0876049c1d289810343068407883b6806f000c01b8021004a149a17cc3c7006a0be406480c50b8a) (ReplayFast.packedGroup 6 0x115c013801b0f8a00bc0ad8b6b03ee091c2488b5509261524241800104ca31d402582be805f115c01384c913022bec588858917f210cc02780ba801b13c406c8027003611ec0c0817f048e25740a38b6b1a3628fc55d8cb68003009c001826704ca0acc0f085f70036091c000835516f218fa000c00304ce0994159802703c2006c123844b15f603ac5888001047a082400680c9017e0a8c03d88a306a600bc1d8894680f71364356400d804e006c21580970006099413381e10566091c2258b11047a0b441fb8349083a0f92001c0d9029e009c00d800300f600340b5816901ba039203dc027003601ec238816901ca01ec06ec24b01b9039612381cb030903764a3818312d90036159817f0b421ae40e8845108ce1f4a001c02702fa009c00d842b01ba311461c800d000609bc0728cfa81bb009c0c4896c81b3009c44e407b82fe2e542d04071809e1ab201dc0270036091c0c2817f05ba2dac040845a804f00ec0388d19004e2ca407d84ac80e300ec20a802700360fdc2538071006e015c194832500f2004c10e8c6700f6034c06c8265167212d41588541016a25ac23c8355092612dc66740d987ee129c02b807901a610541268325065205dc06c896b010212a4680855a81b303141aa812b029101ee25c84ad0b1209944b58031108605da03cc1bf074901c61fb803b094e009c01b805989160fdc25382cf06520c946338265093205dc0b18b991ab6109456c403b85b201e402a805900e2009c00d83f701b225ac0ed80b70076094c59683250982356c245829d00f62524653897c81b30b6402c8079091e01c4013801b018a122c04080b906561c64172834f0a0a1afc06c40b9806a059c0cb813904b21b9203cc0590916043a038c1430071016601380b505162612012c2d9064a00940138059194e13ac01d807117922612038cacb18962b2202cc2d9064a0094013803b0102016424180b500be312c2a485071591017e0eb8acb174212fc07780fd126d0166012815080872b2c1d5403d883a00d42b883e51af2035c10a8464807702e424940258922050c194850d004a0ca4013814308920fdc21083db15d22c446258b670076015404080790c4e30e401e80fd17c6069c0698c51009608e402182ad0539012e57c822b15c21522021c10104720ab40858197076a0dda01ec01b004e050c224832907ee10840128b11007602045748af90a92120c05e403b8b920ff416540258652050c0124039890e122402540278072010c01d8027007a0c94038403d804e00e401d80590cd22dac0538043003603740fe871905ba13841328505088205ac06c4027807200ec02c866916d6009c06e8177007a017c19282db05ba138424785050a52110423a815681d7074c159851880b300ec0218039004e037402c805f0b8a01c401e88d902ed01c6013812703fa017c5a48ca9006a2bac0758ccd16e20a1202cc03b014e010c01c82db05120af401d8039064a0164038803305ba010c06e82650b120acc4aa8145029605ac4a440d98512252202cc03b014e036407e8be300b208b42cd4059807200ec0388033014e036407e82b3028a2f8c02c83250086006c06e8949053a04641cc41459a362fec5b540d980b200ec01c8325014e010c00d80bd873a0a7202cc03905ba00ec038803301ba0fdc2368a4f029629f415981e706760d5c57a896b010203ac5b581448077010c01c8027003601843178059198e0c9416e81d3007613840e98b05073a07ec52740438072009c021807f0916036417680bd00bd036601c804301862dac245801100fe0cd405382af0036037419282dd00aa03f42a0839d0166068c565823519ba2522059c543099a152463f40438072009c06e80610c5e331c16e8ab502ba2b2201cc01b01ba0b64195803501b200e4245804312d602cc1aa84b909062fa42c88ba115ca04d60978986817b294c46a40438072122c01c82af01b2010c24a813511aa07545638817072e32cc241806b19ea225c05e82370d5904d601c84830072036402183fb14c5010e1578355004232cc2028cbc8073036416c80dd00720d54010896b1966135c31781d3079a010c27585b0808709940ac8b0507be17a4491403981ba010c06c81350072205c56441358036037416c832b008604d406c803501d605d413281e10316016433e845315ed062e16c80dd008605d413281d3026a0f3427587cc82eb010c06c80dd02ee356c40b8419052504d613384228087036401e8cb309260f840218465007a0e5c40b8135020219342298a3503ca352209ac265056608b409a810e8087036401e8cb309260f843178005072e205c16c801b01ba0cac01a804303860724232818b04ca05ac0ba418b8202114c591814f82b225b206cc2d90036037419580a7029e03f402a80710066015c01a818b055e122c2a0819104c620240ca8c2b01b2080c0d58ac9038a2b2c0d1c0ef097e24da0cac0dd05b2053c061848b066a015c612854919462b220c8c0c309160cd401a8cff03e6156c2a48ca28317053c0ac8265014e03f40538541053a04440658928829f0b640388033014e015c00d80dd065600d4159801103ce053c0a48b7b03ae2e64373812d82ce0a741b385350259059e0cb815f8eba15f436a4153851a352c3b141518a6e26020a7c0dd15920acc16c80710066006c06e832b006a)))) (q (q (ReplayFast.packedGroup 6 0xf1c100817b130d00ae00682d900ae10740b8841f06520f1c018848f00560a5c6668d7900260f9410682010406064c564849715fa08a45c481eb165605ac2598c928057099c29888e2804b003416c8057083a05c45b1400d85b2015c20e8171078e120c5d0848b0022075c68f802501ce0032012c2d906522b242838431004a2222006c2d91742120c1e3805305a5002e16c83c7001600340158057083a06fc12680d3008e23dc026817116c60cd45d082d2809b0b641e383af01fa17ac2928a110df21bb437f86f70dde14e416a404785b2002c015841d049a00341e3804702b203f4245848314220664161404785b20f1c023833517420132023c25b0ddd00ae2bb8120801b002c02482d900560034471402b801601240158047083a09342cd40478312229a015c2d9065205f40238b831872029c17e400b8092002c16c800d86522272005c2d900560f1c005805500ae06fc066800d01fa08b4564802100a7120c12f804d8bd6050426a890c801b107416c83c7014e01441e282651592122c0cc87f90fea1ffc12487e0801700ac12380c9087e0034010800b0916066437e402b85b2055401580c900aa015c19281bf083a107c113814906aa03540eb81ff00dd00ae0aa82d91896075c015892518ba05740338429084e02345ac8001014e03f45d080208093012402680c9018e18ec1b640498212246a005c2d904f2002c22e8048809718ec155402184ca01445b14017818a031c01080310096312c23f85890186141c00b404b804200c456587770b122b2c01880c3096a1e043c787970e5602743714021807e0b6406380c500aa0084649801300ce01e40df804b159606f42c48bc301f21e04395821f0dc5012e16c84d108fe0cd459b82ff08aa133c21b853d017900fe06280c700420b64194804b002601dc03c80530916120c268803e80a70b641e380c70096004c062807700d2107420f832907ca0dcc2148431086e014c26781d704821622029c5050422310a025c2d9018e107420f831f078e0ca40628021006602340298505091612ec6258123035e0f9401880d706e203442948b15050a012a029c0c5018e0084046803100be222462580530186141c06182d9018e0ca400b405f818e0b6401983291596017c06a84ad03b200fe16c803f03ad017e06280c70042023416c83290062107420f83c707ca0cfc21b8427085e14a429e830100be014e0188588809718cc12b899f041e26a201fc05f1742150201dc4570f8900be0148d870109009e26c826a80070844001401b8a26299c5d983628007122c36a86e50916000c36e8c170539000e001848b04b60fd414f81fd07b60a74607821b087a1864287847b14360e441c680e105b61b642fe866501f2128414a801b019201540db401b83fa01dc2168033018e011407b40038da2093c289829f04361b7a000c001005e000c1fb84a7140d000e0018027000200fc00d80f7012e113c6228bf916d618fa001c03b004e000400d809705be03dc227803f005e1ab435284d9155e3114001895f114605e42c4894716d62dfc51f403f800207f40138001003603dc2438097089e00fc1a381a10296110416f842b005e14f4280848f093e090c4ad827d04f609dc025828500a6023c0d9405381ee111461c404b8b4232340b7402f80020fdc253848b0076009c000801b012e0b7c017842b012e120c4ad804b012e113c6228b1110f20f2403e8b8b015d012e04b844f188a03f41f58331039900ee00081fc805f009c000801b01ed0006013801b0002091c025848b004e0004017804b00760b7400d8957006a01ec029807101422afc2228ab719ba05b45e182af158e101424180b307b102865d080e680e301c40138001001901c60258027006a0004017803b00f6014c05082dd1a36120c29486670a8201c2050c0fd008e08cc1168acf030a2dac68d848305223222029c035082a12e425a82d1070a088c1a6805280f7009c000802f009600ec16e857902fe2dac68d87c503fe07dc12f854100f612e425a8c9d015901ee07e80718196018a025c04b0076043a025c415004e000400d802f12ae00d4025800304ca0ad427c813105a214b2025c415005e0b7401380010036255c01a804b09822dac0c2826504460ad416881308097000401383f70a0a1384025817f04ca13f459684f880970e142388c8b095900ee0178001004e012c24580c900e20d3c167850504ca00ea038c027005e0004025848b05ba123c064834f0a0a138405c4051882a05c2025c0510002009c06480c7069e02045b5804b03b1014601782dd000200d4013801b17f2031c5b580c9030a0d3c0f9810704be12e42a081a3009715e41c28aca805f000401a802716e200360c38946800300bc248800d0006099c00080270b121b9c622863e801b100c0008035004e00341f5854116ae012c31f80a107522a5c0fa8a9507a6239410484b50b920a3c06d841313123044027888c809700341f58001004e031c0fa863e807328ec479400d801a00d41d084830002009c07381cd15de0452006c027006a039c090400180720034625802f049600e40008027019100e62508451005e100c246835508ce2de44c4835501020142017c037064600e2006c02704420c8c01c835504962de4040800181b201c406c84f1001a00bc0008982805f009c0be40019896) (q (ReplayFast.packedGroup 6 0x4420a8c97045a126c0058ac90209004e2478011056e137c20a8c9709ae00a424d80a9007600b400984f6805b000c00882a515b600bc01e81cf05fe00b413b8cd30509004e05f8012807b000c0058029010a33644ab403b800600a420a849b0022194413381128067000c0058029160603da005c00b1522004426b800c8017000c08780030016099420a8011160a325c018c2310575002e01884150022002c0158c97002602fc025889c8017000c2818011006202ac285800b0066205c1cb8307036a00ec08d802503f2230a019c031002202ac285800b0066140c04b85c3036a00ec05f80248017000c4b580870016025a019c50100220adc20a80290912121c52c81d1008e1f4c01984f70077000c281808b04e900ce008863302b215a4019403189ae0042014c003006e0184008802906ca03da014c003006e018400885010426025c57f846708d600a420a84bd09ee0b9a014c003002202c4014402d94de29c45a886b88053000c014402b8006085a014c26502b20e6a008c48b0006004420a802b005213dc1cf848504e2095a015c03500561c743ad82a900061bbc12e848f160a1d8c288821a805704f4014c0030d3e000c24786950d5e0a1c3218b04804b000c039401380062c1401a801301da1a7c00cc00305321a9a00bc1e1082a0ad40998035011e087403683e50bbe0b442148d588027105409882b504ca056401580128023122c006c003021d002e01685f4800f024426b40038082000c06380c900ca001c00680b7008a002a006c00d0022000c06380a500160acc17f8a71039e09f4327400d800e003416c8017098a0a741e3819701da006414183aa8033123c0244017800600640068017000600c200bc0070a0a010a008c00701fa003414e85410196044449b400d8006001c241807f0022030c07e8541019600340318cff01cd003600180c9000e03f42a080cb00c6036c0738207001a00a46bc86c718fa0002006c54101fa0032001c2d9007e0b6402a800700160c7c00b82c70916000c16c805514e229bc18f8007053a2d8c09c8395077a057c0ef875b129226d401d8380802f002c16c805505fe001c00b8025007a2d8a012c017000e010a00bc00b05b2015417f842f084a29c418f83830502001c2418025159614843bb80170182038c1a084f30516076c086854b12810126003812c8083002c21c81ec807f0c84005403d8862000423f40339af632140e84031818e2a44005402589960774266401987b6031c0648065000e314c020863b05b22bcc07e834f18d60044159887d0a3600642b6858905c22964281814c801b1ff449b81250049001e00380a7016a0a2c006400780620ae42478033000e054c5f24007800e142c16c808109820862019c007091e00c428582d9006601441d783370196096c3c882d50f0900c6003850b006601442a080a7006202d440a850109fe11f4245800106a200fc01e87e4807f001c01982d907ee105406380c9065e0b241a3803f164a018a01fc3f7033d00c6053800d0062001c01980510a820d440ac826512ed00f624780a705b20cdc02c8159082225c43e3400d800e00cc028800c80670b6402b84e6801b15040658998800f029c0068007091602d2003c007001a029c018c48b0515001e00681990972001c16c83370062015c20f848b00a2023c25f85411226046450240318192138c1a9400d800e107c006402b8a82032c08489288027032c02e400d802600340158265023e056412888a88057004c0ac826500550036006801385b20b1402880570535003616c8337170e023c13280cb0a8205640068119136900362a08048800f129c16c8337082a004c0eb8123000e00f40268033006212e45d182d107c9001e16c8013066e001c0288541001a122c2478261105e1354065812f1379003625382d9000e014400981d702460cdc571803f0062120c00640498196240201fc54105b20cdc0738589033209b40b284bf1229004e009803f082a0f9406a8048802700fc0098053018e017c19f4053894e0b6418f800a8093001c02881e305b20cdc20a8435097209cc13283e51af20dc42928c88807f0b6401f805700f100fe01f8049009a031c05182c7001500fe024804d00a6129c05380b5007e215c02fc42f1642002a029c2d900920cdc20a858903260f9428e8372809b00f401880330b11012625c8ba10bf203fa019c4a705b213fc01f809f014600cc0dd403d8246129c16c8337082a00f4247850309fe30ec01f809f16420b24019843e807b04ec1f2400d85b2129c0eb800702c200f2005c00b12fe043448d800b12fe0464024800d018e032431d887e801b0b6402b800d11d9011e5cd8b6b012d00ae16c8057134a2984128800d819a06fa005c97b0092002c006888d008e00ac45382d9078e1074064810310fe00a40b880e7020621fc5d08203053a0e8c45e822f0c7e2d8a023c23f083500ae2a080cb11790096209879c801b0034010c54101962622006c2d9083a015c0058171001a08fc1ca848317420ab42458011161229140eb85490a0d003616c805700160034012802b0042002c16c8025001a015c20e817106520f1c023848f0a6e0c0a023c29d06ce065c48d810301e204fc36a402b9246040c47b4025801a0b6402b841d02e2009401582d906520f1c02388e302f62e4c4d5404785b2) (ReplayFast.packedGroup 5 0x13c004401b80161cfa00ac13d0011004e0058760801f002c3714009800600241de86a880130094004849b0016000c00a848300261a8c35681ad001e128c35385110aca183c2c985d30d3a2e8451d80890d51003e001801509061aba004c0150906000c012803907ea1aa400a801300362e8400784b509720ac46348b8712a200241f18037005d006e00180130d46010c1f9801b0d3500e600186a70016000c35686a906960f2c009801506b21a8c66a823b0d3a2e8401f8a3b01ce066a00ac0030d3e000c00a800b00061ab401683c706961aa412d805a805b009425e40158d4e000c01c8015004a000c15a813101da0a6435440158016000c00986ad0d46005414f84d70cc21a9200ac00b00061ab434e81c10d31004e01284f7002a00f4022800305722c14009800b00060ae435682a309b2092414c802d0d3901160058003075e005415c86ad078e1aa415182f30a6a0a7c16b404380061aba01ec003002a00e615c810e802b002c00186ad007a00e4354801500820f1c362857d0d66067407682830d85010601284f6802b002c001803d00721aa429a840b0d5a1b0c26c8a4705ea186c30e86b30bae16540ce80ed002900e601284f7000600dc1e384830082097c30a84d50006039c01c40418016000c356835d006e120c00183c71742185426a803f0986039c194811d022d00fe0018a3b0006185426a80e7122100f600185411822262200ac2f3002a0eb201dc00b0b1100ce012849a801f000c608800e805f0fd46af402d81da0672003c40f09b202541388be70daa001c38e40278eb213640018244804b000c20a800b005e1ab4013802d004a1074165809900061054016800b0d5a009c01282cb077a1a5458880ce805f00bc0018137001610541358aa314ae1b2a017c5350059009601685fb0a6a0ef4012402d8006105432b86a88053032c0074025883a27a200cc0030d4e04f43ad401380061a9a007c0f3001d002e245800a8023000c68c809a8017000c0878003091e00a4008841509be325c26b849b01da004c0058025005a03e458283bd003100b6001801101520adc0c7802d0986315414a81b118e214a4671402d805e0042005c01109ae02a4005802d005f09940f48266805b000c008800b031e004c01484150936135c247802d1922044a016c0110016063c00984d7015200a426f82b71316073c019841f005a0d8414a81af03e100b620a89508017004c2478003011600a420a849b0022137c00580bf020a205c4a3802f13f1004e001801109be004c1cb859b091e00ec00882b709be105464b84d70052126c054802d0026210c01740198032024a017c02904ca))) (q (ReplayFast.packedGroup 4 0x120c0c680df121d002e000800700a2012401180590ca600a2004c00900160f9c24180068017001c00485410a12000458f80110ca500260008011000a001c0008029059a120c26a40038072003c000c00103de0022000c007097203b425a84830006001402b8687009600fc02a8ba10b22006c00580010faa0a0c3eb4009800a001c24184d50269000e0018005806a00b2001c007096a0dd42418057000600dc00284d5008e016c09788ce800b001c25a84b90092015c158803d008605cc5c34003800a001c25a8009189e000a004c00709061d0400d822509461ce409786eb09f628741874007801200cc0034009802a0174009804d0a6a020c2ff8a15148e1d62003c03b001200543ab80130eb2009c0034009801a0024020804d075e00543ad8731003e102c29a82550a2a00741348c2280130b640268019033a00c40f0865f033a010414b83f9002e0b7c68980090cf500660268015003233543a1405d84ba1bba004c56d06a9001e00380088007000c200405b800601d202cc0030c5d015e0018cc680ab000c594400b8016232a012c025179d014e0018cda80a3000c074404f80061722026c0031609012e001806a8093000c4b04047801619e2022c0bf0011010e0018816807f000c5f4403d804a32d201cc137001100de00584d0805f) (q (ReplayFast.packedGroup 3 0xbfc1234011800e0024156803d097203d425a82910582089c13f859100a60092007c1cd0251003611f825d0019000e26a8003000204bc171400d89aa000c00085eb05a6050408e888480172e840034009800e2e8401c86dd001200e400180010d9600bc43d40098072037a001c007000600245d08028801300e402783bd000e000c24180db080e00bc07380350002227a001c00709c60114000c2d9006600e400080070012120c0058003001a00ac007818d002212044ca40118072001c0008483001e013c2f58406801f002c0008009001e001a006c009000e0004006800f8cce00a2006c039000e000436e83bf0012) (ReplayFast.packedGroup 1 0x21000a001c241800b0002003400140018022001c004848300161354156803d09720004116800f0002346c0ad8b9f084a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19785 : (runProg 6 (evenMask 217) (s19785,get4 s19785 0) p19785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6461 u24 24) u40 40) u88 88) u104 104)
  have u77 := (R (R (R (R Z6462 u24 24) u40 40) u88 88) u104 104)
  have u125 := (R (R (R (R Z6464 u24 24) u40 40) u88 88) u104 104)
  have u16 := (R (R (R (R (R Z7426 u24 24) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7666 u24 24) u40 40) u64 64) u88 88) u104 104)
  have good : Claims4 f s19785 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5410 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1345,Z7820,Z1345,Z1345⟩,Z2382,Z3859⟩,⟨⟨Z289,Z6757,Z289,Z289⟩,Z1500,(R u60 Z2646 60),Z4538⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z7246,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,Z1818,(R u128 Z2871 128),(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z999,(R (R (R (R Z7661 u24 24) u40 40) u88 88) u104 104),Z999,Z999⟩,Z2166,(R u128 Z3305 128),(R (R (R Z5168 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5538,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1384,(R (R Z2483 u80 80) u104 104),Z3886⟩,⟨⟨Z329,(R (R Z6823 u24 24) u88 88),Z329,Z329⟩,(R u29 Z1564 29),Z2734,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z7344,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,Z1854,Z2989,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨(R Z1117 u24 24),Z7698,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2204,Z3498,(R Z5206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5641 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1416 12),(R u113 Z2521 113),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z380,Z6867,Z380,Z380⟩,(R (R Z1653 u80 80) u88 88),Z2776,Z4836⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z7393,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1943,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7741 u40 40) u104 104),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u60 Z2259 60),Z3641,(R Z5322 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5809,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R (R Z1462 u76 76) u124 124),(R u49 Z2579 49),(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z495,(R (R Z7176 u24 24) u88 88),Z495,Z495⟩,Z1753,Z2817,(R (R Z5068 u14 14) u78 78)⟩,⟨⟨Z934,(R (R Z7575 u24 24) u88 88),Z934,Z934⟩,(R Z1998 u40 40),Z3158,(R (R Z5144 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),Z7785,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2319 109),Z3738,(R Z5359 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1352,Z7838,Z1352,Z1352⟩,(R u45 Z2393 45),Z3873⟩,⟨⟨Z296,(R (R Z6767 u24 24) u88 88),Z296,Z296⟩,(R u29 Z1505 29),Z2666,Z4608⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z7266 u40 40) u104 104),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1826,(R u113 Z2921 113),(R (R Z5092 u14 14) u78 78)⟩,⟨⟨Z1009,(R (R (R (R Z7665 u24 24) u40 40) u88 88) u104 104),Z1009,Z1009⟩,Z2177,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5572 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1391,(R u113 Z2508 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z340,Z6832,Z340,Z340⟩,(R u63 (R u29 Z1568 29) 63),Z2754,(R (R (R Z4762 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z750 u13 13),Z7351,(R Z750 u13 13),(R Z750 u13 13)⟩,Z1864,(R Z2993 u124 124),(R (R Z5110 u14 14) u78 78)⟩,⟨⟨Z1138,(R (R Z7708 u40 40) u104 104),Z1138,Z1138⟩,Z2212,Z3540,Z5240⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5666 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u60 Z1422 60),(R u49 Z2532 49),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z6975 u24 24) u88 88),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u49 (R u1 Z1679 1) 49),Z2780,Z4887⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7505 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1960,(R u60 Z3056 60),(R (R (R Z5130 u14 14) u78 78) u103 103)⟩,⟨⟨Z1191,(R (R Z7745 u40 40) u104 104),Z1191,Z1191⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3682,(R (R Z5332 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5828 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1468 29),(R u113 Z2604 113),Z4198⟩,⟨⟨(R Z509 u76 76),Z7186,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1760,(R Z2836 u103 103),(R (R (R Z5074 u14 14) u78 78) u84 84)⟩,⟨⟨Z979,(R (R Z7606 u40 40) u104 104),Z979,Z979⟩,Z2083,(R (R Z3181 u61 61) u64 64),(R (R (R Z5151 u14 14) u78 78) u107 107)⟩,⟨⟨(R u93 Z1293 93),(R (R Z7801 u40 40) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2330 45),Z3761,(R Z5371 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5486 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1356,(R u45 Z2397 45),Z3877⟩,⟨⟨Z300,Z6775,Z300,Z300⟩,(R u93 Z1528 93),(R (R Z2679 u84 84) u124 124),Z4716⟩,⟨⟨(R u12 Z574 12),Z7280,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1833,(R u60 Z2958 60),(R (R (R Z5096 u14 14) u78 78) u107 107)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7673 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2185,Z3331,(R (R (R Z5181 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5593,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1396,(R u113 Z2512 113),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z349 u103 103),(R (R Z6840 u40 40) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1582 93),Z2764,Z4772⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7370 u40 40) u104 104),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1868,(R Z2998 u124 124),(R (R Z5116 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),Z7714,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2243,Z3575,Z5256⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5694 u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u12 Z1427 12),(R u113 Z2552 113),(R (R (R Z4167 u14 14) u78 78) u107 107)⟩,⟨⟨(R u65 Z441 65),(R (R Z7095 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2784,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z894,(R (R Z7509 u24 24) u88 88),Z894,Z894⟩,(R Z1971 u104 104),(R u60 Z3066 60),(R (R Z5134 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7771 u40 40) u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2298 45),Z3710,(R Z5340 u84 84)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z5853 u107 107),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1477 29),(R u113 Z2614 113),Z4239⟩,⟨⟨(R u12 Z519 12),(R (R Z7234 u24 24) u88 88),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1765,Z2840,(R (R (R Z5078 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z985 u84 84),(R (R Z7637 u24 24) u88 88),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u109 Z2128 109),(R u128 Z3199 128),(R (R (R Z5157 u14 14) u78 78) u103 103)⟩,⟨⟨Z1327,(R (R Z7806 u40 40) u104 104),Z1327,Z1327⟩,(R u45 Z2335 45),Z3816,(R Z5388 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5527,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1360,(R u16 Z2448 16),Z3882⟩,⟨⟨Z316,(R (R Z6810 u40 40) u104 104),Z316,Z316⟩,(R u93 Z1535 93),(R u113 Z2714 113),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z7325,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,Z1847,Z2971,(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1091,(R (R Z7683 u24 24) u88 88),Z1091,Z1091⟩,Z2197,Z3341,(R Z5194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5621,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1408,(R u113 Z2516 113),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z353,(R (R Z6858 u40 40) u104 104),Z353,Z353⟩,Z1606,Z2772,Z4822⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z7377,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,(R u45 Z1873 45),(R u60 Z3009 60),(R (R Z5120 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),Z7721,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u12 Z2249 12),Z3619,Z5294⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5774 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u60 Z1431 60),(R u113 Z2556 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R Z455 u77 77),(R (R Z7137 u40 40) u104 104),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1737,(R u63 Z2795 63),(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R Z930 u84 84),(R (R Z7571 u24 24) u88 88),(R Z930 u84 84),(R Z930 u84 84)⟩,Z1975,(R (R u60 Z3074 60) u64 64),(R (R (R Z5140 u14 14) u78 78) u103 103)⟩,⟨⟨Z1254,Z7776,Z1254,Z1254⟩,(R u109 Z2313 109),Z3721,(R Z5350 u84 84)⟩⟩,⟨⟨⟨Z277,Z6748,Z277,Z277⟩,(R u93 Z1489 93),Z2626,Z4356⟩,⟨⟨(R Z559 u76 76),Z7241,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1812 u103 103) u107 107),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R (R Z5082 u14 14) u78 78) u84 84) u107 107)⟩,⟨⟨Z992,(R (R (R (R Z7644 u24 24) u40 40) u88 88) u104 104),Z992,Z992⟩,Z2157,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5163 u14 14) u78 78)⟩,⟨⟨Z1336,(R (R Z7812 u40 40) u104 104),Z1336,Z1336⟩,(R u109 Z2358 109),Z3829,(R Z5399 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5413 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1347,Z7821,Z1347,Z1347⟩,(R u45 Z2383 45),Z3860⟩,⟨⟨Z292,Z6759,Z292,Z292⟩,(R u29 Z1501 29),(R u60 Z2648 60),Z4546⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z7249 u40 40) u104 104),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1820,(R u128 Z2877 128),(R (R Z5089 u14 14) u78 78)⟩,⟨⟨Z1003,(R (R (R (R Z7662 u24 24) u40 40) u88 88) u104 104),Z1003,Z1003⟩,Z2174,(R u128 Z3306 128),(R (R (R Z5170 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5560 u103 103) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1385,(R u49 Z2491 49),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z331,(R (R Z6825 u24 24) u88 88),Z331,Z331⟩,(R u29 Z1565 29),Z2748,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u12 Z585 12),(R (R Z7345 u40 40) u104 104),(R u12 Z585 12),(R u12 Z585 12)⟩,Z1858,Z2990,(R (R (R Z5107 u14 14) u78 78) u103 103)⟩,⟨⟨Z1127,Z7703,Z1127,Z1127⟩,Z2209,Z3503,Z5210⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5648,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u60 Z1417 60),(R u49 Z2528 49),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6905 u24 24) u88 88),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u49 (R u1 Z1669 1) 49),Z2777,(R Z4851 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7489 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1948 u40 40),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z5127 u14 14) u78 78)⟩,⟨⟨Z1186,(R (R Z7742 u40 40) u104 104),Z1186,Z1186⟩,(R u60 (R u12 Z2261 12) 60),Z3675,(R Z5323 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5817 u103 103) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u49 Z2591 49),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z505,Z7177,Z505,Z505⟩,Z1755,Z2820,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z936,(R (R Z7576 u24 24) u88 88),Z936,Z936⟩,(R Z1999 u40 40),Z3176,(R (R Z5146 u14 14) u78 78)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7797 u40 40) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2322 109),Z3756,(R Z5366 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1353,Z7840,Z1353,Z1353⟩,(R u63 (R u45 Z2394 45) 63),Z3874⟩,⟨⟨(R Z297 u78 78),Z6768,(R Z297 u78 78),(R Z297 u78 78)⟩,(R u29 Z1507 29),(R Z2675 u124 124),Z4616⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z7267 u40 40) u104 104),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,Z1827,(R u113 Z2927 113),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z7667 u24 24) u88 88),Z1042,Z1042⟩,Z2182,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5573 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1392,(R u113 Z2509 113),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z343,Z6834,Z343,Z343⟩,(R u63 (R u29 Z1569 29) 63),Z2758,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z767,(R (R Z7354 u40 40) u104 104),Z767,Z767⟩,(R Z1865 u104 104),(R Z2994 u124 124),(R (R Z5111 u14 14) u78 78)⟩,⟨⟨Z1139,(R (R Z7709 u40 40) u104 104),Z1139,Z1139⟩,Z2214,Z3564,Z5245⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5667,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u60 (R u12 Z1423 12) 60),(R u113 Z2549 113),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R Z429 u13 13),(R (R Z7009 u40 40) u104 104),(R Z429 u13 13),(R Z429 u13 13)⟩,(R u113 (R u65 Z1695 65) 113),Z2781,(R (R (R Z5057 u14 14) u78 78) u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7506 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1967,(R u60 Z3060 60),(R (R Z5131 u14 14) u78 78)⟩,⟨⟨Z1192,(R (R Z7746 u40 40) u104 104),Z1192,Z1192⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3684,(R (R Z5334 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5838 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1469 29),(R u113 Z2605 113),Z4212⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z7229 u24 24) u88 88),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1761,(R (R Z2837 u103 103) u127 127),(R (R (R Z5075 u14 14) u78 78) u84 84)⟩,⟨⟨Z980,(R (R Z7610 u40 40) u104 104),Z980,Z980⟩,(R u45 Z2084 45),(R (R Z3182 u61 61) u64 64),(R (R Z5152 u14 14) u78 78)⟩,⟨⟨(R u93 Z1299 93),(R (R Z7803 u40 40) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2331 45),Z3762,(R (R Z5376 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5494 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1357,(R u63 (R u45 Z2398 45) 63),Z3878⟩,⟨⟨Z308,Z6776,Z308,Z308⟩,(R u93 Z1530 93),(R (R Z2680 u84 84) u124 124),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u12 Z575 12),Z7288,(R u12 Z575 12),(R u12 Z575 12)⟩,Z1834,(R u60 Z2959 60),(R (R Z5097 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7674 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2186,Z3333,(R (R Z5183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5601,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1400,(R u113 Z2513 113),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z350 u103 103),(R (R Z6848 u40 40) u104 104),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1590 93),Z2768,Z4773⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7371 u40 40) u104 104),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R Z1869 u104 104),Z2999,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),Z7715,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u60 Z2245 60),Z3613,(R (R Z5286 u103 103) u107 107)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5698,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u60 Z1428 60),(R u113 Z2553 113),(R (R (R Z4168 u14 14) u78 78) u107 107)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z7110 u24 24) u40 40) u88 88) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1723,Z2785,(R (R Z5061 u14 14) u78 78)⟩,⟨⟨Z926,Z7519,Z926,Z926⟩,(R Z1972 u104 104),(R u60 Z3067 60),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7772 u40 40) u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2299 45),Z3716,(R Z5341 u84 84)⟩⟩,⟨⟨⟨Z247,Z5864,Z247,Z247⟩,(R u93 Z1484 93),(R u113 Z2615 113),Z4326⟩,⟨⟨(R u12 Z522 12),(R (R Z7235 u24 24) u88 88),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1770,Z2841,(R (R (R Z5079 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z986 u84 84),(R (R Z7638 u24 24) u88 88),(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z2133 u107 107),(R Z3209 u125 125),(R (R (R Z5159 u14 14) u78 78) u107 107)⟩,⟨⟨Z1329,(R (R Z7808 u40 40) u104 104),Z1329,Z1329⟩,(R u45 Z2337 45),Z3823,(R (R Z5392 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5532,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1380,(R (R Z2456 u40 40) u64 64),Z3883⟩,⟨⟨Z319,(R (R Z6818 u24 24) u88 88),Z319,Z319⟩,Z1553,(R u113 Z2719 113),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R u12 Z581 12),(R (R (R (R Z7335 u24 24) u40 40) u88 88) u104 104),(R u12 Z581 12),(R u12 Z581 12)⟩,Z1848,Z2978,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z7689 u40 40) u104 104),Z1095,Z1095⟩,Z2198,Z3403,(R Z5195 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5623,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1409,(R u113 Z2517 113),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z354,(R (R Z6859 u40 40) u104 104),Z354,Z354⟩,(R (R Z1628 u24 24) u64 64),Z2773,Z4827⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z7379,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,(R u109 Z1905 109),(R u63 Z3018 63),(R (R (R Z5121 u14 14) u78 78) u107 107)⟩,⟨⟨Z1148,Z7728,Z1148,Z1148⟩,(R u60 Z2250 60),Z3632,Z5296⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5790 u103 103) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u60 (R u12 Z1432 12) 60),(R u113 Z2557 113),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z459,(R (R Z7145 u40 40) u104 104),Z459,Z459⟩,Z1749,(R u63 Z2796 63),(R (R (R Z5065 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z931 u84 84),(R (R Z7572 u24 24) u88 88),(R Z931 u84 84),(R Z931 u84 84)⟩,(R Z1976 u104 104),(R (R u60 Z3075 60) u64 64),(R (R Z5141 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),Z7778,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2314 109),Z3722,(R Z5352 u84 84)⟩⟩,⟨⟨⟨Z283,(R (R Z6752 u24 24) u88 88),Z283,Z283⟩,(R u93 Z1490 93),Z2628,Z4364⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z7243,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R (R Z1813 u103 103) u107 107),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z5083 u14 14) u78 78) u84 84)⟩,⟨⟨Z993,(R (R (R (R Z7652 u24 24) u40 40) u88 88) u104 104),Z993,Z993⟩,Z2159,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z5165 u14 14) u78 78) u103 103)⟩,⟨⟨Z1342,(R (R Z7813 u40 40) u104 104),Z1342,Z1342⟩,(R u109 Z2360 109),Z3830,(R Z5401 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5426,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1348,Z7828,Z1348,Z1348⟩,(R u45 Z2384 45),Z3861⟩,⟨⟨(R Z294 u78 78),Z6761,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u29 Z1502 29),Z2651,Z4556⟩,⟨⟨(R u12 Z568 12),Z7250,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1821,(R (R Z2889 u88 88) u104 104),(R (R Z5090 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R (R (R Z7663 u24 24) u40 40) u88 88) u104 104),Z1004,Z1004⟩,Z2175,(R u128 Z3310 128),(R (R (R Z5172 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5561 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1388,(R u113 Z2506 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z332,(R (R Z6826 u24 24) u88 88),Z332,Z332⟩,(R u63 (R u29 Z1566 29) 63),Z2749,(R (R (R Z4760 u14 14) u78 78) u103 103)⟩,⟨⟨Z724,Z7346,Z724,Z724⟩,Z1859,Z2991,(R (R Z5108 u14 14) u78 78)⟩,⟨⟨Z1128,(R (R Z7705 u40 40) u104 104),Z1128,Z1128⟩,Z2210,Z3528,(R Z5227 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5657 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u60 Z1420 60),(R u49 Z2530 49),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z6971 u24 24) u88 88),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u49 (R u1 Z1675 1) 49),Z2778,Z4852⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7501 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1956,(R u60 Z3054 60),(R (R Z5128 u14 14) u78 78)⟩,⟨⟨Z1187,(R (R Z7743 u40 40) u104 104),Z1187,Z1187⟩,(R u60 (R u12 Z2262 12) 60),Z3677,(R Z5325 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5824 u103 103) u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u113 Z2602 113),(R Z4190 u84 84)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z7181,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1756,(R (R Z2834 u103 103) u127 127),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨Z941,(R (R Z7580 u40 40) u104 104),Z941,Z941⟩,(R Z2001 u40 40),(R (R Z3179 u61 61) u64 64),(R (R Z5148 u14 14) u78 78)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7798 u40 40) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3758,(R (R Z5367 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5476,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1354,(R u45 Z2395 45),Z3875⟩,⟨⟨(R Z298 u78 78),(R (R Z6771 u40 40) u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u29 Z1509 29),(R (R Z2676 u84 84) u124 124),(R Z4636 u103 103)⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z7269 u40 40) u104 104),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,Z1828,(R Z2942 u125 125),(R (R (R Z5094 u14 14) u78 78) u103 103)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7668 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2183,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R (R Z5178 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5577,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1394,(R u113 Z2510 113),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨Z347,Z6836,Z347,Z347⟩,(R u93 Z1580 93),Z2760,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7362 u40 40) u104 104),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1866 u104 104),(R Z2995 u124 124),(R (R Z5113 u14 14) u78 78)⟩,⟨⟨Z1140,(R (R Z7710 u40 40) u104 104),Z1140,Z1140⟩,Z2215,Z3566,Z5251⟩⟩,⟨⟨⟨Z141,(R (R Z5681 u103 103) u107 107),Z141,Z141⟩,(R u12 Z1425 12),(R u113 Z2550 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z7010 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2782,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7507 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1968,(R u60 Z3061 60),(R (R (R Z5132 u14 14) u78 78) u107 107)⟩,⟨⟨Z1193,(R (R Z7769 u40 40) u104 104),Z1193,Z1193⟩,(R (R (R Z2293 u76 76) u107 107) u124 124),Z3686,(R Z5335 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5841 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1470 29),(R u113 Z2612 113),(R Z4223 u103 103)⟩,⟨⟨Z512,(R (R (R (R Z7230 u24 24) u40 40) u88 88) u104 104),Z512,Z512⟩,Z1762,(R (R Z2838 u103 103) u127 127),(R (R (R Z5076 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z983 u84 84),(R (R (R (R Z7635 u24 24) u40 40) u88 88) u104 104),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 Z2115 109),(R u128 Z3195 128),(R (R Z5153 u14 14) u78 78)⟩,⟨⟨Z1304,(R (R Z7804 u40 40) u104 104),Z1304,Z1304⟩,(R u45 Z2332 45),Z3763,(R Z5383 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5499,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1358,(R u109 Z2412 109),Z3880⟩,⟨⟨Z309,Z6777,Z309,Z309⟩,(R u93 Z1531 93),(R u113 Z2708 113),(R (R (R Z4752 u14 14) u78 78) u84 84)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z7290,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,Z1838,(R u60 Z2962 60),(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7675 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2187,Z3335,(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5602 u107 107),Z87,Z87⟩,Z1406,(R u113 Z2514 113),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R Z351 u103 103),(R (R Z6856 u40 40) u104 104),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1591 93),Z2769,(R Z4788 u84 84)⟩,⟨⟨(R Z776 u77 77),(R (R Z7373 u40 40) u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1870 u104 104),(R u63 (R u60 Z3005 60) 63),(R (R Z5118 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),Z7716,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u12 Z2246 12),Z3614,(R Z5287 u103 103)⟩⟩,⟨⟨⟨Z174,(R Z5728 u103 103),Z174,Z174⟩,(R u60 (R u12 Z1429 12) 60),(R u113 Z2554 113),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u65 Z447 65),(R (R Z7112 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1733,Z2786,(R (R Z5062 u14 14) u78 78)⟩,⟨⟨Z927,(R (R Z7567 u24 24) u88 88),Z927,Z927⟩,(R Z1973 u104 104),(R u60 Z3068 60),(R (R Z5138 u14 14) u78 78)⟩,⟨⟨(R Z1198 u88 88),(R (R Z7773 u40 40) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2306 45),Z3718,(R (R Z5344 u84 84) u103 103)⟩⟩,⟨⟨⟨Z263,(R (R Z6723 u40 40) u104 104),Z263,Z263⟩,(R u93 Z1485 93),(R u113 Z2616 113),Z4332⟩,⟨⟨Z550,(R (R Z7236 u24 24) u88 88),Z550,Z550⟩,Z1783,(R (R Z2862 u24 24) u64 64),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103)⟩,⟨⟨Z988,(R (R Z7639 u24 24) u88 88),Z988,Z988⟩,Z2136,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5160 u14 14) u78 78)⟩,⟨⟨Z1330,(R (R Z7809 u40 40) u104 104),Z1330,Z1330⟩,(R u109 Z2356 109),Z3826,(R (R Z5393 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5534 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1382,(R u128 Z2467 128),Z3884⟩,⟨⟨Z320,(R (R (R (R Z6821 u24 24) u40 40) u88 88) u104 104),Z320,Z320⟩,(R u29 Z1555 29),(R u113 Z2726 113),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z7336 u24 24) u88 88),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,Z1852,Z2979,(R (R Z5104 u14 14) u78 78)⟩,⟨⟨Z1114,Z7690,Z1114,Z1114⟩,Z2199,Z3460,(R (R Z5202 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5632 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1412,(R u113 Z2518 113),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u16 Z355 16),(R (R Z6861 u40 40) u104 104),(R u16 Z355 16),(R u16 Z355 16)⟩,(R u128 Z1639 128),Z2774,(R Z4830 u103 103)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z7381,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,(R u109 Z1906 109),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z5122 u14 14) u78 78)⟩,⟨⟨Z1167,Z7730,Z1167,Z1167⟩,(R u60 (R u12 Z2252 12) 60),Z3637,(R Z5299 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5802 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u60 (R u12 Z1433 12) 60),(R u113 Z2558 113),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R u12 Z462 12),(R (R Z7146 u40 40) u104 104),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1750,Z2797,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R Z932 u84 84),(R (R Z7573 u24 24) u88 88),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1989,(R (R u60 Z3077 60) u64 64),(R (R (R Z5142 u14 14) u78 78) u107 107)⟩,⟨⟨(R u29 Z1260 29),Z7782,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2315 109),Z3733,(R (R Z5357 u84 84) u107 107)⟩⟩,⟨⟨⟨Z285,Z6753,Z285,Z285⟩,(R u93 Z1493 93),(R u60 Z2639 60),(R Z4392 u103 103)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z7244,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,(R Z1814 u103 103),Z2867,(R (R (R Z5084 u14 14) u78 78) u84 84)⟩,⟨⟨Z997,(R (R Z7653 u24 24) u88 88),Z997,Z997⟩,Z2164,(R u63 (R Z3237 u61 61) 63),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107)⟩,⟨⟨Z1343,(R (R Z7815 u40 40) u104 104),Z1343,Z1343⟩,(R u109 Z2361 109),Z3847,(R (R Z5403 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,Z7830,Z1349,Z1349⟩,(R u63 (R u45 Z2385 45) 63),Z3866⟩,⟨⟨(R Z295 u78 78),Z6762,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u29 Z1504 29),Z2660,Z4576⟩,⟨⟨(R u12 Z569 12),(R (R Z7257 u40 40) u104 104),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1822,Z2893,(R (R Z5091 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R (R (R Z7664 u24 24) u40 40) u88 88) u104 104),Z1005,Z1005⟩,Z2176,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z5173 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5562 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1389,(R u113 Z2507 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z334,(R (R Z6831 u40 40) u104 104),Z334,Z334⟩,(R u29 Z1567 29),Z2750,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u16 Z729 16),Z7349,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1860,Z2992,(R (R (R Z5109 u14 14) u78 78) u107 107)⟩,⟨⟨Z1131,(R (R Z7706 u40 40) u104 104),Z1131,Z1131⟩,Z2211,Z3531,Z5231⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5665,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u12 Z1421 12),(R u49 Z2531 49),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z6974 u24 24) u40 40) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u49 (R u1 Z1678 1) 49),Z2779,(R Z4879 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z7504 u24 24) u40 40) u88 88) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1957,(R u60 Z3055 60),(R (R Z5129 u14 14) u78 78)⟩,⟨⟨Z1190,(R (R Z7744 u40 40) u104 104),Z1190,Z1190⟩,Z2279,Z3680,(R Z5329 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5826 u103 103) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u113 Z2603 113),(R Z4192 u84 84)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z7185,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1759,(R Z2835 u127 127),(R (R (R Z5073 u14 14) u78 78) u84 84)⟩,⟨⟨Z959,Z7599,Z959,Z959⟩,Z2003,(R (R Z3180 u61 61) u64 64),(R (R (R Z5149 u14 14) u78 78) u103 103)⟩,⟨⟨(R u93 Z1292 93),(R (R Z7799 u40 40) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2329,Z3759,(R Z5368 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5483 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1355,(R u63 (R u45 Z2396 45) 63),Z3876⟩,⟨⟨(R Z299 u78 78),Z6772,(R Z299 u78 78),(R Z299 u78 78)⟩,(R u93 Z1527 93),(R (R Z2678 u84 84) u124 124),(R Z4651 u107 107)⟩,⟨⟨(R u12 Z573 12),Z7275,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1832,Z2946,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7671 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2184,Z3327,(R (R (R Z5179 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5587,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1395,(R u113 Z2511 113),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z348 u103 103),Z6837,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1581 93),Z2763,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7364,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1867 u104 104),(R Z2996 u124 124),(R (R Z5115 u14 14) u78 78)⟩,⟨⟨Z1141,Z7712,Z1141,Z1141⟩,Z2242,Z3572,Z5254⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5682 u103 103),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u60 Z1426 60),(R u113 Z2551 113),(R (R (R Z4166 u14 14) u78 78) u107 107)⟩,⟨⟨(R u65 Z440 65),Z7028,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2783,(R (R Z5059 u14 14) u78 78)⟩,⟨⟨Z883,(R (R Z7508 u24 24) u88 88),Z883,Z883⟩,Z1969,(R u60 Z3062 60),(R (R Z5133 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),(R (R Z7770 u40 40) u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2297 45),Z3707,(R Z5336 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5848,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1473 29),(R u113 Z2613 113),(R Z4232 u107 107)⟩,⟨⟨(R u12 Z518 12),(R (R Z7231 u24 24) u88 88),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1763,(R (R Z2839 u103 103) u127 127),(R (R (R Z5077 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z984 u84 84),(R (R Z7636 u24 24) u88 88),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u109 Z2116 109),(R u128 Z3198 128),(R (R Z5155 u14 14) u78 78)⟩,⟨⟨Z1307,(R (R Z7805 u40 40) u104 104),Z1307,Z1307⟩,(R u45 Z2334 45),Z3793,(R Z5385 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5501,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1359,Z2435,Z3881⟩,⟨⟨Z310,(R (R Z6806 u24 24) u88 88),Z310,Z310⟩,(R u93 Z1533 93),(R u113 Z2713 113),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z7313,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,Z1846,Z2965,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7676 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2188,Z3339,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5606,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1407,(R u113 Z2515 113),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R Z352 u103 103),(R (R Z6857 u40 40) u104 104),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1593 93),Z2770,(R Z4818 u103 103)⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z7375 u40 40) u104 104),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,Z1871,(R u63 (R u60 Z3006 60) 63),(R (R (R Z5119 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z7720,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 Z2248 60),Z3615,(R Z5288 u103 103)⟩⟩,⟨⟨⟨Z180,Z5736,Z180,Z180⟩,(R u12 Z1430 12),(R u113 Z2555 113),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨(R u65 Z452 65),(R (R Z7120 u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1736,Z2787,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z929,(R (R (R (R Z7570 u24 24) u40 40) u88 88) u104 104),Z929,Z929⟩,(R Z1974 u104 104),(R u60 Z3072 60),(R (R Z5139 u14 14) u78 78)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7774 u40 40) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3719,(R Z5345 u84 84)⟩⟩,⟨⟨⟨Z276,(R (R Z6736 u24 24) u88 88),Z276,Z276⟩,(R u93 Z1486 93),(R u113 Z2617 113),Z4336⟩,⟨⟨Z555,(R (R Z7240 u40 40) u104 104),Z555,Z555⟩,Z1801,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z5081 u14 14) u78 78) u84 84)⟩,⟨⟨Z991,(R (R Z7641 u24 24) u88 88),Z991,Z991⟩,Z2156,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5161 u14 14) u78 78)⟩,⟨⟨Z1335,(R (R Z7810 u40 40) u104 104),Z1335,Z1335⟩,(R u109 Z2357 109),Z3827,(R (R Z5395 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5536 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1383,(R u128 Z2473 128),Z3885⟩,⟨⟨Z328,(R (R Z6822 u24 24) u88 88),Z328,Z328⟩,(R u63 (R u29 Z1557 29) 63),(R Z2731 u125 125),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z7341 u24 24) u88 88),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,Z1853,Z2982,(R (R Z5105 u14 14) u78 78)⟩,⟨⟨(R Z1116 u24 24),(R (R Z7697 u40 40) u104 104),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2203,Z3465,(R Z5204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5636,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1413,(R u113 Z2519 113),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u16 Z364 16),Z6865,(R u16 Z364 16),(R u16 Z364 16)⟩,(R u128 Z1645 128),Z2775,Z4831⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z7386,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,(R Z1920 u103 103),(R (R Z3047 u124 124) u127 127),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7733 u40 40) u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u60 (R u12 Z2258 12) 60),Z3639,(R Z5318 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5807,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1440,Z2574,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R u12 Z475 12),Z7152,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1751,(R u63 Z2807 63),(R (R (R Z5067 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z933 u84 84),(R (R Z7574 u24 24) u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1996,(R (R u60 Z3078 60) u64 64),(R (R Z5143 u14 14) u78 78)⟩,⟨⟨(R u29 Z1267 29),Z7783,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2318 109),Z3735,(R Z5358 u84 84)⟩⟩,⟨⟨⟨Z286,(R (R Z6756 u40 40) u104 104),Z286,Z286⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u60 Z2645 60),(R Z4532 u107 107)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z7245,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R (R Z1817 u103 103) u107 107),(R u128 Z2868 128),(R (R (R Z5086 u14 14) u78 78) u84 84)⟩,⟨⟨Z998,(R (R (R (R Z7660 u24 24) u40 40) u88 88) u104 104),Z998,Z998⟩,Z2165,(R u128 Z3304 128),(R (R (R Z5167 u14 14) u78 78) u103 103)⟩,⟨⟨Z1344,Z7819,Z1344,Z1344⟩,(R u109 Z2363 109),Z3858,(R (R Z5404 u84 84) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19785 ok19785)
