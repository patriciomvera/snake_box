import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s32097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 9076626836764408348708) (lf 57349)) (node (lf 3154485291) (lf 8264916043329066860560) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 864786791738638382) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 107212584960024) (lf 1098979471933243440) (lf 1646737)) (node (lf 3691421747) (lf 900803493189894168) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1135012667535835200) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 4362543129) (lf 918817892639277080) (lf 4362543129) (lf 4362543129)) (node (lf 1558297154291384394) (lf 1130493675953225742) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 210014640521278) (lf 9076689875064563744782) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269899) (lf 112163272966220) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1008911876090232862) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (node (lf 3178809) (lf 7305649325995941199894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 878285499884830736) (lf 8560262117887677497380) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 810727102998806544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 8264961099116549947444) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1062968269717995608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 107214463729694) (lf 140750776483888) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 8264916047727113371672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 1080976068271784012) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 1153051256375050252) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283269) (lf 98966985949236) (lf 9076861041537218084932) (lf 117110136283269)) (node (lf 516139) (lf 8855446045267516456984) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 140754333843470) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 204817) (lf 1135023665269669972) (lf 204817) (lf 204817)) (node (lf 1614019) (lf 116553870327838) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 7969822184643240591382) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 891803990382477350) (lf 11074183301)) (node (lf 34637904994343) (lf 864770299064221712) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449731087) (lf 8855301946572114755638) (lf 7449731087) (lf 7449731087)) (node (lf 7449927727) (lf 1130537662727225452) (lf 7449927727) (lf 7449927727))) (node (node (lf 25840603750407) (lf 116561319460894) (lf 1108019656671526960) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 7527082313574408159256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1080987063388209238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 738668407435853838) (lf 7986913369) (lf 7986913369))) (node (node (lf 84023517438318590189256710) (lf 900825483422752832) (lf 8781713137456840015942) (lf 84023517438318590189256710)) (node (lf 2056363) (lf 819750793317302302) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 738675561106538518) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1062930883168043028) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 6641512492847125954576) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 783720898397323308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 127553751547952) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 8707908120375079010326) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 107212584501272) (lf 9076689888258703278118) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1134986279256702992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510157841) (lf 900825484362317888) (lf 6510157841) (lf 6510157841)) (node (lf 7584210993) (lf 6051207673089068548108) (lf 7584210993) (lf 7584210993))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 8781623057767711047736) (lf 26939175854093)) (node (lf 135801968418983) (lf 7379562404179991855128) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 1130512367516958732) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 972855590743572494) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 1080969471201927232) (lf 1153056759033544792) (lf 3825410069)) (node (lf 16980123837) (lf 1080962874132037662) (lf 16980123837) (lf 16980123837)) (node (lf 140752589652184) (lf 1107970730551590934) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359023) (lf 9076689878363098628116) (lf 3359023) (lf 3359023))) (node (node (lf 12282355879) (lf 900799095143383056) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1130531062167699512) (lf 7584161893) (lf 7584161893)) (node (lf 3211625) (lf 828752495148138532) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 8707745998485074772004) (lf 1138821)) (node (lf 11745452171) (lf 7084333429808762830864) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 8855337970971087274030) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 1130522267014070342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 1080953530968047640) (lf 1044942872669356080) (lf 1006739467)) (node (lf 16308936883) (lf 83568655319064) (lf 16308936883) (lf 16308936883)) (node (lf 51132995510293) (lf 8855355999663247949896) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 5704425491) (lf 107214061289518) (lf 9076689904751377694788) (lf 5704425491)) (node (lf 101717107974297) (lf 954846689524039704) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 882790748645785614) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 9076861011850404134926) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 2080563215) (lf 1135019267223158860) (lf 2080563215) (lf 2080563215)) (node (lf 141300197744825) (lf 109956397858846) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1130538757407031332) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 9002749780780306956310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 9076770951952484466724) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 8855247882485865283600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 7527172400960118521908) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 140754334449752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552868493) (lf 105564055535646) (lf 1108004263508508720) (lf 112711552868493)) (node (lf 134702591025331) (lf 7084333434206809341976) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 1080976068271849548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896951) (lf 1153056753933271052) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230218758660702340) (lf 1080962874132160564) (lf 9076897070334237114436) (lf 7822230218758660702340)) (node (lf 1548467) (lf 810742494416699422) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 85222083657748) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 7969732111551181389844) (lf 3195149) (lf 3195149))) (node (node (lf 794641) (lf 138549404860502) (lf 794641) (lf 794641)) (node (lf 1613893) (lf 138546787237918) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1098969578946330662) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 8560172038198548529174) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 107212048089104) (lf 140748628820006) (lf 1543626759)) (node (lf 25841409253391) (lf 7527172381168909221904) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510207053) (lf 8855337975369133785142) (lf 6510207053) (lf 6510207053)) (node (lf 132507192058031) (lf 140754334629998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723237347941498886) (lf 123151745310750) (lf 7969876246530466807864) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 698139315498287116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986683961) (lf 7969732108252646506510) (lf 7986683961) (lf 7986683961))) (node (node (lf 83573018345606) (lf 105564055650368) (lf 9003083073541012045894) (lf 83573018345606)) (node (lf 4362575925) (lf 954858784151683102) (lf 4362575925) (lf 4362575925)) (node (lf 778319) (lf 1130504671606538262) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 8707691946493453205524) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927599370608674) (lf 7526956208386795044880) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 130852286480432) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 9076870023447705403414) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10268844167) (lf 810737553325326360) (lf 9076770953051996094502) (lf 10268844167)) (node (lf 26941189365777) (lf 9298113855443775946768) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716463577138528272) (lf 8265060184905422045248) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584161841) (lf 7231862344203410636812) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473615) (lf 94568939372588) (lf 8781695115361749106744) (lf 3288473615)) (node (lf 9076653869361651925158) (lf 864774697110732824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 1130531059214909452) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436585662906428) (lf 7231952417295469838350) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10268893333) (lf 918844286085726280) (lf 9076897090125446414440) (lf 10268893333)) (node (lf 1135012671898681516) (lf 918834384642424862) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 8707908119275567382548) (lf 3211569) (lf 3211569))) (node (node (lf 8486322024707295297670) (lf 79170608807952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 1008900880974135340) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 140749837656120) (lf 16175145191) (lf 16175145191)) (node (lf 3244399) (lf 1044925280483147812) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1153029267752779812) (lf 1138823)) (node (lf 26941055131661) (lf 7822203192758487072784) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1080959575597367342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639725) (lf 1130533262130511942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 1134990677303123992) (lf 1107993268392067120) (lf 13624270987)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 8560181039900245147660) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 8781623064364780814404) (lf 5704687637)) (node (lf 12953526453) (lf 1134990677303214104) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1044920335231418382) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 6051207677487115059220) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 253969) (lf 123151745400899) (lf 253969) (lf 253969)) (node (lf 1153027620231151800) (lf 1080973869248479262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8707610882799672016918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 810737552788455440) (lf 9076843009546522525732) (lf 4630814725)) (node (lf 846771849111306380) (lf 819734302253563920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 8265060178308352278580) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 1099005862830047336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648401546) (lf 109962102112286) (lf 1108013059601662000) (lf 918828891648401546)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 123151745466446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7305577264003856629774) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140563) (lf 100066497577014) (lf 8781623065464292442182) (lf 17044108140563)) (node (lf 1564851) (lf 918828887084204062) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 891797948303196180) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 6789149498030877360148) (lf 3326223) (lf 3326223))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 1135023662652096542) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 101165472088112) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 8560181045397803286550) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 1080943082922598416) (lf 7305793449980110340134) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 8855337954478412857360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583948873) (lf 100061330128950) (lf 7583948873) (lf 7583948873)) (node (lf 131957436268718) (lf 140754334695542) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783705509597364358) (lf 131954482479134) (lf 9002893914660080746552) (lf 783705509597364358)) (node (lf 65424633159703) (lf 7379517368183718068248) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1130493675819008012) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 9076536752677232869390) (lf 7047159865) (lf 7047159865))) (node (node (lf 100065692762246) (lf 954870336271843392) (lf 8707908156658962727000) (lf 100065692762246)) (node (lf 4094074925) (lf 1135002771930857502) (lf 4094074925) (lf 4094074925)) (node (lf 794713) (lf 972862741730230294) (lf 794713) (lf 794713)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 15369347237) (lf 8264825971336519286800) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 7527136367765052981292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 135250333057072) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 6789149506826970382372) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 900809545872900120) (lf 9076897053841562697766) (lf 1646727)) (node (lf 62126769446957) (lf 8855446040869469945872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1008911876090347584) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 9002749775282748817420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 401425) (lf 1080958479508570156) (lf 8781713129760258621496) (lf 401425)) (node (lf 9076653868811560468630) (lf 7527172385566955733016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866671256) (lf 1130534357749841932) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224653533) (lf 7969876223440722624526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877015) (lf 109956934729795) (lf 1153052362329145452) (lf 14563877015)) (node (lf 4228309023) (lf 1008906378532012062) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 1153051256911921172) (lf 3391797) (lf 3391797))) (node (node (lf 15637880999) (lf 6420241635954756255760) (lf 15637880999) (lf 15637880999)) (node (lf 7047028805) (lf 7379517380278345973806) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 972885282054144068) (lf 16175145161) (lf 16175145161)) (node (lf 3506547) (lf 1107975676205858852) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 8781541981979301953572) (lf 1204363)) (node (lf 59926672416805) (lf 9297942718657935556624) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1080959575597432878) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1130538759688732742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3020038157) (lf 95668450738206) (lf 1062958370958917680) (lf 3020038157)) (node (lf 64325255864357) (lf 7527046284777389129752) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 8855446071655795523656) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 8560262104693537964044) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 900818892459933748) (lf 8781695121958818873412) (lf 117110136283283)) (node (lf 864792845495992472) (lf 9298113859841822457880) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 1071941932995690510) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 7969669061156398088212) (lf 3227907) (lf 3227907))) (node (node (lf 4362330137) (lf 138546787237955) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 112155958018078) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 972859988790083606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 864780748316999696) (lf 1153051257985663012) (lf 1613957)) (node (lf 8707709974640019669132) (lf 7379562399781945344016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 1008905279020646452) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856700463) (lf 140754334580840) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603766799) (lf 10939383838) (lf 1108015258624950320) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 9297942723055982067736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1080980466318360660) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259766) (lf 7969669057857863204878) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 8781695123058330501190) (lf 47832447000599)) (node (lf 1466539) (lf 1008900880973791262) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1062934734143586324) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 882786895388868628) (lf 3490077) (lf 3490077))) (node (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1080987063388209182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 108862053597232) (lf 7986815079) (lf 7986815079)) (node (lf 3375445) (lf 8560262110191096102934) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1134986279256612880) (lf 9002893904764476096550) (lf 1368199)) (node (lf 131403384938639) (lf 9298077826646756917264) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583932489) (lf 1008906378532274230) (lf 7583932489) (lf 7583932489)) (node (lf 7584211053) (lf 9076437672385918910476) (lf 7584211053) (lf 7584211053))) (node (node (lf 95667176464518) (lf 783720904101576748) (lf 8781541992974418231352) (lf 95667176464518)) (node (lf 93696104730989123407757334) (lf 819738700836945944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 7969741115451901263886) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346069) (lf 1008911880586788928) (lf 9076861052532334362712) (lf 48929945346069)) (node (lf 8389107757) (lf 98961281417246) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1130533258909286422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 9076680871163843870740) (lf 3309863) (lf 3309863))) (node (node (lf 10846928735012479320070) (lf 783705503086919696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 109964519030918) (lf 900814489246040108) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577781927) (lf 882806692436803640) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 107212584894488) (lf 891813885987192880) (lf 1253509)) (node (lf 11216124826914795126800) (lf 783709901133430808) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151123) (lf 8855392024062220468288) (lf 5839151123) (lf 5839151123)) (node (lf 140753663541480) (lf 972854491231944716) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 9076897063737167347768) (lf 1543675923)) (node (lf 4362543159) (lf 8265042148516679974936) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 140747891376140) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 9002893891570336563214) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007061) (lf 112161125417036) (lf 9076897093423981297774) (lf 119309428007061)) (node (lf 516127) (lf 918839882200645662) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1130522264732368932) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 6125057705276382412822) (lf 3408183) (lf 3408183))) (node (node (lf 1908901) (lf 7379472327789397770256) (lf 1908901) (lf 1908901)) (node (lf 119310502125765) (lf 8855256906177794457646) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 1062957274601717828) (lf 16040960235) (lf 16040960235)) (node (lf 3449251) (lf 7969822192339821985828) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 7305793448880598712356) (lf 90119)) (node (lf 3154468875) (lf 8855211853688846254096) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906181) (lf 8855301942174068244526) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 1130538759554515012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1646745) (lf 1008895936929988632) (lf 1107986671322202160) (lf 1646745)) (node (lf 7717969971) (lf 918817891967811608) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 8707755023276515573828) (lf 7748434236364146507923)) (node (lf 11511056563710617616408) (lf 8265060162915189489688) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 747682759824424974) (lf 1827037) (lf 1827037)) (node (lf 210014103650366) (lf 8560262105793049591822) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 172045) (lf 1008918473160097859) (lf 172045) (lf 172045)) (node (lf 4362575921) (lf 1080969471201902622) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 1130534359360454692) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 7969732112650693017622) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 89619861585936) (lf 8707836070477622345764) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 7822230214356251344912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 8855256909476329340980) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1130533263338471512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787531) (lf 100066497314846) (lf 1044953867785797680) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 8855211858086892765208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 1135019264605536332) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 9076870017950147264524) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 810731505810817156) (lf 1008905283517022260) (lf 1153051260133146692) (lf 810731505810817156)) (node (lf 417835) (lf 9298167903037351002136) (lf 417835) (lf 417835)) (node (lf 794717) (lf 738675560972320788) (lf 794717) (lf 794717)) (node (lf 3482023) (lf 738671705970737172) (lf 3482023) (lf 3482023))) (node (node (lf 532505) (lf 123151745466435) (lf 532505) (lf 532505)) (node (lf 1630403) (lf 5772001310) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 8781478923887937257494) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 89619861979152) (lf 972868784883105830) (lf 13221666949)) (node (lf 26941189316623) (lf 8265006115321614434320) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 9298023804341949300790) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 140754334613612) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 5771911198) (lf 140753863868464) (lf 43433863667727)) (node (lf 1499191) (lf 810731501045317656) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1135039055815114838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 6789140487533087719438) (lf 7986913337) (lf 7986913337))) (node (node (lf 84023517546404981246148614) (lf 900827140743299136) (lf 9003074066341757288518) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 864786790262095902) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 747682760361295894) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 1098959680723877908) (lf 3178785) (lf 3178785))) (node (node (lf 29140078338053) (lf 6715299469142098378768) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 783720898934194220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 138004279394352) (lf 7986798663) (lf 7986798663)) (node (lf 3408215) (lf 9076843001849941131286) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 774708756306296856) (lf 1153030367398641702) (lf 11208417415)) (node (lf 1071961176664227982) (lf 954842291611795472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583899665) (lf 8855337980866691924032) (lf 7583899665) (lf 7583899665)) (node (lf 7584194665) (lf 9076473701182937939980) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973581) (lf 900814494413422636) (lf 9002983986652628320312) (lf 1140973581)) (node (lf 135802505322663) (lf 7527136356769936703512) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 972862741059141644) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 1071934784022118414) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1080971125838446656) (lf 8781713156148537688168) (lf 5972893717)) (node (lf 12685058221) (lf 1135006070465789982) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 1153030366190682132) (lf 3457327) (lf 3457327))) (node (node (lf 15503581351) (lf 918813493921300496) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 1008900880974069804) (lf 4899528773) (lf 4899528773)) (node (lf 7047258185) (lf 1130534360702631992) (lf 7047258185) (lf 7047258185)) (node (lf 3228009) (lf 882795691481890852) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8781532974780047196196) (lf 1204357)) (node (lf 15772016811) (lf 7379481334988652527632) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 8855355985369596788782) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016382146554406048989228) (lf 1044943975603830854) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 1080947480969371672) (lf 1062957271447273520) (lf 9597722763)) (node (lf 12282388627) (lf 1008889885857398808) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 109956934778952) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 8707745985290935238668) (lf 7852679253) (lf 7852679253))) (node (node (lf 3556974613) (lf 954858789453594670) (lf 1153030369411907652) (lf 3556974613)) (node (lf 12953526455) (lf 83568655712280) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1130511268139532302) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 9076870019049658892302) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 4228112399) (lf 1135019269370642508) (lf 4228112399) (lf 4228112399)) (node (lf 141300197728441) (lf 954873077803057182) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 140754334023716) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 9076536757075279380502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 878296495001272336) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 95119232770189) (lf 9297969740255699828752) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 900818886755680308) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 1062977065811017832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774698310208405636) (lf 105557613084702) (lf 1062977062656868400) (lf 774698310208405636)) (node (lf 99517816152213) (lf 7379481339386699038744) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 8855446073854818779212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974935) (lf 5534689832924518449166) (lf 974935) (lf 974935))) (node (node (lf 954862087049461892) (lf 1135006073083625524) (lf 1153055658179723332) (lf 954862087049461892)) (node (lf 1548459) (lf 819749693805658142) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 137998641790996) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301))) (node (node (lf 794689) (lf 138546787303491) (lf 794689) (lf 794689)) (node (lf 46734412161093) (lf 116554004594718) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130537658029604902) (lf 15906676901) (lf 15906676901)) (node (lf 3375433) (lf 8707745990788493377558) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 1008895936393117712) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 61026049810471) (lf 900799095546380304) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948877) (lf 918834385313693750) (lf 7583948877) (lf 7583948877)) (node (lf 131957436268774) (lf 1130538762775740532) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81605370723245044590043142) (lf 123158389325854) (lf 8560172056890246201400) (lf 81605370723245044590043142)) (node (lf 65424767508519) (lf 8855247886883911794712) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1130484879725854732) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 8560027918612425900046) (lf 7852597337) (lf 7852597337))) (node (node (lf 100065759912082) (lf 105558351306816) (lf 9076897071433748742214) (lf 100065759912082)) (node (lf 4362575917) (lf 95663283355678) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1130511268676403222) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 8781478922788425629716) (lf 3260709) (lf 3260709))) (node (node (lf 10773348923200854310916) (lf 684626313432203280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 138004682096688) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 1153052356557783062) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1187975) (lf 819744752580083736) (lf 9076861025044543668262) (lf 1187975)) (node (lf 62125695688749) (lf 1008885487811346448) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473472877428752) (lf 8855355995265201438784) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 132507192107241) (lf 7305649320498383061004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288473613) (lf 954857689941966892) (lf 9003056044246666379320) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8265006119719660945432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 1062934733606715404) (lf 119311307448473) (lf 119311307448473)) (node (lf 1711436585126035516) (lf 7305739393590442262542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462613) (lf 918844280247222339) (lf 1153055660595642472) (lf 101715094462613)) (node (lf 1564735) (lf 100060793061406) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 90170355744804) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 9076843000750429503508) (lf 3244337) (lf 3244337))) (node (node (lf 1368229) (lf 1008885487810887696) (lf 1368229) (lf 1368229)) (node (lf 7047028807) (lf 8855446056262632734764) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 140754334187576) (lf 15638257865) (lf 15638257865)) (node (lf 3285391) (lf 1062939679261065252) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 7969885242734605287460) (lf 1204359)) (node (lf 24741897609229) (lf 783705505771405328) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1135002771931119662) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1071965573368102982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 140750642249776) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 6641602569237720039448) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 8855392028460266979400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329169461) (lf 8707754992490189996044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 1135014320159031342) (lf 9076770969544670511172) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 954846689658306584) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 675621311187435540) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 532511) (lf 131952334995534) (lf 532511) (lf 532511)) (node (lf 140750441922748) (lf 1135017065582231582) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 882796796832153638) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 828744798566744086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 878300893047848976) (lf 1153049058962374692) (lf 1155205)) (node (lf 1062952877763674276) (lf 819734302790434832) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 1008905279020580916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1130537662458789992) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 109955995164702) (lf 140753058463792) (lf 918828891447050372)) (node (lf 134702591025301) (lf 783709903817916440) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 131948912230478) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577872102) (lf 6051207674188580175886) (lf 16577872102) (lf 16577872102))) (node (node (lf 30238650343447) (lf 107214598225974) (lf 9076770970644182138950) (lf 30238650343447)) (node (lf 1564843) (lf 94563234840606) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1130512368053829652) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 7231871355800711905300) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 1135030259721961539) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 123151745466398) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 138001057775664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211601) (lf 8707754997987748134934) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 1080953530431176720) (lf 7969876236634862157862) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 9298059812248247402512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302198289) (lf 1008906378532208694) (lf 5302198289) (lf 5302198289)) (node (lf 131957436235950) (lf 6051171644292049518604) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79174434898054) (lf 138549404860446) (lf 7969885253729721565240) (lf 79174434898054)) (node (lf 93696104730989123407855654) (lf 7527091320773662916632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 747682759690207244) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 1153011674090078222) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1253401) (lf 105564055715904) (lf 8781695132953935151192) (lf 1253401)) (node (lf 499765) (lf 819754091852234782) (lf 499765) (lf 499765)) (node (lf 141302345490649) (lf 1130522263792844822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 8855121781696298680336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 864785691690139692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 138005219033136) (lf 16040911047) (lf 16040911047)) (node (lf 3440987) (lf 7231871364596804927524) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10268844165) (lf 900803493190197272) (lf 1153055656166457382) (lf 10268844165)) (node (lf 62125695672337) (lf 9298167898639304491024) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1080969471202017344) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 828739301008605196) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956877) (lf 1080971124496269356) (lf 9003074058645175894072) (lf 9731956877)) (node (lf 1515577) (lf 900803493592891416) (lf 1515577) (lf 1515577)) (node (lf 119311240331416) (lf 1098963530625744908) (lf 119311240331416) (lf 119311240331416)) (node (lf 9445872513900345131228) (lf 8560172033800502018062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007063) (lf 1008916274136809539) (lf 9076897092324469669996) (lf 119309428007063)) (node (lf 516151) (lf 1080963973643681822) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 1153052356423565332) (lf 3424565) (lf 3424565))) (node (node (lf 1908903) (lf 6641602564839673528336) (lf 1908903) (lf 1908903)) (node (lf 57730333745221) (lf 819750794927980590) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 1130522266879852612) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3252619) (lf 140748494602276) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 9002902910864219226148) (lf 1335435)) (node (lf 33538393350157) (lf 7084360451406527102992) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315497029) (lf 8855446057362144362542) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091565) (lf 140754334302278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5167521805) (lf 95662008287262) (lf 1071965570347876400) (lf 5167521805)) (node (lf 64325255864341) (lf 774702704026288152) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9298167929425630068808) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 8707836057283482812428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190661) (lf 918833290969448500) (lf 9003056050843736145988) (lf 99516071190661)) (node (lf 516157) (lf 1008889885857857560) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1130534357884059662) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 8559964871516177481748) (lf 3260675) (lf 3260675))) (node (node (lf 4362330129) (lf 138551552344142) (lf 4362330129) (lf 4362330129)) (node (lf 581699) (lf 1008918473160097822) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130522264866586662) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1071939182068629526) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 1153055656032239652) (lf 10000375941)) (node (lf 1062952877763625100) (lf 7527136352371890192400) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302214727) (lf 8855446060660679245876) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 1071986464089030764) (lf 7449960527) (lf 7449960527))) (node (node (lf 43432789811215) (lf 5235040286) (lf 1099009158747635760) (lf 43432789811215)) (node (lf 9002857885867424759956) (lf 6715425574329711493144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 8855446078252865290324) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577773750) (lf 8707538820807587446798) (lf 16577773750) (lf 16577773750))) (node (node (lf 30238650327047) (lf 1080963973643788342) (lf 9003056051943247773766) (lf 30238650327047)) (node (lf 1466523) (lf 1080958476085461022) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 1098963531162615828) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 891794094777827348) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 684626310210977808) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1135030259721961502) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 138001997414448) (lf 7047274567) (lf 7047274567)) (node (lf 3391829) (lf 8707836062781040951318) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 1135014318145765392) (lf 7969885243834116915238) (lf 1630343)) (node (lf 855780147877691534) (lf 954842291477528592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5167980561) (lf 1080963973643943990) (lf 5167980561) (lf 5167980561)) (node (lf 62129856946225) (lf 5534689831825006821388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95667109314694) (lf 878297596391964716) (lf 9076689898154307928120) (lf 95667109314694)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 882790748511567884) (lf 5973385289) (lf 5973385289)) (node (lf 1693417238545760312) (lf 1153012773601722382) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3825410071) (lf 1008911876090257472) (lf 9076870059731589120088) (lf 3825410071)) (node (lf 1024061) (lf 954862082686615582) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942040) (lf 1071941933532561430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 7969885233938512265236) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912193109418018) (lf 810727101253795856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035937878814244998) (lf 8265042159511796252716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 1130511270958104632) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 8781397866791225835556) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1646725) (lf 954852741401444376) (lf 972878680487821360) (lf 1646725)) (node (lf 11216124835161333678096) (lf 810731499300306968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16309199059) (lf 9298113881832055013440) (lf 16309199059) (lf 16309199059)) (node (lf 140753663525096) (lf 1062926485121531916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 1153055657374416952) (lf 10134659219)) (node (lf 3825655833) (lf 8855337958876459368472) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 698140415144149006) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 7969885230639977381902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139161) (lf 112163272900684) (lf 1153056760509939822) (lf 14564139161)) (node (lf 12953575607) (lf 105558351282206) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 738672805482364950) (lf 3424567) (lf 3424567))) (node (node (lf 1908921) (lf 7527046280379342618640) (lf 1908921) (lf 1908921)) (node (lf 13490512069) (lf 7379562416274619760686) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091)) (node (lf 3539321) (lf 8560118002699601379364) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 7969876235535350530084) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 9297933711458680799248) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 9298023799943902789678) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930605) (lf 140754334285892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900803498022584452) (lf 1008889885857701912) (lf 891820483057057840) (lf 900803498022584452)) (node (lf 12282405043) (lf 83568118448152) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 9298167925027583557696) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 7305793435686459179020) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 918841538044854318) (lf 8781541999571487998020) (lf 1220629)) (node (lf 106115288719541) (lf 8855355973274968883224) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1130494775464869902) (lf 1810643) (lf 1810643)) (node (lf 1720439936224313406) (lf 8781623034677966864398) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 761877) (lf 1080976071694614604) (lf 761877) (lf 761877)) (node (lf 4362543153) (lf 1135012667535654942) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1098968479434702884) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 8560027923010472411158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 79169333739536) (lf 8781623046772594769956) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 810727103535677456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 7822284277342989189172) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1130534362850115672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 100060054863902) (lf 1062968266563715120) (lf 95117487743109)) (node (lf 93091568025196665124454420) (lf 9297933715856727310360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 8855392030659290234956) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 1153052355886694412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954846693886673028) (lf 1008905279020490804) (lf 9003083072441500418116) (lf 954846693886673028)) (node (lf 1414164371881738282) (lf 9298239960631389061144) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 794649) (lf 131948912230467) (lf 794649) (lf 794649)) (node (lf 1663171) (lf 123151745400862) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1071947981182058534) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 9076626829067826954262) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 107212048023568) (lf 1098969576328527910) (lf 13221798021)) (node (lf 61026184060967) (lf 8855301925681393827856) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 900819986804178998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 1130537662861443182) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81604190059559036492267526) (lf 13086933022) (lf 140753998102576) (lf 81604190059559036492267526)) (node (lf 31339772796967) (lf 7822230218754297856024) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 9298240000213807661152) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815065) (lf 7231862345302922264590) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 9076861042636729712710) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 900815587817930782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1130494776001740822) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1107966880112836628) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 7084234350616960499728) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 8855220876281263800364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 129752774836272) (lf 7986798631) (lf 7986798631)) (node (lf 3424599) (lf 8781713111068560949270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 878296495538143256) (lf 8560262118987189125158) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 8265096187314162008080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473472877428808) (lf 9298059838636526469184) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 62129722695729) (lf 738667307924226060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473615) (lf 918828892922937388) (lf 9076770962947600744504) (lf 3288473615)) (node (lf 135801968320663) (lf 864774696573861912) (lf 135801968320663) (lf 135801968320663)) (node (lf 103971162662587912732344344) (lf 1130522263121756172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436585663037532) (lf 1107963581577953294) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 48932092846101) (lf 1135012670153392192) (lf 9076861061328427384936) (lf 48932092846101)) (node (lf 16980091061) (lf 864791188308672542) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 140754333909014) (lf 876645) (lf 876645)) (node (lf 3506479) (lf 8707836061681529323540) (lf 3506479) (lf 3506479))) (node (node (lf 15503646887) (lf 79170071937040) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 1080958476085739564) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 1130537659237564472) (lf 7584161865) (lf 7584161865)) (node (lf 3309929) (lf 891802890870849572) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 9002893903664964468772) (lf 1335429)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 95663283617838) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1130531063107223622) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 1071964470836232240) (lf 13624254603)) (node (lf 16308920467) (lf 1080947480969068568) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 1008916274136858696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 9002893890470824935436) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704458261) (lf 1008901984982138926) (lf 8560262135479863541828) (lf 5704458261)) (node (lf 106115288719513) (lf 1008889885857792024) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 1153052356020912142) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777367054) (lf 116561319460942) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304824) (lf 109956934729758) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 91269867372582) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 747680004737122326) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 8781695104366632828964) (lf 2483200005)) (node (lf 130303739125901) (lf 7379517363785671557136) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 8265042163909842763828) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 1130533264412213352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918813498284261508) (lf 107215269134366) (lf 1071984262045827120) (lf 918813498284261508)) (node (lf 134702322573477) (lf 7527055291976643887128) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 9298239989218691383372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974903) (lf 6051198666989325418510) (lf 974903) (lf 974903))) (node (node (lf 954862087250813060) (lf 100066497511478) (lf 8560262136579375169606) (lf 954862087250813060)) (node (lf 1548443) (lf 864785690750451742) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 1130504671472320532) (lf 761933) (lf 761933)) (node (lf 3162383) (lf 8707601874500905631764) (lf 3162383) (lf 3162383))) (node (node (lf 6510092313) (lf 138551552344150) (lf 6510092313) (lf 6510092313)) (node (lf 42336097181701) (lf 1008922871206674462) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 1130538757541249062) (lf 16443547845) (lf 16443547845)) (node (lf 3244363) (lf 9076680872263355498518) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 1008885487811190800) (lf 7969822193439333613606) (lf 4764852231)) (node (lf 61026049777679) (lf 900799096083251216) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231057) (lf 8265060179407863906358) (lf 5302231057) (lf 5302231057)) (node (lf 1080995317913796782) (lf 140754334679156) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387275) (lf 131952334995486) (lf 8707746009480191049784) (lf 96216999387275)) (node (lf 65424767508503) (lf 9297969744653746339864) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 1130485979237498892) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 8781388847497343172622) (lf 7852597305) (lf 7852597305))) (node (node (lf 819738705199775878) (lf 107215269249088) (lf 1153055658313941062) (lf 819738705199775878)) (node (lf 532541) (lf 1008901980485435422) (lf 532541) (lf 532541)) (node (lf 778271) (lf 891797948437413910) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 9002839851673342902292) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927598900822020) (lf 7822104113566684741648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 7527091331768779194412) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 134150821412912) (lf 15638257863) (lf 15638257863)) (node (lf 3277145) (lf 1153056754604359702) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490069639) (lf 864780748853870616) (lf 1153051258119880742) (lf 13490069639)) (node (lf 62126769446959) (lf 1080943082923016208) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473472877395984) (lf 9298077853035035983936) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 141303419363565) (lf 7969732107153134878732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 139277) (lf 94568939438124) (lf 9076843020541638803512) (lf 139277)) (node (lf 9076626847213796245654) (lf 8855301930079440338968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 1130533258238197772) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020088509751603462204) (lf 8781478919489890746382) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507029) (lf 918844288233209928) (lf 1153056760107286632) (lf 119307280507029)) (node (lf 532543) (lf 954863182198259742) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 137999715532836) (lf 1925349) (lf 1925349)) (node (lf 3326257) (lf 9003074038853966594068) (lf 3326257) (lf 3326257))) (node (node (lf 15637733541) (lf 1080943082922557456) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 8264952088618760306734) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145189) (lf 891820488761327684) (lf 16175145189) (lf 16175145189)) (node (lf 3342703) (lf 1071946878650023972) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 8560181053094384680996) (lf 1335431)) (node (lf 59926403964941) (lf 8264925050528321617936) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 8855392014166615818286) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 1130534361642156102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 94568939094046) (lf 972886377069330480) (lf 1155085)) (node (lf 64324987412517) (lf 7084324427007554584600) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1008916274136924232) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 9076689873965052117004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 1153040265016705092) (lf 99516071190675)) (node (lf 12416622745) (lf 8265096191712208519192) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1062934733740933134) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 7231799298206673846292) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 794655) (lf 131954482479182) (lf 794655) (lf 794655)) (node (lf 140750441922744) (lf 112155421147166) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1130511269750145062) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 882787994900496406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 819744752043212816) (lf 9003074047650059616292) (lf 1220741)) (node (lf 1062944631225090188) (lf 8264961079325340647440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 954862082821095476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211023) (lf 1108013062084804712) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 112155286855710) (lf 1071986461069115440) (lf 918828891648401540)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 1080987063388209230) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259766) (lf 675618012652552206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47830836387863) (lf 1008906383028650038) (lf 1153040265150922822) (lf 47830836387863)) (node (lf 1564827) (lf 954857684640038942) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 1044920335634071572) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 7305658332095684329492) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 131948912230430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 107762541953072) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 9076689879462610255894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 1080971122617221136) (lf 8560172046994641551398) (lf 1171591)) (node (lf 96218744414351) (lf 918813494055895056) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096335) (lf 1080963973643878454) (lf 7584096335) (lf 7584096335)) (node (lf 131407344877742) (lf 639588116121894924) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 138546787147806) (lf 8560181064089500958776) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 819738700300075032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1130494775330652172) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338862825528) (lf 747675606690611214) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910037) (lf 105558888177728) (lf 9003056061838852423768) (lf 1677910037)) (node (lf 8389107765) (lf 864790088797028382) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 1130531059885998102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 8707745989688981749780) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8855301941074556616748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 17181138992) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 7305658340891777351716) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 918841536568459288) (lf 1153056755678101542) (lf 1187973)) (node (lf 11215908654132681342992) (lf 9298239956233342550032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7718215763) (lf 1135012667535769664) (lf 7718215763) (lf 7718215763)) (node (lf 132507124990184) (lf 882782497342357516) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731948684) (lf 1135001675037114412) (lf 9076861034940148318264) (lf 9731948684)) (node (lf 31339772813337) (lf 7822320290746845429784) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866572952) (lf 1130537656284774412) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445872513900345131196) (lf 8707745986390446866446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393365) (lf 1080973874818842696) (lf 1153055660864077932) (lf 12416393365)) (node (lf 4228243487) (lf 1135007169977434142) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 9076897043945958047764) (lf 3522869) (lf 3522869))) (node (node (lf 1515685) (lf 6715389541134645952528) (lf 1515685) (lf 1515685)) (node (lf 7047159881) (lf 819750795464851502) (lf 7047159881) (lf 7047159881)) (node (lf 1925227) (lf 1044942876092203076) (lf 1925227) (lf 1925227)) (node (lf 3375481) (lf 7231952429390097743908) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597579) (lf 109962102112323) (lf 9076689887159191650340) (lf 1597579)) (node (lf 59926672416781) (lf 7379508356586416799760) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167947789) (lf 9298167915131978907694) (lf 5167947789) (lf 5167947789)) (node (lf 132507057627309) (lf 1044953871208480856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167751181) (lf 98966985670686) (lf 1098987168514752560) (lf 5167751181)) (node (lf 64324987297813) (lf 7822194189957278826520) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 9298239987019668127816) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980628) (lf 9076770938758344933388) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 98966985883700) (lf 9076843027138708570180) (lf 117108257235077)) (node (lf 499755) (lf 1080947480969527320) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1098963530759962638) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 8707538824106122330132) (lf 3293443) (lf 3293443))) (node (node (lf 6509813777) (lf 116554004594755) (lf 6509813777) (lf 6509813777)) (node (lf 614467) (lf 1080976068271767582) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 1107967979624464406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 918813493921341456) (lf 828753594659766310) (lf 11074117765)) (node (lf 1433647) (lf 864770298527350800) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9298167918430513791028) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 1130534364192292972) (lf 7449960495) (lf 7449960495))) (node (node (lf 43433863553039) (lf 13086867486) (lf 1108016358136594480) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 7084360455804573614104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 9298167936022699835476) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 9076473702282449567758) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 9076843028238220197958) (lf 47832447049751)) (node (lf 2056371) (lf 1135001672419213342) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 972858889278455828) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 6346364587667236257808) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1135039055815114782) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 118757658394672) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 8781623039076013375510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 89620398456856) (lf 8560181054193896308774) (lf 10134610055)) (node (lf 1071961176664260774) (lf 79170609201168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096333) (lf 8855446061760190873654) (lf 7584096333) (lf 7584096333)) (node (lf 7584211049) (lf 9002677717688710758412) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1153030368606601272) (lf 1187857)) (node (lf 135802102669463) (lf 8855256894083166552088) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1130511268005314572) (lf 5973385241) (lf 5973385241)) (node (lf 2072827) (lf 882783596853985294) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1008913531800387648) (lf 1153052360986968152) (lf 5972893719)) (node (lf 12953559221) (lf 98961818288158) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130534358420930582) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391789) (lf 8560181044298291658772) (lf 3391789) (lf 3391789))) (node (node (lf 10847144907794593103878) (lf 819734300642754576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 8855337969871575646252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1130512370469748792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309923) (lf 9002758795676143108132) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1253521) (lf 954870333587488792) (lf 1062950674377408560) (lf 1253521)) (node (lf 11216124835161333661712) (lf 819738698689265688) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916691) (lf 1008911876090413120) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103080490516530) (lf 1098955282677366796) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 1153056756886061112) (lf 12013707411)) (node (lf 4362543157) (lf 9298059816646293913624) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1130485979371716622) (lf 778323) (lf 778323)) (node (lf 210014640652382) (lf 8560181040999756775438) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667668) (lf 954875284275494988) (lf 1153056760912593012) (lf 972878684850667668)) (node (lf 12953575599) (lf 954868679756480542) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 6789140491931134230550) (lf 3506487) (lf 3506487))) (node (node (lf 127555698213028) (lf 774698305979777040) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 7527136368864564609070) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 1071964473856475204) (lf 16040943819) (lf 16040943819)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 8560172045895129923620) (lf 1106053)) (node (lf 11611234443) (lf 6715398548333900709904) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 900815588220796974) (lf 15638012101) (lf 15638012101)) (node (lf 62129722466349) (lf 972886381565771846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 972885277557686320) (lf 1138699)) (node (lf 12148170899) (lf 954846689523646488) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 918844280381472840) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 7969876222341210996748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556941843) (lf 95668451000366) (lf 9002902928456405270596) (lf 3556941843)) (node (lf 12416639157) (lf 9298077831044803428376) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 85221681004558) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 9076770939857856561166) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1279072875734794252) (lf 1080976073842098252) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 11806208975238779568176) (lf 918844280247222302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1130537657895387172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 8707601875600417259542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 107212047630352) (lf 9002983975657512042532) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 8264952072126085890064) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 8265006135112823734324) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 1130538760896692312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787525) (lf 107214597963806) (lf 1071975465952673840) (lf 112709673787525)) (node (lf 101716973740197) (lf 6715398552731947221016) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1008918473160179788) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1153055654421626892) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 1080962877555081268) (lf 9076870048736472842308) (lf 954862087250813074)) (node (lf 1564861) (lf 783720896249823262) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 532497) (lf 131954482479190) (lf 532497) (lf 532497)) (node (lf 1728707) (lf 131948912164894) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130534359494672422) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 1107976775717486630) (lf 1105927)) (node (lf 61026184060943) (lf 9298023783451228373008) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231113) (lf 8265042165009354391606) (lf 5302231113) (lf 5302231113)) (node (lf 132507192090799) (lf 1130538762373087342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370651179753903570950) (lf 123156241842206) (lf 7305793459875714990136) (lf 81605370651179753903570950)) (node (lf 31339772796951) (lf 810731501582188568) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 698136016963354636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815033) (lf 7305649321597894688782) (lf 7986815033) (lf 7986815033))) (node (node (lf 819738705199775878) (lf 918841539252813888) (lf 1153051260267364422) (lf 819738705199775878)) (node (lf 1548349) (lf 95662746484766) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 85222217875478) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 7305739396888977145876) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 7379382255796850196496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 138004547862576) (lf 6912794663) (lf 6912794663)) (node (lf 3473751) (lf 9076861016248450646038) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 783715955561054232) (lf 8781623047872106397734) (lf 13356032135)) (node (lf 35737416622125) (lf 8855391997673941401616) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644405983100600336) (lf 918839882334961728) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584194609) (lf 6789140486433576091660) (lf 7584194609) (lf 7584194609))) (node (node (lf 139279) (lf 918841537910636588) (lf 8707908139066776682552) (lf 139279)) (node (lf 7010591510958326464662) (lf 7822284261949826400280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1044920335097200652) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436585663037500) (lf 140747018207246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5973155865) (lf 1135012667535679552) (lf 1153052362060709992) (lf 5973155865)) (node (lf 16980091053) (lf 900819985864507422) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 747687708499165220) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 9002983966861419020308) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 954842291477135376) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1130538758749208632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195245) (lf 972867685371478052) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 9076680879959936892964) (lf 1597573)) (node (lf 26941055131685) (lf 783705505234534416) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 1008901980485697582) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 1062958374113345606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476787339) (lf 1134996726496591896) (lf 1098986069003108400) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1134990677302820888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1080973869248528456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 7969885229540465754124) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704425477) (lf 1080959579020197934) (lf 8707836088069808390212) (lf 5704425477)) (node (lf 12416639129) (lf 1080947480969461784) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 1153056754067488782) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 253977) (lf 5772001347) (lf 253977) (lf 253977)) (node (lf 1153027620231151800) (lf 1008916274136809502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 137999849750566) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 7969741119849947774998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 130303739076749) (lf 7527091316375616405520) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 8855337974269622157364) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 1130534363923857512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 109955994902558) (lf 1099005860212703280) (lf 7527046280383705464964)) (node (lf 103916265447589) (lf 783709903281045528) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 1080980466318344270) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 7231790287708884205582) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 954863187500105782) (lf 8707836089169320017990) (lf 1237015)) (node (lf 2056381) (lf 900814488306286622) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 882790749048438804) (lf 1024093) (lf 1024093)) (node (lf 3244303) (lf 9002749779680795328532) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207314849808) (lf 1080987063388209219) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 55531042086981) (lf 1080980466318344222) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 140754334040102) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 7969885235038023893014) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 1008913528579162128) (lf 9076626837863919976486) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 8265042144118633463824) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510207049) (lf 8855355989767643299894) (lf 6510207049) (lf 6510207049)) (node (lf 1080995317913796782) (lf 140753998405750) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 131948912074782) (lf 8781532985775163473976) (lf 96216999387271)) (node (lf 30239992635415) (lf 7084369463003828371480) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 738675560435449868) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 9002749776382260445198) (lf 7852466233) (lf 7852466233))) (node (node (lf 100065759912070) (lf 954868685058244672) (lf 1153056757825585222) (lf 100065759912070)) (node (lf 8389140541) (lf 1080959575597105182) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 9076626827968315326484) (lf 3326245) (lf 3326245))) (node (node (lf 12148121765) (lf 684626313969074192) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 8264961094718503436332) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 138005084799024) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 747687701318516772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 878307490654584856) (lf 1153052357631524902) (lf 1253511)) (node (lf 62125695688721) (lf 1134986279256768528) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473472743178256) (lf 105558888267840) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 141303419363561) (lf 8560027917512914272268) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473613) (lf 1008900885470511148) (lf 1153049060304551992) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 9298023787849274884120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 1071941932861472780) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304224719085) (lf 7305793436785970806798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416393367) (lf 109956397858851) (lf 9076870070726705397868) (lf 12416393367)) (node (lf 4228309039) (lf 100061329932318) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 9076861015148939018260) (lf 3375413) (lf 3375413))) (node (node (lf 1515687) (lf 1134986279256309776) (lf 1515687) (lf 1515687)) (node (lf 5973286981) (lf 7084369475098456277038) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 1130512371275055172) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 1098968476816900132) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 8707755005684329529380) (lf 1597575)) (node (lf 26941055082509) (lf 8855220860888101011472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 1008901980485763118) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 1130537660177088582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020005387) (lf 107213926793246) (lf 1044943972181000240) (lf 3020005387)) (node (lf 31339638464533) (lf 7379472332187444281368) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 1080973869248593992) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706483601589) (lf 1153030365653811212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 8707908145663846449220) (lf 117108257235091)) (node (lf 12953526425) (lf 8855392002071987912728) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1130533258372415502) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 7305586274501646270484) (lf 3162371) (lf 3162371))) (node (node (lf 2080579601) (lf 138549404860494) (lf 2080579601) (lf 2080579601)) (node (lf 140750441906360) (lf 954875276826345502) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 891795194289455126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 878301992559493136) (lf 9076861023945032040484) (lf 1351813)) (node (lf 1062952877763674252) (lf 8855256889685120040976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1130538761970434152) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 112163272884254) (lf 1099008059235991600) (lf 1171471)) (node (lf 6936804533563976614036) (lf 8855220865286147522584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1135030259721961550) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577872054) (lf 7305586271203111387150) (lf 16577872054) (lf 16577872054))) (node (node (lf 47830433718279) (lf 1008906378532118582) (lf 8707908146763358076998) (lf 47830433718279)) (node (lf 2056383) (lf 94563771711518) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 1130531059751780372) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 828743699055116308) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 1135039055815114819) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 138546787303454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138001863180336) (lf 7449944167) (lf 7449944167)) (node (lf 3342673) (lf 1153030366324899862) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 1134996725959720976) (lf 8707745999584586399782) (lf 1237127)) (node (lf 131403384971407) (lf 7822338300747308433424) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583948817) (lf 8855392018564662329398) (lf 7583948817) (lf 7583948817)) (node (lf 1974385) (lf 8781289767206029213708) (lf 1974385) (lf 1974385))) (node (node (lf 95667176464522) (lf 138551552344094) (lf 8707755016679445807160) (lf 95667176464522)) (node (lf 93696104703966975552176150) (lf 7822239225953552613400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401625) (lf 85221546786828) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862694456) (lf 7231871352502177021966) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301653) (lf 107215269314624) (lf 9076843038133824847960) (lf 31337759301653)) (node (lf 499757) (lf 900818886352863262) (lf 499757) (lf 499757)) (node (lf 1153045214564942040) (lf 1062934734277804054) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 9002893894868871446548) (lf 3260711) (lf 3260711))) (node (node (lf 30239724199943) (lf 774698303697960976) (lf 30239724199943) (lf 30239724199943)) (node (lf 126457260597442) (lf 7527172396562072010796) (lf 126457260597442) (lf 126457260597442)) (node (lf 16577781959) (lf 17181925424) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069637) (lf 89620398850072) (lf 882806686598234160) (lf 13490069637)) (node (lf 11216124835161333678124) (lf 774702701744472088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7718232147) (lf 954868679890862144) (lf 7718232147) (lf 7718232147)) (node (lf 140753663541484) (lf 891789696731316236) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 9076870042139403075640) (lf 1204243)) (node (lf 3825655861) (lf 900803494129762328) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627771322520) (lf 1130538755796418572) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513900345000124) (lf 8781532962685419290638) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877013) (lf 1135017065582231619) (lf 1153056760375722092) (lf 14563877013)) (node (lf 516143) (lf 900825483422728222) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1130512369127571492) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1153055654958497812) (lf 3359031) (lf 3359031))) (node (node (lf 15637880997) (lf 7084324422609508073488) (lf 15637880997) (lf 15637880997)) (node (lf 12101532535098123534404) (lf 8264961095818015064110) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449976939) (lf 1130531062973005892) (lf 7449976939) (lf 7449976939)) (node (lf 3424633) (lf 7305739405685070168100) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335443) (lf 734170311808974864) (lf 1153030367264423972) (lf 1335443)) (node (lf 59926403915789) (lf 7527082309176361648144) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 7084369478396991160372) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 1130531064315183192) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017446539126980612) (lf 98960543219742) (lf 1107994367903711280) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 774702704563159064) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 112155958034508) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 9076861010750892507148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136316053) (lf 954862087988478004) (lf 9003074065242245660740) (lf 117110136316053)) (node (lf 516147) (lf 1134990677303279640) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130538755930636302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 9076473705580984451092) (lf 3350935) (lf 3350935))) (node (node (lf 6510092319) (lf 1080980466318344259) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 1135019264605519902) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 7305739397988488773654) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 918823943845543952) (lf 882796790993518630) (lf 13221601413)) (node (lf 26941189349415) (lf 7822284257551779889168) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 864791189785149494) (lf 5302181903) (lf 5302181903)) (node (lf 7449927759) (lf 1099008061853302892) (lf 7449927759) (lf 7449927759))) (node (node (lf 25840603750411) (lf 116553870237726) (lf 140753461166128) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 7379508360984463310872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9298239993616737894484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 6125057700878335901710) (lf 7986913385) (lf 7986913385))) (node (node (lf 84022336846697872777953286) (lf 900825489529700416) (lf 1153049061244076102) (lf 84022336846697872777953286)) (node (lf 1400987) (lf 810743593928343582) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 140754333892628) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 1044916484390125588) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 6420151563962208682000) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7379481350381815316524) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 138003205521456) (lf 7449927751) (lf 7449927751)) (node (lf 3539285) (lf 9076770944255903072278) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208351879) (lf 83567380250648) (lf 8707755006783841157158) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1080943082922950672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932433) (lf 900825483825446976) (lf 7583932433) (lf 7583932433)) (node (lf 62129856913457) (lf 9076464693983683182604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973581) (lf 819749701120606252) (lf 8560262128882793775160) (lf 1140973581)) (node (lf 100617327796375) (lf 9297978751853001097240) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 891797947766325260) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 891790796242944014) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846103) (lf 1080969474624847936) (lf 9076897081329353392216) (lf 48932092846103)) (node (lf 12953559213) (lf 1008905279020367902) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 1130537656955863062) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457325) (lf 8707754996888236507156) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912192639614982) (lf 864770297587548176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457193447558) (lf 918828887218683948) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 1130522266074546232) (lf 1908841) (lf 1908841)) (node (lf 3178857) (lf 9076545771971115532324) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13490135185) (lf 83568655622168) (lf 1071957873766367280) (lf 13490135185)) (node (lf 1466419) (lf 864774695634059288) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1080969471202082880) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 140746883989516) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 3825639449) (lf 918817892102406168) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 210014640652350) (lf 8707754993589701623822) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269907) (lf 112155958018115) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 105558888153118) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 7231862349700968775702) (lf 3522871) (lf 3522871))) (node (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 864786791201767470) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3219847) (lf 9002839860469435924516) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p32097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b863e087a0a5bf1f5c3ac52dd8a1e10ba96dc5d1239e15f432652d98ba21af496bc57d0ca94b5691f87dea5a709140ee52d18afa1a72967c06724094b3633f85ad0b0d4b2e24383b6a59316b4250924c8ca70e8432952c785a24af20a0c39b07a6050416087a487bb170c25e83d285df175c02d83dc85db0bb419882ee815f00cc07980aea46306c491852c58d3a0a2431852bd83664af2062c1b30486077406292c38eaa1cbe3f9872ea583002c0038146a57f001c0a452bd8b7a013c0ef43d787460f5a3f5c1b301f2055c16481df02861cd63ab82c18fd61cd215ec06107b5053e16083290579052e0a7801302954aee07d81228d4b14c4350c4e70ab118c6352856f0d4118b6318856d0c594ae629a87070ab91fbe404875f8fde1d7a95bd2b7161e113458252b788be115c57f52b58e22157a959c5b103a54ac617282dd03f94abe2fc864ca55b022c05552ab8a6a1c42954c37f05cd4a9e07d8148a54b15ac2b6864ca54716a48f052a181f604a294fc08b01a102be04580ae8d771b7438946b78d6e15dc35d529d837607a62ec81e8a53706840c88a8ca3fb0df48fe5295866608ca2b0c1a92529157e2b085030abd4a6640d878d864a1e4c3c6529785aa20543bdc7f90ef54a560d0819115154a4e2b5864ca5230df4326528f834e06840c88a7ea51b022c056528b830202b2944c47b0d0d4a1e04580d29cab039c07680f11ca94a160de820700454a0e4dd819513a14a068c18317024549fe16581dea4fb0df41c6527b847a193a93cc0150b0d49de2e3927587360f428afd15f0d9a1b2c872515fa1f21b448af52738ba6192a938c39b00a60f4a937c285068949b636186c121bd49ae0218124a4d306ec2ea8586a4cf101c2f9526580aa03d2534c243141d28ae5348a2b0d1a288a534c68f0d2229a2931c49524991dae3f9876aa4c3179c0ee925f8ca21f7a92ec7fd0ecd496e91f87b0901f203c40887b8a4b3004c00c80d2a4af373c35f8dd2a4ab081412d5253887e292a69ecde5052e34f2928c48d249f201c3dec7f90f7949361d0840500720f1a925ca452467064c4f646838b0e1b7c341851e845b169c33686ef0c4e08b421692330c51492620185f2a48f29c40c88bb8a48b17948585243900e1fde36b87218e421fda920c399076948fe3fe879ea47b142c28e8430839706c40e5523b834e0684576523980ae021291bc9bb032627128c6c25b0c9d1a064e789c3027a26ea154c5c90be508b6116866d0b4e1bbc31486270e220aa419a91d723061a7a154c6ef0cda1c3c2aa85530e220d7c2d386810862146c06c91d7231a470c10282a88d03169c21386810d3a1a7c24b851f066e460a340c6df0d0108b633685a70dde18a431387110e1e0d7c29992330ab208b4288851301b2475c8c691c305531a7c1548344a46b0e642c783f1076948ce388835f01b2475c8c691c3040a1a7c15882308d031a0428f5231852e164401681cc8f031d443fe8780a45f1a6c37b40b581f60492058c0b1001202d2916c537077610c234cc6990d2a161a915c6ab0df948a61ac86090dd51be68f6873e872f14ec37c412d8dba1bdc37c867f0b4e161a093c127001604b21cac397064e0e52913c043078548962fe8416a44701948fc52218b22072a12ac2e52421023e047825501a1487e2eb867f05ba1ae290ec5370869413e82686c5209d486e36886c720d1486600c81488f0b1fac3c25217874206e40228022a42b08141184d199a36346428f52138b6201141e2479b8fae1e6a3a3c7ff0e8d484633f86b8a41f1734906474f81fa0d1238fc71f0e9d024e0c080928f9b1fac3e643d987460f62906c3a307b5482e2e985db04b948161d19204a41300640a852078bf2192a902c5db07b5480e0dd81e8a40303ec0a3411d822e047401151ff8afa1a7a8fec20504c147ee29b84aaa3f3175c1efc3a307bd47de1d191f58bb60f7a395c7f30e5547ce1b083928e671fac39951f18cfe1a723bac53308611c9e3938774a3df1b7437c47c18ffe1e5a3d7c8110f811c8e39187ae8ebb20143ae47c98fb21f228f6c7210f8947ae3cd87d70e9947a61af91bca3cf1e5c3ff87e0a3cb060406951e38d1e0d5437451e18bf218a28efc7730ff2201a8eec20504b9476e2e585f2a3b315ac35a51d78aee15f432551d58ad615b432551d38a92463a8e8c7251015473e2e886b4a3530d5c8d451cd949606445c451cb8e0247268c38800a38f204c40191b4a38b152431a86fca3870d7c1c651b586a646d28e0c35f062e0e328c0c313230146fe0de81bf068946f61028236a377105428f51b9865609728dbc6dd06ce189437d51b58a5e1a3c3744737900a1cda8d9c1cf06c608c23b8c8050ee146c61d283a70a3d46be14082a2a35b13342398490a35701941ed51a98a5e181437551a79496030c4f051a5834e064c4f051a385020b528d0c52f0dd1467e2d085f28ca716b41e346518ffa1d4206cc6510aea194a06bc0d7002203628cec81b070e1e463938790a33718dc35686fea33318d42a486ad0df9465e381919584a2205c3b1c7ef0ec5464e31b91918a9a1c0a8c7c6350e0546361be87108ec320443b0518b81f6008a401c80510051cf6408873ca31320643a0c7d90e81461e408880ea30b0ca41745183862246061ae838c8e730d8c11947258e4a1ce28bfc413085d) (ReplayFast.packedGroup 6 0x2b0a215c3850f2635b46b58fe31fe615ac1e29263084a10ac2a9851e90231ff41798810a70b0bcc0fe87fd07b23f947ea8ec7070a090c02592a71e4e05849c4865727094e260258fe504864e242288441262e40642da938ba3aa17ca9c4cfe5161e19843339019202e4e1e2e49206a70b09ec3b3865124360762904c2f303fa1ff402b808502e205a496685a3078a106490483e910233f9c7648385087e2042904c7fd1fca3f547638f27070a090c02581831cd61f1480b866704f64c5c3b487670ace158c3f386510c16076410682c3241202aa9c1c3c70b5a3b3a9c0d381149610fc76486d11d954e0680986d120294dfe9bb8a4b26f610fc9becead0306394a9bdce6b26f3060c793532fa6864cba9bbc0e701da394a9a1c43f087a3b32997cec72032039c2208a4aa6530224126932381924b0c0ee53058ffe404c1f59020a5d71ea43ad81dca5cb199c98b52cda59a404c1f19004a59b0fbc1f49002a59711b4936c54f09e949267f38f231d823fa402686630b7649d47f587a10f8a1f047f1858f005e4cbc9ac522f9fca19a480a522b85e6404c7f290151e4e19a41f890032592053c80d922185362b2a3c9c3850f263f8a90dc2c30295413e5758193151520467f381fd1fae483c121804b2026171c98b81dd0cce1d543ac90230e5e1e9c064927501120f8c73687c5200920163f486448fff0fd41f490148ffb039c0788ec08ff3014c975414180a20502062c04b01890f462de83d08fe7162c9a147f18b7e4b923eec053264508b62fc822c8f2f486c827406380c61e5a3ecc3a125991f5e029930487bb0e6c1ee47d580a64ca23e9c6bf24d906c60d892208fa31b7491747cf8a8a48aa3c9c5a3249107260d881c8838f06c40e341cd836207321d9c39907650ee61cc83b883b306cc0ec43d387360f4a0eec1b303b9076e0d981da87ab0e6c1ea478f87e64b2a3bfc7930efd1cee3c9873a8f171f643c5476d8f1e1db2398c78f0e611c763eb871c8f4f1f5c3d347738ff21dca3c4c8050f111c6e402871a8f5b20443d6477790221dda208c7f308211ed63f987b48e531ffc39447178ffa1c5a33ec7f10cf915a63ee85688a031f4c28047ad8f9e14023c5c7d50a011e263e8850088231eb420843258f160c9238dc7890649001638d80048e331c6400247178e2e001238ec71d00094dd62be8628a6e7171c029843f24e94cae026932aa5e7014c97942bd87460af2959c1b925654a2636f9288a4ef014c93b5225874a48921cbc6dd072d489e1d09226a3870df48e1408f80be023a081c17f02051a1e36f8686882f0e9420b41d38372074a1e1c3a107850f261d083c88bff1b842ff46f78dba1bda37ac6dd0de91bce36e86f2851f06fc14746fb8dba1bea9b8c35b23410f161d083c487830e841e0536f8bae46aa909c3a1242546de29d91b6a6db01340298ebea6d70ce419982e88e5b195c325423b8e5a1e5211ac235065608ea9b4c3fb24194d9e1ff936580b60f62965c02f25954d8e00c80aaa6c30ffc9afc05b2607174c906526187fe0bbe1d182ee8f8b16a4981479f8ed609ea063c189018d1e5e07d87968eb71e3c3ad479785ca0532244c4150869120e2e886b287a306cc122865f24c10ede92f85e6876b00bc1cd87e10fbe1ffc3fe87970f3e0ed41db83d307a212242418543081e14043e284c2a5ab4b542f347bb900a1eea9aec6ef0d3d4b2e1cc858f25954d561cd9354a6b7176416d9210a6b30e641db41df8366077a972c1b326560934972535789664af20f4c06303760b940f452fb8b4e4bea9aac4b707a54b4e0d992d2a6a7128c0bc84f2a6a314043e2c7c50ff21f4a9a7c5bd25d94d3603083dea697163c2db865f0bcd4d2616e86b68ea31ff43a892bca60319fc2d69300a68f19fc9a2c5d90d6547d61d1806723e94d0e33285e6a683129457d84f70e0e18c21fec06507f94cfe24c851ea3570e8c8d547eb809e1faa99ec53709594cee2e683d68fcf1ffc3f3472d8ffa1cb23f4c7f30fd14ce692e827882e705cc98653378032036a99ac20d01554c5e0d99316a667128427947ed8c8a1d6c3c787eca5e3168c978532180a64c82998c38504f54bc625192f08f0f20443c38324a5db06cc976532f890213ca991c4b726454cb62cf85f90cd618aa995c5bf088649d2991c39b0b8e4c8c994c2c925e54c9e0bb8035010912ce16186b687b70e8c2e6840107b512be257850509654b8e02992e2a64b0d7c11843c787420f1a991d2df07a54c86979931f8586053298ed27501921cbc3d1531b945a4c3c1c28a38a6332b44987838515c14c5e0ee827b24bb49743a853158b964bda989c32b04b54c462b786b2a61f0dec173832907194c0e1d0803f26054c3616e814aa5c74b8c96f927f836649fa985c47d0a3d4c262bc857b00454c1e11e80d4a60b0e6c16883dd25e64b7e96f87a6a60710b41e242e38856109428f42e185c20b8c1a247db8ffe1f6c2b45301894e0acc351527f8b8a49fa0b5c16b2401193e33585c90c9d4bc61d092f0a5ff19ac32752fda5a2189a97dc67f0dde1a7297cc1b30b8a0b440ef43fd8b9a0e8c1fe83daa5ef19fc35952f5870a0c0a978c04325e14bce0d985c703bd4bc620183c6a5df128c05a52ed84860772975c1b30b8e077c974c2c30d714b9e11e80daa5cb1e9c96f81dca5c70e6c2e184b507a5)) (q (ReplayFast.packedGroup 6 0x4f464f2844f13d54ede176814f27724eec9e093b7087e28c29e7c005019201f49e753c19cd63c9c80c901b01c611049e053cfa41e4de49bb8189279b2794228844f088210fc4f689eb203219bc2af53cb9fee0fa47fc53799f060fa47c0400581924de402d8059000a4e929e4cecb272e05ec9648ec30d9a3b3a9e3d015205e3cac21f829b16b14f169df83eb1afa35ec28f53bf9aea35dc28f40279f0a0fac7c04005a60a05ec9d3817702a64efc1cd83eb009a3e147378fd91e560b2407c81890112009c0d9813f058200129e1c1891f094de603e937907960fac98293a502ee05ec964843f26ee3cac9d3814f205e4f0614d8a20a6f30f649828e6b02ee4de29dfd305202a4e9c96493bd8d9a406a9ddc1891ef14ee60c48f7ca76f0b241658f8aa6ff077c38e8758a66749042b192748193015c064800b02924edc02b9333241e032401a803326fd4ede02b9333241e032401c800b259a05c40a453b59d8e0f8c76253b38b8e4b0a9d8c1831d594e8e38b8794a6ff01cc9bf5333819200cc01c802500ae4ccc9c893a31d963b1c7298ec50b764e143e087e1275219a476053a3a722015c06480390066002c03c814d266601d401a93a3087e292c07480e31cc94e8e7358f2701c6271c0858a1d060e0a1415b8ff706ba0c0451c539180ae0f629c0d1e72751497e92f93a8a6670f641e7d381202a0fc4801419f87ea0fbc80340c980ae0f3c1ec819f03e607ec7f08fd11d863fdc07485c70096090c21f81dd24564b0c3aa83e30e5e1ed47fa80c90b4602241e28e67083210b47fe866727624c5a0cfc057079e0f6499993a3010a03d40cf939103de3b0c21f8ff6a7230f64924843f26863b0476586690b764ecc27a84f309023b4c9538ec5276a4e42769c4f30a62340467f8495244a147c2a98ed2a44b02342129224a76b4ea42c7802f0fc21f049ac53b39d924ed47648af7096a4ecc7685249a02a3b1c7ea8fe5245e16f49a786510fbe179c9d4858b20061f1480b419f80ae0f649d1808501ba067c0f78ec31ff63fdc7f0804d0cd216ec93a87a3247e1ed43ef84690bce4ea420c8589078a3fd20cfc3d903fa067c9db92eb249249b49d55249a5d63f3c96f82c302d649b492453b795e64ed60b192a72721067e80a8ec71faa3f9491785bd0096090c9d592c3033e4c5a9d1c16f1d863fdc21f807d01ce292a999c05707b20f3c9828171010a4e9c0f780dd07b203d49d083d9274a4c149d1843f202a0fc4801933320361afc80e93b3a5621ada9d1c3d9273e4e949d183eb009a3f642e382432586064c98b53a3a7464c129d8c19f08d54ebe161816aa6533b047e78fed1cca012c99453aba7563b2c7638ebf0cd24e6493b53aba75611b43d88651247e4ebc80a92771fb14ebe9a78fd526da4eb62dd9274a69f012c9a753aba45e19a47ec921b25bd49267e78fe524ee49249cc53a98b1e179a9d3cffb07d63fda9d2cecb07d63b1a9d1d01507e2400c999817320361afc80e53a1a73e48bc33487ff07c61f14803539f9fca0fac7f4539d9d960fc4762539b8b7619a493a9399a4b611b29cbcec907ea3b2a961c04b0486077496180caa72b19a4330902ca5bf49dc96f92f2a72709ec92e81d8a7134b0c0ec5385883a48d29c0c3eb07c6401a975d36d1d923f9c7eb922b8b8e090c815d2eb24ed31be20c841d083e400c80b8c5f8b520f123ffc6690cce40aa277c3c5096110ae9a18ec7088240621e7c05707b20bcc1e781f3085613bc637922b09ea4a9c62f843f1d823b2c75683850cd21ffa62fc2f315e605847918f2b070a19a462f9221191d48ae1ec82f31fca48bc1c284f5254e3c9c3ffc1610ffd31be1ec82f318de48ac953938115e610fc7608ecb070a19a43ff538182ce0584794522ba45610fc764855102ce2be2915caf3034a3232637c2f31fca48bc80983850aa2059c57c87ff95c2488457d44ef8ffa05c403e938088570f3c0f9805707b24c140b8842b07d60f8c7659007087e4b24977902f05e63cac0a781610f2510ae02b83d9260a05c43ff82f31fca40541c283f120064b2480d842b254e3c9c0a78161053648ac9108abc8857406c17984ef09463c9c0a7816105362b0c2278ac8879f0bcc02b81fd079e31bc03e9385271213d4953939102c22bcc9a1843f0b923b041c2842b15c14e469b68f231d5a3c849c5d3730b8e090c975538985e607f4408855102ce2be45798af70abe4d0c21f84b50cde172476891d70d654e161ec82f31fca3b1c1c2938909ea4a9c793816127094e267f2838505e6404c2a8816715f24e165798ae10882488480c932fa3aa0aa2637c3cf05e607f43fe805707b202145258a4d02e24cbc637843f10223b042a884b5070a293c7688a39244248268eb848298df17241798fe520260e142a88a39149e10ae910938a879f0bcc0fe87fd00ae0f64904807d01ea4e149b683e9102213d4953842b0cae48841e78ec11d5a0e140b08ae5079a2ba21e7c3e3087e4e241c28ae518de05841e78f21271f090c98b52218e1a0e52215c3e326da1ff4179842b27223b047568ec502c24b249c7814f1d9e1144910539187c60bcc21f9389271e05847908f250b8e090c3e293170cce3cb29c7cb0f15ca2c2c22c8661072a1c2c57f8b1101521f3c54d938d9026200c8d4538985e63c8c7f181612592053c7f787938536) (ReplayFast.packedGroup 6 0x492457981fd171a04e496f8b671fb23f3c18585bb0cd22ddc93a81ad273111ae7c0843f1e510f3e16192de818f3f9c25c8ff0804f009c0638ebf00b248140f993a4818f03240138eb3000a031c1e7933b276a4bc475692c91d9e3b1c2e381fb1d86053c0ab829b0fd60f3456143cfa74a3b2c9ce82ef25923b4435f8ece804f11ac0f9846b00b24814063800501920f3c01c808503de48149cf93a7004e03d40ad8189070a4e8427a8a8d244229fa39ac03909cb168c1e2446b902207ec9b280c7000a0324073873501ea1394024846b08a210fc7fb8fd51fca0b241218385272511ae0649365102207ec00280c701ce1cd407a84e508d63f547e883e302b63f4c96492f11fba053c3c98f2088d7204407381fb26ca03242358ff71fc24ee49d9446b81924d9440881fb000a031c073873501ea139403a82c90092039c0c4846b1e22090c7f283e31fc53c469c480ca88d706240ad82c90092039c2d192f10f8a0f1420c846b0b8e1f5496187571e460b0407c813e89cb039c7c08f7d09ca3de47bd804d0b8e1f14121838525ca3e1a39acf1103f61cd47ea8fd1087e1d0a39acf1103f61cd421f8ff71fca0b240ad838513864c3c4e247359e2207ec39a80390b46407c1e287c508323e24235c0491fca49b480b81890486199c23547358e861cd280fc1fb25e24dec7c4c5c70e863f849dc92c29e2307ec7be84e51ef64b2497880e91e223e240a781611381394e287855c90234d9440880c70192009c0028e53273e03a464683cf01ea0624961843f2032489480f84f509e6154c29884952789394e9cf83cf007202140088049048632340ee87550ed603a40c492c3018a114421f808904f24cd47354c8d8b7a171c80a48119faa0fac7ec474382b6039c4e5473184864c8a0d7c0e92585031e0d780c7272e3b2499d83e91d8d06be02c920503e64c12063c1af26ca031a235c0cb08d61cc43db41af819200149b293cb26f2039c0c48c8d1ca601ac0d783e9102106be1c2818901ce056c02493b71faa06bc16482430e8619440ec4c8da6f2056c4dd400580fa0012616c19518590016966817b191a3b0c064800525c207cc76586c71da2176435986cd0cfe3b3a970c17b1d863acc75f82c91d821ff498d52cda6ca323476380c91d663b2425b800500fa1ff45264e61809a39847bc52538b120f127c1cf831efa1b447c24c8da6ca0014064807d19193ca67bc804b1f0239869158f7a991b39840c48c8c9cc33e040739252991b039c4f0419f85924b7a002c0c9000a4d941e781f326ca01f40cf47359fee0f8c7fa419f89ca4ed40cf818901ce05ec0bb81530092279421f8f271fee3f5407c82c91fca04fc121873503b11e9633785f2800b001401987a51cc24e9476385a307d20f1c76484e902ee05ec9648ead1d863b3c0a7829b1e524d0c6464f299d86168c2e485f31d821ff403e866f070a0e5450d4e6180b6483c9e44e539fce0fa47f24bf3981a04f45f94c2b946e04f453647a5a6ca1e940bb807d01924de40c480e7279a4c123d2d365000a00cc06487a502f64b2461585a3078e13a47294c8d986611846464e539ca601f40c480e727a1394e0a78f811f12039c21f8c8d80fa2882615c7a5259203249b2817b029e4e9c0138189185531be51082fd147930ae9e383eb277925be14581028f4b4d94064817d018f07ec9824005818e05dc9be80c9000a031c0bb87a526ca4f3c9eb93d88f4b4d949bd83e31cd2060c79244e59f020f8c7bf40c7800a03240cf80c71ca63b147598ec909ca3b1c02884b712de3b2c0cf87a492df00ac2dd938525c20f4a272c05b241e4f0476540c7818e4cec002819f019213948098f83087e4f62272d377018e4cec002819f019213940c487cd80fa2782272ce611f023dfc2a8843f083a323464384678a6610c411dc50f0ab1031e9b28005033e03249bb823b0092139401a87cd087e119c06347cda006405473593b718de00ac9c287990f6a48bc23744e5819200140cf936526ee08ec02484e5202640148108e6d1e520e6c21f802b270a022407c896f274513969bd8467887e12dc645423b9cc23e0c7c28f811efe154421f841d00564e1423387b50f31031e80290211cda031c015823b2709067e966805b241e067c80283f1204100166158e532762032461580051d92139476587a59d920324759933b1d8e12dc9bb80f514991396759803902a64f047638051096e16ec1e987a50f9a154427286cb09024e0a9e0c2ef0d8a3b42615c00518564cec9e0817727a94f0661581fb000a30ac9bb8039267603240be9329278210fc9e953c1a0263fdc367901a985700140649365278205dc0bd92c9029e4dec21f8c2b1f124f660c48b889f133c447be829b1f114f3e9e78e60a7834d9400293c102ea4f569ea93d7887e4dea9ead37727a703d452553cf83063c42063ce6d1f06022406353c1a6ee4d9400280f5149610fc80a901327771b447fb53b78aa2404a80cc441087e4062994c4a70ca5001600293291ca64cec76383e91d924ec60bb93b0a65301bc00281f3000a483c01c85a3078e0f1429b83a101924f3c0bb817b2592498c27480f526ee4ca42e485f30cd610d42fe841527a6161c011828d02054ca60a7937701ea4f449dc93bb276e4f0402585c70b9610fc2f993291442195c12182fd262d4f4e421844f1095))) (q (q (ReplayFast.packedGroup 6 0xac20e84690f661ec43e0923f2665191625b87308beb19a432e8fec8b870a1415b420b8416161a2b2c1030045018e01381ef00c508b63638ff080c7039c52e804d087e009c00283e103e602040418ebf0bea10143ec85651ff61d0c03190310b861b0c93a902f0f461ed4322846d1e2240cc11687fe8c8b153c27884a51d991596026843f0b7619a493a87a3247e1fa43ef93a90bce3fd42b2858d0d8e1914806900f1022402a3eccfe91fc63f842dd86c70d9a49d4794923f1f1117d6026843f079606ec1f0840b1ff240847f386c70d9a16ec3349029204e49d42ec87d910221e8c2fa90250fd2191275fc005010602040138a5d009a10fc1f08f871d924e6c75f4645848e1912788c43f205a4e549cc932a9d9f129c1e447438e863e12031c0631d9b3cac0b089ca9d9307cc0f7808101063fec073816713953b162ba862694bb009c0028a5d1d8a3b240f78ff70d8e1b3480e934720353b26013800507fe176c76481ef1ff13b2636386cd20524bdc8134a5d804e297475681f32029297601385df1d5a07bc52e40cb8092032a762cec5202a10248094ec587fe10048104ebf8da207bc7f04eada3ea009a737c385271d032e0c480ca833f1b1c366819f1da129769dd90148ea3106c91a473182be273a35cc4b714b917ae5d1813318a111ae29a86f2879f0acc254416b86fa0e42062c5d307bd009e00283e10102009c20484010be217ac0fd80c51d7e3f447e78fd51fae1b3c36480e9087e3f747ef88111fb6198452f40c5818a3b0c7648ec70d9e1b247678ed10cfe204435c9343079d031602580c520264e2c7f340c5818a0ed47fb86cf0d92406c98a8f80818b3f947f092e30d9e3e0c7c04027800a01c4041808100f60f840fe816b1d963f647f480e904860ed480a83ff07f6009c062846b0b8a40c435b8ecb00960b0c9e18f1088d73f641da9015004e4f0c0d740c5818a17149a49030818b4084074804b0e6202240a492a71cde040406284dd09c2135c5318a6b0a6212aa1dac04b271505ae0fe800501060f840b583b51d7e3b0402785bd0cd211ac76387d71da21d4476484051d8a4ea43ef865126ad1d4676384cb0d9612dc2058ecf26022044756934302b22c2a235c3e107fe0fec7648ec50d8a1b2c2c78ed11d9e0f444088ecc876b00140fe816b010602041f08049076a11ac7e78fd501d219a421f85bb24ea1e8c91f87b50fbe11b49d48fd3080a4bac25b84e1139d11ae002808301020f842de846b0ea24d3c33487590ca21e9c3ef93732752404c20290028ea30f847f2843f0fae4b7c2598f8088d70f8426586c50d96102c7c08f8301d24d3c3ac87a726e6406c98088111e4e40640ac89ca876b0f841ff83fb076a3f5c36286cb1fbe3f742eb92f6876b16f47bf85bd0d8a1b2c79483b5269e19443ef93a90bce403c80690110b12162c2eb92110cfe4024183935c876b16f47f18ff11fde4ea42eb92110fbe0b0c3a8416b83fa001403883e11e4211ac7598ebf1d823b1c2de866926da3de476484051d8a163c9d487df0ca248fc97983d305861abc0b583b51d593de636293491da111ae00281fd1e42020c04083e108d63de47e78fd501d219a421f804d0b7649d49d5923f0fbe4ea47e9840525d63e1e27084d1139d3de604183e10b7a3de47c3843f245e3f94809934f080a19448018f898fbe4ea27c3c3e101063de4025921b0b7a0f840ef92df0ca248bc80987df080a4ea48014f798d8a3de40a54f8380963f947f787f110223fb27c0c04b203a4e2c7f84f7985864ac480e843f25bd3c8603883e107fe0fec7bc8f211d663b2436286cb1da2487c7674f799ef23f5c36286cb1fbe487c7ee4f218b7a3c847bfcfe7200a3df69a7866924bd3c862de804b0d8a1b2c790858f1e52179c3f087df0f8219443c7934f03be3c8c9d78f7a9e5319743348fed1fe220447f74f219efe403c90f900c835b057c16684b915b1067e4088ece819314cc21740c5a00e408400c80fb02023cac24389cd095614dc056402788820f7c2e9902c800b03240028027018a067c7598059240a3b1c0f981ef1d963b0433481ac8fd7179c9d4858d0da23b1476792c91d9106b67608ec302b60e1457b8afb15c212dc91084f51d91067e06281f30192001401380c5033e016490281ef035a1faa769c11902051fae3f58ff69cc300ac9c248118cfe120a0cfcf8500b248147c085bb009a10fc93a87a30f6a07bc7c18f7b01d219a496540c5804e001406480c5033e07ec75f8eb31d860b24760815b263106b621f81ad15e520162cc9358833f00140648027018a07ec402843f1cc2067c0fd8fd102b62bca0cfc04d2456067c7f0480583f64cec7fb8f810fd706240ad8a80835b322c09a8b88818b031475f81fd1d963b0433485bd01923acc0278027000a1ff40d693651d8e4d0c3f5815502ba3ab476493531d8a4ea43ef8651247e4af409c83d28fd73acc3fe8ecb1d821e4c07a86690b7a013c57b84b71d9213d47698ec515024ea409e87df0ca2077a3c9c9c7149a04d44f041ad8cd216f47598a4b00ea01ac0d68ec724ee1e8c91f87b50fbe11a49d485e70832494c76241ad8b7a013c17793031da23b34963824507a21d542b28804818b4d940138005019211ac07381ad087e40547ea92491fca16f40c48e6b011203120d6c0e708d6012452580f50312) (ReplayFast.packedGroup 6 0xed4108414381f203748ac90b907ea19a423687b10ca24d3c0a140499e1202d407c80dd22b201242a8875b0f0645943d293d907d23c423d2c43f1e211e0e07c80dd016a3c2402491590aa21d6c0c490b907ea1ccc8a2805b17121104794475ba1720f841fd8407228a4594399c43f2735158e8ac9145096e0fa45ec43db9e422a5a05ac0f900fa02d2163c5310956071e2868558816b02d47e3915902ba44848ac83ef016a3f1c07c812901e63c240c48081150104a689081c121723a7c11a8433042e107454c40b5a24203e48ac90b900ae04a405a8e9f01e63c241f781c721ea0e140b382c70f06158c7b7816907b5158e018859d0ffa0a5c3ce871f03990f6e95d920105220b0c18142c7806216743e087470ffa4d640e68f6f09020a4439992a0838f44848ac83ef038e07bc83541c7a17210e40afc1fb22c902d685c8129006216748ac821703961d343cd815f0ffa4d647b7848102d202d20afc3ef22b104a603a80f9a2b242e40af91450c8a40dc07c8025007200d401991211ede3a7c1f28487042e3df207cd15902be45141f4915901f2057c8a2864507b6459481b8057217204a42b1859d0b3644848b984070eb64ca40f98f6f20d600b402982c7038e1d1432892ed1e12060c3f4808b1d3d0b1e10b8e9f076a4a1c784412987b6459481b87a50f5204a489080fb00623dbc3fe879d0e3e073414b82c68f4b0f6c8b2903721720a443d2816902de3dbc0a7802d0b4207343a2874d0ca21e6c8bb87fd2242101c0f9874b20d645bc02985c725a51ff624393588f4b015c85c808503e6101c8359121076a00c478481cd0ffa1d12094c0570f4a1d4c3d49121006204a43ce871f039a1ccc0f9932120d51cce0b4816f0e651ea685c84070eb603c450e47a580ae1f043a381292242101c3ad8085039a05a40168f6e825300c49ac8481090e3dbc0b481288eb7015c203808503f605a4399d0f5052e3dba1edd03714ba05bc2c883ed0b76015c85c81ef20d619a41da83db0bcd1916399915887b73c243fe87de82bf03e402b91592172057c0128039006e00d40199121206e3dbc74f8487042e0f6c10b875b07e63df21edc3e11ef9057e07c915902be3c241d180572172191483583db07c20fec200912122ca163c2de86690bce127c3f08e9f0f82022c75f878f206e3dbc0dc918a8eb7483c8b2464580ae176c90681ef21ea1004760415f81f2456405b83db080245940af814287b7015c042816f21ea050476043d38096090c2de93168283015c90740f98282451402d80f907b645920a1c14320d503e60a0914500b603e4764936502bf0f8475640cb81ca032a0a0c0f9028245620a1c1ef14b905067e38ec71e1103e60af8e9f1f8e456407c814120d607bc0f98ecc82830f843999037028245141fd84012242459475985bd1d7d0506027808b00aa12dc2e383d30f521d6c3ec40f9a2b23f1c0af8e9f0e6640dc02a8033217202140a9814321ea07bc0fd831702ea41ac8b28f6f009e16f42c880f90c8a45141f684b7149a31840cd81408c8b0fd41e88f2882870154019808502a6022c7e386d10d9e45948b9917703e61684835804f059219143ab875905821e9c3a5916f0b82050c3d2920d22891e9625b83e907a5050e2bc857b0b9a008c8a280f7096e050a3a5c5c90f49191698381d8842307cc835415f9f8e45641088f0902be1914399c1f503f23b32322c64500aa025485c9037046a00a410b89f907de448401c80850e6643d40ba883c8e67054c01c873326521b3c8b9473385e640dc7b780f9052e27cc0e3814f0e9616b439983c70902044a7bec59d039647ac9ac464581d642e20afd159217203ac04183e11f8e42e4322906b02be43d40fa81fb206e459401482170b2216f40d887470fc23cae33485e682bf0bcc0af82c905da270a322c095217207bc0f590f5206e08d40af82171379084610880830c8920f60c18f6e8c8b084485c80e101123f1c02491590c8a451425b815d139d191604a83fb080244848b28433073200ac20e8e61107a278c4e4879502621c5a108d0b901c208448ac8645149a135c4e346459f8e4d948a283ed0c8a4594163c1fb21e9084685c80e1012a3f1c8ac81831ede00d40ba90f5070a06244f089df0422086e1af838d066608da108d0b901c23f1c0c4838513be3cac81b89d7043608441639181256607e489083f322c90b1e1b5837d06f627644ee8247058e3de694c86fe9e57038404a81c1042e08d44eb4ead87f63ab2794d30322dd3c861fa83e922ca3c4699d91449da30fac1f1916525e24482766ca5d22c93b2e02d83da9d9347dc8354ec781ce10fc35c4ec38e661d2a760c6d122c93afe01885910bce1f843e087472482072c20c820d015d3ace33490b89d5b448478484392171297636890f4887316f47be44338866141c21c47fd8ca21fa49798019263d1fae2e38053048a10f481547e98b8e014c32887d9a60e07723d9c61d0ce91e8e12c85d52405127e9c08e6084ab11fc3428102833f127c99f40058ffa0012031c05126a9009e2ec8254800b018c01380051d5a3b1c3d18eb300a20f840f981ef1d963b0c76085bb0cd21fac3ef923f24ea067c9a147a380c63ab47638027000a0f840f981ef1d963b0c76085bb0cd20e143f587e30ed609ec11e81e90d8e3b423a1c30d07191cc61bd838e88d3)) (q (ReplayFast.packedGroup 6 0x30a611d8434943b025440988030e6e0d7c1c6833122b230a4054835b03224dc48da852f030e1a2485c8a1ca2b314ac301914586b61baa890c11f057530a6401873726e246d41ad852f030e1a2461490b9820a0aea81bc05f00453b2631b8635180d271e2b78ec88287063c819818f206e2bec1af83790a9a06444e390b902860e4c1ca8f8506f62aac56880d90e0642fc40a877b10260bcc18886ad157e0a041a9871b15e308fc1694143a1721c2c57e835b0a5e1c0c4098803236a4dc43758abf0d1a18043018af515e214c4054843501ea050c20a90f580aa036a85cc63515e540de0c79037206541ae30d91eea06f0d7c386839306f62b44356814b0d6e2bdc09e8fcca05f1a348175033832a2be2817c6ad1fae3df2816c61d015208da815c52723c540a635682d4a04b4094813c1a303262a02812cae1031e2dda810cb910c062e1a80fc763049d3e1e35882811f0d406e1bb8379168940661b08f84a01f190c381500d85020d5434791e30216402e8ef82a2a00b204c40191e29ff70afc19c82329ff34a541c64ff7812a061a7fad1c926e13f7e293868d0dd13f7634693709fb7063c5d74fd9a3921ba27ebc6d71fa31c8440a4fc788e61c147c4c78b10313e1e94c87049f0b0df41c94f8389a644ca24bc4970a3d3e0635887009eff15247bec373054b1ab4380421384260a927b7c50d09513cae1a88525013a3ca608881868ab714c42ad4f21862e0e52788c7c910313c2678181891f713b4620b851e9d9b12b4254804318bd3b262be86269d8f129431842eb86f20634380812f0d4e0baa761c1e104b53b061bd830d07213afe2ce8a5c9d6705a49534e9f939626fc06189ba98c301748c54bd98b8e07725e6c34501fa0a3a3d1c05f0f4520f602e933702a120162de85911e551ec603093028917122c40247a9807e0f0a3adc59114b91cbe2d880450791032e06581cc87f30fe490645b78946489a2b1c5b70cba10f4759443980864ca20afc5c125a504a614c859b0399044e14282ea81973b0c08940498092032c9b391448197032c87a81290b76057a094c0cb21ea057c85c875b0252016402a906b1e124d3c32887df02ad04a609480330092032c87a817b217210e404281ef01e641ac78483eb076910e63ad8129009242e41f084052242055c2b187df20d6194402983b503ba3c2411e83fd81e64a7a0abc66907d6179a094ce9f019643d485c81f503f607bc81b916520d6164410b85bd14ba1d243a3876b0fc219a407785e704f20f841f5824517b1032e02490b90872102409480cb1d3e03bc0fc8157206e08d47e3821707fa1e044fc914500720f8c8904157825e42e40658e9f01de04a421c82f303f207cc81b823520d60bb410b82c913e9032e09480cb009210e420482f3006607cc83581f90f023f1c17682c90e5e448496485a325e249348b98f6f029e13a414d815715751e060b892388e5f10e40fc903700621674094804903e641ac63082f3217204bc164878305da1d4c3a387a9039a3dbc17f817701e2270a094c439217207e40f9807d206e41ac3978f0901e63a7c11a8217070a1e048908433025210745e882fb05fe2f245e687a586f6460a3c0c43900924bc441e472f81ba012421c840918c242e43d2804b048606bc1c28189262e3f1c3d883fd0b464514890830387c60ed2065c439009210241818f090f4a42e463081f320d6012c12192ed0eaa1cbc06584f48607012421c840918c242e402a8ebf006603cc0f98085264e07e4835815302e23dbc1c290371f8e0a5c16487830f020c0a75fce9f00aa012421c84092172483c8a28ebf03f201f481b84f7042e00a4240883d25e23b447be9120907b20f474f4ebfa1723a7c07780490872102475f81f921723a7c0779037046a085c4fc844f14013afe024843908124c9c7b7920f228a0bcc52583e322424b248b981f90536053c51040cb809242e40b880cb1f8d3ace96a92749d5b49048f385e68873459402486cd22e64b2489090b918c219a41f893a9093e1f7c74f8ead07fe45142b1906b08723c24322c05501e6022c3f4456387e242e4334849f1d3e4ea43ef923f0c8a49d402685629d5b3ab481b8eb303d641aa759d0b900921b348b992c9224231841f88669093e3a7c01993a90fbe194421c87831e123f1c02a80f302e20212756cc61217201243669173259244841f8866927521f843a391770eb648c401881cd1ede0a4417f8177268131860248c6122ca16dc2dd916f26c24512630c049081207cc83585c70b822f668a2935f22dd2976014821703951ec60248409217219848b7874b22ed1ea6017829703991e0e02782c903bd1d6e024858f0b1a448496491728c8b42e433485bb087e158e7848ebf03d640da236c7bd0a01084690685d30ce9050e1b191bc81f302a421940498092191481b40b586fa460a024c0f922b242e40e080b5009203cc74f82350052085c0a1914507d2084420391650b2219a40d885bb07b71d1c3f085e68423456407c8049016a03cc0e0823521723a7c10b814300aa158c7e3807d07b6058c9538f6e828701541fd9303241e42e48b7866122ca19d41fa8bdc809301247e38f09016a45642a880570286012c026906b228a176c9b4414380ae03e406e875b028610fc2208f292289050e07c80dd0eb6015c8ac90b902864594907914507d2) (ReplayFast.packedGroup 6 0x1c9e3558473081e14947c48700820f041c0a18727145a293a579c53515e52bee31981d514a70df412e4a518a42478a527c317149e2f749108afa949f0c5c5278a5114a61c5c623835d1859311e18b85e1071a0cc41b58c2d06ae311c0ca854d0d5a326c380881310063f7c6244a5394a2324a527ca4f14a33c84386819100fa2942527c195062e326438b8c9b06f215348da8801230e1c043558c94945b050c7648a4f02861c9c7648a2d14a6041c0a18ec9203646a44009187231e4732529ca5320430d843858ec0945b050c7649021032228b2810d0210c6a3b248e64a538322294a810c10702863b24810906aa3230d848f7506ba0362e3440988030322282c1be91a914a640ce1b0870b072540860a18ec920422afc0c88a4ca043050c76480b9234d406e0c889f8957f15341bc86b1157d3b2603e872697b70d74189839097270c5c93e4b8fa0d6201a5c6c37923212e2e274855e96ef1c3c1ca4afd86ea464a57dc19517b52bde1be91808e770d5c79586930e7620349834af38e1647ba54bc52b0dd51d96356828125321c0214fc20f053d1c9e3938143020e1d940c78a9715ee2bf48d48801230e463c5794af786f20d843858f8515e63b2455591d3040209ac06191948ec30d741c8472782861c9c0c78afa8e4f050c3b2922105e61c342af84cb0ec20d841ae8727031e2bdc57e868f16cf1aac597d24326e12b4636b8fd10e011d860a18f8507260dec3b0818f0a9a0de45798af715561ab40618643157f04f438287cda31206323b2c18f20651d860c78ad08e4f063c55f43258ef60c9222ec7410ec9050e8108b7702862e4422e82f30e4e1d84540472788ba0bcc0a18b9120422ddc3e6872688bb050c5c8902116ee11745408b2f0f9a2e3a597d305150111760a18b9120422ddc22e8761834a1c9e9108b8e88bb40845bb92eb20422ddc3b08107165e11745c983590d5a4c64085868f05021c9a3b0c4d71719050e0838b2f08ba2e4c8108b7702861d8498c4b45902a201c7be84f90dd51d86179860506b21a3c37388070ee60c5c1858a8116ce042c8d7414388ba2e4c0838b2f20422ddc0a1838d06fa0dec5b3938d0d5a2d120a1c107165e11745c991a910021d848c383270652050c5b38b8b05d21a9c8e28b88968b2d1480d86370dfd2e2e0ea81e1168a406c100826b23492e1e0f0825c8287041c597845d172646a4400918706e6050a22ec107165e0d5c22e47178e120e5222ed02116ee117438587168f9b06a43e64b5786260e5222ec45d20422ddc1b0853b0dee1a245c38b452636406c8108b77072a40845bb82f3062e0c441858a8116ae2d9c35682810dfe204c40a87710e420a8c0b186d6970f40645bb445da0422e1c22e881317162e3c5bb870b06c2080c5b383730d5a0e4c1be8b450dfe4c6e3218b88a34b18dc1274b8b88ba204c8108b77034a2a041b085e125be2d9a22ed02116ee2e2c3858709171e11745c84b8ba0422ddc1ca831715022e2c29a81a5171d2e2e0838b2f20422ddc5c58b8f20422ddc1ca8317034a2a025c5c73706c21c2c04e852d030e0e5418b8a81021604345ab87d11715408681091a4a60f182429586eca453461c8e951e78a5648a2813c323041e0a82810c07d204d1fee23984cd0985041e083838120424092393c2a30dae1c9c3fd506b8f7a1242810c10700fa4692806c36d115f15148f347438d124dc20a1d1d31711041e0a181070e2f2e3c0d281a913c201f454045e186f61d0a083c14316ee0d7c8068b930e1641ac29a8b910dee1a240838b6704070dec1c94107993a2d1431b901b116622bc10686ad0dfe204c40a877b0e42041c5ab81d786220e52083c77106a60a0417b871b05420a8c16986d5040600b408381d70bc21c5c3a281caa01b050c5bb93070a5e0d6c1af900d23860e349108b4520360dec5c8863716ce1ab437f881310061bac30090210152086a806c14316ee4034975c30b16cd40360a182f316ee4bac540900d26330c445ab500d8a5e4032983c14316ee27840d08a8125d74bac5c89305862e4882975c35f062e470c1c68b4520360cc41bd863716ce1ab437f881310063f749b891b517161a248908b56a5cb3c4426152e186160e3296fc5411ef94b5635686d6901f11cc26686ab0922203c38052d386f2479a966c54706f21aac8e5d1cb1fb94b2e1b3906aa58714cc2ac526d814a49b28c7c54b06f2463a950c1cf056d4a562e785f28e0718dc381526d8142008a92fc0a90c4a30a2929c50f086949262d483c68f7f1c9c3df41438326050a91cc54d1ef928e628a84348287050c0c78ae1032201f451c522f83aa0b4a8c5c355231541ae29a906aa45716b41e2521f8326064451c521b88fa040a908c73b0f7d41ae383906aa40b1c1c2af51e78d561c028efc80123c546f62a580c30319462e151877322ef201c3744a4f832a06445274a1d86b614bc30086ea8287064450e814300fa06545275173839e45bc3778232a2df073c15c4c9d86be3e12649c1951931311e0ca8c46989332449b88c2f823e1a2415d4a1d82863c840a183170e1a1c2c2a6835f143a32741c6833106f631247be881310064dc48da86890d1a30bc15d811f192528768e1854d06f228747648702a2cb460485cc11f06620aea50ec70b143a064403e8a52943b204c4018a1d06b614bc37586010435)))) (q (q (q (ReplayFast.packedGroup 6 0x22b403e8097831e025a6d8c0ef083a0f8c994884094130e8c196833519be37b420e88b70306063c0c98d3110ea251c0ba838c940706e401b802290e34c7c44a472990e2337a04fc729013d25b62cf866b055121c621e8cee903b08c431647b584ba4c823ccc3851bd11e3e196833507190f461e8878f13ee09ac522478f84ce09b450143d193e20f4450b4487a3fe18a21e8c27114110f3e04e8aa285bb014c1e841b38cda17449034131a4f60772090c5f924d1018e4b68dc10f32018c3688db0812f21840c9886e80c7335c0318175243d018e3cc896d1b8205fc031814705ba47da031c79902fe06046a3806302420e8404b802303763632090c4cb02fe142c28c81811b6a048469484ab090e056443e887b004504860bf850b0a3204941e78122812f351c4b68dc10b7a1e6403183f519ae0cfc0bf832d03020e8490b8023046235ac01486c51ba2025c09081591a524c043658dcc8243218c04c8081103d025e02781b310e2207447188b1012e04c4099937e80c71e644b68dc1004a018c6c6812107e64732090c5bd0f6a132c19f832d0a1614643628dd10f1e179c32b86cb1b9a37542d3867f0dde4bec34f8121056212ac11883bf0c591e3e3c787e0a3ef1b146e8406380c647dc6dc533585b61ad2031cd471b8216ec1f680630f421e3e3e08039006a36d43c78d288f334cd43cc47b58b1e16446da80451ad51e666de896d1b82335c012833f02fe0cb40c08799004606e40dd85730b0208c46b58d8d005216442de87b526824d1c2f387e10e8e073492684a3094234a414e8dcca68f15cc1f083eb078e36e425092611b9a1afc6e85341804a25b46e0818102fe1e6401185730b020cb419f81b9046206ec6c685bd0f6a179420281068f6b335c28e850b1b6a10c41f8849f0cae18aa3ccc96d1b82335c012851d067e0cb428583a10ae215fc6da8431083a22dc3cc86570c56189c6ea82310dde37340fa86cd1b611e6673087990f6a10741f880ed032a11ba4b6ccd7004a14740bf850b03024d1c9a0802307420e8c6da8db9086210741f1896d26ba10246de535d874236d42bf859f0a1614642658dd50ce2189c3778dcd095212144be534183720cb419f82310b024d1c98480250b3e4d042f8862b080e48f29a0c59f26814d5e463819312b14c260bf818126114d5619f8335030217242e7825d01b54d262ba862ea68f00e4012859f0a3a0cfc196850b268e19ac2fc803704624d229a3c0391b6a00d401b9346a66b4cd466b5349886218aa9a3ccd7247a10746b58d29067e0cb419a833b030201d40f981fb04ba36c415b80d1052e341c0718a1ea68317cc3388dd4a39b00e46da4025804a335c8e69335806a487e0c18d28804b47340128bc919d546be077841d13f52f2601a81831a7110de0c087b100ee034a210c76b04f9038604480e1013d0096196833f046e47340128039006a10840c18d2e8843142c28e8039086e087421080ef26690096012851d065a142c19d8039006e00d421b8cdb235e333c9a08ce7243e01e40fd8a9919b20adc17f8bc8a68306c43a6879b0ea14cfe598818f15314cde3a38768a66b01d44fd51afa66a46bc6755335842e08746bf5333a666091c1218da4a6671474289850b0a32340c995c2451a314c860c080daa39b0cb419f82370a3a142c8e68dc519ae4c8421a8d6b043e107c44b532199ae3714196833f046e14740bf850b030206e490b8023086e36d41d184211b72239c04c884126424ca6040896ca6430f9c0fc8dc0a633364c1218d08a39b473428e817f0a16060498c8219043a333c0dc9217004610dc66d83a319be487c4bd843f07c6331c4b6808123c94c668e6832d067e08dc28e850b263210dc90f889782fe060447288e7004521968f2817f03024c84011889700fa063c4325321912a01f498fc18f10c54c66196833f046e14740bf850b03020e8401188e9263210d44728081089a20a298cc18102fe0e8401185730a3a142c98f52d3832a23ba8e6c51d02fe142c0c08ceb239a008c0dc85731afe085c9698df926324c7e21a83c4a63333ac196833f046e14742859319086a239298cc09b010220a2969c32d067e08dc0dc8d7f19d6085c28e850b075210dc20e88e4a39b0cb419f8237239a3684675818107420e8c6fc8e0f0056171c02992d31afe085c2ce81cb26321d12969d2d3263707e471553198ca24bb40ee92e71a294b4e6d083a31c1e0e846fc858f25a61e6c73052d38b8e1f940ab51cd8a3a05fc28581810376008c1d08437239a33ac96981eb1afd4b4e1d08df9042e107447351cd8a1614741d0843725a64732975c3db03614b4e285851d074210dc10c88e7243f107c20d8cdaa39b473410e841f11cd47360f58cce91b705fc0c088db11b2008a8d7c219199d1f4629c83650fa1469630786150b0d46560f185dca32706f40dd825aa0d715042918788a04b0e841d2842e8453080405e82288f8f15dc2b586a2863b1c8c3e3422984d20ddc3219196844708a418e8222a03706a4764c19513bd050e0f0825e820f041c0a19024993717ec20b44cf88e6133c24847cd86f21f3264cc34b04ce326a131c5af03a5097e131833304bd050e0838c990285326e1008224993301f490f4c958c3210ba649c54725a5312623987ac988f07841764c2d8d4e0ba2527c1e126d60972516c6ab0ff5) (ReplayFast.packedGroup 6 0x94675851d02fe142c0c0803d01c6485c217928b01e600946758181007a05fc0718dc50372008c1d18e0f03d6368419f83351a2a096c8e640e380b6383c07181eb1b420cfc19a80551a2a10fc6e2825b01d229a419f8335016e10fc121825b00da301a071c0e300b6383c1f5931a81c70094675803d037205fc0c0921700460e8c6fc83e31c1d00960718d15012a009224fc3f1093d08e60bf81811405038e28e850b012a10d40bf818101c608e4220843f1c76383c1d185d300b61ae49068df9083a01ec0118081107d1ae602d80390f6a0fec2b983c48473038c28e850b012a10d419f832d12f2016c02b8e0f1aae25ec6fc8bc913fa08e490984050d7238825e4c05b1c1e01b4083873507d638aa4bdc41d07c629540368c8692f314742858095086a05fc0c08bc91bf210744bc897a9793025419f817f065a06043da921712f208e404e88e892f725ec5e480229a6b09342e08441264534c627683d69a5f4c249064cf999e62dec0c78ae499e7068c0c98a84804b01540124cef81ba035a673c00701b5337e0ca8b7899b7063c4f54cd98a5e4512669c13d0d623582667cd1107d63432504ca091993110421f8e12998f21b40c788a893fb27f404e8a5494131474289850b0a32346421e8d0c93f3135409a8d508e670fac3994437886e06ac0c989ea92bb1d6c484d33704f1240e122933902bd240625992f290cb110c60640df80c6219466b80df00aa341a432c0eb01ca015466343d1871a0f42395c18f137911a60c989d6886f406c5214089886e02241f383f31c0d10de6f68df507da37c2044c0891c150f6e0c781a3034a2e02044c3e51c39018e28e850b011206ec3da843100c60cfc0bf832d0676060423480ef03e607bc0f5823107b60e8c011803500ea01ec03c82b712121cac1f884371a5e26f408589f28e5737d46bd8217235d0f6e1ed8df51af6382c20e802b042e16740e583e323d649021edc51d0a26142c28c86690c9e0f6c730849f0f3a16ec38f875b277d0f6e6f68d710b761d6c2c883da8c9f0fac1f88dec88d302240dd87b519b6018c0f981ef03d6339c66c8ccf07e227e4018858f07e205fc0c080230746337c2dd81570fc21f043a39359039a48c424082910256332221bd1f719b503860ca895c811303841e580e1011247920d8c3fb0f610226070806308d20cb419f8231011206c413380810f61099e28e85130a16146466f8217277d06c64328035086e34c40c18cde81c30224196833f08d208c40318025066a096c13381b12666193c4028029042e225c3ad87490e9a1cac3cd80e11cc24c62070c0ef0b5200e43da882901020f1420c80e11a1a00e49849368912f34441218d9c900b359c1218cfe8c9f17e432741b180c6099c19a833f04b602241968469046206c42bd88d9042e02746ba890326d248f20d8c06304ce03bc19a833f04b6022428e817f0a1606043da8431141206c401147b582fe06041d080390045099e19a833f04b602240318cdf19a6331c0748243074605fc0c081b12612008c9068081105906c628e850b007210c403a8a0d141e111c03d8a0a8113018c19f817f066a06040d8826704b602246698cc701d210fc1218907141e01d40114089866a0cfc133825b0a3a06c419684690462018c012850b0f6a24042188805083a225c044821717ae01dc8d7408981de359c9b68cff0b8e10fc04482432639225e0bf81810046225c677897892030cd419f825b0f6a03bc0bf818100724c240118581120219549994cef842e10fc67f4901905a020448047b582fe06041f1880500724c2401185810f6a4bfc99988d9120e085c9a148059ae234246c982170e5310fc1218bc084cf06c4196833f08d208c4031802504ce0f2c39488051bd20fac524c3e31be927e603d81069213292404e89f8900b05fc0c08039004637a43dac32d06760f841f583e9249235ec70e84a10946085c7188d35057e0a7446e4729804a0cb419f84690462167c9aa932d0cd6499c91e43cb867e0cd43da4267879605fc196833b0302334c6678909247a00e4011826719ce101c08383e919c64bc4964896d199233cc15f8729053a2472133c5c700a606041f58267100924260bf81811212336c2d48039078a008c1f085810fd618ac677866d19f124262e3805303020f8c3f58cef265a339c33493a904cf1f7c32892e703b906c6196833f08d208c403180250a3a144c19a850b074215c42bf84310c56195c4848cdb19a6333c1f180530b8e00c43f58cef265a19b467393a90fc21f7c3e087470ca248fc91a81b103ba49dc1338449072615744ae490992120cb419f84690462147428583a10862003c031818101a621946d891f7842e35c26d8c41d07c64ca2484c57f065a0cfc2348231004a15c428e850b074210c4315865700c60cd412d91f712124ccc99691ff1b3a364c2dd83eb093d11a603180250a3a0cfc0bf83350a1606040dc9217006e10c49848023141236c412d91f701de242499992af0cae19ac8ff8d9d1a06364c1f5843f009a11a28ffc5c7048634241f1849f1a2124264828909083a10fc68451f799a6331c8e6c43f048624226d8c18102fe485c28e850b086206e401b80231412018c6d88cdb07c637a68f28dd98102041a6eac887031e232a6d8c18102fe06e401b8023242e36c48f281f5065a0cd41c68dd9070a)) (q (ReplayFast.packedGroup 6 0xede312839685b3108c214851e85af0b6418f82d6876b010c767430380ae03ec0a6c16902990afe2d392fc84cf0a740e64265852218c2117c0530ac5038e35792f281bf0edc0ee408980ba036a038c19318d1019e02a8a02808f0094071804700ce01ac1f0897900c64c243e2920d00e2381c1f78dec80e30f8c1f48df080cf3764023c979004a05fc0c0806700c64a2c21680470376008c1d181f307a9011e0338063250e019c0318979004a08bc02383e1251610b422181810156083420c833f02fe0cd412d807101122014416882f0045022602383e1004a25e40338063045e4a2c20c842d030202ac106844300e237140bf83b50c9e0e8c2008df5004619a442940718fe2193c3cc406780e2011e071804700c6037c02d805700ce02246e08db91a8e36f413284b714990226071804700c6037c19a8059067e015412d808900ce016c02b889704ca099c037879284cf350c1218cfa84cb0fac1fa8e068113015c5058a1313b201bc4fc89be80cf011c031802512da02240fc806681130cd402c833f00aa096c02d8db91b1a356c1e5406780c6016c02a833500b20cfc12d80df266633245058a13141e0f34133404792f2038c0128181015608bc3e2820d00ce4c24023805b00b2015402b8005076a02242e485cb06060afc13243b5830202ac106928b0832009411784430c9e23fa033c02512f206043e2822f01c605fc289850b07a2188c04283d50746019c01181fd062e15641da43d5a51600940c080ab0c26083420c822f1b8a038c044844307aa35ec6fa864f8b3a22e2311c979251600940c080ab0c2608341178dc501c6011c02d805900aa02246ba830308850f4601289791b8a4a2c0c080ab0c4617ca1dacbc914d1038e071805b07fe25e4697433b8152189a154c08502f607f2071c0e30552009419d80630f8a193c083433b92f2038c1548025067e0cb419a833b00b2015412d83b512f6365c686934f048619a4074875507a21dac32782790b524b2492687c5041a099c25181d303ea0aea4bdc2a901c6241e1f5810687a301ac8d38a0a876b0cd402c833f00aa096c6dc8d0707d610fc6038b8900d602e452540e381c6382c6e082a9004a0cfc19a83b500b201544838ccf04b6225c074843f00d6283a1dac0630f8a25ec08342a981c605fc0c083e1055210144bc83d11b82382c48383b51b3a06ec0118a491a2203a421f808110890ed648383b514923442483c05900aa36741da8d1087a3241c04083d0845f060411743d1804a06041e8822f845e02aa483c3d107c200940c08081015602b410684190c26110c1ea805900aa00142c888b911ff37b46c983b51a110f560c080ad083202ac106817f26120f5401188ff0b1e22e4334885523ca1e6247fc66910aa47943f843d5a3ca0f5245cc0311aa1110e6b58db50062355a1eac1bb066a464c6ba8a09120e210c45c93330172341a154c2a907a301c403142a9804a00cc0408dc481c7102407141318b8e014c328813081c700942cf80e3252a038c012859f0552038c012859f067e0cd412e844307aa015499988ff07a201ac664c0df067e0cb44f881f904610f4606f832d066a083403581fb07a123fe1ea8007030223fc106806b015523fe01283d5000e167c0718443008e1f1402a806b06070c0c0128181015608bc47f43038a3a144c28585191b4a37f470983031a3123fe999833f066a09746d087990fe21d643a2865102be03a468147f181d234223ccc0e919fd1d66018859d03950f560318033004a038c2cf83d488870cfc19a825d1b7236346ad83cb00c600cc1ead3090be50f2e6dc80531b92015402b8d071992351c221824d0eb22d1c3d3806f07aa04d455740e38bd20094335867101c6018c3e281f307961e646dc8dc91b1a36d4683805307c61fc23ccc3cb067e0cd412e806302fe0cb40c0933300660e4c0fd879911fa23fc01140e3804a001c071806b1b8b06040558a0d8c3a02b2071c0250cd60cd428e833f0a16037c02a805904b637140718431266649945058a0d088e283a6e2c33500b2015c00a8007002e0cec28c92c918be469434381fb1b630b9c35b4da181ae28245074d7f831e2d1a6bac33f066a46326b8c6250155359e00b92789ab716fc2e38da49aaf00940c080ad01561064106822f1ad616746a8d24123d6072a6a6d04f032a29fa69cc111021a270268ac00723c933ae2dd858f02ad335e2c79240999317040af81dd049a341a643c193117903860c980e097e722b40d588ca979306a421b4a69909606444634a49a3ca280e079806290cb09342218bf3168d099619f833504ca354467d8d431a9a356c6b084b5049a21924fec18f13c925ee5248e0a92f3001c0198062907f4a3c91b42bf866a0cfc12d8d071b7236346e48dd11992093425e8c0c81c71474285843100c6015402d80df1a0e335c6da8db9087e25ea065c59b053a032a01ec33f065a060405680b1007a08ca012c02519d6038c19f832d04661ae46ec883f1a2a27f4707843f12f2038c6bf832d06760fac1f48e2b1c424b249788e3f057e34e414e8b59123a06243da80571aad27f64bc802519d600fc1fd805b1a5d019e0bf81810376019c011497981c6142c28e842f004a33ac19f832d030200cc11980b2907f038c0128ceb067e0cb411980f30d7314742858181016202ac01f842e81c7) (ReplayFast.packedGroup 6 0xf3c582532d815208d28f5d1eb077145be38586f6a2430a048b74309850a0c24890529986be17821c3c271070d46761b08709072d40ae17e919c8e2b1c541db4b8f84024a643814693a0561a4c5c752a786f2063294ac6ab098d130e2a384c28e670134399528b86e24a2a8ecc54123b133fe1bb8cfe84cf00b4133447f851a11fa707c33f008e1804196823685d7153417543d59c1e0f52407c545101d3e1e1b98f868ecb0dcc3b2506780ba4a9a821c195034a2182770c2b908720ada76cd0431db23c141228ee0a087419c94a9042a643153c99053298f322d92954c1ab25514c8e008800701654c8607081ab11594c7e2d683c8a63b004400380aaa5c34b84258531b86ca1bea98cc331064e0ae2980c1b926013b4e23e8ed2a60f11f40a8449d8512127297fc24525fd4c060de8232a44f180402343c1a4260f0491385ad029d4b462d392d10c5d4bfe2e09316a5fb168c1e352fb8e5e0ae2826cfa121ca0b4482652ed832a153c2b081a513754b9e29d842ea5c3484c0a752d7814e008a769c2871da54ace2b985810c5d1a5e2b59348893b1a5c9444497893a125a957c7bb09194aa60ca88a899bf06ac66f4ffb86c63fea94fc1950356069453f529d8b520f022b2c17502de1592157ca3f0d1a291a153c2af054d4a5e3468b2e9d9306a40d58ec8a0cf091c1219066a52b093485352938aee15ac34e4e799cf2087c7f3528b8a8e04f40c6519d86da4674457527b9672063c55052798eba0a0490b8778a4531c0c8e48a4a9c771a3c71d4c99a3921baa61ec281242d301e64c8c068d0f16bc34f42e185c21a1c61e42e18d1e48a2047c08f05c10a3e1858311051d49368fb924d0b0d354602a8d51010949de02e8148a4cf16ac0e94e1d808a074c2d5842e9933387464c525f8012001c069524d9ace007406851df83fa020c2f94f2986a614a4794500ba016477a91ec1a703222e0291bcfd10db148c60c88b4ca45f04f47c0476186221d82914c68d186d34be3028d2ea0930934824500b86aa092a376d00b0dd91a0e2eb8682a43f0c5c38b521784020d4438d51ff8a56478a697c68f0dcd1d7614082f51a5d1bb61aa86ec852b15dc96b42218eba1c6c14a8220a3f747842fc9292876f0d9c1db41d183a208d26bdc5ed1af547de00d801501a147ce00c801301a932f617a82d4884b14dc28f842509611a1e3488cbc88ff11fc3434dfd86e637f43588139252d47962bd85810c9547662a28549196147463878c9ca39b0dec9704dfd8a8a37f2125c281049546be1aa8a4aa34f4744815518d837206ec0fe4c0f8c6a303a8b9c033015945be09c8f80a2bf0d7c1c9424b8d5a092a379c6190de54516195805ea1c7044434882a283831a240e050278cfe1f1c35a4443a04e110a81bc25d061e409e19c87f0a0370c2c1ca500fa102121c83e47f7900e0bfc3fb4f8186e61ac494b8798890f169c24342df85be096a150c801236907060e082a09ef346d4767d1c9115d3b0e2d282348daf0a0440988150ee21dec39082a305aa056436b4eb98ad61a7a759c52f1ce7401491c4e3f8b421a7a71dc52f231538c600d800d015936863568da09c570df4289405f84c2097402f92869923007400780aa95f32be427184dd19212be658a84db15f138861ae927c9c3b04e40998bb29c270eec8fd4e0f837a06ec12e4e0ba0fa3f8410f8e729c0f01549434dfd8d621c126fcc5750c5137d678884be9be304bc0ea82e68fdf20047ef422586b208943f786ec9bdb07f402c9202824b00d4092424b86de461c3bb824b0f0d124e29484929bd30ddc128c63704a1124e08684dd0925376629b842e89871abc23984cd027a130a6e4d29f000e4a326e2c05500b2096a6e0c36f233536f608684ce9b7315e42bf864a9b6b003c01081248ce71c2430d86729b4b07f433883949b431aac62c4d9d86e648a26cbc28505cd364e40686ec941b28341184d8d9002461c3cc4d7b8bd2161a124c2c5049135d601980849ab7041415b4d578b961ad26a8c00901a1350e1bb88ae84930dbc16582491ef134d60fe8059253934be09982d49a3304bc178424b84961bfa688c11f029d34360e782349a13187411a4d0786ca45ca1cbc619072d340e30e823299ff15248074cfb8a06494a672c331056d092e191824b05a5338e02f80d4999f14dc5794cc9877610ca105c33906560cfc1054c99963604f45454c6986720cac15c4c0795b6316409a8b7097b314dc1dd8a4d09512f26917825c841746fc1058344971315bc8ec4af3877610ba275c3bb09d612ba153c2a706892a5e3af8c9894d30d8c0e78ffa949b14542174a4b8c062a5a323c6470c92161a117c3eb045d29260258d348e6703a43994a0b86a2409a501c53524bd158e1f5856282af16ec0ab470386ee1c0a133c59b04cd27e602f8a488453152411449d986c645ba3fec02f0ff925ee02592ec88230e74208482f8a9a20ba3ccc3730f3125e60298bd8891700bc245496d80ae3aca47fc359260d0f7602883dc9173457c35f86c70d8a438a1dac5ad0769225e1b08af28e6b101c39a4045808a4aca417c3790e0120161b2811f0d360aea3f8c1e125511e662a28f808f2714cc2ab462399ca338c28f461386660c9c11945138e1247ca221c37f1d8510a619c8329039e08ca1eac25d04c2022c81b43d1869e3f7a1e5c4b51d71))) (q (q (ReplayFast.packedGroup 6 0x4dbc71b82cb067a0cdc1748dc306820cbc68d825d03b30e341c28bee836307e46e181eb1b3e091468d8e2e82cb07d40f581f9066e0cf43eb8651036237846cf8dc303b2355413b8e0d03be49841ff8e3705d205948d54277836207e43eb865103ea37840f58d9f1b8607646aa80530b8e25e4979815f12f608f416187e325b238ba0efc1f903d607d40d88dc319d60e8c3eb86511bc2367c37083410a360d0c28883370a1206e468d825d1c5e170412281db03be0b2c3418e3683bf38bc6fb8e1f1b86142428b85ab0b5e38b471984a9090a196c33a8c1483b31b8402787830592057c2da81d9154e38ba0d8c7d70ca207d40f586e1066e0cf448084830fc21f040d882e703be16f49a783dd04ee1b7c6a48cfd1aa601542458d630966353c02986bd02be17446ae44b38dc2146c1a185110a1206e41d185d70d064d2c2d585af1a9635642c98d5e8917354c16592e303b6353c12280c51ab90f769a785bd07ba352467e848b1ac60b2c97981db1a9e09141ff87b11ab9122e9308d4f00a625e40af823d25b235721eec5bd0dc209de0278783258e07740af8de31bce08f49ae41df83d60cf419b81f503620b9c3eb923f0dbe351413b937b1b3201441ee92751b5a1af42e88796836307ac0fa87d71202120c3f087c1036216d42de848b26f506c60f581f50fae240432881b10ea24d3c0ee81df047a1f8c32884b303bd1f8e16187d70ca2057c91f81f50fc6379c6f18d1b1bba1ac493847e38fae194493f883d1a3d1d460d881eb0fae48fc13b8d9924ea1f8c9be87508fc736643cbc43d1b4d1d460f581f526ed09de0f581f51b221f5c48084830fc21f0413b936c89170cf419b81eb03ea09dc17483a30dc21b7c0dc934b0b0e36542d78dab091634aa13bc3a30dc2146c1a185110a1206e42eb92610d064d2c6cd85ab0b5e36546d185931b5506c60d89223036207ac0fa87d712021944370827700a61f8c3a8824526ba38523a8c0530ea20cbc19b81db05860e341c2879702c20c0c69947e386821b7c19b823d04ba076c2e892e884ef07ac0fa8751036200043eb890109061f8c3b587e10f821b841a083371b3201346828d8f047a09742e8934b1b2a335c20c83850e5a09ec13b80eb041a02bc66a4d8f9b32041c0268d050102035a3cbcbfb01062aa20d8c1eb03ea06c43a8879726d934ae1818d268f2f014c3638e188ea337740298d90836307ac0fa875103611b9634486010dc91d469b387510f2d346e19b81f526ce0e8c0fc86e10dbe0cbc28885090372174c32585870b5619ec1c68bf18ab21aea3a8d3670ea234ac6f34751a6ce0b2c3688e2683630cf419b81eb03ea0ba400087d71202194437083410362096c3a88bf1269e09146e58d1a97e31b8468282471b96369a3a8c1db17e2341404080e9140d06c61d1833d066e07ac0fa82e90fae240424187e10f82194437083410dbe06e46d981db1b22363c12e85d30362161c6ca85ab0ea2368a6c7cd8f17e136ce0f581f50fae2404370823d1b6636b41228e471b97174c32a4db383ea4d9c6954d8fa6ce366c2888509010615642a8816715b534ae36386c51bbd24063288d8f1b661b1c6e986d11b7e49844808dba8faf07d40fc86dd0f2a1f5c6e18db30d9a373c2d786c71ba61b446df92c91b6e47c42c7848126b212940178d2a8fd719746e547d78fbe1e540fa81eb03f20cdc19e84831bc2367c9398e0d0fd61a9c97187d705960ba470f8d5502e20c0c69b8de1065e0cdc1c6838502c22b3a3f5c1f903d607d43ef84830f2a49cc7068e370fd64df62e893788fd7367c3f58e2ea6f31b7c35953618ad61aca9aec5d10ca94d2e37086df03720e842d885868b27164c9a5527383f207ac0fa86e10a360d0c288850903720e8c6758df724e638dc34192610b1216ac2d78e1f1c5a38cc9a5c48508360eca939c1f903d607d41d18de10dc21b7c19b833d03721a9c17481650b0e16bc3618e32954f08f432a41659b3e0b2c1a083370ba60974717824517e2020c1ff8bf5154e387c25c81651aaa0c0c69b4ceb8746367c6f086e10682146c36f83430a220cdc284833d037216c41fd86830b0e38dc17485d305960974717824517e1120e370851b0686144428481b909060e8c67585b10d064d82675c6e119d636446ed85bd26964ea46f1865724e533ae1d186e10a361b7c1a185110a1206e467586830b0e174c9ae86c71c054d769a586c71c8d33ae2d585af19d616f43668daa99d71fcc3668e4089074d749bc937b26fa120c6f786692751120e36f8ceb0d8e120c701537d9bba33ac6ed537b8b7616f46cc53798dc21b7c0dc83a10b62161c2e89360a6ef36449b6c6c71b594d869b0936b8da21b146f35361a6c2377c6f392c91bcb1afc6f253618d9a4d849b4c6c71c4d4d8696486c71c954d769ae8ddd1c2a4d2c36686d11bde385c9648e08a6bb4d746f186cd1c8a33ac6ff92c90da238929aec5bb0cbe4d2c2f3858d26ba1fac6ca535d8fd636446d586d12592366a8b7c36122dd037e02980dea6ab08640e553498096090c06f4e6d843239b299bd33704f9037e2de80de85bf0ce416f53478c3a19da97ac15b25e9445688a910b07de44d292ec053048a057c92e8276a22b0fa41f19114a687014c481534180aa0212938c5c724e14ce614c8219039147ae01891eaa667204c4018cd8879f) (ReplayFast.packedGroup 6 0x25d6294869123591bd61b3861b0de920ce29d883291cf14e4465c7090c36464243ac217030d216e8e48b8c90ab1c243e84847908e3562398c3050e610a161ae8284908f01f4423484f8d56471c4174847909e0644465442988522762142c285060a0aea04bc097115a068c4304845a30e4712420c449129920ce1d283a11929034e06989870be233da069c0d319ee15e42b8882b810217ca069c0d30a6a003c1d283a1003a20ac6a28d71086120ae2bc80d319ee15c42af870b0be6020c415923b10a920ae415894d117a066c422482b88ae112c42040d38aa2034c4ba882b01022152415c0d30aa225d40d080831119034e2bf8571074a0e84069882b0a66351421886290152235c0c8885a9057034c4cd844b1315034e2bf8571074a0e8441580d31a8a10c430086290152336440091871066211441bc191117920ce22b918f104d034e010801719ee157c6958083029220cc3018cd91002461c0408017003a45cc38880d303f607cc9878e55106e48e44134833916e063c0c88d04905734ac2af8cf7010215fc2b885330c4e14c42c1801d22e61c4434e808303f607e46da821b029e239c66c880b0e4a21d4420884710563cac4194875834221e422688749a5734ac67b49878aa2041a479c8e7130e182447948e78c0618144734cf78aa20e8c1d0840b020d221e140922e90df33dc84a483b8dba1c423f6c9a712ad17de84c8fe5043e39da2dfc37d24a915462df855107de17da2a8c5bf07de0e8c1d08d330fda16fc1f081fb210a21bc6a4855101e2441441d884f0cc2488442a486f80fa0e8c69983a103f6431c3f685bf07c215e42b8855102ce221c43792210be535261d083a3210a15c4078883b0e960e52699c3e90b7d1fb62df83e90fd926b674481831ea51fb61d087ed074616fc2fb908503f60e1486347ed87de16fa2fbc3a307420fa41fa91008b7f0e8c1d08d531a9207cc6a787ed20a634cc88a86571a9219bc33889ad221e10f42fb85be9abf0d841ae8e3e9a67354c1d08d331a911fb61f18d528eb308643ac45bf8b7e1fb26aec94707562542210c749034610826acd0431ba9354e1d183a121fe356482d81f31aa535661d183a121fe356486981fb1aa535666ae83a31ab2425417983a3202607540fe80f107460e8487f859d006244d432b866f0ce244c48978245043224249aa4d5d87460e8487f83e10af215c41f885f3225935661d183a121fe07e46a9c3f12259353e1f190869a97085c74d4d4987d60f8c88649ad87c644424d3c3cd129926064c089a70c0626b26a2c53320491fb602982450fda057a699c3e11a5715e42b885f29a3f0a140dbc363254106d60da81b70e35346e2aa8553236125f6346897c9a0b21d403f884099fb359c06a465f8cbe240a67bd0a9097a3e62675cb9d032631aa305c56b0aea18aa2b3c97b0ace182a66dc7a50905335e2cd82171212297266ac59b05320e1499b81c8984712ac91584ac97e7165c9aa4bef97de2fcc1fa8fb103123bf25f9cfaf03123bea5f7c3e907d63c22553c5310ab1290e1ca838d06c21c3a070c0e117e527460189358932b14d48b74933815203d2480c3fb26c920f6288850917e10c0e1818e388bab1b841a083370c9603642ea825a8fd7175432a47e399ea1afc67b47d7932a19846e3404d809a10fc9d644cf88e611b426747d58dbe176499a47cd9c721afc72647978ac24bb466d89d08f0b10fc0748a0e8f0738341f18df68ea30fd41f48e0c8d7b391c35f8e448d0f197c02589028d0719a43f545b18dbe16c232dc6bf1b55170637086548b63175c35945ab8ba638322c9c54d0f9912ce355893284ef0cbc19b86dd071a1c420ecc6df1aad05960f581f503b209dc0b2448b87ea0fc46f94277867a0cdc6d841b1894a1a720b2c1b102ca07d425982770b2616ac24586c71bb9122e1f3848a8b5738641f38e028b274b242c98de70d9a392a2c9c6c71bc912ce0b283e126c9122e70186c71bb51216764923d13d6064c5214483a53e413c1a1c18f03462e02181cdeb0d8e39420ecc16507c24e440ec41dfa6d6077a0ecc1b102ca07d40f583e1006e0cdc19e81d905d20c0c13b878106860f761f583f11bdd0d0e1f0803706820cbc19e85b1078a4b2415d81d3205a0fac197833d05760cdc1748ddd1b76366470c8d331c2e0b2c14d8669184509de13b83f51c1109de1f681dfa6d2377a0ecc1d907d637743688e0883b34dec1f080370f0203741f58ddd1b7636649bc85d11c2a197c12286b70586076c3aa876b266106c60b281f503d607e46f08d9f0362077c0ec82c305961adc71b41d99b86378436f832f066e09dc1c6838503b2473c71b86ab187d07666e18d9f06820cdc12e8e2f048a076213bcd9f1c1a171c029803706820cdc19e82e926f2174412e8e2f1b8609146f083e1065e0cdc1c6838504ee300406e84d30f02387a13bc6dd048a4c5c32b87111c71077e0fc81eb1b3e06c470681f51bc20cdc19e82e71aaa1f5416487570f0a370c6f086df065e0cdc36e838d070a4bd462182910d1e1a1c71941b183f2370c0f58d9f02ca0f840fa81b103be09141218e2f0f62344a0efcd9f1bc23554164833d066e0b9c1f0834103be1ec412e81d883bf367c6f08d5505920cf419b82e70682096c0eccdc31bc20cbc19b81d8836306c40fc81eb1b3e07d46f0816507c2)) (q (ReplayFast.packedGroup 6 0x12e49678daf05e20b4462283f31d9638e20a0c5b11ca21b140a08e3885cf16c417385cd06050e3e3628e5086070c0c72842e78b62394417383038d8a38e2173c6e10dbe0afe2d18d67241907666f58341066e0cf46eb81d900aa016402d80571a42096c6d78e1b1aca0b9c12182c90fae394425e8bf483b30afc0ec81f30dbe0cdc19e82e90b961aca0d8c1650dbe0cbc36e833d0361076615f838f02ca0cbc36f86dd067a07640d8c5a1036238fa0ecc1d91ca237ac3618e4c857f37ac1c782bf02ca362c36e829105320a5c7268ec71a7d0afe71c838f0606498470d85bb02ca362c2c88dd70dba18bc9648e0500620f9c0e6874d0e8e1e6c3f089d12482179c3f984810832195c15f8e428c5f38e46f586cd1c990e3e1c78daf259e38a470d8107001e06ec37086df07da0f9471c8e050b9e168c2c3438f9c5237ac1c78d650c5e386c1f487dc8c5f07540b2920f03f90e3e7148deb071e4dbc317438f9bd6375c71481d5065e0cdc1c783411c3618e49be8e4904ba09141f4838517f51f5e0b286df1aae34d231cce291bd618be3648e5082d300d402b81690109189e19c832b056d160e10b895c8af3003c05192d68aa300d40914239801e08e21a6c00b257d034e069841f08363a1a069ce9b083a443a038ccdf00e22e6a04bc195034a29da007c627012e154400781071316114464340978aa2025c0c988c4812f18bc42385790b061acc2a8836d0d5622bc4098803190e034c04b84e90aa221f4383834c8c5f06ac2a846278aa2189c4c34551801e15444ab894d0c4e211c2bc85830d661aac420845510fa258c41987128c4f189c04b4551812e003c4a18551099618bc42384e912ae25442a286ab08e622b4417881523da269c25f462f801e250c227894c8c4f13b4069457f8d1a149c40745718a1214442ae4097801e025a259c35b030d00861bd8020874b150438143a39dce412485f43a186fa477219ac0e11dc9044e8bc9071048a4302070d047049a42f201ec35f172500861828112803b1aac8ad401786ee2e3a007c0170106003c6ac4017801e211c083844f001e3414423400f81c215fc2b883a301a60084386870b0aaa154c00786291a8a23cc01291b11c2238f421e87d6801f00741af80d30042154c2aa870b0e1a00f43008047236209dc0698017001e224c06984ed09ce209c430403d9a66351401e8203236100761af80d30042154c2aa870b0e1a15fc2b88d330152189c1018d1b066a00741c64203868233da00ec02107121c34385857f0ae2034c2aa85531a6602a431380e1003a244c8ee91fd13f2346a00ec0d30042154c0bd870d0e16155469980a9111a007418584b2803b15e42c186b3002e007407080db0afe15c431380491302241410188370c72391c8d84203933621e445e402181a6008400b820306be0e4c1ca837b02f6051c4104203840614d429885710b061a7407083a30a6615fc00783a1003a18bc059867711e6451c7509171224645d421e841d12fa266a101c203096600841d2801702a215e42c186b320322192101c3a506c2080a45bc37b2065224e0bd808490f3034c966898d031e13a443c487d81c20e8c8bd843d229d0e9644983a490c3218443e489381c20e540fd8678904f063c0d08826906f03841d18a08874b224c46b857f0ae2008400b800f003a05241d28627104202cc4798ea103063dc2410c5790b061acc1af8c9d07260dec45b43a5911a034c2bf8571074a0e846a284310c5202a44108457106d224e06985790ae2160c27484ed0d661a742f9889291ef02a421848d781a60084007839502f2075c09148b78966219600b85792406007406d80e1074645ec8a78fcd1e1e219483a47eda392479a1d3d12b07c64532070c0e1108e034c6dc85790ae2160c3f68d45106619b433583a709d21a74359889382f623da1d3c097074e36e43f680e1108e3514336839502f6034a1d3c0e1108e1fb46dc88331a8a19b430e83a1074a14cc2188c910af215fc32a8f8506ba00840078123074e034c440c08109e50e9e2b885830d3e0e9a430c88111264b3443047ed916e36e407088470fda1c342bf85790ae2195464e83950c5e23060fd867a916f36e407088470fda1c342bf857906c226e23f6c8b701c2211c06985790746160c1d0809709d213b44ab86b31a56250c35587ed221122de070884701a6025c27688b6869b0d340c988c11fbe235a699c01700c646c4197834102ca08c245bc107190e111c0c988b69a5735744a140e181c21124682c195117903860708195116d326672d841d1e2906c60d882b68e630d7439849b99f0a1952453c21919a922862c780311d5903866dc83a5074220cc4538dd90866410c0ca80950a9e15fc2bc865501c22bdc46b88c11142469c79448d199322e32453cdb90cda180441988a7032a235a453c54f19b206549908d5910020e54186918725be229a446c8d1031e22324c5c9630326234247bc8f7131645b436190ee93171afc36690fc91ef43ec8be86c722d523ce47989b911ee181c4c548499d821ada410c821104e15e401080170b061acc42481490d5604d46b08fcd1ac6346c38744b38d5a12ca67bc165046532562df81ef2385244e0b28341065e08ca482c9050c06244a4d3c957134e250a1d3c3a1074e251e29b84b0908321044a349d98d5a01224c3c38101c1) (q (ReplayFast.packedGroup 6 0x91448182790006027c3b441d985e208bc25181831a4d072e71783f507d6389470a85b125921af20abcce907d63382026c10703f600bc02680af06820cdc0ab805900b6015415e825b00d6072412181cb04321e1470841cb978227c405d8b268393072c6894157828207ec017804d007202bc0b28341066e08440f7827d05520af40ab81d91c5a383410c85970392096c3948d1283b305040fd802f015e013410881ef04fa00e40b282a9057a055c06e817b06820cdc2c881c904b6175432b81cb04860f4c0ec821907d638420eccb2703322a420e5c3eb1a1d072606e92c900721b8428d850901e610d40e583c5078615ac25181c90e921dac2e0823d0e5a09e20e4ca5d039233d414e8cca82af0d0419b86dd0cea0974388838105ba076434180f302ad0b767168e0d1c5e0864333925c857b367c1f58d9884fb013410882dd00720af404280dd0a22142436e8559107a0e04185870f0cae09f43b4874702961424288855905ba00e4057851b05ce10d41e280970b12301c52e8ccc85cf14442848559015e03cc5f7809716710b7610c87511c450af62888509062e2fc2117c3f51b35084602680af06820cdc0f7822f1c5a367c10c866704221ec433a8e2f04ba0c0a108ce2d0cce08646cf8341066e344c12d824304222f12117c1ef045e0fd46cd85b12592196c6d6422f809a07bc0578341066e08bc12d930303b319d434182bd178a30440ec82190882345a15ec51b0a22142428b8243265508be1a083370f6219d412e83fd0d06055e28d8509086a072c5f08bc5048a38f420f8cf0809b02bc0b2851b0a22142428b8d7d009a4efc0ab83f51af207362d892c91b121afc6c341578a2e146c0b285110a1235f402693bf1b02162c3ff8341066e07bc6b493491a021ec40e6867503b209741228c08809b05941f58d810b16055c3ef923f009a340402a81cd039603cc04581ef0fd235a20e6c05502ca360428d850911c608bc21a8cd1083e2f5a0e5c16503960b746c041cb8432085c67640af82ca0d0419782310f8a080a017c1fb015e37dc0178341065e0594118820d1afa167401881ef1b3e072c3a2874d0ca21e6c15e8e0d039a05ec0ba8e1f1a6e0fbc3fe42bda47e0f8c9b986451a250736019805b010a03cc689897b0b8a16c471b402f83f602bc6fb81651afa00bc0a0851b0a121b7408383e307de383470f817b039a0acc15e8d5101e633a42188217083a4cfa15ece2f1a2611041238d7f155d0ace33691fa839b0d0419b82bd04c2464c33681cd05650af61a083370f6209742ed82bc856705941a0851b065e142436e8431103907360e685d5045f003c019833d0a2e03cc04585650109073602a85d4815f05040fd802f015e037e1f88106815f19a40b28d73015e083410b8cdd03de36540b28d730b2200cc06f93491a1603cc95640dfa6ca0f72057c341065e059405782311ae61644334803301be37fc0f78d95045e37bc02d81cd0552122c08341cd81ba03cc3438d0a81bf19b406c81ef1b2a05946b9859106820cdc11e825b0f6237bc1ee80de815f19a43708341066e02bc1ee80f1039a174c33687b10c9a09960f7825a839b4b3c6ff81651ae60d0419b8d9504ba091434389f10b06342c0798cdc815f0d0419b8bdd0cda07bc6ff8d9504ba09145df402f83f605040b283410a360cbc2848233085e00bc6b98df71bf619a42cb8219039a2f5c20f8cdd03de02ba0e6c1cd0ad637dc1eb83dc839b37dc0b28d731bf608642cb86690dbe1b7413283dd039a380402d869f01e20a440e487490ed609f41c082110e2109960078df702ca35cc6fd82190b2e19a4284851b085e0d0419782330dc21b7c5eb8bdd083e19d466e9269015f02bc6ca93491a1507361ee85b10d7e380a017c5090a3610bc0fd8165039a00bc2d982b3001e0b9c33281650dc21b7c20d83f1191209944b486751b0e161c2e886bf1b110b9e007816506820cbc11986e10dbe35f410c841b0cce2f5c5f088e507c619d42d585868567003c284851b085e05941a0832f04661b8436f85b50b0e0acc6be821908362392159c3f1083625a2017c1fb039a142428d842f02ca0d041978233056600bc2dc85bd07e2106c5eb82191b121f546b442b38d1205941a0832f046607ec1798d7d0432106c3338bd717c20fbc33a86db0c661fd48c38b8d166100be1f886650b2a099420d81650dba179c75687e1005e1f0469283b30566120431842658cca1654018821925d507360b286dd1b0238b433480310b3a0fc4173838f27521f843e0874713a207342408264871f16e42de80490faa368a173c00f1c5a059437086df0b66390417385b50b7a161c0dd8da285cf05946c0859d00624ea43f087c10e8e274434881cc85bb087466842bf857e190c31a8c18857f303431b8cb283b305946c182191c7905060a082e71c71050615f8e29071e07643ea8daf0282386c1f38e49057e38a41f681651b16164416e43e7857e38a49be838e857f050470d83eb057d0c0e1228bc4857f076415f87d51b5e05946c585910282386c9bc85d11c920b7616e8dd6857f394408381411c36177c1f383f31c09050637086df0606050471c85cd057d050618181411c5216c472885df07e74b243e64303820e381417383f11c710bc612280eb0b050b9e0fd81d8828316c47288337067a0b9c70281411aca) (ReplayFast.packedGroup 6 0x46341f99221136206a40d288570c8f01f444743f38c0215ec2b9800d003626d4303898907cf17cc0408407015610ca1f2c3e5043e08747f743e59ce2086473e429da186086481d41c5803e003409181b91b9a34ec6c2821907e506161f3868f07c903ae02391bf0c8e0d741a380eb03f606120e1c1a510d1061602391bf06ba191c1a380eb07160a74179800d003e01f4040830b25021a4c2b985850d3e011c8df8347038a06140e181b92075071647a83f311be14bc140868f0dd906160c281c38876063c34788d2830b070c0e285730b0a1a7c02391bf068e16040dd81851e8642dc82290af0c524acc2de865708320dbc84787c5030639f21b7c3f11d5906162b985850d3e06ec0de820f042e3a9c079825b1eee0a4c085888f10d6219c0c2836f0f1a364a14ec573001a007c2c281b9003602ac4188829062e4a0440f869f0bb6042c72e8f2f042e3d0a075c00d00360e5414e80ab10ae336440587250a5e20a441885810ae616140dc918d01d638fc34185db0d0d1a0e7fe907d042e3a0a14ec3950b0215cc006801f0b0a06e4341918d00fa03ac71f812321e63ff47a4829d0d2721a40c7889c8d071a0c8c64687a16e40d414b88748d070e542c085730b0a03ac71f807d0af615cc006801f0372048c343865b0d0621a420481a50be648844914687837205844348297053640d2341c1b91eca196c0b388688cb73d247b682991e59191e006801b01ba02ac078864701da39ea323c00d0036037405585810ae618a407680dd0b0215ec2b981bb037a161400d8e550c8e097467e46478cda39fa322c00d002a006c05580628c7306f40df835f2602489c1a2462f924e1a3c4da462392461a3c4d845db90ae1a3c41845c58c4a0d9c98045c1a5524d5a2dcc11110d116d60d281a312b116ce1af800d037a06e400d8a0d260116c606e8551034e22a22d5c91712be46bc4a245958a6630a22c8c8f1132608a4487458b832223321eec6b107b9161e006801b01560edc71845658a6a1e4c30c92528aa3064c0c88838891724ac302892688cb237434788f4887721a4347888e87e72374085886287db2224302888e87cf24ac34889a087cb1a3448f43dd850232f2101c6ad146906b67ca909120ee06b484341df82ca0d0410182310cda077a003c011000e02b21eac13d05ee1abc1b891a287a70f347c14349869240aa1c7c691101d0cde21d843d0f12204c37e42cd859a0b2482343039f3a0b2c7c642f187d6119492d93ac85cf022c01d800e85bb01540799326815f17448f785f9015d018603083d8857b17e42e98058855314cc2ae41318ba21e5432881310afa1fe213bc5fb011a105a007c00f18c1082e007820a83bf003c1ea4121801e04820ecc00f0c8d0476007811c8393003c8d24157801e49b20a0c00f250904b60078698815f003c0964059801e161a011c00f004500be0178f05087e44c2017c43d08823bea001c1d90006041a014c0510ac5000e0e48141000602bc0ef85df259e00bc964802904ee195c0b2832f066e0e3435d805901ae0374079815707d637746bb8e17042e335202cc03900b20aa433a92490f8a13a407a808485531b843f541c98282000c0ef80af020e003c2ef92cf005e09dc0dd86e10dbe072412c86750b52078c2c341c9a59e0cdc2ef802f259200a413b8657068209840e4866d01ca0fac0b28ddd1aee385c4538e1084fb149c349422f80720f0a0efc1d9015e000c36f934503bd08468e4882e83b3000c0b280af0bbe07f20d8c4e9145502be0578003028205941978337067a0e340ec82b9036220f20ecc0af0282000c19b832f071a20f400783370dba1b7c0a0800303b20cbc1c686e110761c4c10885a300720f1c27485e90b0e21a444e8199122d08460a0833700060cbc1c6883b03b2003c33885090a3610bc36f86e11af6246448d84471239076619b832f071a1b7c36e82911c7e084441d800f052207640bb80350dc21b7c2f485ed0b0e007c0914211866e0cbc1c6883c83b305940ec8d6f1b0e0a6c69241d99a7a0a6414e8d2c8397167c075c6710c5102be00181d9015e34dc0b2833d065e0adc6e18de1066e0e341c28161157a01f450d819116a902be0ec816503fa35f46f08dc3065e0cdc01a838d070a072c0bb807d020e387c07580af043238b43e283ef1bed02be6e1838501d60844057827d1bed08464fb80e5255a344a075cdc302ca35f41a0832f19d208c410b80eb13ed072e01a81cb020e4b3c01741cb9b8637841c28337065e0e340b28d7d067a02bc21c82b9178e084410c81ca83b305946be8de103fa016414b8d3703b237dc083832f066e0e3411781771c3e09f61f292cf1c1908be6e1838502ca35f414b8d37006a0a44042821101e6344c2a880fb1aaa056c0c48a7e8423370c1c281651afa0d041978ce90462085c95d8a9502b635520ecc1651afa0a6414b8e33087234da0e6cb730c0a2dd20e5c7c51c59027e0c789d2812f025c93d404d82ca35b2001c1fb0006370c083802907ea0fc46df8db70b624b2492b402f87ba1e0a014cdc307d636ea001c1fb02821b8436e802f015e00e402685a90f8a492462f86290832195c336810703de146c28885090a2e000c674815707ea188c2d892c90fc5000e0b2851b0a22142428b81cb000635f41fa83eb1af207349df40038052085c0ec8d9f01de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf409d81c3054a2362068c01f01d60dec00a814706fa006c068836b0af6161435a8335106a065c435433583760cd405c83a304d2065c43143a39daa3b941688eb4866b20c4414881f0d5a49e209dc3a301d60dec09d8191106904ee2c280eb06f615ec35a854d07460f9c1be8015003603441b5838103760fb441888290d5a0bdc140921710261de46e0870505aa0b4c319813b25fe0cd21f6c58501d60dec2bd86b507460f9c1be80150036034407080b907da0fcc1378269243e23c21f9c6ad1dc90fb62b9858511ea1a7c356826921810f9e075837d12220f962bd8573037606e418b871723bd0e8e07080eb06fa070c46c807d054b0dec1be88fb11f20a041b5886702660bd4152877920510a961bd837d11f60bd414083510ee2088608582a28387070c075837d06f60dac11085850af61ad42c080150036195406d82a5125a24c432180c30d563c2a152c281242e23a410788ec8443245448e8921041f190c0618abe83871534075837b06d6204c0e189150d5a1c14321891c838703ac1bd836b0386083c1108251831e21aa110c7791026153435687050eba190c43b420f81d60dec10788130a9a03ac1b582a4841f15cc2c2893d132a1c2c5c586a2838715340ca88ef07e624d20bcc6330746091c1228eda81c31a24075837b06d60c9c2bd8573037606e41f3899501c2237444a88df11de1a4435692df11d6205429c877b0dee1d74384838923be218a070c68907ce2654075837d06f60c9c07086fb0a7205e41f240e187ce1614075837b0af61ad43008689132a0df41bd832707ca038437b853902f315040e183510d22242c0bc892e81c30dec1be8689132a0f941b585810af61c241c492910a82038449c891511f609ac38183510402088440940e18a8206e435692df102e1d8c10781bb11f2249c100826b01c20942107c6ad06a20bdc3b29083041e40021f2c8c7126a24341f2892287cf03ac1be837b08ca0f9c1f6860106f610bc245854d26663df21f6c58506f615ec35a837d087618bc284860507d9142649588d3127a24442a683510502005a21dc37b06fa0f9c217843b032a188a245c68f122910ee2c0857b0e1a195433b442f8d1e22721f9c35102f10fb6024868f0d5a24521f3c92b11a624f448883e586a20cbe2a6817984021d92075c5730b0a03ac36e8509065e146c8c1869f07ca0f9c1c683930e1e000c32b83ed07e60614217817915e62624224899682f3460c07586dd085e24ac2b985850d3e0f94197839307ce1c3c32b83f3030a000c1c682f30a36142428b92b3245a10b425884a902f20c2c44789a9224224f2217c0eb230615cc2c286dd0d3e0f94197839307ce1c3c32b83f30d1e0e341f6852106b21504217868f06b21b740c280030a36142421d860915e6246a21dc68f0dd620048c38f7d06162452217c1bb037a180433686eb04ba200447c91871a8624821f9c00307c21b742c081bb0372361c6d58dcf042e086467a8e412566072c20c842d1c6638042de88a087db15cc2c286dd0d3e15ec311830b0d6a24d43568e4a87cf03ac197839307ca460c2b9858501d61b7434f851b0a12160438680030c520fb41f983e7136a10bc1dd8667030a373a1f6c5730b0a1b7434f85110a123904350818487cf15cc2c286dd0d3e06e4302862f1b0e08646e743e5a30615cc2c280eb0dba1a7c2c084651b9e39341f2870d0c5223c43338e4087cb460c2b9858501d61b7434f846511ea393400188dd11de1c3c29085410be2478c8c688010616461c7be88de82eb0c448c640eb81d60d840ba8311071907162bd8081233d05d6075800d003600540de81bf06c20d1403180b3233a142c02386010df614742bd85730b0a1a8c0ba919f07764b9a0bac0eb001a006c00a81bd037e0d841a280630166011c30088970c8a05d4969889482eb011c1b0838d0a16180437d85730b0a1a8c00a80630a3a15ec079817525ce0eec9648107241a0c5c0dc8047002a007c18581470bb62fbc42e40eb8ae6161407583e507ce07141ae838b0cca1a7c0ba843b03f6180433d83ed1eee042c245443b8c0210ec3438605118218ba343c18f11a5199618b83e4838b0f9c1f280eb0c0215cc00681bd002a16140df801b068a1464285851d00c61914059842f062205d434f81c502f601fc99e83c6838b06e42b985850d3e05d400a801f038a0c2c0a3843b0bb7176c10c8d2302aa35022edcd2902aa351a1f3c3e507ce0c4c43843e787ca03ac2b981bb001a06f400a8585037e0f9c1a280630c8a1a7c079825b11b611946e68da9048634721f3c601071623041f34175801a007c0ba812287cf0e2c47885730b0a1a7c23290c30cca07ec8b543e581d618042bd8573001a006c1c683e511ea46342ed88f10c060f9c47245db86ba237447a918d037606f40df8395244219bc47791b504ba20042a088d9230e0ddc96f8701185a237a1f2c3e507190fce1f989b50c0e26221f9c6090c0a26121f2c0eb068e0d741ca83f30c0a16148c68e3f0bb615ec2b9800d0372006c31785f307ca020405545db8b0a463471f81bb037a4884337825d0bb6248c0e1c1a9106201f40e145db801a06e400d868700fa02ac1f285db0352188a343c00d003e048c343862311060bfc0858f4c8d0f06942a081bb037e10ec433937104020ddc4008765230e21ac616870087e7) (ReplayFast.packedGroup 6 0x3d5a00ac01b037e03441af81b9037a08cc26e8e31085a106410685b30b0215ec2b981bb002a007c2c281fd23860e341bd80ad249a477c2f986b5028e0f8420481ad0c9e0012128c4e9154d006e1f681bb037a06e4068835f04660cec6d280d106be0cec21782510712006c11e85810af607ec32a867889bb06f40dc932501a1122e0618465840237a21e8c3d108772004205d18720190fce7ec8c92874f19e42fc867a87471aac45784d7246d0d1e01b81fc80cb173403283de866b15ac1e2430397e6086448442df8a421a3c92191e285a30c3435b42a7820a061a152c54525290a4e383856484ef04444ba424986620b7a120c2f5224105ae1af816a847f1534953414d86660532110c42704ed084617b86d68417093412441df8a8a3e1a0cec3511a5d05960b282a682f306a491e416d86e21d720a6c3410415044e1bd8512815b0fcc05680d5866a05b2056c0d507e606ec0de814d015a0c9c1af836302260a9412e8633038a2594454852f200a2e32056d3010c02006c0e289651152336416882108037003400f801b1f0a0df40ef83028037006c433818f1131006e98081bd037208c4006801b0c3a01f4056414d81aa0fcc0a6833b037e102c4168191113105360dd81bd064e0d7c1108113838a23f206ac3f3037606e4089819d01aa05340bc895f02da0cec4b2834706c614bc15283a3046a025405489450b56180c400880b20da40e4392823f0482061c1498786874705b44b2895f0c023364400918707460e944ac43a387464ad40bd829c82f309b40c988cc829b0fcc06a811302f201f40a6433586ce0cd21c7c0a91a1105e61f9819d022615ec2b9800d002a161496581c512ca157c14e84e909da1a74906894f127e0f1c34683a681ab067411e85810af606ec00a801b01aa19540bc419d838a044c0ce80f1107106fe2a881c51151067608981bd037217040ce92cb038a25941c78813100633648da86010e72245a0cec19d02da0cea0cec3670e21044e0de81b906be4c041188601008e067430e8e31022619c40de81bf085e0d141c4918c885f02040014113837206f41af93010462067430d861d1c6218041c9843b26660dec0898d431261044e0eb843b0ae6161434f9239085e044a21dc8d3031e191a0cec35f260218040ce833b08763364400918708ca09bc2c5446599fe210a0bcc1791e1a090c837443b8b66215c13789b4881706ec1d085b323c90fce06888e10326225219dc5810ae606f40dc823106764c020b6c19d02da0fb603e829c87cf03cc118429d853a331a1f2c4ed0abd05360a685b510d90e8e2bd857307c906760ce816d0af615cc1d1838907cb20ac8c643a38dba094631c80d0833b0d841c9901906f616042bd864d04a20dac2c28f2103ae0e5435a82f3033a06940c788c71132228c44e899523361ab41a986890dad0676433819d0c6e45ea128c8cd1e42063c444416d857205b4128883882db0ae4411816d032a212a0b6c70b0b0e0ae441183610dba15ec0de8585037e0e8c40f9021106a1ad43568e4f068a0df48fb816d10590e8e15c818f104505b611e88530b0215ec31b864d1d4a3c340c1818f03123dcc2af881f02da3f2a1c7ccff12910cd630d930086070df431c42d18d56254a166c52902220e3a15cc5b1057206f40dc83610462034215cc0dd001a006c05585c501590a960e28916853b068c0c9885c84a3064c0d388228443479412e41c5834e064c0d1885d00fa208a0cec6ad10d5065e55385311edd05362da81ab110504ee0fd840a81d7003400a808481c303842dc887a81c30434085891e81a30344188858501d60dec2bd86b501c2034419381bb037e06e415b813b029a05d60ba819706063e4a0cbc2d1059a40f20bad083059a3e720a6c015003e053209dc1b901d60c9c06881bf056e0ae434480e106d615cc2c281750bbe065c34e811f027617c40ce88d310ba22c435682fb09c62cba0cec54d0d5a1c04409881510061c8436a82fb111e218c1ac91a0827703ac068857302ea0df42bd85f3010204ea0cbc0d102ea03ac19381bf03720ae41be8717038a04ee09d819711b209cc416419784d609bc414413b8b22214a070c0d101d60df41bd8327037e06e446f88a311f60c440ba82b9056e038434d83e5027609ac38b8938827724bc43584dd0e2e23ec2c0857b0ae6193449c85f30c6e102485340e18ae6161434e811f04a10346075837b06fa088447d891511be065c09d86e301c215ec2b981bb0b0a06e434f829d071246340ce91df0be60204068419da31a0a740dc870d126a19c415282ff033a21ac03e8834854b3ffc840821921e50a761ac81bb0372430c839829d048a216c373422182761b8c07080eb06fa0dec2bd85730b0a1ad434f822111f20bdc35690f9071245f2110c5730b0a04ec37182210d3e038407581138b0a0dec2bd86b503761ab48be8113071219bc8c6422182761b8c07080eb06fa0dec2c0857b0ae6161432686b50d3e16042b986e30c52088446c890f0c0a2762110c1bb0d5a044a0cbc13b0dc60384075837d06f60dac44a889d114622640cb88a30af615cc2c286b50d3e1ab48604197850208041ac8269104601f442e82f50f0e0d640cb413b81c203ac1be837b06d604ec44a88d3113a228c44c820105020d441f2885d03870bd43c381978ede088209dc0e101d6)) (q (ReplayFast.packedGroup 6 0xe9415f8ee28b0f1adc772858583220e1a2c0c4ed258515ee0c88bb48af30af40d382bd03222dfa2b9c68f0d1a30d22b2c2bd073a06445d945178a2e15921d2c3a5169602f45d1456988c6115c645419b83361c622b2c19b0ad115460cd87da8a2f066c38e45098d5a3142280c42f09f70af40c88a8889bb4d8c0a4416b82d607c41d044938e221572217c1a105790fb65a58ba304522cda1d2c0b9017630321cfc80314390e760d482bc8737142437443878d5a2dba184c09d1d510af615e8a41032627a215ec2bd06121c2c1ca89e9031e0c5c4e7430994de14bc1ad8309070e28941ae87a523020c4c519833113d248e440988031fba1ba46178a62870f27a415e91b51002461c39e8eb3171a28cc319837b0bc20c34194832b24420bac53680b715fa09845094309939e063c4f442bd857a29aa173cfdf23924b7a15ec19513d1066e0cd81a503560654291839f073a22ac42f854120d61e2c409880b25be229415e88d506b646d49b88fdf113e1a2445f835d06110af60cd8195034a217c0d588ab073e0e74835881325be2294186837b06c20e4493e870911360e94467419b83360af44ad819311910af621783870336268c1738885057a134c03f8972870f066c4d1852f13660e6c49b8373070e04f4464439b83360d8417385e111090b9e0cd82e713450e661828e2085cf066c17389830a5a135c15e42e7833626441cd89a3073226cc8ce89af0d56135c8e282bd1e220b9a1ccc52f07da20040cd8399236a24921ccc19b0f4a0e62217c19b109a066c0c888c887330e6449b43ed833610bc4d1438982ae19d21a5c2010035066e1c4852907da0d2c3858389033615e426e897087db066c2af84cb092625c41f688b28927124c2ae853d0abe132c15e834b07120e7c1ce898f08a2111c4d2897f0a0246743de84fb1355124e1c485350926137626e89aa8927157c26582bc8697124c1a588aa885f0e7c1ce85450f590d2e24989550a8a0e7c1cd819b1282134c1a543898926145c217856511560e6c249819b1282134c1c4442f8a2e10bc1cd858109a60af42a88389116915460cd85170ae615ec2a845818336145c2b9842f12d615ec4bb45738a8a0e7c1ce852f0ae515ee28b86ab0a8a066c1cf839b0e1626548ce85790d1215ec810810709a612fc3e587af0efe1fd42c0899f119e24ec3e883d5125116062f286d28af715ec26984d710e515ee3558545073e0e6c25f91ed102a15ec8e28389117515ee467818f1115154628b819b073625dc46a84d307120af228bc99d1186124c4aa819b12e215444c784510a2e2692217c52d085e15e60cd839f073a15142b9c2bd0f12134c4098c9311651596249819b1282255426982bc885f066c217455189d2063c43f42bd873e0e6c1ce85450579148638583b68a37104c02c45178e1a157a26ec4db09b9124e28b836d0926064c46145178336041a18ec31d0889144601f86528927134c249442f92e2111c4c74399873e0e742a28f890f31066e1cc842f0336230c288807d10bd144626b8510870f15144578f11070d14461b68493873e0e6c24944c98d5637d445744938d5622bc2a28df4885f10bc0d3839886771e2419d442f833620921ccc19b0992066c2178399073e0e6c29a870b132a15742af8689118614f435584cb09ce13b425f88bf10be1f0c3dd84928a131a24375860117b113ee2978399073e1a3424644c9885e132446a44dd8a5e0e641cf8fdd0d1a4942264c52f03360e7c1ce84c9117e3f7440087ad0a9222ea264c19b073e0e7427386a50abe14f4461870d11761e2c35588cf10324712260c70d22bd10be455819b83360e6c1ce854d085e1c2c383819312c2252c4aa8635231e205440b91ed0e460e1c247c18908890e1e1cf839b0d5613220cdc18f03350cee40988ae83370e1c0cd854d073e0e7429787ad0f122004409833b26e111b63d687ee86771b04417419b9122266419d855f033601fc42c419b8336115c4b3870d136d0e1e1c389ab070e064c19d854d073e0e744aa898f0a5e1e2c40c855f231e1c344d2442f8676157a1c4c38905cd0fb62a3839f07360e7415ec78905790cee26584ed067621fc1c3c547073e0e6c1a5c6ab071212fa19dc4e7070e1eec1a584cb0a8e0cec1c4d1ed102a324a1a5c99d0a520d2a1c3c4e709961f0c1c384f9067614a44ce438789ce0e1c2a58547131d0e1e3e184cb073e0e7419d899d08da0d2e2658399073e0434247433b873e0e6c09a84c0857b1f0c15e42f985f202f405c8ba685f3304405d8b4e845708ac0b242e789f613e415ec6ab097d0ae617c82fb05ee2af214ec5350df5076612c808b19c507261a58386838b0dfc1858a4e837f12e425a8f9e837b02a467d41bb9f3e3e9425a8fa08373169c2fd8058801b003417341ad801a0af2057c00d015d06160068578801f00340074157801a07620a3c00d0f690476006811c825b00340e440eb801a055a070c00d0259016600680588047003401140d5809e4be2068ca3b015b064c4f1401f8a761bca00dc377232d00560cf84f2801b0714006801501aa034415c807d1071005606a80d1053900362b9800d037a007c2c281b9003606fc06884dd06be08341198e31083210b400a8317062203ac091869f07c202b425784e70f2d02b62b985850d3e003400f8123037203840c28f2f0c9e) (ReplayFast.packedGroup 6 0x50c11283ed160a2a645418aff231e204c40b88030ec6122c556878523522c1a1f6c3cf07da2c7454686c116490fb637286070afa2a7c58f83ed06b214ac468457d8d820ff62258b10879f1e1444b89950e16182c2d3862b0afa1acc06c86f3163a2a341e78b0f156e1aac32180c31d463c2c99183fc8de7193c8bd86ab08962c2a376ca8519262c2a360c37919261e6c40986c11545182637983790c120636767818c8c132a7c589873b158d124623984908287050c304872888db11cc23646098286089430486ec8f371fb4457460995d22b8c3048a7f0a8e2bbc1ad8ae30a5a4b341bc83f3115e2b9c344868f102614c455e87371006479c66c8a950c020104572840f0f1211c439ec73d09ce12b2020c363020a04640c3809524ca010239ec4b124263fea304d2b9240a33e429e8ae914fe0de426586ab0c122b9c273844715c11826207852d08e61e2440987c30e0a10f425f418d8a56479c8f18a9282871f2c11286ed031a050a1a7c447161506361b692cb0f3614ac1a787ff115e204c39b88030dd61ba48f186010d121f743f441438dda08940c687fd0f36479c40091870e7a18240a147fd99e6103c95c92050a7a1ff4273880f888e041a3ffc19315111ff61b6819315120cec543418d832629da0a1c36d115e2a24559854d105e2e3491c86a70c662b641bf81e10286097405b833903191fe63568ad88e4f2abc558872715651fd66c691e68de71bcc53b4609832629dc30491e7013a2a5c40447f380ea008a3f7c54318911fa60c98a7a8fc7064c53c47d793a6113458747d58c6e2342376c6ed15c61f2e0c98a828ddb1bb4309c61315190cee292833a8ddb1bb42258ae48ddb064c376479b83262a3a376ca8d0dcb112c542461383262bb2123c2cf047d089654584830dda0894581852b048e2b6c91c88131006478c56482eb839e0c448c186130dca4c62123ca8b0f4a2b241aa868f07e62c6a112cb0309062a841ac86090a561e6c564868f044a23fc4008807101a1cf48c38773048e2b6c1b882f70502282c3c6424786b20dec8e6830b06520cac17588d1016e091c31982611569089634788ff1002461c3ea868f11fe20048c383590c1214ac1128201156a234441786330d4e0712112c6090a56027411246ed89061f2c5918e2b0e12144c1ca833305622c8c24187cb15421c241ca86ed06222b22376c4830f96144c1bd8adb0d5a38ac55a8a8b0a9a0dac37688130fae1c123eeca691a1a1f6e0828ff68faf190c58647d5a4722b6a14fc76505020a7a3e6c6ad05ee1e4c1408af08f972c84581844b16191ed618592208f6313cc3e385f1074d1eb629884ac80c301841eb433b88e60cea3cdc7a515b61fb491c479386a61d923c2c70b203118861b386210b421bea030c0610f091e2e573811115791e162e992cf04bd1e0e04d809d1379193e31b864e8eff29f408887a514f51ca63948ae28ef31abc16f475d827204d45b446b18f3204e43584751827204d45b2474f860e365a0e0c23303821bea3a6c139026a2772389c2090e251cb60e78d5a8d631ac4972472995ca11344e2471d889a2a1238ccb3b0c122ef2389c37f24dd1c0e06680cf004507c60f886788cab03d401980b28c3706940ca8a788b5f2c3c588835b2451063668c818c8763065453d42b18e120d8437a861b11ce08cc2d782b107621952379ca8f14f61cec543444988922a1236dc6db0cf51bc60d489ee8ddb0ddc61e46e78666144a36dc697074d1b5e0d28a848c0f180c3038aa48d87180c3038b3c8d474a943a544e186ee29e226fc635168d136627084df09b22bd20b5c67102d5122e135848a88cb09ac23243dd86e60f7228bc3110c6105968e1820506fa383c1af8164866f152419b436f8b1e0dba1eec13907b9032e01680ca87630a5435143af87620ebc28b46c19006456235ecab922b22ada35dc10d18491ad652f8637141d1a8631b8c728d0f0dcc3434699a52619c46f6469391724552343c377140d19ce1af91cc895714dc1de84aa8cab0d7c30d86550ce5199677b82451dad19560fb82328283050411846118de2184476846538d222ec20b2c1650461193e31a8aae8c8f167c76146458a064b72313c1cf0c4e46ca2ffc039006a12aa1d2c539074a1bec2ff80e08c4702e4311463980724c7a317c56b1d89188e05d8c128bfb05fc3a745fb800e35d21d3c679074e19522fcc0b9017a2a122edc505149917164f0844f13c9170601c8c5e8b7334e44e6810b1445010611b8235008205022dac0c3142116ce2fe84178122105a15cc5b5057216ca2dac2b906020bf455d45b3959e0bfc60f44918d1a12422d8d2db20fd16ae8c08689217116461b085e08acb0b442bc870b0ac9162e0e791b3046a1bbc63445878afa15d435943ed963a18d458543a58c42184402c42d18a020af42b283ed260a0af416883a503222ed41398b368af71ab461f43a58a0215e41af8b930aca0b442808579057a4c140c883a48ad31ab462d43ed8322069c5bf43a5969609bc5da42d1857a0b440c88bb685a3140415e85650af20e941be85690e1a48848c0830d05a22e2c1f645698a020af42bd80830ad116162b7937482a3015c0a843ed8c620fb22b9c007250d0fb62b9858521810e962b285010af20af42c5870d01ae0e942c3819107d9161e1af8ec10b0d162e15e80d701b2))) (q (q (ReplayFast.packedGroup 6 0xef428d405d80ba486404440098012339a036c07700da008a00dc01b00e20b340e0407180e207040eb81c100e2006c188829f050e0a2a14fc3111a0e0ccc8c1428b8b1601ac075407180e2054c306862b03820a7c715828b00e10a7e0e0807102a618ac17a860d0e12006c37a88e700e2054c81381270b5e01c400d810b0a921ab414f8f4e85eb0bd4618860918750bd6038862b05170a2c6608ca7089632c2145c241189a314c2258c5c83830f6c038c0710516070216bc47326a2130a038c0710382006c166c625015208d40fa821a85630bdc3e6857c80e3006c38a8070853f1b9c158424786f2080432180c30e36091c129428ba33a0a2a0cdc4110335044e3848b568037006c14581130e12075a145c07d09050936250864483871afc7f841178516045c90d416d86da0b32089c07d012e044c00d8483233a0d84384816d0a721bdc344860d00820d4414083731f0a1af410081c282db46741b087090c1a0dcc020835105ea0a047c286ad0d7a08043c3816d0ede0e7c5d641138036120c8ce80410a92006c08984828037006c14f8c5d064a09342808c830626460c1988bb90d5a20144178cbb102a47b42618cc0849b006c5908325003614046418311053e317405a8c1b05f61ab45dc882f0266205440c877b0e820b5c11f824d048615f2192c5010036320c1928beb18760d441b08b93239a306c62e832f17710c9600d8c3b164214046418361239a31741208cc082db0a04192816c853f140400d85f91905006e03e829f068602d404b8343053e460c1b5831107ba16c45458ab515b6153457e826b040218dc1ab86ad0036205c3b1820b849e082c2be45b18a920bec35686bd04d618dc2bec5b1210515260c78b7087bb0d0c3d2829f812e0d0c1ee836124fa0bcc1be86dd0c1a0d448e6857d031e2e945b88607021615248cc86ad23ae1d9440991cf03fe1dc414f8dd1179a3d12303cba516e215248cc828106e61ab43b2881503fe1dec5e4457d95162b6c140922f16350f761a183dd15422f2c2be85f9179e0a0417a8dfd17d10f7631580d90afa0f745f68c2104d61ab435b90bc87bb181c2be86b71b42476485e86fd04d6205460b8bf70ef60f72303cab515b6181c58645af85ea16ba303c2010c0d18363068ac88d7b063c5a6462b8bf20d0a306c18f16bd18262258c3284230844380434380fa14041a18aea8c0f15243c9460389ae07222fcc361239916be17f8c208afb18dc607452ba03e205a280c07d0702120a1dfc2770f7e0e7a103c433086a0efc20a8022822b01bc103811489c3130c37c928a831b1dc438d81ff031907263558fd71a85070603e804080e301c40e081c9190507060e0819308962e921cfc35321c50896794921104ed07262258c708383064c5dc418d86ce070208dc2fd0391045608a811b0045050e08a8022808308940a1804103190e661cf8812869f0bdc805418d873214ac0c685010e1a26ec4e5834f098232741bd89bf041e270a1a7c9bb06f20d3c280879b13790d3e0c6870d069e14c41e78e2b06c24b2c06b80b10f0614ac15e89cb1d3e26fc35586431cb202bc72b44718bf22abc05d8a78869f0e640c684710a024884179834f099a0d3c355929689770de42704471831a0f3c7158471069e14ac25d82bc8a57064438e44bb9376272c4df837907fb103c32184ba831b063495b89c8831b1f5c0c683fd05a2117c3559159100221144e5446d8d1e0d541f943cf93aa0644547418d831a0e664e4819115050d3e543819113990636070870b079e327406c88b70c0d038694d89d28083050c02082250e1a0e54179855f099603840c68b0115062c1c355822b9926204c40a88030e421b642ef8a1d0cf50636112814300820384238870d072a0bcc2af818d098232741b5837b073214ac1158a851512103c1ad846d150e111c2738a8084571adc0a584cb0456139c083834f0d563f34223813d15a908ae1cc84710e4e16bc966857d01862c220c6c22502860104070870d0abe08ac2738107031a111c542418d844a01040a1870d01c208ac2af84e7020e0e541bc86031f0a0d741a78447031a2c42301c1fb0db508ae38681d7045516be589902f15b108ae3048acd163e2a942d78b1881c338ac819837b01c22c041158a8281c340cc1bd88970c1a26549658e2b0e1a157c301885501c2139c08385e90cf218cc2238b0b15362abc5618ad506ae08040ef46039c56075c3d844bb8a4a1aac7e34445897611122d7c27724223caa1f6c5350e161572020c143044a01041f644718a8a1524585439996222c7c5478ab9041e2b7a115caff155a083c56940418c5608ac5828b1d151a2c94587854506f214ac207835b259a22bc1f98b1710261a2434785310e6e200c3c48acb19b211c430080410e7908ae315835f0b5e0df48e182050c062c045418aff160e18d41ad852f11a20fcc300868f23d208cc560822b0732052c35b8cd315a5180e3018a8f150a2a248ac86ab108a2002301c3fd06b6180c2958a4b11a2200431a91870dd916be2d78b0115062bfc5568b07041e0d6c2978ad307e61e943478ac08b5f16bc5478a8514f20d6c2a492288b5f193c2a68b8d1026200c35e844b0b5d18ae3c2870b206603641bd8607163a2a345878ab7041e2b72303c6b70c9e45ec35587f88afb15f43cc9189251515f69668ad687db) (ReplayFast.packedGroup 6 0x2eb23b7c07316291d960398bb28e8701cc63e473f80e6330239ec07317351cee0398b708e7301cc5af472980e62e02393c07317711c7603989ea8e2f01cc641471580e62f2a389c07318611c260398a268e0301cc56446fd80e630da37cc07318711bd60398c268de701cc58d46f180e62b6a376c07316411bae0398b228dcf01cc50046e580e62f3a370c07316711b7e0398be28db701cc5f546d780e62f9a360c073196d1afe0398cb48d7b01cc53946bb80e6305a358c07318351aa60398caa8d4301cc62e469980e62c32349c07317491a2e0398c328d0f01cc5dd46859712476a341d293233d19f608f869b095919ae64685bb1fa9194e51585b91eed192e03a87028c2f139c39741d18c2e074231dc08b01e645ca311c073034601022e1c1a300e60104083818f19f2111c5bc4445828a06445234145990205145c243638e7e47b4152426fa2ba48248b0414598ea150c1378c65079a0d8c636837909a61aac4578815102e20648f687230e8212fc15284ff08e6111409a863b18f630140a28aee86c709bc632844718e909be5c2807f031e2bba0cac6df0dc2016208ac1cf06c646cc08a85c2807b0d7c18b91c125323c8401e8331066606540e78d0726320adc39c811f0d321c3a0cac35f2532470401e83330c463c84387864b01ba0f742bd826f032a1adc32986250466020c0fc9245020d194e06e83dd0af609bc6e480e71dc9192e01e8cef1ca9188e8e0836b062e1c5c06e82d100e606445af8f79177515ee03992308a931a0c10c821d1ccd11560398f79190910ee21d91b4854f14c42ca8095054e11522a0c53311ed06f60de82a8888b151404486430186111229fc4cb039114de1dd8ccf0dde12a2288c619003e19142888cfa8a47148c5ad868d16c5148e3478652839b0734595451589a21a4c45c90eb0d9245a2268c6890fa622e48ab86cf21d911560e3933c889f1a1432486b288931aac1bc8ad08763078481b4325899a493c248424b9b1a1ba20d4c2f7049506566d080738352065419280730a290c960d492ec832b06a40ca853708aa1b5a0d5c32503550e7e05491e88357300c31a8bfe817327bc05c8b50817b188c0d540b9817a02e45d4434394ce138451b42dfa63a35d20d5c5491431052602b8148834b042c0888b0882cb1e2c08586ba81f3189407c4073834a11240d481ab0af60b7c1d880730152059216fc195073d06ae0d4857b0a46192c1a1837d0a7e134452881ab08da1aac16f880114fa0bcc8c3927d0a821bf21a1c64b14a220048c38d4303522abc22780811555086e054861d0686086a325c57b089246740d48195151d11260ca84488af706a494f4449834a06a4224439f873e29ea2a8c8030e6e0d6c66c81870c02025410d44df8aa2137c5a74537832a15ea103c537040d124629384908c7f151435843dd87ba491a308c5291b79162e2a28a2c82d719ac0b544d989b22be2208c41117d90e7e148839e88c31b7430843a586ce0e920d4c195010601f40d4807d08c11506319832b170d06a60d489e089bf154426f43dd832a162a1dfc3bf1cf2087473643bfa046352c852439d85ee221a184c327228905160348117828a045a113c22720f90b9e2eb934c85771ad43218635142d09fe1878c46835713440d5424f9b3a20020d5c2f70ef1044e14082f7077d01b6049806c80e70a4403980b5073d033e8e48fdc80e701f40ca80730a82033c1ac831306ba47348c08331035227741738f7d0576044a067c1a913ad01ce03e807306ba065437880cf0e1246740d58ec101621adc0d489e30d560c22067c1950b16033c18985410226201413f80b506ae005c1ee41138352279a067c1950b1615041ce8af707ba1e9413582010352277434383570d561c0431b8017102a205c8f68763049e1fea039c195167a044c59d8455166501a60498069019e01cc011463b990204f4621462b8c02011c16c461b892a0b62306c1810e25033633485828127082406684150146024a304d17f0c95181e92c92768b8b482c9a645b18a0a28e22a7c10d195d0e7e0d58411032a06941cf8523151e0ddc457835b10261cdc4018fdf0dd21bac54386890c02153c224c4491505153e1668107089e2a121cfc195034a4a7c2a784d10d5616c442a87090f4a13c41cf45b1951a115454245af94fe2a1c1e88a8e88e311c474f41ab83560d742d787a50a2a0c4c0899181066206545db8b6f06b60b9c96f82bb175514560ca85148b5f06545da8455174501a607a80690309118623085c48b1706a44f6457b834a2a322a8c6430c6e2e9a123ccff1026205c40c87630e82091a2a4c0c30172298228dd0f501e914560d28a8888eb18141ac87d4835706ac0ca8b7e85071a2c23a86a9050619f2280c1051c2510461ee8195167d0f7630d83dd08220654189835d0bc22d048c0833106b60b9c96f8b490577204c08f88030e860aea1eec61b08220f740ca8b5087bb044c0ca83dc882306540d58b4287bb2d3c22a8b4687b70d941cb439f8d6e45821cdc5771d710d0e0fa838e865f07f41a39266864b190c35042cf8d5615ea127c2cf049d0bee19b84be85eb4abc3e142cd8a6e333c1dd8cc90a2a1f6c258429f8d5615a2145c0332559098e401839a844f3d0414b829b1fd6098c85b41c1830e0a5c113408986ea46f203bc63b0c7e1542038c433243a)) (q (ReplayFast.packedGroup 6 0x1fec40286b70a621c3481986b9000617f41c5878901e6096c13081e303e647548eb86090d3e128c28a47898866128c2ca4393831e1aac1c342d785fe0c7a0e9c6ab15b22a245638eb3163d03f602486590fb900ee1be8dc500ea00ec1be87fb00fa03d438180fd016a4804020806320662014386862d0102000c1c983450d6e0e2c0e9825d03e607ac3c484a305ad1e2608281070f463b1c415818f0f1209065b982f704811e8e3dd815b0919074e3d191d50e96048e0e981fc807700ec0598019016a01f40914805872a0c5c0abc08102ad0e4e905920c82af0df41ca839306561fec1328157065201d438188050296486a402c4f30abd1d8608588048ebb042c0c78b288c2b3cec1f58f3e891b12341f883eb1f4d0bd609a813916d507c617a875d1895055e1be8761024e14c41c9832b06520e5464e90330ff61adc413928903e2157c2ae84a309ce0184414882d02ae17b433d8615008220ae35b810710561f0a416c6b700e647548f086450082111c415c18f0d5a2d4a414c1ef04b9209e1be8761024e12942af41f186fa1d8409385310aba0df41c9832b072a09940f8855e888f01240c7854a83e30df43b0812707260cac28783290ff61adc94483952066128c27381f1088e0df43b081270ff604141ca82f3206614c4083831f031e01040798430863f0c7c120845116d509061408241104d0c7e18f8a8e904f38ec5db4447888e2dcc54682411769111e0c78add1d662c920f8c5c50d6e07c40ab85ed0cf6185402081070f86063c1c386af16d6111c5b441f183e209722adc127033e156a412c56f26c11e26267878910420a648578663216d20862fa8fe88ff720843fd837d06160e3491088248d231a3c3488cbe904b0cac9048b8690471c548f387129043406c18581e100361fec3d2837d071a470c1958b87068f174441081fd068e4c440e948218cde1c3a40fc18f0d0d1406855865921590c7e34780410a5e2a245b38f790996134c18f81c7020e14048c5481d8a6a006a402c10d10091fee18587fa900b063c5ad45938b26463a3fec5491c151fee1bf87f9a4fa0ca40f082e88fdf063c39c47c9821601ca3e1c7c307d60f8c88e47c3a2120fc489e46fd821a1bf23ddc7bb21920fd486547bb87de0fc486f478b860e347a3c4c78921e2198c87447898cb21974873477d961e18dc55746a983462df2320c18f03462de231ec63d02ce056c7de463da1c205747d14505876a03f476992fa838f14140e34617a49216522c5c7110551141e82d9069097a3e3a0dfc1bf21b5134696491b6899312d425b8fc2891b3ec41f18fa888db041c22c83d38346063c5c143afa19a107474143438c2e484a17ac75d02662e6216bc4a70a290a0e29788d08477141c729419b8a0e08ea03fcb9d00fe043e0c7804082130684020407f99d6043c039810900fd043e03e810f034e027a087c6a918d6066c6279021195a043c5ce419b99522e7435483d50efa1f242618ca509d2157c087870b1959043e4278ca880ff01fc04f8191173901fe3548381189e01fc652810f195a14d438582f50abd01fe62786a90d5a13a403f8c8919521adc9b283d31941043e297835b0d1a092c65441098f4a33aa060c4cd08e6132205fc01b0f11027e4f680bf013e29d205fc0bf057a492c1b080c11f0a285a060d24b0f16063c4e990210fde28da04fc52f057a11b404f40bf857a492c04f878b0e16213c53a409fa466030451b8a45013e02fc40a91ed1026200c3c5899514ea01cc15e86b70986299c0c7937113a60c4c2748d1103f21342060c0730f4a291205fc073247202fa04fc09f148902fe3d28a36813f1a243c582bd013e1c2c6498ff514e9027e15e86ab0d120de42a680730e6228dc61587f914ea1a6c53383430b161f0c8f687c90f7620541418705013e133423980730e6228dc2a6885117b60df42948a17235a0b5c246820f017e0304320863d021e04241d7819a8ff328dc7fa92388fdf083c52f47ed88a2116463347e98abe4aac2ac424f849e46a23eec6672179142635585088f731aac2c58f1123891c660c886e08d87064434946b9999e143c35246118ad637e2304d2070c11152e3618b310c0a2e7a292c719173908e60c0817f00ce345402a8022846704d409c8b7283131c347c2414380c608e419f832d008e180411986b8822b06247cd401d89ae0072050c35f1a0501e608a80791a3e0284037814289c31c9c0c98716899f199c330866922c5101e054861d08650ff62038039078d0bd61b286f70d120bd46398c7918d631fc292840f088e318c27680410fde1ee430842f589960d94267804106264084276884907220f041b5837d05ea2ebc6578cb918ae083c60a42f585ea13841fe8b9d088e2e42270c0d9195215a464b82bf0756449a1fec54b09c2313c1fe8bf889c3138408380c3088e302a17acba71942323c6598c550a4a0eac23982f50985133e7ed84cf0fb7063c5d344cf8a5204340c78bb5173a150c20784ce80e72d840c8818f145201f4565401b80e6006a020c07300810bc603982f0840701cc10147d780e6301a170c07305c11cce03987328fab01cc62c47d380e62a2a3e6c07315411f2e0398a348f7f01cc50a47b180e62d323cdc07315691e4e0398c1c8f1701cc538478980e63312237c07308dd1e0e0398c208ef301cc532477180e6) (q (ReplayFast.packedGroup 6 0x89e14882268677151419d40bd84d609c460040b9817a02e21f7c3ef020d10de22e8088885301cc2148bd487e315942bc919105a10fae0c98a3e87cf064c51e43dd83222e0a1e6c19116f102fe1ad852f031e1cec39c91e3017e20021d8c86f096e12d47ce43ab89923ee425e915684f308642cb824304f21da43b387e70ca2159a1d2cf9710de12e484f4345840a0d7c1be8344872f3ec489684b922790c6e2bf84910d1a149c18d87bd22ed0e4e22981068717152c292437f899e140432e866321690dc694781a306cf063c4ef435782c2056c78d43478d6e1452199c19318ed03e60d18c0280c301f4030801b01f24b2c01a870b132a0cf481980d90abe08ec34a81fb06660dec27383a50d6e4d940f785dc81f3006c030870b1102157a030c0f900c20104040810703461fb2106c5e5020d018603e8357110203e400d881d06ce01f41a3873500c21bec37b819706e207e4182807500d60506075814080c303e403e83471d962074310804100364b2c06e820d0d360d5c27384a503f617cc0f985c90f9201847988f4b1e6e4d0c7a3435781f201f400d804125960d5c2af40f98036280c26880f886e3006c2a98601008e1b7424c819f08c208841b2c09101e90d1e00d92cb00820d1c1abc70b07a507c627392c9094a041c9b281f0868f006c965881d06ce1bdc2af87d125921294273810726ca1f240f843418cce1984878433f89be04d415f40db831e137a009c0190026036a19ec01b0e160e52052c0a5242a002219cc70b0abd0c7e22c8106860b11f425841a9803606a2174c81d0a6a06a216cc3cd020d074e0e9879282af1c340ab42d78d560af2169c6490bd24652167c5f7059e39ac10c8e92859f085c10e9016858b069c167411189b213dc318812705c204447b3425b86ca1c1c1cb4229875e106c74041a98f2e005c24281a90626096c11486c285630eac08342a1898e13f426242658a8e112212dce210af5095e2718106848312542ed421189f20dcc10842158d1a092a0cec19d0d1e1fda088c2150e0204443b7421582161bf20f8c1f11eba0f8c7a941f187d607c2104cf131e363c5c3998eaa8407063c5bf41f187e23d420f1c37f0761074e3d8884f0d75072e106860504e6403a0d4c0dd0e321e5c01ec07d007a005a0bcc0bf054105363498cff0f6102fe356837305ee0a048c3877703521e1c37f82d30f6207fc57d4017890a1e5c0e586bd06c2005c5c987be802f1c7424281cb0d7a1e5c0bc80bf1e42080c41788150ef6153432b83610f960dc411e8637062e0e341988333002e1b9c68382b10e11005e31b823d0cae0d5c100826b002e0534162857c83970d6c29781790f961e5c242871d1ce648e4384881306ba0c4c4018fdd0dd216ac3bc41798f2e121438e830d06f61e941c6870906c21af442782bc829b0ddc2958704823b1c341f240ff8d2201ca07bc04500d202fc07b80ff008246740d38d4c81ff02fc02280f7243e05e207bc687032202fe05f86bd00d201f437540bf80d2011405f801b243e4a0a05fc01b086d01a60c78687031e006c0d0871c808b0114376818f0e4d011602286a100d201cc14080be80d30c5403440bf80d20bcc02286a10e7e3e0402286a1027a1c9a034c3dd09c202fc39f80450d420dcc3cc88130e6e200c03486b115ee470c039835b0db60a042978cd926e21c6c10a8727030e0a6c44340698e7e011435086bf041e1c9a022c04509c20dec521406185fe01ca022c045061e1bb40d18716808b0c34376830500e60bcc0d0809f0ff602fc358868f0c061cfa01dc03b0652473201dc1e106160dfc17491c30f4a0e548e6832b06c20d1c12e400b801600d68e1820506be32540fa83e6801700ec27381070076139c9b288050e1a0df4005832b071a00ec0fd85530ff600d435b820906820cfc819804501ea19540f7825f23aa01843e180b50395018693182e2808b07ec19c864b02961adc769921b0946072c3e1403b838e14c43fd80350296201435b837d00160cac1c682f304120ce438690330bfe02d4035808103de07ec01180612436041408381cb0f86074c253847f0076057402083bd029a177412b8bef14f60c7c546403ba2ae0fac899403580160cac5c9400b80fa00ec01a8531100a1c341be90330ff6052c022800b1da611f490d8329051a0e3404081ef04ba475434f84ee808b1fec01d837d100a1c340a580410d6e020403a870304b609840f992cf23aa0f1408387c3091a07c422c82330ad100ee05a8045006a14c4402870d06fa40cc27480690102071c256817f000600ec255869f0b2a475c0798260808b011404980cb80d61fca022c7fb0296201435b803509021c341be9033047a03740bf80f7243611f4194833d051a0e3413285c500761ae408380ff0aa604744a38425008a07ec0e5804903a6078c06581550c2a397c16b8f748197090406586151cbe0b5e3338cd6848345a41f5914a83c740741f5903083a73f0c1f58fb483970e4c0e9411d873603cc03840ffa67a12ac34f403b890e4cf44a3855305b100d629888050e1a0df481987fb020a00ec04980351b8a008c08e817f023203fc0f18611090e0e2c254855309ce000c906819f0826072c35b81070f86074c0c7882b05ae09021c5c4870c221adc25192a3077a0eec12e85f303de14520f1c09306fa371401a80230232) (ReplayFast.packedGroup 6 0x70c00684ed044a3fa420283ff000a3f8c7f280550b1e16ec014849f07c239943f087df01e6022c3e0865103de3f3c00087d88053070c006800500aa0ffc7f284051fc6009c1128fe9009a35ac32b84850cc63fcc7f585530aaa020403d81ef0aca3f3c0148e650116008c0d98ff1097a3dec080851f084e16ca014ce610f2a04c432880e31fe1009e1128fe9038610147f1858f07fe3f947f081fd0d8e1b347f88fef004e20447bd80291fd901462fa8fed087a0bc2006c1c3001a0ffc7f2400d847e3f8c0028055044a3fa42dd858f0386020c040807b002e09a40f487e10fbe1f043288e611cca022c01180010ac63fb48f981d9047a07747e740019cc23994000805100a648d47bd8fcf083200340f780411e4605847f041e9844a3fa42dd858f03860f84242845707ee01440298f7b1f9e07bc12c8fe103d208b2134c5bb0b1e1e843d387c10fca0f8422f84f109020eca11fc405038708947f480df120e3f8c7f292c924c2070c7f742259d963f94204822507c63f8c97883fd00723c8c2748005268203cc0c18e64844b07ec2048ecb1fca0f8c7f192c91fde4bc47918fe1029e0a6c37c822385b21a2a108c1931661082e21b848a819f033c45741cb821a02c20dfd333192506ee220843d06c608fa0c4c1bb0312434c25e90e4831312dc0df4187869a4c7426e415982b22cd412d8b7d0ee2061c5d892cb05222eba0c3c25b16fa056459a877106be47345b686ad0dc6061c0c49221260a2d241888a8716b6148c1aa8211069d061e12d8b7d02b22cd41af91cd16da2ebc1518a87062e2e4c8e08b49066214bc6e0834f10262d6c396855082b305644f381cb041605644f3818704d2096c5be87710e1a488418885170a46430a105c25b16fa05644f382250397082c5d7418784b62df43b88b4906fa061c8198bb0830f096c5be815913ce1dc40c38baf03424c1454341878c0a05644f382730cae0d64371825b16fa2d241be852f235202640d0880910162a1c3af872523020c5c111818716b6148c14b81ca854705640d089e6852305644f387710e160edc22f8b96844b05644f3919d172e11345d0420b88ae2e820acc20b16b60acc5b6828106e608945d783f317620c9459a860506a2148c5a282f70d5a1dcc3bd872105aa0a8c96a815905210ace1128baf07e62ec41928b350c0a0bbc5be820b0ff62d2431b826b0616148c31890bb072a0acc85b43f3844a2ebc1928b3505de2df417d8b4904d6036426f87710e1642fa192c06104b62df401a8b4906be2ec4297820b16b647341a78b6c841708945d783251762096c5be835d23060c448e680b506d62db45a486ad1b82204c40b88030ec6082c59a82eb8a5e0baa105c63706b20804135820b08c90c963b883250e16075a112c77104b62df438681d7044a2cd43b8825b16fa13041bd8b6d006a2d249658bb10a5e0d3c5ad42258ee2089491083f2844b0fec207822503ae2df2207c7710e1a0fce5be822587e608921fdc77116b60fec386870716fa2ec41b68f7917550fee19282f30ee220145a482010abe132c5ad835107f62ec42898ba106f62eac32181df16d90fee34781c917550fce3b8930504b62df2192c07d0d522a1a177c1a3052301f4543425b83462a1c1c0807d079908960d18a8681630c947ef409d93be0de415e8a3d0d56027451f8473099a14a4457881523da0a4204ec01713be0af404e84491926204c401818f138a13a41fd409d802e143c04e80b1245a28f41b389c509d20a4c228809e8163277c2228095044a28fc00b82bd13be13a41778095044a28fc00b84e9240a02c2112c0b1013a0af44ef92cd044a112412d8a1a81630af435589df06f228f429e88af102a47b40588a3f08e6133425f8529066d02c604f8017147a02c42738450816328f404f8635057a1aac04e850f0a061434058826f0e2214dc22840b1802e277c1bc82bd115e204c401809d0a1e140c286848d09ae27141fd84490a6e157a04eca3d14760274058833a813b28f451d809d0677112c04f409d94760af451e840f13be0de404e833b147d027600b82bd13be0d9c4e284e9013a0bbe2248c9323920fea04ec01706ce271427482bd0d5628f4965870713ee02741f2848d05b23a3c1778e9c8163005c4ef83f3147e02c42748445831e27121f9ca3d1476103c4ef837906760af2058c0951476005c15e89df0a1a02c429692cb0892324c1ad881307e61cdc3448187020a1eb21fdc0170a1a4dc48da86891436047c3d642c787f60b1a1f5c54d06f2064c8e58444879b0f341f589e6879b064425440d181a2069c1e643c38072133c1e142af8322064c15744cf8a62308a253c48d094d132624684991755131e30b8466898b157c961850d0a66119c2ca86ef095a4922255c1a716f512a60d38b7c894f0b6489943e187c2179a237c3e108dd0ece1f083b287ef0f8493a410787ee041a22dc45b020d114622881068933136c083446388c6041a1d6c3ad020d124626a8106891b134c08343e987d2041a1f1c3e3020d0fd61fa81068757178c083439787560e5a18dc4cd06350296052925e842b149c10a4485a72a2082230c0fb0a0903061b680c080f30c3c03c445d8cde1a8a22cc5df0cd5114e29c867c851703cc1454449828a291a12dc25b03510ff62d183fc85f71e1400d42e985d24c6a148c54505f5))))) (q (q (q (ReplayFast.packedGroup 6 0x114418f85a30b3e16840d5846b038906ae0d585ed0e22168c2cf85a10bda17bc2b58061053a0c9c19591d507ae11440f3807d03f607fc138826d178107fe22881df0efa1964180907c83cf07cc12e41ab8bde114418f85a30b3e16842f6856b028a319c030829d08662f4c193832b23aa0f5c0d5828b04c106ae2288bff035609ac0efd08d07c6426a0e2cca30c8a0aa207fc1270f9203fc7b641c18346080a0dec45119f106b641291da83531aac4578fd10da50636183814e82af0ebc20f822882770fac1e64121841a123436c41158036005a061c4150a3502ee347860281130dd4061864319fe205c40c87630e82094c6f880888163063c34c40af891a0834851406d88c6272a010c0410042467403683cf008200848ce806d05a21aac01d870d015e1cc435b814b218a03c40c640af808200848ce806d05a202c44278191138101b605880af008200848ce803b02ae01b405d8b1f15662a7c1ad82470f6a2b6205dc04102ae467405d8ab9041e1ed456f40bb8d561c342af84cb24420bcc11540b1815e0104010919d00761c345448a8f0d5602ec4dd81570abe02c425d81591ef2139c53d82d926ca1cc435b914e81770104010919d00762a3c54486ab0e1a02ec53d87310d6e03c486240bb8a5e0d6c35580410d1e3de48da83211002201c404880b230e1c843af87250f9e18cc33b8679268e18042ef8a770daa02640e040af808200848ce803b0e1a2c2c5428b11109e075c561406d8c3a1c340de40218076010429980e100422a140368a9b0a422c441ad852f0322272c01a80a90c9e146c0d488d080db07140108b0b00da2a1407080af162246a440091870f32064456a87fb139502be0e28021161601b454282fb0322272a036ca850a8e0384557826b0c9e036408a834a8043038403680bb004218141ad863508ae0a0c4dd402181c200ec05d84fb038a010431a86ab079e265438588970c3e115c228818d015e00848bd920723ae04840d687c705da139c1dd813a815f0d8401d870b132a010429980af262a459c33490be831b1adc3408fcc817701b401d80e10c6a02ec5c68813102a205c40191ed0ec6122c0c681df0ff6002c8d48b1f15be130c58c41dfa3522ae20c6c03b132a1c2c17d833d0d12157c55982f30996099205dc03b00da038454480bb151e265438582fb067a1a242af818d14f102ee12791a914fa20043fd918719fe29e2036c03b01c20104299806d017629dc290803501522a3c25d851b23a60e6424440bb81c200ec020806d0c6a14cc5c68813100602ec54f8521006a02a458f851b19b206a63008488817700ec020806d01762654385852105f60cf4344855f15220636179853e817700ec020806d06f214cc05d81e7006a02a407a851b0012024424485410102492205dc03b008201b40708635171a204c401800b01762a9466c86010d72114205dc0a901ea146c048922d08a101b601d80e1008218d4036852105a206a44dd89d5171a4b34228852f06b6204c4e684e704c501b64de819114ed00ee01d86f1031a1f340ef86eb06b21bcc34c82150ede01b43cd820f0fa501b637886f30f3220643a0881523da1dec02087d302961f5c1ea928b0e0202ec769801700da0b6424682a480771e9438081df0dd61a648e38cff00761e6a0efc6990082006c8ce80170353115c070418d8d321bcc02081df0dd606a429d88cb0c4a1c0407086350f9e204c1a981ff0de20dcc14082f7031907fe2fc86ea83bf1a64379879703be1bc43fd879b06ee1e947bc870083bf01041ad80a906be1e64409880319b218041cf82370f3607fc32181df1a1a1c020f3caa5019e2a72058c35b042a1dfc05841c5838a082c34c41c581c201040e281e70a420b4401a822483cf13ec0a5837b0ff640cc54f8b1f156614bc23a8a88838b07140f381e99396064454241e7838a052c1bd87fb0f4a40cc25d8b111ef22b0a0e2c0e1008207140f381e9044b02a402e80f483d304bc238859308ae26ea0f3c04101c207a409781e70a1e02040c3922d047d079e07081e9041604bc3528081047d07160f3822d041607a4097814b0ff6181c0c387fb00821c2c07081c508660eec72a8224838b161430892070d6607120f3c0350296181c12491fd0b7e17540f38143068908fe22b8224841703841058457002d082e097804102961f4c3fd805d0f36082c49987cc845b406c0a542258f7227320f4c45101c303840228613161e2c745468379044a2b741078ab700160bec58b81e916490896022837b0f4a40cc0398f79164907a69668a8c83c70c9c98941dd887a10fc77641d98b4a168c73441d381d2074c0ec84b9097a3bea0ecc3cb1d6d074e7808f07096e3af20e1c1c307ea0fa477e41c39df6241c7814131a3020d741989319056e047c34140e38322137a063cb890a29022e98387ac80f7069c1ee4065832212aa028c1e304fe113c3f8402783a61042006c027001a02042b28ff2809b112c014c3e713c9009e0008fe7004e0fa47f2402787ae00047f385cd0bae3fa43628ff0801b00047f3848d09ae00347f486c50d961b447f88fef1fc2020c9ad8fcf1022010420c800505ce3f940298050801b00047f3848d010600047f3800d00023f9c24680271ef612dc2008fe4804f00047f393151fde1b3c9868fe0801b3fc406384b51ef601947f24001804e) (ReplayFast.packedGroup 6 0x33c50f80ad1476005c38587d114ae278c356882f102a47b426182bc819f278c06781931475033e0678041031e278a067c9e3002e033c52b84e9057a213c19c8a58819f005c0678a2f204229641aa8fdf100e1ef413b82bc819f044c15e409b85fe1a3c26b826513bd022e8ef800d03f9015e15e801708d227dc04d89f300ae27fc23984cd019e1cc404589f506fa27c44eb84c323da0c4440a92211b82027a067c0170e162814067837913ad022e04d89f30e622f6c4fa863f1379015e23489f7013627cc4eb8c931026200c3958017062613a408f817d0672015c50293710d120a14045409b8136281442789d68137026c4de8017204227d41ce89d681370bfc26b809b04ca275a04dc0170d121a3c4ca8a048133026c04c8bde810b015c0424229831e1ec2112c38521b9087e83d81fb2145079609681e5065d059627684e7004205940b6821f15ce064c0ac421f8b5e064c9668aee82db00840b6416589da00840b2816d8ffe2ba20b2c4ed00821c1c1ed84ed0082139c26581650e0e186411d80c9080619ea0b2c02102ca2b9c58c843b15890596010847302da2af4577816504f905b61e8816d159908463468158818f00343a5404386ba005c1088043043e031c1438461056d087e29884e70946125425092e0818f031c1ae926b056e053c19882890b5a0e44385869c818f13b427483c08087084410f8225076a010c1e485a30f4a031a112c639029d087e3d2821f076a1cd41a3421f802e08443d2835d056e053c143849b07860b1c15e86b705ae05440be8189008205840ad8f1e8423005c397834304220aac15681c70f5908461ae8211002e0d0c3d280b52442020c06c82bb0082052c31e4211a4263b82107c68d13dd082e1d883a4810b4b04042420381e610cc2d941ff83fe0fbc1f4910283ff443c1f1912e83cf00342f941d983b2037c1f1913683b3445c4839102835f118c22d807e834b087c0d54199831e0e2a094c18f0dc104468f58758812b1c7c094405580620ee2012d32f0e220a7419391b880370df41c6932f237100362d2859f0b4217b42f7856b0036003403f845b013e009420d83e3083a0eb41eb9099202e450c74981fb03e603cc86b905f1dfe0e1409482430f3e1d22012c01b0bda17bc006807f08b6027c012807d01c100960fd81f3003617b42f7800d00fe116c04f85a50b42167c2d1802500aa203c2c4819901e6044404a83952246424c80882ff070a086421441998b46167c0cc908b083e39d20ccc6470b4a168c2cf8199083e076410c8be483334024745821717c9025604f80f3022202548818ef52116415c2e380531cdd0446863907720963ba42e3805301ff090c0d78199262d025604a903f1fa60e1410c82990852079c0394095813e03cc0a9816102b602547ca8f3901fb03ec0a44095870a025413d87690ece1d1c32889792672400a04ac23d04861174332405588b6447c8479107083e07ec0f98e8d21a2416407983850b8e014c9c78ef8804b17bc2b583d6801b01542cf85a30bda006c02285ef004a027c29984330c8a16942d0809501ce156400681fb211e3b7483b82dd0532053c0394095803617b401280f1013d01562f6801b004a027c07885ef07c60fbc2cf85a30bda006c012809f072610cc2d285a10ad60f5c006909d212a07ec0f980330f0241e48208f9705320b240398c5526321d3a012c5a30bda006c2cf84330b4a16842f7856b01ba4cb402a83d7012a0f8c03e81fb051603840128073000a03f484e829920f103f610c84210eb102562f785ed0b46169400d859f08664cb402a856b0b420f5c03e81fb051603840128073012a03f400690770532423a07ec219000902565f282ff218e10fc77440558b3e168c2f6801b0b4a16842f780550bbe01f40fd80e1004a01cc02283d3132a0bfc6618bbd06f20e8a02ac045019210542ed864500aa09444a380e103f607cc06580fb07a64c3c342829f00910156371807d03f6038407f802583ce0f4a00dc5ef000616942d1859f0b42006c371805501fa19142ed8433265a02540d2852f03fe009466c880b0e4a12cc08284250222053c18883150905044603e811083ff114430286de834b17b42cf85a3003603f40d286450dc6162a0d2c5ef08a2006c02a859f0b4603f42d28433019214742ed8645000616842f6856b07ae475403e81fb03ce0694333865903bd0696297809519b2202c39284b3020a10943b081a51585071603e804081fb03f402a85ef08a20c7c633807d0c4506ae1088bd081fb17bc228831f193e015400d859f0bde15ac2b786b300fa1b8c02081ab0d5603f4223803508b906ae0fd839480ab17bc228831f08c629542f78463002e006c37185a30b3e17b43228533092617bc23184510b3e168c00b85330c8a006c2d285a10bda47540d581ff2676118c2198451038a35d40f983e300aa097c35a912483ff1a3c510831103cf4c648c141c5a28619648a441ab802e1564371856b0ade09446988a5b05a21acc34686ab22960f8c894401b8bde114423185a10356006c00b899514c1006e0d585ef08a2168400d8995175201f40c78b10835717bc22884630356005c00dc01b0d8106ae2f78451063e118c2d1859f0b4206ac51e81c5019210cc20a8a61236e00cc05541c58b3e168452c85350c420ba44fd8a1f04e20d241f841ab8bde)) (q (ReplayFast.packedGroup 6 0x271c07b86b3240e00d41af831f008213cc07580f5002600240a081f50ce60c8401d8329120e0a7c1198fb4812303dc90382bf00fa0c7c3008047008213cc07580f50a36004c00480910282125c0fa8321219e4464366912481d718040238221261603aa194c65d0cd24232158c2b10446086c31783d70562088c10d862f03ce0d1a158c5c106520ce41a1859f23b6079c31781c7029a1bbc76682b10ac90d1e2e082b68687170419943398b820ce219ec1a100850ca62e08329067319c4199d365056d0ca62e080f705fe0f5c15b42b18d56034416a83cd0562444a193c48d22ad0c96106807a864711b4320432187c6037c1ab90d4863f01d462f43019d1e241c74c42ff8ce203dc0f342eb892200ba170c393101e010a16fc0ed004e0adc021841f03fe19c410942b785d60ada163c2e1058d0ace168857905660b7a0d7c13d086610c4338850f035d0bee1b8883e858b0b1416b4065805218d403d402980ca00a2178c191174d0b2e16591010b3244ea165c58f0b1a441a164d04d05920b2c7df42ef8cd2199c8a841b1846a06c2175c3f507d20fbc88042e996f6115c5c142e788ae01fa166c4510726027a0c0c13d030246ea157c09f089628f2026c2af013e013402142af81a21134032420f855e083c1e64129859a0fa409442e187d20fbc84242dd85ba0fd4483913085bb454c1f4913885ab1324246849906650b3686983e321910b1e84a83e3210d0ade15b90ff120e443215bc3e301be44b200bc46b002d0096012801682cb059400b411d823a005a159c521002d0a9e1538016855b131400b40c98192005a155c7ad002d0aa6263801683e307c400b42a38ab6005a005c00b002d0a76402801685370d0c00b429988ce005a11dc23b002d071e0e380168337066c00b42978fd2005a128c251002d0a4e1f2801685231ed400b428987da005a143c581002d0a0e14e801685034b0c00b427f8b2a005a0cbc197002d09f6149801684ef0aa400b42738ae2005a138c995002d09b6819801684d3225c00b4265a56a005a131d221002d098695c801684b31dd400b42538aa6005a127c4e9002d09262738016847f14c400b422b89da005a114c707002d088e386801684371c2c00b42138abe005a108c55d002d08062ac8016835f155c00b41798aaa005a0a6c535002d04f6299801682530fbc8634115808a038207bc60b00c218ba05fc61b249102c6010816d01130b6467c4045808a01e60108cf880d31f8c55440458102114201ecfb51f3a1ccc75e403b9f52447425e9100804f06bc1158042802f094c11f803b002e009c08a91d0807701a401e803b01121ce201dc07904a5005e058823f002e094c3fd803b031e1b840138045047e0454343873b049e1a4a058c0b1045200ea058c027008a02fc135823f002e02040138045016208fc08a820d0e1e42ca034c069007502fe094803a80f30c4403c40b1847e005c03e81fb004e045438783950905025e1bd91850bc101e6013823f022a2dda013c027007b063c01dc253047e005c03e803a804f009c129803d06ba01e432b80f70a5e0d6c39d873d0d5a025c9b88cd90d12084430080b110261cdc16686b70eca123410087d7029613d47df4097804e1cec0a68800807b195c01380f706b6094c01e873b02f21ce201ec657004e03dc12980bf027a025c01e86e51d661c5204bc23f002e010410d8096827b195c01380f704a602fc1098105027a46d440091872472213c3ea413d8cae009c07b8253017e01e411f81150e261c043c186ad2472204c40a880323da4dc434482e109d6092437c813d04460a82124c48d0df1084e1bc865701ee08fc00b821300fa1c02109c52f06b608fc00b868f236a201c405880d0ee61c9425982130f1a0a0403e86f084270c8c10940798832009c12980791002461c124803d0082063c058873a8493009c20c865701ee09240208097031e1cec3fa876480f31064129865701ee46d49b88fdd23ce1a2403c809710461b5c1ae8201862645920a6d18701633dfc34940798cae03dc8da8253007a010417587ee804f094c3d28079047e045412980170ff6009c3438089829a46d2013c079047e045412980170ff6009c03e823f022a02c467f8813031e200c8da86ea80f308fc08a8253002e1fec01380790e2a080439c837b0616473419480890d1501e612c807919b5096603c823f002e096410d87fb04c2098c39e8739029a47fa131c23f002e086c0874261847e005c10d8041022a207a12cc48300f3096411f811525321ca41bc80790dea11543a14079847e01e400b414da392053212cc38104a7120c124c23f00fa005a123c43d03bd090e03a92fc847f1b0c2b080830725074e0e9820a846f0de42a38705102a205c8f68723097e0a8427f848e84570c7c0d7809e80f701ec04f41b1877e034c0d54113a1be241c86940cf822602b404f801724420c4c179811d019e1c3400b82bd05ae1adc246916103622cba089c0cf015a027c020818f0082277415e86b705ae005c386813902963f32067c0ad013e1ed400b40ad8086112c1ad8a4b1002461c4f28c930579010e4f1854d022629641158a2f1efa204c40193711fba1a2452b80cf143e02b451d89e3002e063c0208313023e13a402184ae8457033c50f80ad0f4a28ea089c0cf143e02b451d80170e16044c3988a2e8227) (ReplayFast.packedGroup 6 0x198405740bd88864d7422187eb05d901a60348135265d01a603e80bd02da123405e807d003e07cc39a8069027e097c7658ed9005e2aba05ec01f03e61cd4034813f04be042c76580bd09220bac76c80d0817b01a408581c080d3007c034896d00fa0ff408a81fb0c7a02f415f800b038102f603e81f3035a01a44b681fb05da045476584910416141c05e8661048a0b2400d8bf8817b01f40f982ed022a3b2c24881890416141c1c2866105923102034c129017a042c00f8735027e040c09c8ecb00fa01a406981c0827f03cc109867104fd042e1118212820701f40f98ed90206024a05ec129003e0ff439a810b0a1a4cf4287813d00fa07cc08a81fb027e10d407981f9233e15dc07c80bd1db2040e24881c0817b007c1fe87350216143499e81fb027e143c09e8435015207e48cf857701f203cc03e8115025204e47658257017a051207cc2691abe0e346728e3e817b01f408a80f9017a040a0a2c07d022a177c10f81611e7904fe00f83fd0e6a042c286933d03f610b409f8212817b034c05e413fa33e1bbc3088627073504e600f8735007207cc1fe800b04be03cc109827f055a19c41324129825204d633782128253172400f83fd0e6a042c286919f2679042e00f82810e69040e0698bc28203037477d9095202609e482d40eb851a052c35b8103087211fa069c2eb01a3068c5ff40c982fe11f41714093891a05b2027c23f027a1ea200fc213003e024c02780f305320024069807f01920b1c33381fe81934cec199404f803e0ccc0278ecb0191013e199809303ce007c02781d5016e024c2e685c9058e097c76c802f1822198489883e32221007e049807d003d013e02780d107de0fd41f490551d964142068c1f3259e0ada027c04f01a2037c07592cf20c903ae765804e81a3013c9679052809f024c15b80d1009e414a068c2b701260f8c027905a81933bc41f18efa81773a1c1f18e8e81270ccc0cd82130ce2032403e804104ae066c0648213044619bc765809303f206c2049c0f3058e07cc0fd825f1db204a41c28bfd101e2ffa027c5cf03cd007e12b8114801f02ec0278213049e003c00f826d06f61adc01080d1012502ee0278213049e0924007801f04da0dec35b8271094212940109365017603460c78386817705547b083e31eb1013e109824f0492003c00f826d06f61adc13884a50fa200849b280bb05b2013c09c81350d562d4c0858f608177003c00f826d06f6084c127802105ea034200fc213049e003c010801f031e0a745db8ba3169614bc67f88131006478c0eb8b5c803f003c1ca82f30426093c010829d003e03ac5d48b470176075c5ac40eb8426093c007818f0041024e109824f0492003c116936501250346109824f0492003c11693650d6e1424049cfb5042609244838213049e003c116839503f63f0a027c21304924d94127800f045a3eda00fc21304920b64127800f045a00841ca93651f6e05547b184a32216037c0fd913e801f084c124804f049e007c0498b7f16f6003c53f401f8426093c11f821101d6007c08a824901a211441e940eb8426093c020824901d5024e1098249049e040402081c101260342080c13f0382040409fc213027e128c124804f049e4d94265811515d22b9435582d91ec608dc0c186331d2e1f1433b413f8476084c124804f028a093c0648601027e06fc574413f8382040606882130492024e16c8100801f0b64027821326ca08fc10884cb001e1d44228880f17062de400f814502b643745b3868f060e2d52007c213049e013c4078b7909960b6415291ed102a1aac9b2914f1f6e4ca467f87cf069a05cc1728b430c664374049825f02c2003c7b141018426132c09a86ab037608da044c18f174501de04481c0809f0e0411f82110a7a084c12793650996068c1b680b119f205b485082250d5640341c28383229e204c40a86b702e60b6c0da91ed0e420b0c7db9063097e1b6402792bd08f211dc1d587530eae01dc1608237027d007e30c824d003d03460a98cf8814b08340d4409b866a0fe2039c04100ea00241bf809b05360f1411784a10ade15ac0cc83d30d66012414f8285061601cc32d822702c215243ae409b801206640ec40479f660f8c7d5403788fa13ca004c0030c020ac40bc8253001200dc02380a5010b05c428f8101029100de0138015802a180402380090562094c0bc8003006e052408080a50a3d00de00486710562005427980410c02011c114822304a6000c2b28169010a1e0401b833d2562034422d809a81a312740c6878b092e1a5c0dc409b8346112404d8a1a802b00240b882b080130ac400482230ce208a400a83210082093c0e2856502f605dc0db81cf0652093c068845b041d073e127817b02ee06dc96783d724c207f434b82ed039e0b1451580f10d56424406f90b0858b0b1489480df22d106de2d392c50c6206dc9684339800e0f620e2c32103890ca619480df07c644ea194d107120e446a191d089120e4212190c009044603aa17fcfa7120e3ea20a0d0c72202441484281f503de400c82882170cbd03ae0a985c2802b002411182b1253a0c7c12782fa8013009c15880a50c02011c1298003001205dc00a40a584420d9464d4009801218b410d809180fa0c8c020403b814a0502004c0610e2201ac17f93650562094c0bc800306be00d4048807d00c2))) (q (q (ReplayFast.packedGroup 6 0x2b40859365003e15e4187816f03f61adc017402384c64d94056801f0af2008c35584a7005100be1cb890707ea0342011c0bb007220941e38099015a01bc02786b7022e081c30e860f0176108c01c8023077a04f400f85790006014470e811f02a601642e8802f038e4cf2017c01f056a183406b802e80a3039c0288d1125ee17640fe4051813202b4073806f009e1adc08b82070c3a007c13e8369000602ec0a3857903fa4ac40f28051011e0a540174099817602b407380390212007c2bc804f242608bc1e285ad03a23444246811305c202646374109815a013c08480e783f207cc073410986020fa41fa8e9081cf02ec07381fc817702b40279365021202ec1f483ef1d090426056804f056e06bc00f82de81cf00e4056819b0426013c1fe84e50ce24872063c2230cf1013e056801f0212031c15b804f0f8a0fc40878e070386084c12882230d5600a424682d922661adc073830f013a044c1c29094821f042406382b700660f1c2b5856f0d66007c02787c507e2084c111810f05b21aac16a9132821f007c01440c78212007c10982230aca031c703802f803e00a4246802e8213042400f931d07b10426084935f26761eca084c01f0671033e88480df227902b6056807d02f6098c2bc822b049e1aac0148393019d02b603e822b049e053411482110a220b8405640cf80520f342a282d9018204ec4ef40ad809a02b406789e5021e319c22d82930211043e5ca845b023a0422067c0ad034e2792056c04d0052063c1318317008101fe0678a60809b01fc056804d0fb6010203fc0ad00fe013408740ad82aa0b9c021407f93ca117c5ca404d804e08ac109804d043602b4021807f08ae06445ca40ad82aa02b4178809e815b117c0568a6082ab112c226809e80db0b3403680e082a711ec33f82aa81fb03f44e54149a27e037c88541458076055405740fd834e2b9202fc0fd00bd04ce9b3815b01a502861198c5b02662ed201dc03b05fd026e02081610135017e0b080ae8077037c1f18fb0806b0d7c04081f903f63fe400483948023004401a80f301ad00d611c803506fa0044102805f0b9200340ca834524b2497c94691c303ee0a3c05091d680230d7c00891e9040a05ac11881ed270e0e82008c35f01ae004c28d801103f200ea09fcedf0882077a094c1290d562ba209cc56d0ad6002c32641358492016a094c6ab0381040e20f821d0355040680483e3202d03b60ab81aa81cb0c8c1f180df212d02c607280b1083e0692072ce7507c639da069c0d307c6037c86a40db838205b2069d0cb120e431a058d09907c6422a01fc03f09ca4bf412082e2808f011c251824901624d940ec40b1808e128c0588fab02b607ec86640b19d9609241f18fb302b607ec86b4047808e3c740ae8f65049202c47b48ecb0e6a3d7c1f18f548163037c4838f5500b63d7a023c0b1049202c40aa80d31f823b2c39a804681a7037c4838fab00b63eca058c16302aa3eea04dc04102b6059c78c809b07fe102420280810162396c64c80ed008502c631d8208813701040ad809b01a63c5a04dc04102ce056c78c805b0162037c765835680b7016c01c809a81a7241c1f183570e6a3c52058c15b1e2902be057890701be3d42057cf5d07c63d4a02ecf3907c63cea022c04500ba037c483910880bb011412b805d120e44ca02ec05d02a613ca049c0e504f1017602284a300ba4b2401c815502c2241c8a58fb521b61e040f781f520c2407484f82670e8a19449a78f01030603cc74a405d920e3d82022d13d1c6e38d412b9157008a01741f1911d0072170492480bf00d3094c007405d808a44f402e83e32239017612b9157007249243c084a31f8605547b54045a27a01147e183e3223a095c8ab805d1ed6056c9a990ec80bb01140aa8fc2808b095c8ab83e3223a4b248b480390092054c3c090b10cce4bbc7b590b101ba01240b090ed03ea40c410c842104cd007e022807d0082170c00f8045045e084c01c83c500fa01049b280690446002c8ea80db05b90116022807d04ae024a022c41926ca01a400f804501e61f1402e80b1225e425417780af022607bc0fa8100815f05840ad80ae816301740349365008a03cc0e1801f0f8a084c03e80770446241c85182ef087e1f6a02ec045003e1f149b2806900fa045433a80b10c66084c08a82290042425403c816d0d561f3c11b9133102629fc54785af10221cdc1c1852f054d01169b2806900fa09fc180804503d607bc089805d022a008430e80d3212a404c1c282171529034e03e80b080bb01a49b2801f007201f407a804503de044c154816102b602bc069800b00ba241c7dc40d3a6ca01a403e804503de044c0b0815b00ee02be7ad896d1f5d011607a801f00720aa4109936500d201f4057804501a6088c00580d900ba0b7415f833f072e241c7d740d3808a02bc03e936500ee0704068c6ab22650116057801f007201f403482a926ca0c0413f8213022a0084022866d0c3a0b742ee812d093a0cbc18c82c301a102be03e827f00d24d94180821303661adc16e82c3015e0114068c0b101a102be03e801f00720aa407a86b7015e002c185805d261d02be35b82c326ca01a4109827f03660b7403e8301015e195c03b80d1a6ca01a406e905b212a44b412285bd03b6160c3aa90130ed607d413d8385022502be03483d30382) (ReplayFast.packedGroup 6 0xadc00d80e3022900b602583e30096241c15b805f03ea012c04181ef0056006c03580e5004e000c12984f320aa014c0578105005a019c3a9897902be08f406c911880cf00cc072874717e6076403389ac815f0adc02f81ef20aa07d4025808300d600cc20c80e501ba009c0018253003613cc05781f112da067c194803b0b3602d43a9874714ba3a2407984271de6076405ec66704f102d602582b700be07bc82a802b0036045497980d505861adc022408387c6241c803404b80be07d4025900301be4052025c2b7003613cc0138253000601ac019804b00ce096420a80cb016a03d4015811501ca037410b80830e921dac0d18275047a004a025c2b700be07d40f784190056006c08a80e501ba076421980f30cce042c002827900964172041cebf0eb6440202fc02b056e006c08a80d30266017a033c23f030a109c985402b80ce00ac0764067804e022c15b801b008200240ec80670bf60cf420f80b480cf009c00481d9056e006c020808b0cae13cc24080dd01ca03ac03380d3021607bc0fa80050b2e012c880841b0221012e06f90510b7a012c13c880f01fd009e013808b0291009e0418027017a020c15b801b029208ec12c82b305b2034205ec083056e006c010857902920b6407e4083856e006c00784f28057022c015810b004601ac0198419056e13cc03480e501ba08fc2408657001e000c07a8223030a11f428f84130442076433a8083094a04644b682cb021202f40f781f5000a09e408890508107008c15b84f3001e00ac07a823f00d600cc0348003030a11f428f82210cea088c072808b060a20440678129070a008c15b84f3047e01ac01580f5030a0c1434480af001e00cc034800308fa147c11080c303b2039406e84cb0cae034c0fa8005005a0724181402b80460adc279808b01e602d407880f304b21054065800f044610cc05a8407083201d407280dd056e195c2528119065204249338083047a078466b802b2005019e01180ed056e13cc001808b0292019c07984330cda106405a80e50446195c07580d303de07d40c180af03e2419c194803b0106036c11e813719ae0504015d01508b200ac1b7406780ce0adc129823f0046010400486750406067c042814482173bf406f8eee8213008c15c831901a503b6076805081e3060c05740ed8116088c0a440b59d22037c742408b8156022c17080ba811702ac05a808a802b005491280f481d7008c071c15b00bf017c01d40c38046088c06d40b987c610f421f8ef6816b0b6405d40ab8046023c007822301760b6406d4015802a1cd42d9867480b3008c35b80eb05a6016204cc023025a026431584b0812f003c047408b8af24674168408381860962031c247027d00ce0bf8063030a050a00dc22b00fa006401182cd0051006603e8023003208ac166801b08c60bc200dc01b01da0af200dc1090579006603e831700460e542b28019013e006c04585e106be015c15d80d9010600cc1358451141d022e03e8019062e0e5416b86b70036008c04f856504360aec06c915b21ee035c7858109017247143678ff480370c5c1be838d065601f48e18e210046022c0f1825d24be4754041801b0245022e03e8019062e0e542b2802300fa027c04181f303c21adc16b820d064d0066087813d00320802019c48d214d006618b807d0046044c06c801906be178407880b50215006618b807d0226035c72a802301b24c7400c86b723f200cc071930e8067043c089810d00321adc03e80d71caa00cc09e850f1c3a022c2e592b081170c5c00c86b705ca043c089810d00fa035c72a8033027a143c70e80230115006618b807d0226035c72a80330156006401180d9022e054404b91f501c7020c0f980e305b9045e18b839500fa044c06b8e55006602ac00c931d021a159410d817d03a604ac48083df0736065a089c37d062e0e348e18e21072a01f410d8023022e0a2c18481e3241247548eb869f0225045e1be810f062e0e3419591c31c420e54287821b0046096413f85a923c2121c2c2861114a61acc089c1f30a29043e03e802300990436189807d004603641ca87a50aca02d4086810b01e20422086c31300fa035c3d283950046036405285650d6e02d408580f105ae456c78584cd0b6a0562085c6b7214e41fc36490bc816b038c15d40a58106047c127810f0216007c011856526ca043411f8265038e02d425680d901ae1a2416e81c30576137c0c582f9091a0292087c24f038e114a085c315049e007c3e882d1021a008c9b283950215043618a811f049e008c0fc814f0d3604c4132410b803e0c9401482d9091a44b2084c21b14c20d6c297810914420c4c1ae87a5230228c41988215049630bc52d4109909e2792076c0bb00fa1aac0768a210e622f6c35b837d01b20aec8bd40ed81da1aac084859113ca213c530410994621adc17b90fc81db0bcc189830d144228c444389e481cf0bd42f540bb804602ec0f480bb01a306844fe40bb8216042405d8109021a0344073831b0111039e084818f175103460a680e7042214f407684cb01a2098c289827105e60dac1bd86890a122b42085c0e7001d0426011807881db084c073c22301a3008c67c40bb831e0562056c2630099026623d84f2811f13cc00f406f846a1ff4076405180460bea027c02300820594140402f88823baa011c0830046)) (q (ReplayFast.packedGroup 6 0x16000800b00220014007809f001a001c010801901a200ac00987310012114412485b9024e3dca009c001001e004404f8007003200ac010800b000a003428785030436094c00e804d104a161c18586730c7a18a40c384348023001c0d08020801f002c003829100090036005800701b20df4904800506161fe2005c001000e10bc0104009800e008435584d704dd001600280078002001c011800900160ba404e400b8002001c01180090af201943e7881b0f22205439086ab005201ec28781a706da002c12d80a513b6046c17e8f7913ae04844f7800d0896010a006c625199d002e00085790d5600a429e84730a520cdc0604009832200040c9809c800f000417d40058d56000e0018001004200140d0874c800b0004217400380021adc00c814b1f3a000c07780e91cc6381c75e40038d6e00640a58f9d00061064002800701163ed499d935f018d001e7ce80050446195c1c0846f0be21edc063876d000e08f413d40058002027c33486610cce3f0c7e493870091000e00c814b0d6e000c0008f9d1f8619a404f80c70446010c15e8021000e08f40028e63083a03347d68f8b09ae0a6c7df400780023f0c1d380d70ba600f2002c0010ae6001c062803c800700040fd80ac800302049b280090002000c0f3800501ee09a40484003801207ec00f80010012079c00280f70aea01f408a800b002e000c00683950f1e05e401a801101ea105c28f8085006e06640078047024a026a008c0050012003401a801f072a05e43c780030002079c07b85cf265e01f408a800b002e037407981990caa003c043808d02b6021475d8f9114923f12007d0cd07c6435a006c0010e2200ea002c0170002002400681e70aea002c002843301ea004400784510025004614480110c51004e03e8cf8801f00240008005002e09dc07a800b0866079c03e8115001e184410d83d2801f01840088710800b004c00f800f0006029c0518001001204f420c81e70b9e002c00b807d01ba0054012806b01e6032c98480370a3e109c013808f000a1204252802d07c6167401880550222450c3ce809521ad00b600f800f001200040f385cf004a03cc0d6801700fa028c065803701ba002c20c8013002a029c0359309000604f428f8427004e03ec00282ed015200b488190511dde199c049402d802e0024000932f035a01f408a800b017201dc073808905123eac7d686af031e0732013c02707c63c947998f55017a3aba013cf351ebe3c9c05e8eb0804b07ec0044015801200040f385cf265e06b403e8115001607ec07980cb00c6017407d82ed02ea063c5b54013801201f400081150016004c0b081fb20f20f8c83b4013803e003c00180a7014604f4004800103ce15dc997807d022a002c00b81fb00d603cc0659309006e147c2138105027a058401783410a9e068c18280f918e5003e0fc800980160022000c00b0012002c03e803b0ce2088c055800f086607ec0fc80010082012c11a82cf01620e140c78b2c801f01f40478481015600ec338866f0cae002c00081f301e602ec4078063001e165c0888eef01264142007ceff08824502000c1f90076088c338800b003e0004080800f01e6004c21982350356040c20d8e688027040410e82cf07c639a2007c66f085602ea005c013002a007c005807d0082003c03a822f078a209409a80448027004c005800f00ea0c7c1e291d506fd0056009801f001616dc007801700fa00ec01c822f00b601ac0bc83c5053e12540a380030a3e009c09c82890ce601cc04680b28027002c00f800f002e00ec11785c102f2125433a800300d6051c00a851e8017007c03e800b002e000c03a8519017e16c401b80a30195002e00f807d09e6005c001862b0302003c06580c901ea009433a802d0016004a016c027003d009600b80030302007c06580c901ea02dc09e806b0066147c209840d09460ef431592c926ca003c265807d0c6600940058027015602ec1c4805908fe25bc353812f005a036a012c01301e9005e00f807d00d2023a007d33b001e017c00b400f8b46005c00f82430bd2065424a806900fa003c0208181004a090c00f801700fa003c02980ab0bbe0ea42658067007e2a54083840b0f5500fe121823f003e128400b85e925e201a42d1819500fa003c0208099015600fa033c01700fa003c0208243047e007c25085e925e201a42d18195013202ac54f803f83f20b3a007c017048600fc338800e807f005c01f805f8e6a07e41c7403f8486005c01f80538446003a01fc5a3002e007c12185e9032a1254034807509ca060401f802501e900fe00b801f00ea139412192f10b4617a40ca849500d2060405584a10bbe0ea426580cb0516041c3d587af00e2132c23f86a704aa04bc15081c0805b150c18e82a0802f090c00f8069092a005c005800300ea13940c0851b004b03240654017802e01d42724017803e079c03484950006014c25085cf030200b400b8283004a0cb401f851a805b1c4401640538c5603da025c43300dd00be0ee802f21b100ee040802d80fa025a010c019004100ae015863501a100ae31a81e8804f009c00d8115037a0f4a013c01b05f5002615b8027003600ec02580d3005a00240ec802b022a03943338053029500ee02580d3004e00b400481d900560adc072803b0cce006c08a80a100a70c2c1e9404b8056) (q (ReplayFast.packedGroup 3 0x24001800b00fd002600380010012000c15780428017001c00080030676010a004c009000a001c1c0801b052d00263118003800a0a04000801b00060e0417d40038002000c004800b00360d9c4e2400b800a0a02004c0050502001400080090512092401082bd0ce6000402b80010016063c4f7400b800e000426b86ab013e0d640ce81cb0f4a288a004c0190015000e000800900060bea005c00700020b344fe806c801300141438007000200641668a3c8007000416b8002800f0014000800b0446098c0038211047e145c01182730a160c4411d82a30012194a005c00100a1002600281a1009e0e4c05d400784c2) (ReplayFast.packedGroup 1 0x400480048003006c00580010006001a005c00100f100260008020800f001c0704005800e001414b400183420002001c4570003001400482890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32097 : (runProg 6 (evenMask 217) (s32097,get4 s32097 0) p32097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,Z7520,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4808,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1854 68),(R Z5536 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4100 u107 107),(R Z7640 u88 88),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u29 Z1255 29),(R Z4927 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R Z5741 u107 107),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6982,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,Z7735,(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),(R Z5023 u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6116,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7143,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4600 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5263 u79 79),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3581,Z7311,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3976,Z7546,(R u65 Z32 65)⟩,⟨Z1117,(R Z4830 u103 103),Z1117,Z1117⟩,⟨Z1943,Z5593,Z1943,Z1943⟩,⟨Z2778,Z6634,Z2778,Z2778⟩⟩,⟨⟨Z276,(R Z4204 u79 79),(R (R Z7659 u64 64) u88 88),Z276⟩,⟨Z1329,Z4961,Z1329,Z1329⟩,⟨Z2176,(R Z5792 u103 103),Z2176,Z2176⟩,⟨(R Z2995 u124 124),(R Z7030 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z505,(R Z4446 u107 107),Z7761,Z505⟩,⟨(R u29 Z1474 29),Z5047,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6168 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4666,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5285 u79 79) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z7346,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R Z7569 u88 88),(R u65 Z69 65)⟩,⟨Z1153,(R Z4853 u107 107),Z1153,Z1153⟩,⟨(R u40 Z1987 40),Z5659,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2805 63),Z6680,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z317,(R Z4228 u79 79),(R Z7685 u88 88),Z317⟩,⟨Z1359,Z4982,Z1359,Z1359⟩,⟨Z2211,(R Z5853 u107 107),Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z7083 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z534,Z4515,Z7787,Z534⟩,⟨(R u93 Z1497 93),(R Z5223 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6238,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,(R Z7233 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z883,Z4738,Z883,Z883⟩,⟨Z1759,(R Z5423 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R Z6470 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,Z7383,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u79 79),Z7603,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R Z4881 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2048 40),(R Z5711 u107 107),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u40 Z2850 40),Z6918,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z356,Z4326,Z7714,Z356⟩,⟨Z1401,Z5002,Z1401,Z1401⟩,⟨(R u60 Z2261 60),Z6068,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4539,(R Z7832 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1530 93),(R Z5243 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6286,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩,⟨⟨(R u84 Z967 84),(R Z4774 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z6512,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3794,(R Z7501 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7526,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z4815,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1864 68),Z5547,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2754,Z6576,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z4106,(R Z7646 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z4931 u79 79) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2154,Z5757,Z2154,Z2154⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z466 14),(R Z4392 u103 103),Z7739,(R u14 Z466 14)⟩,⟨Z1442,(R Z5029 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6130,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,Z7165,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z729 16),Z4614,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1639,(R (R Z5269 u79 79) u103 103),Z1639,Z1639⟩,⟨Z2522,Z6396,Z2522,Z2522⟩,⟨Z3591,Z7317,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,Z7550,(R u1 Z41 1)⟩,⟨Z1121,Z4834,Z1121,Z1121⟩,⟨Z1967,Z5608,Z1967,Z1967⟩,⟨Z2782,(R Z6652 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z289,(R Z4210 u79 79),(R Z7671 u88 88),Z289⟩,⟨Z1337,Z4968,Z1337,Z1337⟩,⟨Z2183,(R Z5803 u107 107),Z2183,Z2183⟩,⟨(R u60 Z3003 60),(R Z7036 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z509,Z4455,Z7766,Z509⟩,⟨(R u93 Z1485 93),(R Z5209 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6186 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3373,Z7208,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4686 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1712,(R (R Z5290 u79 79) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6438,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4028 u107 107),(R (R Z7577 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1160,Z4859,Z1160,Z1160⟩,⟨(R u40 Z2032 40),Z5668,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2820,(R Z6700 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z323,(R Z4235 u79 79),Z7690,Z323⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R u60 Z3062 60),Z7088,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4522 u103 103),Z7791,(R (R Z560 u79 79) u107 107)⟩,⟨(R u29 Z1501 29),(R Z5228 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6252,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3491,Z7243,Z3491,Z3491⟩⟩,⟨⟨(R Z905 u20 20),Z4742,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z6478 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,Z7393,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4070,Z7616,(R u68 Z172 68)⟩,⟨Z1204,Z4887,Z1204,Z1204⟩,⟨(R u40 Z2053 40),Z5720,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2859 40),Z6949,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4338 u103 103),Z7719,(R u40 Z363 40)⟩,⟨Z1408,(R Z5006 u107 107),Z1408,Z1408⟩,⟨Z2281,Z6080,Z2281,Z2281⟩,⟨(R (R Z3181 u61 61) u64 64),Z7118,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z593 68),Z4554,Z7840,(R u68 Z593 68)⟩,⟨(R Z1552 u78 78),(R Z5249 u79 79),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,Z7278,Z3546,Z3546⟩⟩,⟨⟨Z988,(R (R Z4778 u79 79) u107 107),Z988,Z988⟩,⟨(R u40 Z1823 40),(R Z5494 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u84 Z2661 84),(R Z6530 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3821,(R Z7506 u88 88),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z1098,Z4819,Z1098,Z1098⟩,⟨Z1894,(R Z5562 u103 103),Z1894,Z1894⟩,⟨Z2769,Z6584,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z4115,(R Z7650 u88 88),(R u65 Z233 65)⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z7003,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4414,Z7750,(R u14 Z478 14)⟩,⟨(R u84 Z1450 84),(R Z5034 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z6146,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7174,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4631 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5273 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7327,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,Z7555,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z4841 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z5620,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,Z6662,Z2786,Z2786⟩⟩,⟨⟨(R Z297 u78 78),(R Z4214 u79 79),(R Z7676 u88 88),(R Z297 u78 78)⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨Z2187,(R (R Z5823 u103 103) u107 107),Z2187,Z2187⟩,⟨(R u63 Z3018 63),Z7044,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z513,(R Z4490 u107 107),Z7778,Z513⟩,⟨(R u93 Z1489 93),(R Z5213 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6198,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3390,Z7216,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4702,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R Z5296 u79 79),Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z6450 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3689,Z7364,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,Z7588,(R u1 Z103 1)⟩,⟨Z1172,Z4864,Z1172,Z1172⟩,⟨(R u40 Z2036 40),(R (R Z5681 u103 103) u107 107),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6712 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4240 u79 79),Z7694,(R Z347 u79 79)⟩,⟨Z1380,Z4992,Z1380,Z1380⟩,⟨(R u60 Z2248 60),Z6048,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),Z7093,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4528,Z7818,(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 Z1505 29),(R Z5233 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6266,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3498,Z7248,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z922 84),Z4746,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1788,Z5455,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R Z6486 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,Z7490,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4082,Z7630,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1216,Z4894,Z1216,Z1216⟩,⟨Z2083,(R Z5727 u103 103),Z2083,Z2083⟩,⟨Z2877,Z6956,Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4354,Z7723,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1412,Z5012,Z1412,Z1412⟩,⟨(R (R Z2291 u107 107) u124 124),Z6088,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3198,Z7130,Z3198,Z3198⟩⟩,⟨⟨(R u68 Z600 68),(R Z4567 u107 107),(R Z7845 u64 64),(R u68 Z600 68)⟩,⟨(R u29 Z1565 29),(R Z5253 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,(R Z7286 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z1024 84),Z4799,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1830 40),Z5522,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2673 84),Z6542,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3840,(R Z7510 u88 88),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7535,(R u65 Z28 65)⟩,⟨Z1108,Z4824,Z1108,Z1108⟩,⟨Z1924,(R Z5573 u107 107),Z1924,Z1924⟩,⟨Z2774,Z6596,Z2774,Z2774⟩⟩,⟨⟨(R u14 Z261 14),(R Z4198 u79 79),(R Z7655 u88 88),(R u14 Z261 14)⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨Z2166,Z5779,Z2166,Z2166⟩,⟨Z2989,Z7016,Z2989,Z2989⟩⟩,⟨⟨Z495,Z4430,Z7755,Z495⟩,⟨(R Z1462 u124 124),Z5040,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7181,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z783 16),(R Z4643 u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5279 u79 79) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7336 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4006,(R Z7560 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z4849,Z1146,Z1146⟩,⟨(R Z1976 u104 104),(R Z5638 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2797,(R Z6672 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z308,(R (R Z4222 u79 79) u103 103),(R Z7680 u88 88),Z308⟩,⟨Z1355,Z4977,Z1355,Z1355⟩,⟨Z2199,(R Z5839 u107 107),Z2199,Z2199⟩,⟨(R (R Z3049 u107 107) u124 124),Z7061,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z522,Z4498,Z7783,Z522⟩,⟨(R u93 Z1493 93),(R Z5217 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6214,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,(R Z7228 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R Z5303 u79 79),Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6458 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3707,Z7377,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4043,Z7594,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1193,Z4874,Z1193,Z1193⟩,⟨(R u40 Z2042 40),(R Z5693 u107 107),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2843 40),Z6899,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4314,Z7701,(R (R Z351 u79 79) u103 103)⟩,⟨Z1385,(R Z4996 u107 107),Z1385,Z1385⟩,⟨(R u60 Z2254 60),Z6058,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7100,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z569,Z4534,Z7825,Z569⟩,⟨(R u29 Z1509 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6276,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3505,Z7255,Z3505,Z3505⟩⟩,⟨⟨(R Z957 u20 20),(R Z4770 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5467 u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,Z7495,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4092 u103 103),(R Z7634 u88 88),(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1224 u20 20),(R Z4923 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2096 45),Z5734,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6975 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4370,Z7730,(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),Z5016,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),(R Z6098 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,Z7134,Z3208,Z3208⟩⟩,⟨⟨Z607,(R Z4590 u103 103),Z7849,Z607⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5259 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z6376,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,Z7307,Z3574,Z3574⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4803,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1846,Z5528,Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z6550,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3861,Z7515,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7522,(R u1 Z8 1)⟩,⟨(R u29 Z1056 29),Z4809,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1858,Z5538,Z1858,Z1858⟩,⟨Z2748,Z6564,Z2748,Z2748⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),Z4102,(R Z7641 u88 88),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u29 Z1267 29),(R Z4928 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,Z5743,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6987,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4386,Z7736,Z455⟩,⟨(R Z1434 u20 20),Z5024,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2313 109),Z6118,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7152,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4603,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u16 Z1620 16),(R Z5264 u79 79),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2518 113),Z6388,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3582,Z7313,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u79 79),Z7547,(R u65 Z34 65)⟩,⟨Z1118,Z4831,Z1118,Z1118⟩,⟨Z1956,Z5594,Z1956,Z1956⟩,⟨Z2779,Z6636,Z2779,Z2779⟩⟩,⟨⟨Z277,(R Z4206 u79 79),(R Z7667 u88 88),Z277⟩,⟨Z1330,Z4962,Z1330,Z1330⟩,⟨Z2177,(R Z5794 u103 103),Z2177,Z2177⟩,⟨(R Z2996 u124 124),Z7032,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4450,(R Z7762 u64 64),(R Z506 u78 78)⟩,⟨(R u29 Z1477 29),Z5049,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6178,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3335,(R Z7203 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4675 u107 107),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5286 u79 79) u103 103) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3645,Z7349,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u103 103),(R Z7571 u88 88),(R u65 Z70 65)⟩,⟨Z1154,Z4854,Z1154,Z1154⟩,⟨Z1996,Z5661,Z1996,Z1996⟩,⟨(R u63 Z2807 63),(R Z6688 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z320,(R (R Z4231 u79 79) u107 107),(R (R Z7686 u64 64) u88 88),Z320⟩,⟨Z1360,(R Z4983 u103 103),Z1360,Z1360⟩,⟨Z2212,(R Z5858 u107 107),Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7084,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z536,Z4516,Z7788,Z536⟩,⟨(R u93 Z1498 93),(R Z5224 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z6242,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3469,(R Z7235 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z900,Z4739,Z900,Z900⟩,⟨Z1760,(R Z5425 u107 107),Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R Z6472 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3718,Z7386,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R Z7604 u64 64),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),(R Z4883 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2049 40),Z5713,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2852 40),Z6930,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u40 Z357 40),Z4330,Z7715,(R u40 Z357 40)⟩,⟨Z1404,Z5003,Z1404,Z1404⟩,⟨(R u60 Z2262 60),Z6074,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3158,(R Z7114 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z578 16),Z4540,Z7833,(R u16 Z578 16)⟩,⟨(R u93 Z1531 93),(R Z5245 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R Z7264 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u84 Z969 84),(R Z4775 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1819 40),(R Z5483 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u60 Z2642 60),Z6520,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3795,(R Z7502 u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7527,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z4816,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z5555,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2757,Z6578,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z4107,(R Z7647 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z4932 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R (R Z5762 u103 103) u107 107),Z2156,Z2156⟩,⟨(R u60 Z2949 60),Z6996,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4394,(R Z7740 u64 64),(R u14 Z471 14)⟩,⟨(R u84 Z1444 84),(R (R Z5030 u103 103) u107 107),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),Z6132,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z7168,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z732 16),Z4616,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1645,(R Z5270 u79 79),Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R Z6400 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3593,Z7318,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,Z7552,(R u1 Z42 1)⟩,⟨Z1127,Z4836,Z1127,Z1127⟩,⟨Z1968,(R Z5609 u103 103),Z1968,Z1968⟩,⟨Z2783,Z6654,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u78 78),(R Z4211 u79 79),(R Z7673 u88 88),(R Z294 u78 78)⟩,⟨Z1341,Z4969,Z1341,Z1341⟩,⟨Z2184,Z5807,Z2184,Z2184⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7037,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4462,(R Z7767 u64 64),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R Z5210 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6188 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z7209,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4687 u107 107),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1723,(R (R Z5292 u79 79) u107 107),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6440,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3652,Z7357,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4030,Z7578,(R u1 Z100 1)⟩,⟨Z1161,(R Z4860 u103 103),Z1161,Z1161⟩,⟨(R u40 Z2033 40),(R Z5674 u107 107),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6704,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z325,(R Z4236 u79 79),Z7691,Z325⟩,⟨Z1369,Z4987,Z1369,Z1369⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R u60 Z3066 60),Z7089,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4523 u103 103),Z7794,(R (R Z561 u79 79) u107 107)⟩,⟨(R u29 Z1502 29),(R (R Z5229 u79 79) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z6256,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3493,Z7244,Z3493,Z3493⟩⟩,⟨⟨(R Z906 u20 20),(R Z4743 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6480 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,(R Z7394 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4074,Z7625,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1205,(R Z4889 u107 107),Z1205,Z1205⟩,⟨(R u40 Z2054 40),Z5721,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2867,Z6950,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z367 16),Z4342,Z7720,(R u16 Z367 16)⟩,⟨Z1409,Z5007,Z1409,Z1409⟩,⟨Z2283,Z6082,Z2283,Z2283⟩,⟨(R (R Z3182 u61 61) u64 64),Z7119,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4555,(R Z7841 u64 64),Z594⟩,⟨Z1553,(R (R Z5250 u79 79) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6354 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,Z7281,Z3547,Z3547⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4779 u79 79),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u40 Z1824 40),Z5499,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u84 Z2664 84),(R Z6532 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3823,(R Z7507 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7532,(R u65 Z25 65)⟩,⟨Z1101,(R Z4820 u107 107),Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R Z5564 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6586,Z2770,Z2770⟩⟩,⟨⟨Z244,Z4116,(R (R Z7651 u64 64) u88 88),Z244⟩,⟨Z1315,Z4953,Z1315,Z1315⟩,⟨Z2162,Z5770,Z2162,Z2162⟩,⟨Z2965,Z7004,Z2965,Z2965⟩⟩,⟨⟨Z483,Z4416,Z7752,Z483⟩,⟨Z1451,(R Z5036 u107 107),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7176 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4634 u103 103),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5275 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z7332 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4000,(R Z7556 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1143 u88 88),(R Z4843 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5627 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R Z4215 u79 79),(R (R Z7677 u64 64) u88 88),(R Z298 u78 78)⟩,⟨Z1349,(R Z4973 u107 107),Z1349,Z1349⟩,⟨Z2188,(R (R Z5824 u103 103) u107 107),Z2188,Z2188⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7054,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z518,(R Z4492 u107 107),Z7780,Z518⟩,⟨(R u93 Z1490 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6200,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,Z7217,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R (R Z5298 u79 79) u107 107),Z1733,Z1733⟩,⟨Z2574,(R Z6452 u88 88),Z2574,Z2574⟩,⟨Z3690,Z7365,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,Z7590,(R u1 Z104 1)⟩,⟨Z1174,Z4866,Z1174,Z1174⟩,⟨(R u40 Z2037 40),(R Z5682 u103 103),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6887,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4246 u79 79),Z7698,(R (R Z348 u79 79) u103 103)⟩,⟨Z1382,Z4993,Z1382,Z1382⟩,⟨(R u60 Z2250 60),Z6050,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7094 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z565,(R Z4530 u107 107),Z7819,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5235 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2467,Z6268,Z2467,Z2467⟩,⟨Z3500,Z7251,Z3500,Z3500⟩⟩,⟨⟨Z934,Z4747,Z934,Z934⟩,⟨Z1789,(R Z5456 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6488 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3737,Z7491,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4083,(R Z7631 u64 64),(R u68 Z178 68)⟩,⟨Z1217,Z4896,Z1217,Z1217⟩,⟨(R u45 Z2084 45),(R Z5728 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u88 88),(R Z6971 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u68 Z380 68),Z4356,Z7724,(R u68 Z380 68)⟩,⟨Z1413,(R Z5013 u103 103),Z1413,Z1413⟩,⟨(R (R Z2292 u107 107) u124 124),Z6090,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3205,Z7131,Z3205,Z3205⟩⟩,⟨⟨Z601,Z4571,Z7846,Z601⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5254 u79 79),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,(R Z7289 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4800,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1832,(R Z5524 u103 103),Z1832,Z1832⟩,⟨(R Z2675 u124 124),Z6544,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3854,(R (R Z7511 u64 64) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,Z7536,(R u65 Z29 65)⟩,⟨Z1109,Z4827,Z1109,Z1109⟩,⟨(R u40 Z1936 40),Z5577,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2775,(R Z6600 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z262 14),(R Z4199 u79 79),(R Z7656 u88 88),(R u14 Z262 14)⟩,⟨Z1323,(R Z4958 u103 103),Z1323,Z1323⟩,⟨Z2170,Z5781,Z2170,Z2170⟩,⟨Z2991,Z7017,Z2991,Z2991⟩⟩,⟨⟨Z499,Z4434,Z7756,Z499⟩,⟨(R u29 Z1468 29),(R Z5042 u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z785 16),(R Z4644 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5280 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6424,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7339 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R Z7565 u64 64),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z4850,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1978 40),Z5643,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2801 63),Z6674,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z309,(R (R Z4223 u79 79) u103 103),(R Z7682 u88 88),Z309⟩,⟨Z1356,Z4979,Z1356,Z1356⟩,⟨Z2204,Z5843,Z2204,Z2204⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7063,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z529,Z4499,Z7784,Z529⟩,⟨(R u93 Z1494 93),(R Z5218 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6222,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3458,(R Z7229 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4734 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z5305 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z6460 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3708,Z7378,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4044,Z7598,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1195 u88 88),(R Z4876 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2043 40),(R Z5694 u107 107),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2844,Z6901,Z2844,Z2844⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4316,Z7703,(R (R Z352 u79 79) u103 103)⟩,⟨Z1395,Z4997,Z1395,Z1395⟩,⟨(R u60 Z2256 60),Z6062,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4535,Z7828,(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5240 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2484 u80 80),Z6278,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,Z7258,Z3506,Z3506⟩⟩,⟨⟨(R Z958 u20 20),(R Z4771 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1814 u103 103),Z5468,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6496,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3767,Z7497,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4094,(R Z7636 u88 88),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1226 u20 20),(R Z4924 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2115 109),Z5736,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6977 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R Z7731 u64 64),(R u65 Z434 65)⟩,⟨(R u60 Z1423 60),Z5017,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z6106,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,Z7138,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z611 68),(R Z4592 u103 103),(R Z7851 u64 64),(R u68 Z611 68)⟩,⟨(R u93 Z1580 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R Z7308 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4804,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u68 Z1848 68),Z5532,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3864,Z7516,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7524,(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4811,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2749,(R Z6568 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u68 Z189 68),Z4103,(R Z7643 u88 88),(R u68 Z189 68)⟩,⟨(R u93 Z1281 93),(R (R Z4929 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z5745,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6992,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4388,Z7737,Z459⟩,⟨Z1440,Z5025,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6120,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7154,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4606,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u16 Z1623 16),(R Z5266 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),Z6390,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,Z7314,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,(R Z3983 u79 79),Z7548,Z35⟩,⟨Z1119,(R Z4832 u107 107),Z1119,Z1119⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨Z2780,Z6640,Z2780,Z2780⟩⟩,⟨⟨Z285,(R Z4207 u79 79),(R Z7668 u88 88),Z285⟩,⟨Z1332,Z4964,Z1332,Z1332⟩,⟨Z2178,Z5798,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R Z7033 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4451,Z7763,(R Z507 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5052,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4679 u107 107),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5287 u79 79) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,Z7351,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u103 103),(R Z7575 u88 88),(R u65 Z71 65)⟩,⟨Z1155,Z4855,Z1155,Z1155⟩,⟨Z2003,(R Z5666 u107 107),Z2003,Z2003⟩,⟨Z2810,Z6692,Z2810,Z2810⟩⟩,⟨⟨Z321,(R (R Z4232 u79 79) u107 107),(R (R Z7687 u64 64) u88 88),Z321⟩,⟨Z1362,Z4984,Z1362,Z1362⟩,⟨Z2213,Z5864,Z2213,Z2213⟩,⟨(R u60 Z3060 60),Z7085,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z541,Z4518,Z7789,Z541⟩,⟨(R u93 Z1499 93),(R Z5225 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6244,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3488,(R Z7236 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z901,Z4740,Z901,Z901⟩,⟨Z1761,Z5427,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z6474 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3719,Z7388,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,Z7612,(R u65 Z129 65)⟩,⟨Z1200,Z4884,Z1200,Z1200⟩,⟨(R u40 Z2051 40),Z5715,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2853,(R Z6947 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z361 16),Z4334,Z7716,(R u16 Z361 16)⟩,⟨Z1406,(R Z5004 u103 103),Z1406,Z1406⟩,⟨Z2264,Z6076,Z2264,Z2264⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7116 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4546,Z7835,Z581⟩,⟨(R u93 Z1533 93),(R Z5247 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z6292 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3542,Z7273,Z3542,Z3542⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4776 u79 79) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,(R Z5484 u103 103),Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z6524,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3799,(R Z7503 u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7528,(R u65 Z22 65)⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨Z1871,(R (R Z5560 u103 103) u107 107),Z1871,Z1871⟩,⟨Z2762,Z6580,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z4108,(R Z7648 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R Z4933 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,(R Z5763 u103 103),Z2157,Z2157⟩,⟨(R u60 Z2958 60),Z6998,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4402,Z7748,(R u14 Z472 14)⟩,⟨Z1445,(R Z5031 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,(R Z7169 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z750 u13 13),(R Z4624 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5271 u79 79) u107 107),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6402 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,(R Z7320 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3994,Z7553,(R u1 Z43 1)⟩,⟨Z1131,Z4839,Z1131,Z1131⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨Z2784,Z6656,Z2784,Z2784⟩⟩,⟨⟨(R Z295 u78 78),(R Z4212 u79 79),(R Z7674 u88 88),(R Z295 u78 78)⟩,⟨Z1342,Z4970,Z1342,Z1342⟩,⟨Z2185,Z5812,Z2185,Z2185⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7039,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4482 u103 103),Z7776,(R Z511 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5211 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6192,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3382,Z7210,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z796 16),(R Z4688 u107 107),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1725,(R Z5293 u79 79),Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3665,Z7360,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4031,Z7581,(R u1 Z101 1)⟩,⟨Z1167,(R Z4862 u107 107),Z1167,Z1167⟩,⟨(R u40 Z2034 40),Z5675,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2835 u127 127),(R Z6708 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z329,(R Z4238 u79 79),Z7692,Z329⟩,⟨Z1370,Z4989,Z1370,Z1370⟩,⟨(R u60 Z2245 60),Z6040,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),Z7091,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z562 u107 107),(R Z4524 u103 103),(R Z7795 u64 64),(R Z562 u107 107)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5230 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6258,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3495,Z7245,Z3495,Z3495⟩⟩,⟨⟨(R Z907 u20 20),Z4744,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5445,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R Z6482 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3729,(R Z7397 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4078,(R Z7626 u64 64),(R u68 Z174 68)⟩,⟨Z1210,(R Z4890 u107 107),Z1210,Z1210⟩,⟨(R u40 Z2055 40),Z5723,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2868,Z6952,Z2868,Z2868⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4346 u107 107),Z7721,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1410,Z5008,Z1410,Z1410⟩,⟨Z2286,Z6084,Z2286,Z2286⟩,⟨(R Z3183 u61 61),Z7124,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z595,Z4556,(R Z7842 u64 64),Z595⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5251 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6356 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3551,Z7284,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4780 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨(R u84 Z2667 84),Z6534,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3825,(R Z7508 u88 88),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,Z7533,(R u65 Z26 65)⟩,⟨Z1105,Z4821,Z1105,Z1105⟩,⟨(R u109 Z1906 109),Z5568,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,Z6588,Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4194 u79 79),(R Z7653 u88 88),Z247⟩,⟨Z1316,Z4955,Z1316,Z1316⟩,⟨Z2164,(R Z5774 u107 107),Z2164,Z2164⟩,⟨Z2978,Z7007,Z2978,Z2978⟩⟩,⟨⟨Z488,Z4422,(R Z7753 u64 64),Z488⟩,⟨(R u84 Z1453 84),Z5037,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2322 109),Z6150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7178,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4636 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5277 u79 79) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6412,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z7333 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4002,Z7558,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1144 u88 88),Z4844,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5632 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2795 63),Z6666,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4219 u79 79),(R Z7678 u88 88),(R Z299 u78 78)⟩,⟨Z1351,Z4974,Z1351,Z1351⟩,⟨Z2197,(R Z5828 u103 103),Z2197,Z2197⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7056 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4494,(R Z7781 u64 64),Z519⟩,⟨(R u93 Z1491 93),(R Z5215 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6210,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7218,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4714,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5299 u79 79) u107 107),Z1735,Z1735⟩,⟨Z2575,(R Z6454 u88 88),Z2575,Z2575⟩,⟨Z3691,Z7368,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4036,Z7591,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,(R Z4868 u103 103),Z1186,Z1186⟩,⟨(R u40 Z2038 40),(R Z5683 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6889 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4247 u79 79),Z7699,(R Z349 u103 103)⟩,⟨Z1383,(R Z4994 u103 103),Z1383,Z1383⟩,⟨Z2251,Z6052,Z2251,Z2251⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7095 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4531 u107 107),Z7820,(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z5236 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6272,Z2473,Z2473⟩,⟨Z3501,Z7252,Z3501,Z3501⟩⟩,⟨⟨Z936,Z4749,Z936,Z936⟩,⟨Z1791,Z5460,Z1791,Z1791⟩,⟨(R u113 Z2614 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3739,Z7492,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4088,(R Z7632 u64 64),(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1222 u20 20),Z4899,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u45 Z2089 45),(R Z5730 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6972 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4362,Z7725,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨(R (R Z2293 u107 107) u124 124),Z6092,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3206,Z7132,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z605 68),Z4576,(R Z7847 u64 64),(R u68 Z605 68)⟩,⟨(R u29 Z1567 29),(R Z5256 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4801,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u40 Z1835 40),(R Z5526 u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2681,Z6546,Z2681,Z2681⟩,⟨Z3858,Z7512,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3935,Z7537,(R u65 Z30 65)⟩,⟨Z1111,Z4828,Z1111,Z1111⟩,⟨(R u40 Z1937 40),Z5579,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2776,Z6630,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z267 14),(R Z4202 u79 79),(R Z7657 u88 88),(R u14 Z267 14)⟩,⟨Z1327,Z4959,Z1327,Z1327⟩,⟨Z2174,Z5784,Z2174,Z2174⟩,⟨(R Z2993 u124 124),Z7020,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z500,(R Z4438 u103 103),Z7757,Z500⟩,⟨(R u29 Z1470 29),(R Z5043 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6158,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,Z7183,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z786 16),(R Z4651 u107 107),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5281 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R Z7341 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R Z7567 u88 88),(R u65 Z67 65)⟩,⟨Z1148,(R Z4851 u103 103),Z1148,Z1148⟩,⟨(R u40 Z1983 40),Z5645,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2802 63),Z6676,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z310,(R (R Z4224 u79 79) u103 103),(R Z7683 u88 88),Z310⟩,⟨Z1357,Z4980,Z1357,Z1357⟩,⟨Z2209,Z5845,Z2209,Z2209⟩,⟨(R (R Z3051 u107 107) u127 127),Z7066,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z531,Z4506,Z7785,Z531⟩,⟨(R u93 Z1495 93),(R Z5220 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3460,(R Z7231 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4736,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5308 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z6466 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3710,Z7379,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4054 u79 79),Z7599,(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R (R Z4877 u103 103) u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2044 40),Z5698,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2846 40),Z6914,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z353,Z4318,(R Z7704 u64 64),Z353⟩,⟨Z1396,Z4998,Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z6064,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7108 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z572 16),Z4536,(R Z7829 u64 64),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),(R (R Z5241 u79 79) u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6280,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3528,Z7259,Z3528,Z3528⟩⟩,⟨⟨(R Z959 u20 20),(R Z4772 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1815 u107 107),Z5469,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2626,Z6500,Z2626,Z2626⟩,⟨Z3773,Z7498,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4096,(R Z7638 u88 88),(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1227 u20 20),(R Z4925 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2116 109),(R Z5738 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2916 u61 61),(R Z6979 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R Z7732 u64 64),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),Z5019,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z6108,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7139,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4596,(R Z7852 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5261 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,Z7309,Z3578,Z3578⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4805 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,Z5533,Z1852,Z1852⟩,⟨(R u113 Z2719 113),Z6554,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3866,Z7517,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,Z7525,(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z4814,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1860 68),(R Z5543 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2750,Z6574,Z2750,Z2750⟩⟩,⟨⟨Z194,Z4104,(R Z7645 u88 88),Z194⟩,⟨(R u93 Z1286 93),(R Z4930 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R Z5753 u103 103),Z2151,Z2151⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨(R u14 Z465 14),(R Z4390 u103 103),Z7738,(R u14 Z465 14)⟩,⟨(R u84 Z1441 84),Z5027,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),(R Z6122 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,Z7156,Z3304,Z3304⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4608,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1628 u64 64),(R Z5268 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),Z6392,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7315,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3984 u79 79),Z7549,(R u1 Z40 1)⟩,⟨Z1120,Z4833,Z1120,Z1120⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,⟨Z2781,Z6648,Z2781,Z2781⟩⟩,⟨⟨Z286,(R Z4208 u79 79),(R Z7669 u88 88),Z286⟩,⟨Z1335,Z4967,Z1335,Z1335⟩,⟨Z2182,(R Z5802 u107 107),Z2182,Z2182⟩,⟨Z2999,(R Z7035 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),Z4454,Z7764,(R Z508 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5208 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,Z7206,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4680 u107 107),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5288 u79 79) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6436,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7353,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4024,(R Z7576 u88 88),Z88⟩,⟨Z1158,Z4857,Z1158,Z1158⟩,⟨(R u40 Z2031 40),Z5667,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2817,Z6696,Z2817,Z2817⟩⟩,⟨⟨Z322,(R Z4234 u79 79),Z7688,Z322⟩,⟨Z1363,(R Z4985 u107 107),Z1363,Z1363⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨(R u60 Z3061 60),Z7086,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4520,(R Z7790 u64 64),(R Z559 u79 79)⟩,⟨Z1500,(R (R Z5227 u79 79) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z6246 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z7239,Z3489,Z3489⟩⟩,⟨⟨(R Z904 u20 20),Z4741,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R Z6476 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3721,Z7390,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,Z7614,(R u65 Z130 65)⟩,⟨Z1203,Z4885,Z1203,Z1203⟩,⟨(R u40 Z2052 40),(R Z5717 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2856 40),Z6948,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4336,Z7718,(R u40 (R u16 Z362 16) 40)⟩,⟨Z1407,Z5005,Z1407,Z1407⟩,⟨Z2279,Z6078,Z2279,Z2279⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7117 u64 64) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),Z4547,(R Z7839 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1535 93),(R Z5248 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z6350,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z7275,Z3545,Z3545⟩⟩,⟨⟨Z979,(R Z4777 u79 79),Z979,Z979⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6528,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3811,(R Z7505 u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7529,(R u65 Z23 65)⟩,⟨Z1096,(R Z4818 u103 103),Z1096,Z1096⟩,⟨(R u45 Z1873 45),(R Z5561 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6582,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z232 65),Z4114,(R Z7649 u88 88),(R u65 Z232 65)⟩,⟨Z1304,(R Z4935 u79 79),Z1304,Z1304⟩,⟨Z2158,(R Z5764 u103 103),Z2158,Z2158⟩,⟨(R u60 Z2959 60),Z7002,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4406,Z7749,(R u14 Z477 14)⟩,⟨(R u84 Z1447 84),(R Z5032 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z4627 u103 103) u107 107),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1654 u88 88),(R Z5272 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z6404 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7325,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3996,Z7554,(R u1 Z44 1)⟩,⟨Z1140,Z4840,Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z5613,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,Z6660,Z2785,Z2785⟩⟩,⟨⟨Z296,(R Z4213 u79 79),(R Z7675 u88 88),Z296⟩,⟨Z1344,(R Z4971 u103 103),Z1344,Z1344⟩,⟨Z2186,(R Z5819 u103 103),Z2186,Z2186⟩,⟨(R u60 Z3009 60),Z7043,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,Z4486,Z7777,Z512⟩,⟨(R u93 Z1488 93),(R Z5212 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6194,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z802 16),Z4695,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1729,(R Z5294 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2557 113),(R Z6448 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,Z7363,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,Z7586,(R u1 Z102 1)⟩,⟨Z1170,Z4863,Z1170,Z1170⟩,⟨(R u40 Z2035 40),Z5676,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2836 u103 103),(R Z6710 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z332,(R Z4239 u79 79),Z7693,Z332⟩,⟨Z1374,Z4991,Z1374,Z1374⟩,⟨Z2246,Z6046,Z2246,Z2246⟩,⟨(R u60 Z3068 60),Z7092,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4526,(R Z7796 u64 64),(R (R Z563 u79 79) u107 107)⟩,⟨(R u29 Z1504 29),(R Z5231 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6260,Z2435,Z2435⟩,⟨Z3496,Z7246,Z3496,Z3496⟩⟩,⟨⟨(R u84 Z920 84),(R Z4745 u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1773,Z5449,Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R Z6484 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,(R Z7489 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4080,(R Z7629 u64 64),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1211,(R Z4892 u107 107),Z1211,Z1211⟩,⟨(R u40 Z2056 40),(R (R Z5726 u103 103) u107 107),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2871,Z6953,Z2871,Z2871⟩⟩,⟨⟨(R u40 Z369 40),Z4350,(R Z7722 u64 64),(R u40 Z369 40)⟩,⟨Z1411,Z5010,Z1411,Z1411⟩,⟨(R Z2290 u107 107),Z6086,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨(R u68 Z599 68),(R Z4557 u103 103),Z7844,(R u68 Z599 68)⟩,⟨(R u29 Z1564 29),(R (R Z5252 u79 79) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3563,Z7285,Z3563,Z3563⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z4782 u79 79),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u40 Z1829 40),Z5521,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u84 Z2670 84),Z6536,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3830,(R Z7509 u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,Z7534,(R u65 Z27 65)⟩,⟨Z1107,Z4822,Z1107,Z1107⟩,⟨(R Z1920 u103 103),(R Z5572 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,Z6592,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z255 14),(R Z4196 u79 79),(R Z7654 u88 88),(R u14 Z255 14)⟩,⟨Z1321,Z4956,Z1321,Z1321⟩,⟨Z2165,(R Z5775 u107 107),Z2165,Z2165⟩,⟨Z2982,(R Z7008 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z489,Z4426,Z7754,Z489⟩,⟨(R u84 Z1456 84),Z5038,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2323 109),Z6152,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z782 16),(R Z4642 u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5278 u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7334 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4004,Z7559,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1145 u88 88),Z4845,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z5633,Z1975,Z1975⟩,⟨(R u63 Z2796 63),Z6668,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z300,(R Z4220 u79 79),(R Z7679 u88 88),Z300⟩,⟨Z1354,Z4975,Z1354,Z1354⟩,⟨Z2198,(R Z5830 u103 103),Z2198,Z2198⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7059,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z521,Z4495,Z7782,Z521⟩,⟨(R u93 Z1492 93),(R (R Z5216 u79 79) u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z6212,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z7227 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4715,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5301 u79 79) u107 107),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6456 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3696,(R Z7369 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4042,Z7592,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1190,Z4869,Z1190,Z1190⟩,⟨(R u40 Z2040 40),Z5689,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2840,Z6897,Z2840,Z2840⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4248 u79 79),Z7700,(R (R Z350 u79 79) u103 103)⟩,⟨Z1384,Z4995,Z1384,Z1384⟩,⟨(R u60 Z2252 60),(R Z6054 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7097,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z568,(R Z4532 u107 107),Z7821,Z568⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5237 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2482 u104 104),Z6274,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3503,Z7254,Z3503,Z3503⟩⟩,⟨⟨Z953,(R Z4769 u79 79),Z953,Z953⟩,⟨(R (R Z1812 u103 103) u107 107),Z5464,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2615 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4090 u103 103),(R Z7633 u88 88),(R u68 Z180 68)⟩,⟨(R Z1223 u20 20),(R Z4922 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2095 45),(R Z5732 u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6973 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4364,Z7728,Z406⟩,⟨(R u60 Z1417 60),(R Z5015 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2294 u124 124),Z6096,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3207,Z7133,Z3207,Z3207⟩⟩,⟨⟨(R u68 Z606 68),Z4583,(R Z7848 u64 64),(R u68 Z606 68)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5258 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6368,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7291 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z1030 84),Z4802,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1842 u4 4),Z5527,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u49 Z2682 49),Z6548,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3860,Z7513,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R Z7538 u64 64),(R u65 Z31 65)⟩,⟨Z1114,Z4829,Z1114,Z1114⟩,⟨(R u40 Z1940 40),Z5587,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2777,Z6632,Z2777,Z2777⟩⟩,⟨⟨Z270,(R Z4203 u79 79),(R Z7658 u88 88),Z270⟩,⟨Z1328,(R Z4960 u107 107),Z1328,Z1328⟩,⟨Z2175,(R (R Z5790 u103 103) u107 107),Z2175,Z2175⟩,⟨(R Z2994 u124 124),Z7029,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z501,Z4442,Z7760,Z501⟩,⟨(R u29 Z1473 29),(R Z5045 u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z7186,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z787 16),Z4659,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5283 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,Z7344,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R Z7568 u88 88),(R u65 Z68 65)⟩,⟨Z1149,Z4852,Z1149,Z1149⟩,⟨(R u40 Z1984 40),(R Z5657 u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2804 63),Z6678,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z314,(R Z4227 u79 79),(R (R Z7684 u64 64) u88 88),Z314⟩,⟨Z1358,Z4981,Z1358,Z1358⟩,⟨Z2210,Z5848,Z2210,Z2210⟩,⟨(R u60 Z3054 60),Z7082,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z533,Z4514,(R Z7786 u64 64),Z533⟩,⟨(R u93 Z1496 93),(R Z5222 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6232 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R Z7232 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4737,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5421,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z6468 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3715,Z7381,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4055 u79 79),Z7600,(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z4879 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2046 40),(R Z5709 u103 103),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2847,Z6915,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z355 16),Z4322,Z7712,(R u16 Z355 16)⟩,⟨Z1400,Z5000,Z1400,Z1400⟩,⟨(R u60 Z2259 60),Z6066,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7109 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z575,Z4538,Z7830,Z575⟩,⟨(R u93 Z1528 93),(R Z5242 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6284,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3531,Z7260,Z3531,Z3531⟩⟩,⟨⟨(R Z960 u20 20),(R Z4773 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5473 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2628,Z6508,Z2628,Z2628⟩,⟨Z3793,Z7499,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4099 u107 107),(R Z7639 u88 88),(R u68 Z185 68)⟩,⟨Z1254,(R Z4926 u79 79),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5739 u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4380,Z7734,(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R Z5021 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7140,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4599 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5262 u79 79) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3579,Z7310,Z3579,Z3579⟩⟩,⟨⟨Z1042,Z4806,Z1042,Z1042⟩,⟨(R u68 Z1853 68),(R Z5534 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩,⟨Z3868,Z7519,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32097 ok32097)
