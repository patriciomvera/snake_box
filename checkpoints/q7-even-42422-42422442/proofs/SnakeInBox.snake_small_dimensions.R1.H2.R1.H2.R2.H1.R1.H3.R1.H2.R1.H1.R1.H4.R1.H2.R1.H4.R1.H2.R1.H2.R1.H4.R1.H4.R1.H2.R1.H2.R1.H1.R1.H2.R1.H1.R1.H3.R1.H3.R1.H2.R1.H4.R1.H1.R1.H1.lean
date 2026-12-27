import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 8560226100085774745656) (lf 57349)) (node (lf 10847144907794593103878) (lf 810740302104395800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 918844288368394372) (lf 7527082325669036064814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676901) (lf 1130533259848810532) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 3473791) (lf 9076897093423981297774) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 8265060162915189489688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 140754334695542) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9298059819944828796958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1135012667535818816) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 1071986461069115400) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 109956397858883) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 123156577386580) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 138004682096648) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 891820483057057824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3391835) (lf 8560226106682844512324) (lf 1597573)) (node (lf 128105521160357) (lf 774702704428941336) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 864786791201767470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130512370469748792) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 963877532842246168) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187603) (lf 9298167903037351002136) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 963869283820683316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 882787994900283400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 878301994572759086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 864785697729937452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1135017065582329928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 7231862345302922264590) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14765162636) (lf 112163272949836) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 783720900679024684) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600452128) (lf 1130537656284774412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 1098992666072973344) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 9002947965552190685254) (lf 1409392645)) (node (lf 7315234859) (lf 6715425574329711493144) (lf 7315234859) (lf 7315234859)) (node (lf 4899512329) (lf 8265060175009817395246) (lf 4899512329) (lf 4899512329)) (node (lf 128108474212521) (lf 140754334285892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 86867056287774) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 774706004842872862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 9298077847537477845046) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 1071946878649925640) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 98966985932852) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 963869287578779700) (lf 106115288719541) (lf 106115288719541)) (node (lf 794697) (lf 1008918474234003532) (lf 794697) (lf 794697)) (node (lf 141304224555201) (lf 9003074038853966594068) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53328528793625) (lf 123151745450051) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1130517865612050452) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 9076626836764408348708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 1153051260938453072) (lf 4764803079)) (node (lf 1062952877763674252) (lf 7379562404179991855128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 1135002771931398190) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 109964250382408) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 819741999237611550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098986069003108360) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 100063074869302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 918844286421270600) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1008923971792142422) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 8781713111068560949270) (lf 3383707) (lf 3383707))) (node (node (lf 29140078338053) (lf 756691609017630744) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 138001997414432) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 1153055656032239652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3391821) (lf 9003074058645175894072) (lf 548869)) (node (lf 127005338443943) (lf 92369177919512) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 140754334023716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 963853888912998424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 9298059832039456702516) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 891790796242665480) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10182836929063844724740) (lf 94563235029036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 1008893184392675358) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839052823) (lf 1008911877164236864) (lf 5839052823) (lf 5839052823)) (node (lf 7986815033) (lf 1108016358136594440) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410057) (lf 963880277192015939) (lf 3825410057) (lf 3825410057)) (node (lf 8389107757) (lf 117659019378774) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1130484879725854732) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 1071964470836232224) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3539291) (lf 9076734940747651481668) (lf 1597575)) (node (lf 127555698237606) (lf 9297933715856727310360) (lf 127555698237606) (lf 127555698237606)) (node (lf 57729259987013) (lf 864786793483468846) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1130534360702631992) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472331) (lf 1134990677303123992) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 92369580572702) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 7379562420672666271798) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 90162369658888) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 95662746656814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 94569275195436) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 9298167929425630068808) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719085) (lf 7674728318260832927758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1130494775464869902) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 1108013059601661984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 8781713137456840015942) (lf 4630683653)) (node (lf 7315234853) (lf 810731501447970840) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 963865983540903982) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 1130534361642156102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789794823) (lf 1008893184392585246) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702591025331) (lf 783713201815928862) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192783) (lf 1008906378532257846) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 1098969576328445960) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782161559) (lf 1008913530995081268) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 900819992307105846) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 7516880974) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 891795194289324054) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1297089471455674392) (lf 138546787287107) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4362575905) (lf 8265006130714777223212) (lf 4362575905) (lf 4362575905)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 8707745998485074772004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 8781713156148537688168) (lf 2617434119)) (node (lf 3154468879) (lf 7896071238244798824472) (lf 3154468879) (lf 3154468879)) (node (lf 5302214667) (lf 7896026217641687826484) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930637) (lf 1130534364192292972) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13959807116) (lf 13087604820) (lf 13959807116) (lf 13959807116)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 1044943972181000200) (lf 974903) (lf 974903))) (node (node (lf 31337759301653) (lf 900827140743299136) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 1008916278968844360) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 137998104625160) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 1153056754604359702) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923200854310916) (lf 6715326495137909162008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 94565516820524) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 138004682096672) (lf 7852630117) (lf 7852630117)) (node (lf 3408193) (lf 8707745999584586399782) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3359055) (lf 1153055657374416952) (lf 286731)) (node (lf 6715398561535624495238) (lf 1134999475275661336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 7583834159) (lf 963853888913047576) (lf 7583834159) (lf 7583834159)) (node (lf 130306155323589) (lf 9298077846437966217268) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 675621309442588680) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645284720644) (lf 1008900880973979692) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135802102669463) (lf 86868935475230) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 8265060189303468556360) (lf 118211661586583) (lf 118211661586583)) (node (lf 958521) (lf 7674584201973245181964) (lf 958521) (lf 958521))) (node (node (lf 101165338640532) (lf 109962102440008) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980123837) (lf 138549740404848) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 1130504670935449612) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 1044943972181000224) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1153049061109858372) (lf 1335443)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 900815588623450158) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 140754334187576) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 92369580851230) (lf 1482805) (lf 1482805)) (node (lf 61029271330887) (lf 900819986267308086) (lf 61029271330887) (lf 61029271330887)) (node (lf 1990771) (lf 129749620097032) (lf 1990771) (lf 1990771))) (node (node (lf 84022336846697872777953286) (lf 95668451278894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 900815594260594734) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839069209) (lf 112157702864972) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513900345000124) (lf 9076861011850404134926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572064459407374) (lf 1135019264605519939) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516143) (lf 810742498443296812) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1130531059349127182) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 140753326932000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 1153055658313941062) (lf 13221601413)) (node (lf 95119232770189) (lf 9297969744653746339864) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 963865983540953134) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130531063778312272) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105864873598986) (lf 1134996726899245086) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 7084360459103108497438) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226540220488) (lf 9298122883533751631926) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104664576181) (lf 1071957873766367240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 100066497511478) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973658265) (lf 100066833334326) (lf 101716973658265) (lf 101716973658265)) (node (lf 12765570287955020955674) (lf 1135030259721961550) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 117655261069379) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 900814488709169196) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 8707800041680603316260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 1153052362060709992) (lf 11208351879)) (node (lf 7449468943) (lf 7527172385566955733016) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 7379562419573154644020) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1130538762238869612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 13087604848) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 105558754050112) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 140750776483848) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2214797335) (lf 107215269298240) (lf 2214797335) (lf 2214797335)) (node (lf 1564843) (lf 963882481718313036) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 137999715434504) (lf 6241820749) (lf 6241820749)) (node (lf 3490059) (lf 1107975676205760544) (lf 3490059) (lf 3490059))) (node (node (lf 125905692598437) (lf 711652309242986520) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1135001672419541036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 17180131355) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 9076870032243798425638) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 8707755023276515573828) (lf 1106053)) (node (lf 8486322024707295297670) (lf 7084324427007554584600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 8264961095818015064110) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 909820592747806859) (lf 900803493190197272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 167133284139054) (lf 8265105198911463276568) (lf 167133284139054) (lf 167133284139054)) (node (lf 8707854109071898132676) (lf 963869282075836468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1062930883167813640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268876933) (lf 1135001675037114412) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 1008893185466564638) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 1008916274136858696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 1153051256375050252) (lf 2056435) (lf 2056435))) (node (node (lf 221203) (lf 1135017070347386952) (lf 221203) (lf 221203)) (node (lf 1548461) (lf 7379481350381815316524) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 1130531059214909452) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 140750776483872) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1153052359644790852) (lf 872488965)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 5436416069) (lf 9298059828740921819182) (lf 5436416069) (lf 5436416069)) (node (lf 7584161895) (lf 1130533261996294212) (lf 7584161895) (lf 7584161895))) (node (node (lf 13758734477) (lf 918823944785068062) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 9298059833138968330294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 882795691481792520) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 900818886352986164) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 864790095776448564) (lf 4362543157) (lf 4362543157)) (node (lf 6510256153) (lf 1135019264605585484) (lf 6510256153) (lf 6510256153)) (node (lf 210014640652350) (lf 140747420729364) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 122056462221454) (lf 123158389325902) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575583) (lf 8264961094718503436332) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 1130494775867523092) (lf 827427) (lf 827427)) (node (lf 3391789) (lf 140753863868448) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1153049061915164752) (lf 1105927)) (node (lf 130303739076749) (lf 819738700300075032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 8265105211006091182126) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1130537660848177232) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 98967322124340) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 7527172407557188288576) (lf 14027432137) (lf 14027432137)) (node (lf 138554908754100) (lf 936856480001851400) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 6715326495144419672198) (lf 1008906378532118582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 963875884648546368) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 1135024762163740756) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 8781478923887937257494) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1135030259721961539) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 900814490990870572) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1130538756467507222) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1153035864822644772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 1153052362329145452) (lf 13356032135)) (node (lf 131403384971431) (lf 900803495874592792) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1130538762373087342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 82814444134824463330082835) (lf 819749701120606252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 900806792127774750) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 1135012667535769664) (lf 5704818709) (lf 5704818709)) (node (lf 135805928128694) (lf 140751447654408) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 18143619751945) (lf 105560633008192) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056363) (lf 11274977358) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 138001997414408) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 1071957873766367264) (lf 3260685) (lf 3260685))) (node (node (lf 8412526037914533249156) (lf 711652311524687896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9298167914032467279916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 7305793459875714990136) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 9002947957855609290808) (lf 90117)) (node (lf 10847144912192639614982) (lf 864783497632940056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 810743595673223214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130534359360454692) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 3506559) (lf 1153055660998295662) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 918817894384107544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939107644646129676) (lf 900818887158333492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 936825693675814920) (lf 7584211047) (lf 7584211047))) (node (node (lf 945853788350218387) (lf 900827139401121836) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 918821191039942686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151175) (lf 8265105220901695832128) (lf 5839151175) (lf 5839151175)) (node (lf 974965) (lf 1099008059235991560) (lf 974965) (lf 974965))) (node (node (lf 31338296188937) (lf 109964249645128) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389140541) (lf 11275206740) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 138005084798984) (lf 6510338135) (lf 6510338135)) (node (lf 3522835) (lf 936856480001851424) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1138823) (lf 3440987) (lf 8707800059272789360708) (lf 1138823)) (node (lf 101166412513444) (lf 7895981166252251250712) (lf 101166412513444) (lf 101166412513444)) (node (lf 1646665) (lf 864786791604420654) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130517868027969592) (lf 16577798375) (lf 16577798375))) (node (node (lf 1207006484530044932) (lf 1008889885857701912) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7717953587) (lf 1134990677303492632) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 1008905280094470196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211049) (lf 1062931982679457800) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 900814494748966956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 8265105225299742343240) (lf 6510272597) (lf 6510272597)) (node (lf 1711436585662906428) (lf 7674584203072756809742) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14765490324) (lf 963882476215304259) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 9297942734051098345516) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 1130538755796418572) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 1107999865461932064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 1153035867104346182) (lf 2483134469)) (node (lf 59926403964965) (lf 7084360455804573614104) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 918829989012013102) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1130517868967493702) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603750411) (lf 107212987596830) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 963870381587415094) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 1098968476816801800) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 98961684193332) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974313) (lf 1008905283852566580) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510157849) (lf 9298167931624653324364) (lf 6510157849) (lf 6510157849)) (node (lf 17249042656) (lf 9076861015148939018260) (lf 17249042656) (lf 17249042656))) (node (node (lf 53330676293663) (lf 123158389325908) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592313) (lf 864785691690139692) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 1130531059751780372) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 1153022670682914852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 9076870055333542608976) (lf 1543626759)) (node (lf 1062952877763625100) (lf 7527136356769936703512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231115) (lf 7084369478396991160372) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930667) (lf 1130538761970434152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 783713206178758790) (lf 112161460944931) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 7896026205547059920926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 900825486107148352) (lf 5839167571) (lf 5839167571)) (node (lf 974963) (lf 1107993268392067080) (lf 974963) (lf 974963))) (node (node (lf 7896026205551422750854) (lf 1135007172595253302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 109962437705800) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 9298167937122211463254) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 9003074039953478221846) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 6346391613663047041048) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 918828889500385324) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 138004279394336) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 1153022670817132582) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3440973) (lf 9076861034940148318264) (lf 90119)) (node (lf 100616656707719) (lf 963862689435271192) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 810743597954924590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 92369177567256) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1008889885857792024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 918833285667848244) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1062927584632881160) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 94568939421740) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 86868935426078) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667543) (lf 9298167925027583557696) (lf 7986667543) (lf 7986667543)) (node (lf 974905) (lf 140753461166088) (lf 974905) (lf 974905))) (node (node (lf 101715094462613) (lf 963880284506996808) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 1135024765116842070) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1130485979237498892) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1107993268392067104) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1153035866970128452) (lf 1204363)) (node (lf 127555698237604) (lf 6641611576436974796824) (lf 127555698237604) (lf 127555698237604)) (node (lf 40136939708425) (lf 9298023799943902789678) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130537659237564472) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 92369916772382) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 92369580621854) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 8265006136212335362102) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194641) (lf 101158828113928) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 1135001675372658732) (lf 35737953558581) (lf 35737953558581)) (node (lf 794711) (lf 1135017065582559304) (lf 794711) (lf 794711)) (node (lf 141304224719069) (lf 8707745986390446866446) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18144022421519) (lf 112161125695564) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 810742496564248620) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 1130511268139532302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 1071986461069115424) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 7315234829) (lf 7896017195049270280216) (lf 7315234829) (lf 7315234829)) (node (lf 7047028745) (lf 1008901980485697582) (lf 7047028745) (lf 7047028745)) (node (lf 128108541313192) (lf 1130537660177088582) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 43433863667727) (lf 1008913529518686238) (lf 43433863667727) (lf 43433863667727)) (node (lf 99517816152213) (lf 783713202218582046) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 100063075008566) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 882806686598234120) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 98966986162228) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107875993) (lf 100066833104950) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 117655261069390) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 1071939182068498454) (lf 17248813248) (lf 17248813248))) (node (node (lf 10625756967207516225560) (lf 1008923970718318659) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362543137) (lf 864785693971841068) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 1130538756333289492) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 1153029267752779812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 9003074085033454960744) (lf 4764917767)) (node (lf 3154436111) (lf 8265006119719660945432) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 1099008059235991579) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13959807116) (lf 123156577386531) (lf 13959807116) (lf 13959807116)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1062958370958917640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 918839882200670272) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 109962437984328) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 137998238859272) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 882795691481792544) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 963864884029325356) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 138005084799008) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 1153029267886997542) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 1153056756886061112) (lf 286739)) (node (lf 8486322024707362447522) (lf 6420241640352802766872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 819750794927980590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1130531060959739942) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 783715955561054232) (lf 11476770955) (lf 11476770955)) (node (lf 7583834157) (lf 1008889885857841176) (lf 7583834157) (lf 7583834157)) (node (lf 114912724033677) (lf 98961684283444) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 81366008102920) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268876947) (lf 1008913530458210348) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 1134993975838146590) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 918844282663174216) (lf 135804653068487) (lf 135804653068487)) (node (lf 860217) (lf 1153022669072302092) (lf 860217) (lf 860217))) (node (node (lf 12349284502) (lf 109958679560259) (lf 12349284502) (lf 12349284502)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 1130511268005314572) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 1062958370958917664) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8781713136357328388164) (lf 1597587)) (node (lf 11611234443) (lf 7527055291976643887128) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 7896107279136445759534) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 819744752982736926) (lf 13758472325) (lf 13758472325)) (node (lf 31339638579237) (lf 1134999475678314526) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232104501263) (lf 7896107283534492270646) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986913395) (lf 130849265942536) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517438318590189256710) (lf 107214061568046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 963865989043896366) (lf 4362543159) (lf 4362543159)) (node (lf 712729) (lf 963882476215369804) (lf 712729) (lf 712729)) (node (lf 9445872513899808129212) (lf 675621310113693716) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014031999119) (lf 5637783619) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 9297969755648862617644) (lf 516127) (lf 516127)) (node (lf 876645) (lf 1130534357884059662) (lf 876645) (lf 876645)) (node (lf 3260711) (lf 1108016358136594464) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 8707908152260916215888) (lf 11074183301)) (node (lf 130303739125901) (lf 7084369463003828371480) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 1008901980485746734) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535279146) (lf 1130533262801600592) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9961593105864873598982) (lf 1134993975838007326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 7379508364282998194206) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078771784) (lf 1008906379606097974) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104664461493) (lf 1107986671322202120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 100061195821110) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288604825) (lf 900825489865244736) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 138546787516494) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 7231952421693516349462) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 900814489111822380) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130512368188047382) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 8781587017975575740452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 1153055660595642472) (lf 13355835527)) (node (lf 61026049810471) (lf 900803493995544600) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 7527136372163099492404) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 140754334613612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 138551552704636) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 864777997390446622) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 963875879145553984) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805189939383) (lf 1044949469739221000) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 1008918477992099916) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 137999849668616) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 882796790993436704) (lf 3178765) (lf 3178765))) (node (node (lf 6641602578041397330052) (lf 711652309645639704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 963864885774172204) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 17181925408) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1153052357631524902) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8781541999571487998020) (lf 1138821)) (node (lf 101716168335525) (lf 7379472332187444281368) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 819750797209681966) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 900827138058944536) (lf 1155085) (lf 1155085)) (node (lf 167133284139052) (lf 963853890657894424) (lf 167133284139052) (lf 167133284139052)) (node (lf 8117504253868195217548) (lf 1008905279020630068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 82465519747080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147957909) (lf 1135001672419401772) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 9298167906335885885470) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 109958679609416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 7231799294908138962958) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 112155421147203) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 783720898799976492) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1130533258238197772) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 1044949469739221024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1153055658179723332) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 8264925054926368129048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 918829986730311726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 1130534361507938372) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988677) (lf 918821190502998046) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864341) (lf 774706002963824670) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 7896125297933001785398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 891802890870751240) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 900827139937992756) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 900818892795478068) (lf 3825639449) (lf 3825639449)) (node (lf 696393) (lf 8265105227498765598796) (lf 696393) (lf 696393)) (node (lf 210014640521278) (lf 7674584206371291693076) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 122058542669974) (lf 138546787237955) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292335) (lf 819749697698054188) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 1130504671472320532) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 140753998102560) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 8781713142954398154832) (lf 1006706695)) (node (lf 846771849111306380) (lf 8264961083723387158552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127556839325892) (lf 963865985285799982) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1130538760359821392) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 100066833752118) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 810734801861902366) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206733) (lf 900825483825446976) (lf 15101206733) (lf 15101206733)) (node (lf 134706416615604) (lf 1044942872669356040) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7895918115861830975622) (lf 1008913531129298998) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 833265998702641304) (lf 1008911880922333248) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 123152819290196) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 9076626829067826954262) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 9298059827641410191404) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 140754333909014) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 891803995751956615) (lf 3383707) (lf 9076897092324469669996) (lf 891803995751956615)) (node (lf 105015105872015) (lf 9298059816646293913624) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 140754334629998) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 900806792530427934) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433429) (lf 963875879145603136) (lf 7852433429) (lf 7852433429)) (node (lf 1112522164304265398) (lf 1062977062656868360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338296188949) (lf 1135012667535679552) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126004373065187498) (lf 117659019165774) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 138002668584968) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 1098979471933243424) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113556504708) (lf 9297870665461944008728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1135001672419770412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 936838887815544859) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1153035866164822072) (lf 155653)) (node (lf 100617059377319) (lf 900812294651969560) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 810743596075876398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 1130537657895387172) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989885655097350) (lf 3539327) (lf 1153056760912593012) (lf 1188989885655097350)) (node (lf 1071952929991475342) (lf 9298077831044803428376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114897932) (lf 8265042163909842763828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 738668406630367240) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 8265060166213724373022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054855) (lf 963875880890449984) (lf 6376054855) (lf 6376054855)) (node (lf 7986913337) (lf 1108015258624950280) (lf 7986913337) (lf 7986913337))) (node (node (lf 2214797321) (lf 109956800512067) (lf 2214797321) (lf 2214797321)) (node (lf 4094074925) (lf 138549740404820) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 138005219033096) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 1044942872669356064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3473755) (lf 8781587035567761784900) (lf 1204359)) (node (lf 1044936279962468516) (lf 8264916047727113371672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453701) (lf 7896071250339426730030) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155211) (lf 1008913529116033048) (lf 1155211) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 864783498035593246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 9298167918430513791028) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211025) (lf 1071939182068416520) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 918828893258481708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167561) (lf 963880278936961096) (lf 5839167561) (lf 5839167561)) (node (lf 1711436585126035516) (lf 7231871352502177021966) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14765490316) (lf 1008918477656555596) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 137998239006734) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 1062977062656868384) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 4094009381) (lf 7527082313574408159256) (lf 4094009381) (lf 4094009381)) (node (lf 7047094345) (lf 9298077843139431333934) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542568) (lf 1130531063107223622) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43432789794827) (lf 963857187447791646) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 7379481342685233922078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 1008906378532208694) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 882796790993436680) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 1008905283517022260) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 98967321706548) (lf 101717107974297) (lf 101717107974297)) (node (lf 794649) (lf 1135019264605814860) (lf 794649) (lf 794649)) (node (lf 17249042624) (lf 1153055654958497812) (lf 17249042624) (lf 17249042624))) (node (node (lf 53330676293657) (lf 7516880963) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592289) (lf 864785692092792876) (lf 4362592289) (lf 4362592289)) (node (lf 1990885) (lf 1130533258775068692) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 7305793448880598712356) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 1153052360450097232) (lf 2617368583)) (node (lf 1433647) (lf 864774696573861912) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 7379517383576880857140) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 140754334580840) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14026924173) (lf 112163273637964) (lf 14026924173) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 8264961087021922041886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 9298059838636526469184) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 140750642249736) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 900825489529700416) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 109962437754952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1135024762163953750) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 9076861016248450646038) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418740527108) (lf 6420178589958019465240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 963864884029276204) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 129749620097051) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 1153051259327840312) (lf 155655)) (node (lf 100617059360903) (lf 1008898685709058072) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 7084369475098456277038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 92369916723224) (lf 2885804043) (lf 2885804043)) (node (lf 4362461229) (lf 83570400542744) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 1071934784021839880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981059645284720658) (lf 963864889196724268) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 101717107859607) (lf 963857187447930910) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1135012667536048192) (lf 65426780905495) (lf 65426780905495)) (node (lf 958569) (lf 140753863868424) (lf 958569) (lf 958569))) (node (node (lf 101165338640532) (lf 1008916274136809539) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 123156577517664) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 1130493675819008012) (lf 778327) (lf 778327)) (node (lf 3227927) (lf 140750642249760) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3375457) (lf 8707908145663846449220) (lf 1335435)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 7527172397661583638574) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 1107986671322202139) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 774708756708950046) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 963862689837924382) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 864791191529979958) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161873) (lf 107756703186952) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832446984211) (lf 1008901980485607470) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813337) (lf 819750800967778350) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272537) (lf 112155823816780) (lf 6510272537) (lf 6510272537)) (node (lf 141304224719037) (lf 8781532962685419290638) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614550798358) (lf 112157702848579) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516151) (lf 7896017206044386557996) (lf 516151) (lf 516151)) (node (lf 140752589668560) (lf 1130512367651176462) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 1099008059235991584) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 1153051260267364422) (lf 10000375941)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 95665028448302) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108407095464) (lf 1130538759688732742) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961448981879698046982) (lf 86868935335966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418185) (lf 8265105215404137693238) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852433461) (lf 891813885987192840) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 1135006073083625524) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 963870387090407478) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 1135024762163740750) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 1107967979624333334) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1297089473536073752) (lf 1008923977362178134) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11806208975238779568160) (lf 9298023798844391161900) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1130493676490096662) (lf 1990887) (lf 1990887)) (node (lf 3506485) (lf 7674737337554715590692) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 9076861061328427384936) (lf 4765048839)) (node (lf 7449468967) (lf 864774698855563288) (lf 7449468967) (lf 7449468967)) (node (lf 1053954476615417994) (lf 819754095744565300) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1704078) (lf 123158389915744) (lf 1704078) (lf 1704078)) (node (lf 31339772796951) (lf 864777995511398430) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089988771729391762) (lf 918839884616663104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 1071965570347876360) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619768329) (lf 105558351306816) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056381) (lf 1135017068535447624) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 137998641561608) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 936838887815544864) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 7379409281792660979736) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1008900880974118956) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 135247849324571) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 9076861025044543668262) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 7674737355146901635140) (lf 548883)) (node (lf 8486285992611741450374) (lf 6641602569237720039448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 819750795330633774) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 810737553325326360) (lf 13624254603) (lf 13624254603)) (node (lf 167130062766124) (lf 83570400591896) (lf 167130062766124) (lf 167130062766124)) (node (lf 130306155323533) (lf 1008905279020580916) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 882786895388639240) (lf 16040935598) (lf 16040935598))) (node (node (lf 99516071190675) (lf 94568939651116) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 8265105202209998159902) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 9298077857433082495048) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 7674737324360576057356) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12349284500) (lf 109964249923656) (lf 12349284500) (lf 12349284500)) (node (lf 1548469) (lf 6715398563727063498796) (lf 1548469) (lf 1548469)) (node (lf 778271) (lf 1130512367516958732) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 1071965570347876384) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 9076861041537218084932) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 783709903281045528) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 8265042160611307880494) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1130517868833275972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1417357) (lf 900806791725080606) (lf 1417357) (lf 1417357)) (node (lf 64325255864371) (lf 6420241643651337650206) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028197523471) (lf 8265042165009354391606) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896979) (lf 134148203479048) (lf 7986896979) (lf 7986896979))) (node (node (lf 84023517546404981246148614) (lf 1135002774548742190) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 1008901985317683246) (lf 3825655833) (lf 3825655833)) (node (lf 6510256201) (lf 1008918473160163404) (lf 6510256201) (lf 6510256201)) (node (lf 9335178535360133824700) (lf 1062930883167911956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218043535) (lf 117653516173379) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 7379517379178834346028) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130538755930636302) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 140753461166112) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 8781695128555888640080) (lf 13221666949)) (node (lf 103915460010125) (lf 7379517368183718068248) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 95665028497454) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1071971067906097179) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 94569275613228) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 810734799580200990) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 9298167919530025418806) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 138554908754148) (lf 140749836845064) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 118209782210711) (lf 963877534855512118) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084382990303170461848) (lf 918839888374759488) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810643) (lf 1008923970718318676) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 7674674279463350894614) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 123156241973344) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 7896107278036934131756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 9002947946860493013028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 1153056760107286632) (lf 11208417415)) (node (lf 61026049777679) (lf 7896107267041817853976) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 864790089736650804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1130537662861443182) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 9298023791147809767454) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820741) (lf 1008911876090347584) (lf 6241820741) (lf 6241820741)) (node (lf 135805928259798) (lf 1062963868517138440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1677910025) (lf 1008913531800387648) (lf 1677910025) (lf 1677910025)) (node (lf 1466539) (lf 112161461239884) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 138001057775624) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 1107976775717404704) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855906) (lf 7895918115857467949080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412128261) (lf 9298122878036193493036) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 9076897053841562697766) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 9002902928456405270596) (lf 1204357)) (node (lf 128104447402149) (lf 7527046284777389129752) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 7379562416274619760686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631))) (node (node (lf 1206988890263601156) (lf 83568521404440) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 98963563380788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 738672804676943880) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1134993975838375966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1008916274136907848) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 882783596853854222) (lf 2072701) (lf 2072701))) (node (node (lf 12684796045) (lf 112163272900684) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 7895990184446622285868) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 1062963868517138464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8560226107782356140102) (lf 2483101701)) (node (lf 1417261) (lf 783709905562746904) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 918829987132964910) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1130537660042870852) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758472325) (lf 86866653634590) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 936838887815544840) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 918833290969448500) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 918833291304992820) (lf 4362543129) (lf 4362543129)) (node (lf 5704851481) (lf 963882477960216652) (lf 5704851481) (lf 5704851481)) (node (lf 210014103650366) (lf 8707691946493453205524) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 122058542669966) (lf 117653516222531) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292319) (lf 9297978762848117375020) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1130511268542185492) (lf 843843) (lf 843843)) (node (lf 3178801) (lf 7674593222366639472676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3391859) (lf 9003074071839315427408) (lf 1543577607)) (node (lf 1062952877763674276) (lf 819738702581776408) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 127557309112518) (lf 1008901981559586862) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943787) (lf 1130533264412213352) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745353871) (lf 105564391891008) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 9297969747952281223198) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 900825484228100160) (lf 15101206729) (lf 15101206729)) (node (lf 1135041812513980596) (lf 1062957271447273480) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551489900690) (lf 100063074762787) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845361676440) (lf 105564391473216) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827019) (lf 1135030259721961556) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 138549404860528) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 918828887621337132) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 137999715434528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 9076861023945032040484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188963496369373188) (lf 3408255) (lf 1153055660864077932) (lf 1188963496369373188)) (node (lf 131404458746023) (lf 918817892102406168) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 864790092018352180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1130538762775740532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 864785690951942188) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1008911876090396736) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 1071984262045827080) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 2214797333) (lf 918844280247222339) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 123156577386574) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 138004279394312) (lf 1810637) (lf 1810637)) (node (lf 3162383) (lf 1107986671322202144) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 774711505085366296) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7084360467899201519662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1130517866685792292) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 1153029269094957112) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 1153049060304551992) (lf 286725)) (node (lf 96218610196615) (lf 918826693161484312) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878448541828) (lf 7896017207143898185774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 1130538757407031332) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188989885655097348) (lf 734173610880778264) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1071961176664260750) (lf 83568521494552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082885) (lf 900818889037381684) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 882783596853706760) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 94568939372588) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 918821192918990878) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667591) (lf 9298122889031309770816) (lf 7986667591) (lf 7986667591)) (node (lf 974953) (lf 140753326931976) (lf 974953) (lf 974953))) (node (node (lf 3825475609) (lf 109964249694280) (lf 3825475609) (lf 3825475609)) (node (lf 8389107765) (lf 1008923975550238806) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 17181925384) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 1062957271447273504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3490139) (lf 9002947964452679057476) (lf 1335431)) (node (lf 127554691580068) (lf 774702706307989528) (lf 127554691580068) (lf 127554691580068)) (node (lf 4899528773) (lf 8265006131814288850990) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 1130533261190987832) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 83570400190488) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 900812295054622750) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806791) (lf 1135006070466281524) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 1098960780235292680) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 900827139535339566) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1008900885806055468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712789) (lf 1008916275210747976) (lf 712789) (lf 712789)) (node (lf 14020088509751603462204) (lf 7305793436785970806798) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 120958896734348) (lf 1008918473160097859) (lf 120958896734348) (lf 120958896734348)) (node (lf 532543) (lf 7379508371979579588652) (lf 532543) (lf 532543)) (node (lf 123709958095056) (lf 1130493675953225742) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 1071984262045827104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 8781695123058330501190) (lf 2483200005)) (node (lf 3020201997) (lf 810731501045317656) (lf 3020201997) (lf 3020201997)) (node (lf 5436416009) (lf 95663149400110) (lf 5436416009) (lf 5436416009)) (node (lf 1049465172316979368) (lf 1130533262130511942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43433863536651) (lf 1008895937332641822) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973740197) (lf 7527055295275178770462) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 100063074959414) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679253) (lf 1062940778772611080) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719529) (lf 1135006073419169844) (lf 106115288719529) (lf 106115288719529)) (node (lf 598041) (lf 117653516222542) (lf 598041) (lf 598041)) (node (lf 141304157438144) (lf 828744798566613014) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1297071879269629976) (lf 138549404860500) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738222010401) (lf 7896071249239915102252) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876163) (lf 1130534358286712852) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 7674728330355460833316) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 1153055658985029712) (lf 4764852231)) (node (lf 3154468903) (lf 864774696976515096) (lf 3154468903) (lf 3154468903)) (node (lf 5167996939) (lf 819754093865517108) (lf 5167996939) (lf 5167996939)) (node (lf 59930564993069) (lf 1071986461069115419) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1163404) (lf 11275624532) (lf 1163404) (lf 1163404)) (node (lf 9002857885867424645268) (lf 819742001116659742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 918839882737614912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974935) (lf 936857579513495560) (lf 974935) (lf 974935))) (node (node (lf 13745439023113) (lf 900825483422752832) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 963880282695057480) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 1135030259722092640) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3227913) (lf 9076897045045469675542) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927599370608674) (lf 6641539518842936737816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 1008900880974069804) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 130849265942555) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 7674728331454972461094) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 1153052358839484472) (lf 155659)) (node (lf 127005875364007) (lf 92369178198040) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 1130512369261789222) (lf 7986815079) (lf 7986815079))) (node (node (lf 80396297311661228071944203) (lf 92369177829400) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7583686701) (lf 1134990677303214104) (lf 7583686701) (lf 7583686701)) (node (lf 121510062301381) (lf 918833287546896436) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935654) (lf 1098956382188716040) (lf 16040935654) (lf 16040935654))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 1008893184392724510) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 918844280784126024) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597305) (lf 1107962482066194444) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268885140) (lf 1008916280780783688) (lf 10268885140) (lf 10268885140)) (node (lf 1581245) (lf 1135030262674980960) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 936857579513495584) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3408225) (lf 8781695121958818873412) (lf 1597579)) (node (lf 3154485291) (lf 7084333434206809341976) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 900815588220796974) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130538758749208632) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155205) (lf 783715955963707422) (lf 1155205) (lf 1155205)) (node (lf 8929043885775664726162) (lf 1008898686111711262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 7527172402059630149686) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992464) (lf 127550328406024) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447049751) (lf 1008913530592428078) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 864786797241565230) (lf 3825655861) (lf 3825655861)) (node (lf 712777) (lf 1008918473160114252) (lf 712777) (lf 712777)) (node (lf 139104664527037) (lf 8781695092272004923406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798350) (lf 1135019267223158860) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652176) (lf 1130517865209397262) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211559) (lf 1108015258624950304) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 1153052359779008582) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 810731503327019032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 1135002771931119662) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 140754334302278) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105863866925062) (lf 107212987826206) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 783713204097630238) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 963870383332311094) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329169461) (lf 1062950674377408520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 900827140072210486) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 1008906383364194358) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 123152819290190) (lf 778267) (lf 778267)) (node (lf 3162371) (lf 7231862349700968775702) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 117655261069347) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 1130504671606538262) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 8560226089090658467876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 1153051262549065832) (lf 10134610055)) (node (lf 7449600047) (lf 9298023787849274884120) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1108015258624950299) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1704076) (lf 11275624560) (lf 1704076) (lf 1704076)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933445) (lf 9298077853035035983936) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 1098987168514752520) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188951) (lf 105558753960000) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564851) (lf 112161461010508) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 16844587016) (lf 8389402717) (lf 8389402717)) (node (lf 3457291) (lf 1062939679260966944) (lf 3457291) (lf 3457291))) (node (node (lf 95119098552453) (lf 7526983234382605828120) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 94565516869676) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 138005219033120) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1153051258119880742) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 8560181070686570725444) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 6715389545532692463640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 7896026214343152943150) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 167133283991596) (lf 1134990677303263256) (lf 167133283991596) (lf 167133283991596)) (node (lf 130305886822541) (lf 98963563331636) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 936830091722391560) (lf 16040902830) (lf 16040902830))) (node (node (lf 12147925139) (lf 94565516730412) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 963857189192777758) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 109956800561224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 9076861010750892507148) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 1135017065582231619) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130517865075179532) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 1107994367903711264) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1153051260133146692) (lf 1089541)) (node (lf 11745452171) (lf 783709903683698712) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 900815590502498350) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841))) (node (node (lf 1679501) (lf 900827138461597726) (lf 1679501) (lf 1679501)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 900819988549009462) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13651122103080490516530) (lf 135247849324552) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84023517546408279848181766) (lf 819754099167117364) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 95668786823214) (lf 35737953542169) (lf 35737953542169)) (node (lf 794709) (lf 112157702914124) (lf 794709) (lf 794709)) (node (lf 210014640652382) (lf 1107966880112705556) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 104464276177038) (lf 123151745400899) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575599) (lf 7527091331768779194412) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 1130493676355878932) (lf 827459) (lf 827459)) (node (lf 3326247) (lf 1108019656671526944) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 9003056057440805912656) (lf 13221798021)) (node (lf 130304812884133) (lf 7527091320773662916632) (lf 130304812884133) (lf 130304812884133)) (node (lf 114362699792580) (lf 1135002771931168814) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726091) (lf 1130534362313244752) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 95668787241006) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 810734799982854174) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1135007169977909302) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980596) (lf 891820483057057800) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 1008906383028650038) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992488) (lf 105564391194688) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 117655261069396) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 8707691947592964833302) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 123158389456992) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 8265042159511796252716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283)) (node (lf 3277113) (lf 9076734923155465437220) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 9076870070726705397868) (lf 13355901063)) (node (lf 96218744414351) (lf 8265042148516679974936) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 864790090139303988) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1108016358136594459) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570224147) (lf 810742501865848876) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258007) (lf 7527172388865490616350) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433477) (lf 105560633098304) (lf 7852433477) (lf 7852433477)) (node (lf 135805928259766) (lf 1098992666072973320) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410071) (lf 105564055928896) (lf 3825410071) (lf 3825410071)) (node (lf 2056371) (lf 1135019267558703180) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 138001863180296) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1062950674377408544) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 8264852997332330070040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 1008900882047959084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1130511269615927332) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 1153055656166457382) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1153030369411907652) (lf 1335429)) (node (lf 128105521160359) (lf 774702704026288152) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 7527136368864564609070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1130511270958104632) (lf 6912794663) (lf 6912794663))) (node (node (lf 1207006482449645572) (lf 107212584943640) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3691421747) (lf 1008889886931681304) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1135006070466052148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211053) (lf 828744798566531080) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 783720904437121068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 109958679658568) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711436585663037532) (lf 1107963581577822222) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12617678988) (lf 112155823800387) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1098955282677194764) (lf 6510223393) (lf 6510223393)) (node (lf 3244321) (lf 1071971067906097184) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 3020251173) (lf 9297942723055982067736) (lf 3020251173) (lf 3020251173)) (node (lf 7047028805) (lf 7896125293534955274286) (lf 7047028805) (lf 7047028805)) (node (lf 128108608430249) (lf 1130538759554515012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758734477) (lf 107212987547678) (lf 13758734477) (lf 13758734477)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 918834387058524214) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 1062939679260966920) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 98966985883700) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511056563710617616408) (lf 98967321477172) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 696345) (lf 9298122895628379537484) (lf 696345) (lf 696345)) (node (lf 1720439936224313406) (lf 7674737328758622568468) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 35736342749209) (lf 117660831105108) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 7379562415175108132908) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 7674674287159932289060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3424627) (lf 9076861048134287851600) (lf 2617319431)) (node (lf 1062944631225090188) (lf 9297978751853001097240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 127557309112516) (lf 9298167915131978907694) (lf 127557309112516) (lf 127557309112516)) (node (lf 15772246187) (lf 1130534363923857512) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 109962438402120) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 7379517371482252951582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 7896107289032050409536) (lf 123159329734856) (lf 123159329734856)) (node (lf 138554908639412) (lf 1071964470836232200) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7896026202252887867526) (lf 100066497790006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 1135012670488936512) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 138546787516500) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 8781695096670051434518) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 138546787516483) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 138001863180320) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 1153051257985663012) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 1153056760375722092) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 918817892505059352) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9298023803242437673012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 140754334679156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 900814494413422636) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 900806794409476126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 105560633147456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1112522164304265398) (lf 140753058463752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 11275206734) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 138004547862536) (lf 2072797) (lf 2072797)) (node (lf 3244303) (lf 140749836845088) (lf 3244303) (lf 3244303))) (node (node (lf 10846928735012479320070) (lf 783718704340123672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878649893058) (lf 7379508373079091216430) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 1130531060825522212) (lf 15906676933) (lf 15906676933)) (node (lf 3227975) (lf 9076689898154307928120) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p33025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3430f806f1e46000c0008007001209ac8eb820103521edc3f2880508221404283815d06223f5a8fac42323e702148f8c1851ed947be1368200a3db19dc8f5c5d30da9156e1ef85ef09ee0fea104c209040a115c22e851f8846113c7e68ebd03120184042876d0fca201475e806107c2156c208861b0a3d156e283851f9fae1bdc35c87111fa9147628e855b0a3d447603c911ca3d313e41fd47ed87ce1fb28f3c16d1ed9479617d91d0a3c700f401c8f1090030f8420881330f1e20028f0c1750a1229d28efc61b0a1a10428eec083064b20ac3b5432386460dbc19251db80c606ac09951d98bee19228a8c1cf22a147460e891d0a3af07441358201019a1ec48eac8610efd474e0e882012306020a8e8c61300d2080a20cc3e908311e3e428878e85cf01cc20e42e585ce0da417251cf8b2e169a880c07922011b7e0a1859b0a351b6622985f90c8505861c1837f07022eca0aec161004a057233fc6df0b8a1b6233dc67f0b8619ea3ddc8590f75473636586cd1a01472e3a285aca393181c0fd51c78caa1a428e2c6b90dad470e2cc81bca38315e43a251bf8af646728dec3bd077e08628ddc3bb0639056e07d815aa0af17042e18690a00720244378812a0031f94423424da006415c388900083d3073c021824d03d1400e389870d200546e635c8878a36f03ec09051b581f646ce0488034a3631c5c3a351afa1ca1b6a37ec6b90db51be637c85cd0df943168628566a35b07643188218a35715ec2d345af86e209722d6c5af0aa616b28d4c8850fc70d943f787e2a34f0c0443f87d390ca1f4a8d2c5c10d21468e1f38607080d468637b86f5063614628cfc3110a3146762cc85a6a337076c1198034a33345cc042517780c245da8cbc6210d1d46561788202a3270edc1e95191804e17728c7c61f081d46363168692881f0f84207518b8c561a3a8c4c3e100da10428c3c2a706f546160ec862d0bb9460e34b8762a2cf10c48b351818c5a1a3a8bfc2650d2945f604087a58f4a45ee43487648f8321843e051798c7a08048b8c697107d1ef643387bca2cf459c8b88080a2ef0f842079175810245ce3fd917190ce1d8a8b7c7011cb545b6224842f1af145ae1188280a2d31b246e446bf8bba1c6435f8566a2cf0f840e887ad0ff6080c375841090c71884322475b8eb6218a8b2c56f0e3d458e1ef83f8a2c31e8c8afc8670ff545766718aff037e29e28adc1cf03d145661408692a2a70e1c39050a38c42190a164c5fd0e5219dc33a87450e860e342bb91530b4e094c2af869521ca428c86c86d705920dea8abc3df0bca10ec1fc51558eee1e9a8a9c745071a1a5487290a321b208c436b82d304b5454615b85e7008e07aa8a7c4630ada11f2858c3bd216145360cb83ab024a06b22a5c197075e032c0d74485871219bc392447f906220cc3f543dd88fe152c24243db87ba0d9c1ed514b80aa10023aac7650ea7005c3aa8752a293196c23651478b421cf48a2d0971059450e2fc83fea28317ec10e8646a27f0764186821f042d44f62f381e8a27717dc3225139854e0c7a89bc055024144d607d815e8faf21443eb513387ce075c02b8034a263113c892478590d21e12427c867109d44be6d98566a25b181c02b84028fef20ac3fb512b90d21e92894c6b90df5449e22891258c4a4482891c0fd06f543f607d87ab80a60b7409047598eb21eaa3c8d0fd0f21106e1f4841aa2430fa420e511d87d24472889d1130f2142ae34082868f2f1d743cb4815a156205288fc6550d1d4476319841ca23718c410b511983b2086288bc0fb02b1445626b85a6a11b15ec846511390f620b2888c231050d443e1f48420a21b43fc2d0510b87d244263198420a20f07643198218a20b0e3c1ec477790c21dda408c87b10211e1e42887869097218442547338e2e1cca881c8690fe5440631982168ebb1d7440a47b990de1ee287fc86d105d43f643d886aa1f715f487cc38f034943de3fb882b0f51423e2be908ea1e715fc87950f58fe621a442050f3873a0692878c6cb070e1c8a877c38f07a543b632a86768d771c6435d8566a1d708c414150e98c46190a873c5c10ded193629f8d1e8c97192c2e0864ca1cb1734871c5d30d1d43862e085c30d1d437e2c890a490f318a437b485590f221ec42a48578eba215a86ec73b21b7425c43547378b221a1439b50d9871a0f4a86bc35307a543561a79092a1a70c9c1ba828aa1a3076c0ee837aa19f0ce4866c591074e1a14848d0910799432e1188260a123424439e50c9a17a0f32863c1ed0726096a862c10103751f2643787c8a1870fac1f68566a1830a7c16150bf854e08c41c9837aa17b21b43f450bb93da2b4c85cc395216f046c0d150b5834a06841ca8120a1670d2c0c950b1828206ea857c5f70c851fb630184048d2f219c3d646958d2a172c34b475f8ebe1fb2856c6870dd21ce241bc6850b221ba439b47518ea220dc2df50ab90b22202854c687214f165439e50a58d0a1cf2851c3b70e89428607d803490db21bc436509f8fce427643d8790a137164c0cb868507661cf40d7909991061e664198798a12f21ec43c476190f222043b0875d10d62054392854b097142561a6909387160f4a848c87910f61f9a847c0bf211b0e640d2508b899216142d050898ba6170c1ce857f03461cd408d86daa10f065c2c483a50359) (ReplayFast.packedGroup 6 0x3ef430f83e100b2142420887fb10ce1d8c0428ebc900305947e68ebd240201649058147028a062c79d803b00fe1db43f288050c362002905d2091f7a01647a88ebd1f9a187c1f0850908221fec433876302ca0212904c07101d945ee284917aa4033f3475e92011f7d481e2fa8086a40b185c25a840ea2f70f848bd51ff877206da8fec1ab23ef0f2c0e3517b8c3e45ec89fc2ef227d47d635c86f68027004c75e51f383b2440241cc06d107147ae036913ea3c7166c1dc81bc90031be47eb477f80ce0f8428481ab082220043ff800f10c21dfc066519587ce10128bdc64f08213f6620780cf23aa1ffa788c38f033d37f61ba82808f7b1ef43d64dfb8a12104242ec04909f203cc1fd81350fe21e2643387888b7316e42d882ef0405143e1f380510a1d20e630d864f1047074441147c38ca219c2397c04d21411ac61f082fb23be44fc327d1f71005143e24b840288e317e442e42098a1e159a009cfcf0412004a18cc14903250c568b9808484df018430d42098b7216c4137820906320c547eb826f04121894358870b1f7d0c562d8826f041216e418a83199f7a017c327431583b2177c13782090c4a0fa46fe8643089e3f1c2f78fd50d72177432c84710dee0c5418c837a88e3177c39786d4841320e410491f287f3447c7e942099f9a09bc2ef82091f7a0fe47e383e700c2177c2388081006e478c24b91f5080511c62dc85b10ed620ac3da820104ca37ea1fcc061007e17bc04083f91fa908260ec87c303b23f34030820884df3f442f58fc707ce11c4312826e88e33f3423888398c4647ca238c0611fa217a47ea84710eda1f94402861b1fae0fe635c83f888e347c404243f98b6e16c43b6876b0fca20ac40287b5082247fc280850907f23ef216dc869107216fa10bc1d9042d086616a86da80273f3c00982190c4a0b6c7eb84711f7e1ac47de81d100be1874327c64f0ed620ac3da820104ca18946fdc26d238e3f4a358c5f50d61217e0e8805f104718748ca447185b61c2c7eb40878caa19e2042c0850002021a16dc62507d2208c7de805f0c9e1d9443487f308e23efc00a82da90bb113c32148238c4a076423887c39f7e087c187821688e317d43888fd908e23f52395c3df007e0fea37ec5010a123d4437dc18b2269197e310869284333f3c32f801284130624042876d0fca201437d82170432082432146fb8c363f5c31383e10bea0c6c7a885090822185c7e9865510c60814349465f9f9a01849008fbf0df63ef40e8861f0dfa44fc10082e923e6188c8fe865e8dfb01841f087b70f5a1f9443388050ec6104429980848df717d435bc6270d63087c322451fa3d619d2238c6b90e521b521fcc6fb06363d42009cfcf1fa21ac40098fbd00be11c47df864f0eca21a43f9851f224a113c7e383df007e0fec1fc855b09f2005423c8fd51e763f5c78882d505f601347a8818b236d197e1368fd2802b0f7c00a464f87d2020401b803f1f8e113c2fc84048a3f017c0e887650ed621a441587f30f6a080c2de861d1fae44942278fc7002b00fc1fd855b09f200547ea82d51e7511c602f8189010a1d9443487f30ed620ac3da805f0e163f5c28f82e905de11c428a8f508a3f074410181ff0c32099434a8fd2802718940ec80131f7e087c10b830f1fae087c312870322763f52009cfd103b2004c88081890c4a448422786411f8e00fc04387650ed621a441587c30fe60f7c28f44f584720dea238c62507d2107c37d844f0d723f1c07b8fd485b73f1c137c44f083904de8bd87f281ef00fc2ad4015807e156c7ea85f70df9004e174818903b218941f4870b0e223f647eb8fd506360c5418c85f70d723d442ee805d010a1d943b6876310d21f9443388390fe6214c3c480130b7a005409a8501240e107c01f9204802b1ae46fe80f31e7613d4887850f0a26159c32f837b05b61cb436b40138c9e3f5c7ea86b90bee3f643128dfd221e14042878513026e04d4009800501ee03d427a85670cb63f4c00a869f0b7e1adc42e885f10de219443e882308e21a3413785950e7513d639586d488e318946fd85932242113c7e383fb07f213d42388550a40f18941f485010a4e107c1fd9205889e3f1a8ccc1d10c3a0bec10146b18d623f3a89fc1d10c3e080a7b6c627227d147e7b6862703b208641328299052a19b4321851f07f23f1a7b6c3cb1ed91ac67e680611fa248047df86b11f7a0764313821f227e085c7a8830f02ea3f5c04291730c351ac67e6806107c2187c8f9919924023efc188862300c247c43588084a40709ac100520180c20f840c4870b0e2202147eb8fd50eda1dac31185f70d721f9441588050f6a47fc7de920106363d4428484110c2e3f4c32282050d2948061f086fb10f214047e98617082147fe1f081d10c3e080c20882e90a021bea8cccf510a1205d48cc84108d63187c0e883e10eca1db43b588690fca20ac41c88050f6a1044100850104ca1ac28f9cfcd00c23f5c30d87fb10ce1d8c8f951fd8c3e07441f088790df2174c28086910822099440191f704011ac637d85d30d621a4c2df86511fa5186e1f0861b0a0e10428fdc5010df147e688187fca3ef20ac3da51d783a2187c21a83e11e463db40c280850eda1dac3f2882b100a1ed42078411040212d428382651fa63f5c31486ff0ba61a62004d15f107d001e03a8fbd00ee)) (q (ReplayFast.packedGroup 6 0x47461ba8326a39311d48b151bda1ea459a245c095091644d28dcd1670bca012442091030621468e308840ea343019490a517b8c2608028b3c5e50c79453e32791eaa27f11d48ab486590ca450289ec5ff08053f6e35686ab1fb542261db90ee9fab029401a4fc7a2f2187c135886490f74384851486fa1ca211a434c621223d219e2bd81a090cb20143db820090c318b410a441f8c66107a061c0c30ea521760b5885c90b318748b348538c624682428c05f23a51eb630987ac90931784289483d80da45ea41dc05723450b2632a82c890671c6c844483187ce3f52415c05b242920a634f8852904f017c8f345b980d216e2358c06d0d6120961f091de904301b489f481f839e44f240ec4c1229d06be0cb81ae83cf073c0f341e5839e07920f5c1cf03d50fde1ef83f687fb0f7c1fe41b1832e06c20d6c197035907fe0e881fe88230f84208420183a20802206c3e10819104e1f084128fdf10fc7e340f98fde03e23cdc7ef0f351f6e41987da811f20cc0474819906620c2407c83310391f96419880e8eaf1f943ab476d8fca1db2401c82b10051dee415877a8e9f21643a7480d90b220323e5c8650f95194e43786528f8b21bc3e2476f90de1dba404c86f10111f7643d87dc8f9f21ec3e747a190a21e8240bc861102d1e7e430879e89cf21a427342a590d20a923bac8690ee9005e43380168ca7212432945bf907a16fa3f0c83b0b7d154641485508fbf20942a847dd903e15423edc8270aa11f16410855089cf206427343658fc20d923c1c7dd06c91dc63ef83648edf1f6c1b242a58f8a0a9207cc78301f1023e3b8808e8e9f1dbc04740178e9e005a3abc757002d463e39485fd23d945e630f806d22e312a4207514b8c5610628a4c067240909be21a826e85cf0fa4173514783b246f28a1c1d7239107a62f681e8a28301b48c7513587d645222a5c5930a9544b61f3914aa2370edc86c510b87ce450a884c627228108ee0ed823a842b076410a421383b2084a236c3eb08d9421e0e1908683f7075c0fd41f983ae07e20fac1d703e907de0eb81f684230764108440187ce1002203c3e7080d1cc638b8730883f0fa420f42af83ba0aba276c3ed09d907ce0eb81f28e6b1c5c39a440387ce100a1ffc3e707fd186e03a861aa20f18bc9014f6d80ea3db285fc079220d3f5e1f3912c9fab124c2014fd386ea0dc418f4fd184fe1a527e7c1390069098e06a803484bf097c1b58262884310fc2104fcd8c5e44827e3c04908413efe31591209f7b195433a450f8bfe143a7a8c3bb217d3cee11e809c9d7b0ac40904dfb835627823dbc7e50f6d211e31486f48f5b074413686a322f11dae8b8863c8dfb161c8a3461b83b20c6c88d451583b246f40db4009801218f2210c3df0bca47a21fdc3e11bf50fe603c910a84eb074413a820086230f7c1fd420383a2080a003cebd06223efc210861b1ea2001c28083f91f9a145437e461b800e14041fc8fcd1fa23ef490c844b02ea0214003861303a21dac41587b523a208048f282e904da3f5c7e9870d23723f52210cfbf1d7a0c440038637044e001c37e850107f23f342108633000e1c348fa8fd48843211c00343f9800e112c1f0861100c210448f88fce8623001c75e844b07f23efc30d92191f8e3d4403b91011f7a10843d688670ec6483c79d86fb06221bf2880c1d9242d3f1e90c8007089605d47e88fbd08423c8e7e387ac8843001c30983e91e4648742104fd1800e07648808847861e1bf63838fd68c370fe41f480070c6e089c03c910887f3001c75e844b0c6e3f3422e861100c23efc30d8fbd044e07445b385090a0e3d447eb83110dfa3cec01d818101061db43b587e51056211c3da820104da3f4c31483f88dfb001c2258b670a0e3f5c2848f510622186c7de80610dfa01bc8eb461b80c2001c308844b226a3cec01d818101063f3c3b6861b0fca3f5c4238fd0a26b001c225921f23c23d4403a830d2269487e03080070c220f84225816503163f3c6fd8f509f7f001c3898fbea43b18cc3158fbd1fa647be0e891ee9e47001c03c80731f7a4854791521980be48640ec8fbca43707641879100a433017c02e8fbd1ea2485e1869100a42b184c8f3521380e6443a908c5e50c1a1a8c31e520f80760202894c03f01013f46318830f07f30fe4894863d0bc63f521fcc0070d521a8c1fc8fd0a41b18c437a50018eda400431e5201a0021db27e7c007086e0c527e3c8670ec60212289c6a90c79101609b8082800f001c75e4015a30601f2003cfcf002a0fa4003842308823f1c2fc8405240108262898208a4171894904c4232241480e1f480770a2a107a900c015000e108c8928fce883b0fa403c841c880b0064202477d90ce1df2429c24b0bd611e43e147bd8f7a0a5a400c02b01c5005600a8fcc8fe71a343db87e510a51f660078130802b001c21a8ebc802721ec3ec8364800f3f3c0098007100201cc7918ebd00ee3d4403c8fbd00b205d43fd808505f61d943b58fd710d220ac3f987b523ce16c400a84711f8d200603b80791d7a01640398f231f7a3efc7a8817305de1fea238c62508e11fee0e8826b010a460c0ff477f82e21dfa003cfcf0026480475e92091f7a3f3430f8801000e1fea32ec65d0d25001e0378f2300b2479c3d688670ec6001c04051e783a2480a3fdcebd1ea2479c9048f511f9a) (ReplayFast.packedGroup 6 0x12b6268846f080d002630686a1094e002213bc5f908a612c2046cf0504ee412c21a907704ee412c30b8f0500c212b481a85f9011a3fb413691ed0402417c3da8453064a12c404080391e2d0236256903520ee09dc82586171e0a01840468e7100e24a047ee8831007a4a9c82f528180ae0a92418c5f908a612c478b8f051fba00f404087652256097c123927103ca2c8c2f8821f20f6402c15b8f430fdb01543f644b180a220c2256d07704ee412c30b8f0500c239bc01f9177010212b425884a70eca1d8c881912b0d2e457c13d84111fda482c7ee85f324e20c448b1857109c6492e240880d0fbd482e313821d0e5f17ec3224277811a41dc7828e7100e64a3482f82770002017402f8f651fda4a2c22380850eca492c88190350e5e3f74152804f00a63c5c9488f428e5f4a3482f8f05088e076403983e923924a0478b8f4301221cba13bc08d00e6482c83b8f0504ee3d0c01d925900fa1d8c34b827b1fda1d94881808d251a417c0398e71249640d49488f1725023f7402782a4a5033c1401d85f309f1492e039913084ef0234946905f00e63c141e18277007e487e89890348787111c7824277a0ee0234946905f00e60fa478280810eca1d8c3b391030d2e1f0413d8fed03b20f0c78b8091009a09dc01a91ef81f63d921e1c3c300a601547ee91c920690f0e7389125089e40d48e48fdd054b087492542998bf24a0213bc12320ee09ec7f681d9011a01cc31283e90122013413b9119042a00d4155821f0642451c071427b8c3247ba13bd077011a4a3482f86a51ce2099414c83c11f5e0f2c805827704f64a7a13bc19d009a024403983e921a200d407e8113022e0dec13b832706b1023683b8f051e6209c4046900b07861a5c3be82a51fda3db47b2921f095612d482f904b00f2449a1e1c08d20161a0c782805b0ec61dcc040807d07863c5c04592a1256349647a152a187863c5c2118f0525424aae2209034a5431a0c2fc80550b6a100c7ee846f250f091c05043c388463c1492c8f43009a4a1c81a84470bf20f0a943c4411e091a0e7828037007a00ec7ee8f430b6b08842fd82b385a207e2046cf0520ee4a8478b808d006e00f401f8fdd206a17ec0c482b30ec602142118447078720c482f42b39e0a1a5c8af82a505663fb482582ed80f244c2046d2a11e2e3c1483b805b256a1d8c8af82b3011a412a159d25322910a9630c882681a30ae4955408da0ee39bc1388f052542016c95a87650ec61d9c3e092b10efa03440678011001e023415292b90d2e1a0c8f392871fd90a96895829705320e041e583c30b2a1cec43e88830f721dbc3cc824f056606b40f582ed0b6a0a9295ccf0500b64ad483b827125621d9c40b87c10846114482f86a509a60a642ce83c1256f1d2c83f52b1a0ee12ac958845120bd4a86782907704e2016c01c808b256a1d8c3be80cf095612d495892a120bd4ad6782818900f94ac6782805b20ee12d4958904b1eca44940b9807900fa3fb43b1861925671a5c41352b1896a412c957c07722494ab62f99162a51b189494652ab8be207aa8e4c5f323914aa630b8039254f129c8bb52a5854e0c82951c4230c954a86228904aa53f3fb430c8200a53b06147d752539e0a494c215805120694a6e0c18faea5333c1401b803d03ee3f7294bc5f920694a560409293a3060802948cf0524f20fdc825528f82f23eba946c45105cd0fde893905f08ea0fda945cf051eda4a260c4900aa50f01e4892528580ea492a941cf0502e6059c80582d11e854a062278402a4ff18cc10a52798c2e018401c84a724f2103a929cf05084610c42159252a4f7016c93d527d82da3eba93dd14924f345cc03f52778926100293ac6ad085e18f2004c009081d49ce8b190f50c79487e90f8faea4e3010c123915aa4df012415b81eaa4db01a41778202a4d718140fc52698aa6146a933c13d020549962fd81f6a4c70edc84a5261a256210431e525f8b3e3eba3ecc0630efa1e243ec80cca4bb12f481a81df1e2e097c24e824708ea287292dc3cb030e073292cc17d1f5d13e627c8310a4af10fc927523d8d4648f292ad1db1f5d494e82f90350bf220c2928c5090269493e2f9915b21ee0c42926c6ad20bd492e31385fb2493085c10a81f91ea207da923c1711f5d491630381f8a4870e341e9924186e2098291fc60703ed48f67df9076a4771c3c8055239a2560cbc0f5523782360e5491ac57d034548ce389900a9d7b012c75e81eaa4631c3483d44a380be483a24ec49d0aae128a8f6c61f00da09b4253886487ef01241fb51bd8c2210bc20787ff22be205c41f91eca27f09fc316911884c703ec131815a90c309fc4304169a37a44fa098c0f302d204c21fdc06b07f548be1a483d284a7094c916c659244948ae1da83d481a708e42ee40d181a6002c06852298dce2a223d0c2710d191e063d087808e5b1cb433f52278b9619d2912c0930475487e031921ea4470ee41ec52218c42487290fc1ab01a5455e239915687ef13e41fb521d8bea191290cc36b0349485e315910e9f8f01947e3513f808a44fa327c2030c9e104290ac129082147b6268863d08de47b2902c367064d480e2fc8402a3f30e3c0d151f18092156a8f6c5df080547a61548102a3c3154c0d151dfa3f210423cdc79b0aa1475e2cc81b8a3a717e48ca446b88d60262869c3bb21a5))) (q (q (ReplayFast.packedGroup 6 0x11ac20345159e0a3db48058165007e01f43b2912b083a08747ee82b70be63d0c938819d1e2d107604686cd10c617dc83d410b9e0a3cc4046862d1ce2042c20e851502ca02143b287630ed2440c3eb8faf111e085410b826504fa09e4174888b01da1dfc81a85e506221f647b2923b0626402c1bd83cb067e0ac4366907f0e5a41ea3ecc1ab0fb11dfe046862d042a099420e8f0502ca02143b2912b1ce228247ee92c51e2e1dfc30192308eff1074046862d24be412c30887130efe402c91d8f649413181c02b9248911702343168f051ce200dc01e803f1fba40d43039299111607e2447c41d1e0a14540b280850ec6457c03c807520963d9430883fa911708547a882168a2b042c782808d0c5a39c489b8f430a2a3f7444580752476085410b900b04fa09e4189817f06f63ebc07383cb009e0954501838b03e5222e20e8f051e62016c89b8f43007602043b2810b011a3d940b380f31116223c3a98a09018a031c4f089ff04fa06da28ac41d1e0a3cc402d91371e8600ec04087652256042c046862d0bce45440f5881f20160ac491d8f6502ce283c14789ff06b6083428a523b80ea0c3410b5137883a042c7828f31011a18b402d8e71247601d407d8215042e09f413c831306f649547ee803d0bce4b2c040876522563af40f59035056244da92ac05305ae0e640f9523b883a042c7828f3100b63d94966923b24aa00dc01e803f1fba491481a52559e0a3cc402d810b083a3d9404087650ece44ac3cf92551fba207c7d7816d0356283c14981c6a4ab10747828f3100b63d94966923b00a6495291dd07b0bc60ac4941876522564b3c0f5923aa59f41ec782803d24773f74168923aa5073c140408085007a4a0c7ee441d811a18b420e8f04a59b3d940858f051e62016c9538fdd007a179c96682b105aa07ac80587a902e60c9403e52cd9e62042c9538fdd2596495692a8120a5973c1402680551e2e40d496284430f520c9495d52a780a6181416e81f8a4ab009428acf6502163c14046862d1e623ebc28a816d1bf5042e7828f31011a18b402d810b209601e490492a7206a00fc04087650ec6440c8958789221e1404210855b1e8641ec96592cd01e203ec7b2817524a94b362f287ab1fba4b1475e804d1e2d4b2e95390350bca0234316810b209601e49048f05007e3cc402d80810eca440c18892cb2242443c28084211e861d8c3be8789259a14dc0b28f0500b602043b3879f0eca44ac389900b0436062c7ee8f651f5e207c0d5829303954b36046862d1e0a016c29f87130a6e402c966818b06963d947d7911923b606ac132800f01994b3626e8a9ea5974a9c046862d0216412c03c86372593117c89052c7951a130454f52a78216412c7828f3100b64a9a95cc05108014a9e046862d00f2482478292a701021d9489587130e1a402c83d821b1fba179c0f582b10c0646ba91ed23d0d5a113482f52a79e0a00f495c410b9e0a10dc3088f3100b64a9c3b1915f07f63d9403a84110a021df43b2808d0c5a1c4c805821b061a3f7488c86fb007a09947a181810a4e042c078800f019a06a40b1410b8f0a042a953cf050102021401e8189254e3f72962c5e724e14ae695c8fdca5870ed486a5135812a44d2960c611086e00f42f39000a57f1d8c8af83faa52f45c482f52919e0a108c21592970c8d10762118437083a412a83bc03f010516ce34a808c895b174c2e186da811b41dc046906d095a3c5c2d992911fba4af62f3860d0d46498493852bb80724a7e02d8080a5234a7c3b1869720ee3c149488fed2543017c13d5291a5224a7c19288450b6641dc046906d0c1a459c31e90350bbe178c389805720f6402c169821b03f1440610d9100a53f16cc94ecf05253a021293bd27d0105400680080808f43181c02b91948b673c14046844b20d912b6046906d1e0a12b421184490886417c81a805124ed12b683b808d20da183478284ad1fba179c2d986a30c7a211419280848b674a7478244d381023c12256c4d31e0a4a7c798805b01024a7c79884ad209641dc046906d0c1a1d8c192884f108a1a8c8b3863d206a16cc2ef87a124be12ac82f529f809e12b482583e903ae01cc0488035253e02348368f0501ca417c950805d00be3d947f686332576443a950d077011a41b43508f051e863ebc0bc80850ec61a5c13d8fed0c66443c95092bb829e47cc95cc713254f086c80552a19e863c147d78179221e13ac0c7851b0b3e165c54f529f809e075c26984ad20960fa483b808d20da183478292a11e620244039803501f63d9402e8081064a2114072905f0d42459c31e90350bc64a7c83d52a1809e134c782805b20ee0234836860d0d4609c40408767064a1f04422829722ce18f411e90350bc6450c16e907aa3df062404244d3a0ee023483684ad20963c1401f9035007a3f74303925f20be1a8401d8f43006e183494f907b0bc6134c31e84ab108a3cc4192809100e602147d7913302da47ba92fc44d0961134e046906d006e3c1401e8fdd007e40d401d8f43253e41ec2f190770c1a1a8431e8843102e497c269529f8c0e20c616e87ff880e02e40fd44ada0ee0234836860d1e0a018494f840f22ee1ffc01b803d007e205c7ee90351062181c82f86a109594a7e25a84a71e62039482f5291811a41b4351907690633c1401e803f1fba40d43038493080d) (ReplayFast.packedGroup 6 0x3ae0468f0501d6042c2118fbf209610dc83685b58c4217ec323410b8c9e3d0c953907b1e0a023405680c31fda017c085904b01d63efc2da870d20d916d60298f05089e16d481a900b080b00fc0c484050ab5193e085904b011a18ac32790350d7a1cbc83646bd9e0a023405680c31fda017c210c03b241e04dc210464f81d6042c825808d1f7e015c303844f03f241b4386907b05a648ca1e1c04f01dd042e046810b0fb241b2098c50105d2193a085c10b1e864a9c918410b8216023405680c31fda187c782803b22fe2142085cf0525123c1408582d1251e3d0a085d2471eca4ac407581d7015a014c07d925503f207cc2e380352336024413040eb9e0a02b40378f6524fa3c140568073209603ac8368437011a030c7f6861f00de3d9495f808481d717ec431808c818701c443040ad8d7a042c7828f3100b603ac81a803f01021d8c34b80c3015a3fb41e18fdd00a616d409843c39e0a03ac81a803f02163cc402d80810eca440c35e80c3111e156c1e1818b1eca0594194912b020a02b47f68e6f22b607ac1c2823f0ff60bd417c80130f8e0b0a447c10b1e0a3cc402d80eb206a00fc04087630d2e02b47f691e70d7a042c7828f3100b603ac81a803f01021d9489580c3015a3fb42d8861f0c26412c83682791fba49c478b804d08d6009489380ec8eff01340ce90d11fa91af635e900b02163c14798805b01d640d401f80810ece1e7c7d7877f24b520ae2e986da8eff167495b46bd811a43bc1db86948787042c7828f3100b603ac81a803f01021d8c34b80ad1fda16c48f3410b9e0a4aac075c0eb1e2e1af4836827720be0f0c08546bd9e0a112c085d29d015a3fb47828f310ec61a5c0858131905641b2085c76322be03ac78b80ad1fda3cc404685f904ee417c1e191790216412a075c0eb20da030c02a86bd015a3fb43098f051e62022c200846f02621ebc41341319e0a00e409846bd815a3fb478280eb20da184c798842325764acc3b140eb9e623c1401c80ad1fda03ac825861f086a1af4229905f0e5b12a48bb46bd818617e402a919482631dd404f40eb8bf2030c02a844f2329030e0568fed1e0a3cc402d8f43007603ac805817f00fa1d9406191031eca04c42d8861f0c26412c8368077243e0c5e01d844109f104c67988f0500b602b47f68f43007603ac805817f062d030e3b187890d2e1d940e8926d05de03cc2de81ff018604c218bc07d0ec61a5c8f341e5856e0792075cf4301d641b40568fed1e0a00ec798805b23421ed4192818100f903ae92c80ea821f10c4215905f0db240d2075cf0500763cc402d807d015a3fb478280eb1fba0234310803b1e62016c3b2876322061a5c8f383130b62187c83d904b0bee0a54782803b011a13e481a810b889e428a075d2591e6202b47f68f05044217ec01d805b00fa1d943b191030d2e479c2d885bd0c3e412c07580f31eca01dc8928423089e13e481a40eb8f0a3c1401d80ad1fda0744798805b0ea6022c78b804f03f20ac4169810f09f641ea056cf051e62016c046810b20da02b480586831eda087c3968f6520f603ac7a1816706261f647ee43138be20af403e827d8f4a07aa075c10b20da02b4805827901d63f7213cc0530b6903ae085906d015a402c10f86831e0a3cc402d80eb0f520c94951808081d70234085906d015a402c396907b0be23db47b286831e0a456c93e810b20da02b4805821f04f20234507828f13fe09f4085906d015a402c7b68f65043e09e47988faf036e37ea056cf051e62016c1898fdd007a4ad43b3879f015a3d940b9877e815b3c1494d8075021641b478283131fba00f4798805b256a1d9489580d120f617dc13c808d0c5a076418b82b71e8603ec32180ad1e2e49c42f980eb08a640d2056c0ad009a40d4235c5f31d790c4e085906d08d6023213cc10b20da3c14798808d0c5a016c0b282791eca0c4c81a86bd2016223c7ee91090846113c22980852096417c3b185090952457c206488f9e0a17e402d803d062e0adc95a8f430ec601548af91950846113c229904b20be1424254840c8d7b17e435e808c862705947828f3100b600fc189907b111701f43b291030882156a3ecc5fb10c50c4e782803f1e62016c0b2808d0c5a042c836831300fe09e4396900b0ece1e7c7b2877fa3fa3eba396c5f70d7b087c431465d843a07e2189c5f7052b108c321427982ca042c8368f051e620234316805b1ce201d47b6900b0626085c88c821d04ca09f413c8fdd007a01f43b2876722561f04068907b062e0ac415b8f4301f63ebc1e58295048e3c5c0ce837b0a2b1af415740ad809a0f9c01a80ad080d0c5e782803d00b601f43b2912b01a241ec2fb876322be07ac0f285b10be6091c81a8f1704ee417c3218f0500b6108c227917120950c4e085906d02ca3cc4046862d06260c5c7ee846b8bf61dfa18bcf0500b600f403e87650ec644ac8af81eb0b62177c2f990350c86113c2298423252e412a189c313062e02343168e7108d60dec13c865c88d704ec782810b20da0594798805b0a2a11ac81a803f00fa1d94881872c8eff0874431472d9e0a00fc04684410622177c2f98863043a3f72235c36b021641b47b6900b00ea0764738846a8a2b0dac09d810b20da3db480580751e0a3cc40ec805b1ce2145481a846b87ce17e49408fdd056e3d0c02a819d006a)) (q (ReplayFast.packedGroup 6 0x16cc04680ad0212193c82580f3011e03ac0608f051cde13547b281330d06087c7f69277039e0f843b2876322561a5c8af915b23d6103c2088245047e0be417a812d0ee21d4c234874e8d0702b42db81df01d602347e8822289ab023405681090c9e412c3b487630d2e13543b2912b0d063d0c07d806f0d7a043c2db81df0b6603cc04780eb1e0a04cc78b8091009a038c3c2903508d6062c0a081c704451e1602691d28ed3043c94e46bd8212023404786210bbe190a341cf050302023405681090c9e412c047810f0b6603cc3108f0501061d8c34b84d50d26170c321410f811a02b4084864f2096023c310810f1e0916de7ee808d0212023c2fd90a28b67023405681090c9e412c04780eb1e0a00dc01e803f007600e43418fdd206a3d0c78b900b03ae08741f3809124a63fb441e8f6509a701bc8504109884603cc08484d3011e108c782868323de402a084c08f0212113c82587630d2e16cc26ac0f3015a0234132827f1fda0fde30f8200867f1f74085c81b09fd042678280f3084640d401f810b1fba17cc09981091e2d0c2e8ba8410826745f49384109a06a042405680e508ad042e81a810920963c1401f808f01d6108c07980ad043a08842698fed20161d8c3b3861f0d2e457c3cf926d0402080c2088f6504ca0ba428087d703523ebc0c191f682133c1401f808f01d6108c079808d0c4202b41f4807308a2134c887905f0eca1d8c280910322561a5c3c4855b20f604247ee82212016042c0998f6506163c5c1fb8f4305ba43cc33f430b811e03ac10e8fed03ae3c1401f80f3015a013c048803501f605347a180e309f209942d882008267023c0758221201608747f681d71e0a00fc1ef80f3015a16e4177885d22c604d47a1847501e2014c8d98f1682133c1401f84230ab641ec04780eb0c8202342f981eb056246ba079c08d011e188407580ad1e0a016402e805f00c23d947f6904b251609fc10e90bf0c9e11442278fdd221e1af482f814901224972047cf0520da0c2c7ee808f00ba017c0308f651fda412c8809232811f41b4047904b067e3d0c084905f0d5a0c2c7ee808d0c5602b403992091e0a00ec2698325108a1d9c3e087630f121a5c3b2910f0a02193c075845f03021c34389805720f6402c10d82d31fda450c0e8861322f6080c11e863d04ca0ba414d85b707820d6426a8f6501e604cc3a981a90112038a26ac13d226602440774109811a18ac05680732412193c782844d02110cfe836923306163f7483680eb04363fb419f883f0d2e135219fd06d01d60c2c7ee821b1fda184c19f808f2096023431580ad00e648247828769064a1e1491e912920691e16836808d0c5602b4039920906163f74782863d0bc641ec3d580fb010a05d47b24769a0da03ac1858fdd04363fb43da84d5a2f609942d9441d81fa0aba19fc08f2096023431580ad00e648241858fdd1e0a059419f9035007e020c3b291030ab641ec30282dd21c61b6a19fc30b1fba20ec2378f05011a02b4039906d0c5648240b280850ece205c327844d20be3ebc91e859f09a9023e782808f006e00fc01d8039206a3d0c78b830b1fba181c19f82d10ffd0cfe1858fdd0c0e41b4805870f106241ea0e3c071227d023e782906d086e134c3b1915f0c220fec7d780ad20da1844782843706163f74269876322be10442808f650d2e0cfc7f691eb05d245ec13287d7035201bc3b287750f0a1d9c3cf8325108a10743b4900b0df63d0c0e38f17011e02448998109884240d2047cf050d2e45ec1338f650c2210dc8af84110a0247ac17480ad00de402c37d8f430752074420783e1018239bc078801708d2023c3ea8301053e04223ebc06f1002058a0e3cf0520da10dc308830b1fba071c148828d22ce028c81a846f10751da6075832904510cfe056806f06163f74782906d086e134c3b186970c22457c208841d0ed21f5c3b3879f0eca1dd4075808d227e09fc10d900b067e00ac0a580e2867f0c2c7ee8f0520da10dc387907b0c0a0ba4056806f0812075c7d783cb067e0ac43ec8f17009e02440719133006a03940a0845911351f661e581c70352038c00d80891e7607ea20ec50106163f740758f05083a1f647b2886104364a22430c0eb1fda08a48f582e90df64ac23ecc0eb1e0a05cc094900b23d6086c7f6441d815a01c40378fed1eca04a48f5430ba0da0c2c825841d1e2e3c1403084370f0700f48be92c4883b3c14185904b00c241b405680e5249a4b02185c1df01d602b4046862b00e6443c20e8f17012208ac113913f04fe1af418580e30b3606ea35ed13f04fe0554071441da0da023431580ad00e64824782803d03be03ac962822b044e1ea489f8325061a020402e8f648217062478240eb82163c1404680ad01863fb402f80eb1fba00f4040876522561af4327841d1e2e49c496285f320da113c81a441d82163c1404680ad01863fb402f80eb1fba00f40408325108a1d9489591030d7a193c072905f0f0641b422790350be60c4420e81ea8f07184c2f3872f8d5a18f235ed04b0d7a023405680c31fda187c0858f0501d63f7401e805f1cde02043b2876322561a5c8af915b03d647ac10083fb070a0a7c1d4822f0f061f4c19783008d7b03ac7ee85e720da02342ef8862821702b40468f050846193c8258437021641b2327c0731f7d042e04686212521) (q (ReplayFast.packedGroup 6 0x152439249ed865219ac1c486cb0e4221c43e58aa706a60d1c4f68adf2182041c57d50bb820a067a849caf916021f5455c866b07124b6457492e507a60edc1da8adf212621f443690bb0e49424e3749092a5cb4b641c78ae8a1272b1484986870e714b8e1028282844b0a7c1d686cb065e1ba4160871505fe077c31b81fd04494b2e14f832f058142ee2b48575034a02dc57b4afd8d96454a57cd2d915d21f5455c8af9070a2b4c2bf90bb154e0d3457d83db0e8214e457e4af9a5962be296ec6050c021cd2969c34f07b54b2e96c8ae921f702dc87d52bf8d2a41c257cd2d915ee4b2c43e92d315fa2ba43a08391257e2b7c1d686e907b20edc56287390d162be2965c7d515724b8c96c8ae910124b2c3a08afd15fe15b433684cf25b94b2e96c8ae907224b2c2bf8730a59715fc96c8ae907224b2a971c09b21e54b2e36287c925b22ba41ed83290346041416a8ad305860a7c96547278cde15d439352e1873a1cca242c57509094b7e1b1823f05814b76240846315f14b6e2318480a5b31f5455c829315fd4b5e2cb85aaa5ab17f404352d38a6e2bea966c20d23751f563ea92cca5a30e9c941c58d25054b3e1d3873aa59b45c4959d2b315f548be1da922ea5972b7c95fc3b507b14aee3659290a56f0e1c3678722a56b0d1c1e952b38a6e2bf2632c5871cdd1f5663287d522e2338693b8ce0a563149c66f52ab87664a0a951c46319b502c626d85770b4d029e05880a6a53b425c852c59307664292944c6870e79029e0538034a4fb07b4111525d8dc24a22892c49f093617fc8ca4d298fb621d23eac7d518ca44948b883990386497405a8a77034a43cc0cf85691a52041408d81190226347464286cf07960e0c39188710f96494c162829d053e077c65a825b06e2466c0a2831d04162da23ead125065249f43ea81c322e202d453b8399034a43cc0cf8d1d0ad234a4082811b190a4a6e14f86cf24a54a664359097252f165473750b78af642da25cc59307561ba4342873b10fe22043e9875d060206ac25c481b903611ea91ec46308f51f56632912514c21f54924908d23ee3392846c393247902ae2bd908d03460134055811300691f56632912514c249f41948399211e336466e85710faa02d42bf819f19ca041408d8c7125230a7c929528f83fa0bfa929c38724a54a2e1d5858f025e1bac0d883010fa61e527a1c6e90e763d0c38a5171873245c293ec39924f94a260a4851aa4fb4494632917124f94a0e373873aa4fb49f453081c314ed49f693e8cb506962da293ec1c324ef14dc66e525d92d2070c4c75259816a496292dc86b21e149660cf826104b6046492ac60103f1494e16187cb10e21c8a926c353032545e608d82e2a1c70e343ec4c65a1c645e41c6924d025a0f641ed8371069e0d4c632857f0fa931965b6832924a632d4632856f016a0e1c36590f1033e096c438810503be1f2c16252538b2a39bc43e886d16d215bc87885371905493692490e30e85492605a90f2a48f34a429b8d20a47b046c91dc0b5033d48ce05a9242a4631b9c3748cb2a43f1b34690520988c612e279dc07100692ffe61c8bff1862303c79d91aea3fb1a1c3428c2ea3ef1b243658c82a2f344948718a7394ee14dc5395125837e07048bc9124a36702e413051af8ae643c28bcd0e3226d45c62bd87d4a2a31ba4180513f8d921c7a89bc53f1a3944a616a867ea24b42c42bd8ce0a1c702d420742fd84d60bf286ec797097142c61cc87d4a1431664858509387620ecc562507f87221f62447c3bf111d41ee1d9873b20db42640d7505f902a12da825c591206b118c7d74fdd8af63f72805c68b0e793fb643e886d21e13f76121838d0fa93f465bf868b166d3ebe39e881509711da62b986c90e45090e2bd84dd04860e2c0d1811b0ed13d9686d87229e871d6c43f4f3ba1b639ba798c7e511053af62cb85a890bb1f6c44148318af21d041c888308487090c3a0839109b615e4418c7310e6620ae2fe882b0cf11f661db83d8848720c426d885d0fb232fc6988c8f1a8a16441214be98af647e2121c3ad070a0a7c19786cb1cde21f43e4886d05821c8c390854d04861dba3ecc85d10622fa43ec8cd7194e0a7c1c285910af60e3c0d181051d7a1f1c19782c31e2f1b346af4f058dde1cea75ed0971cdd1f6642e8be90cde15d423184bd0af60e3c3ec81a49ce31644737c3ad1bf71ba439d4bfb853e004a5f4c85d09ba12f468d8c971aa60e142ba866f1a920fc4367872710e620341ee809b081d27fe3e582c2911f03748e1486186a60f6a42ec83109b62f8c5dd8be917f62ec42ba8591075a1ba486e90f08427189c1094831876a43bc26e84db100216943a084bd06920d1c1e887d5141e151c6898d1b17b234ac0d285750cde118c3ecc09b0fb2121240dc7e510e920061da91048fff11b42b347d990e6203424047d5816a06923d5c25b0f0b08d433a47698ed229e43b8c53b15291da62a3864c8d7b0ed41a090928d07014c0f945b782461b8419045b3840a0a0226ac3470c9511a62fd81f4881f15ec87c42f981962cda17ac57b0349091603b841a825b0ed41a483d6821f017c21a861f010645cc20841098be649c2079c05b00f903ae0bf926f015b1e94042408f8096034487b855a811b023405680eb011e0424327904b01e6187c7f6821f0d0503ce35e810f0b6e) (ReplayFast.packedGroup 6 0x298429f8cdc94ab0ecc52a4161844a27b43ea816117ad349e2bf92e093ff15fc4ff4cdf82360d440ca4bd799c2070c5eb82931a4d2d4e3a4907c932318140fd44b98afe12e2144c4df01d90a161448371050925961ca8f6088c3163c955416182c208944f681970faa15ec6408991177e31c41c2896519ca2d4c66e86cf2616337c2c784e31a524a8c66c912508c21f6c43a92b6a54733946388cdd0d9e0e1439392a310e934a626d8cd919b61c9c2318d28a61733946388cdd0d9e2efc1c28197239e12f426d8cdb19c63364391859308c619ac43988750fb62034277847aa54733740cb858f09c64a8c3ed4b538ae633724b2cc8112d225942bd90f313fe02940578113006a2efc671828f183a2d4c1038229261a088a983cd290e49492e2b8924aa60b08147e9cfd3050544962bd80b7224a219a981c4ef0fb9264698385270faa27b40cb822502c20e942ca9303260e1b341bf857b260a1cec43e88850f9221b43b4899111fe240c5ea8bdb21e627fc05280af022600d4984c14703252646981837f06720a4c14692df21561f8c14e8d250af6165c97d90f313fe26544c88cb7186e0294057811302924b3401a53058faa058464086e926124c2c659828d18662d9c1029305044608a408c930d8bf607ea985c319052632da984cbb506322f52892c11922494c1e3ea8d1f05262f4a982c16103294c0e6409302a5fb1d7c2a852fb8e8a16a20b0c161190315ec85c44b9823627fa0b0c22513da1f5425c8160901702dc87944b9897215e48e792fb10162f541498d249017202c149852717a5202e2938d1e8d771b9c27184630ae2217439d44b9a5f6202c33084bd0af21c5c1ce90f313fe20cc399873509b6046408985a32186320405284b908da2f644c886bb051a00d436d8c3716d617dc3028207044d32065d38c870cda3202405c80b25f527fe1ce81a2901712f42bc832926060dfc26d84b91a36344c1ce90f30346118c04d8d1f020a2dac36685710696120465b880b053e27fa25cc32905264bf45e88bcf0696118c5da829f09714c0e5d38293190d4bee2bc8cdd25f6473c95852fb99c643cc25e8bbf013602dc66c8cdb0cda118c2b8848122a74a74403416182c20d2c8a9822516a5454e0b0834b16d61f540b0834b25f9058611289ed0faa4bec0b0857b0652472c25e84db26060a4c5da8ba7179e2f4414f86cb0cd215d4231915324a621cc082880d0342026c240530385262f6a0b0c7d513da089497d8161074a0ca40cb8bd9190e34ac65b829f25b2344c980c4db23954bfe05b81a0a5fb0a4c59152fb977e31c4654829f0756338c672866b07120ca40cb86cb17fe454a96cc6cb0e4e2ffe435887100261f2c96f42438af24b62112c7d513da090c1128bff16d54bde1db8282a43f15bc8784c358d96487a5ffcbd917fe30d285bc11b032930d661a8c870716218408d81a30afe1d0a61ad0b7190d2ffe0cb8c3510c21d041d98595070a0ac41c792f3245e2ffc97b8cb6986b0ecc61a838f25e616241c28197186e08bc91790ab196d4be62758102986b065c1d98595071e0e14979922f186a32d497bc22f21554bce1db90d6a5cf19ec83e517987221d041ec50938af616a25ccc59507661bbc8494225848627b43ea92e722f24bcc5ed92f717321a1c853887d10fe1f243e9875b16460d4c97a8bb5044a2e9c85bc38b216d08961c38224a5ef2c8c1a99088a5eb0e3c91752f38e82218459151fd80e208428bcc38f22f221843ec828f166145e61c792e723fa1d0443e886d25e619ac1c487690e4a1c842ba86c50d962d941a983d306de43ec8bc8c8aa5e74bb48c9835316d947f68fe83490b2a42947378cb0a3fb0e3c8c991fd214f0ecc85352e7871e4b9a978c74307b54b9e97392ef97ae14dc5e94d119a1e14dc68852ed851e30e2642cc830a6e3212975c6cb25d31d0c83e52e7a5ce0a3c97250a9875e42a2973d19306a62da65b2853716d14b9661a853718611d86342876121bd3d8608d819e95f318040fb4a05876e4352121c9ed0faa090c50281c1071e44dc2bd840f1ec2198487d8af9179e19a45ed92d98e821cca57cc57b071e19ac3368af90e8234528d4c5750e493d8687d87d5048627b450281c1226e0e3c2bd81a323521d0433d8171030a14fc7b091fd0d2a3c027b0c741071e15ec0d1859507660edc1e992d90e7a220c3cc81b101823d8487290e121464b9414082390d1e18a404687030e0e41ac16a86d6a5cb29ec7514f619ec229ec14452d98d0a345a8d4c7d923fa1a5483c867b0e6217f433c85d3222f08641ed50ab8dd20a7c8d4873a940b28145394a7b861a01d488b4a05943628148558a7a940b43ec53885750b2a2812855c3910e821f641478a30a12704bc39f8a55a13206c2121ca790faa27b452a90930e82090c2d65093881e029487d8bd91a2634ac33d866f0aea34ac1c48991132a103c1c7857b034601341d985950e4a21ac84b8e6f0e7632dc37083b521260d04153811706420c7c03a8034a12734ac68f86c9190e19fc19d9009068e2daa7b4c6e91ed1295669381c114f128163378389071e1c9443590971cde29541da83d3068e2812580c0c121552be6330866b0cda1ccc05b8d1495a718040fa49ed93da2bfa553c3b521dd27b63ea8ab915f22c0496c8ae9212627b4569834d154d430643f88711cde))))) (q (q (q (ReplayFast.packedGroup 6 0x503e861857d135116de2ca83b30b6d503643587688b6f427484b85b6a8170b7c30282e285cb0e5408f82e5009e067aa04c07702bd501e08289fe86cb1e641b2540591061cfaa01c8830f32163a1ebc3d705c1500630090eca7ff21f485642738752425c3e7827300254ff623992aca7f718bc37b47558eaa020a9fcc59119e94fde19e88a4a7eb0b544ff47338e961cca9f9c57f13fe0b5439a4faf8b223eba966c14525994ebe9d78b5aa7e30e4c16e8259034d0f562d783d4a15b0ea485653ef8b9e175434743d786de0f5a9dfc6e102464efa9f6c68519e94ef61d98595277a429a9f5c6851f694fa62ac9392999b1b9c66653e7a69632aa9f2c1bb00de06f29f1c393023e02ec0cf53e190d6425c78253df84da3eca9eec6d505c14f6e1ba825aa7b31a2c7d953d78c461bda9eac68b1a9d0b2e165837aa7a70cd453553d18b1a4a229e7c12506014f362ca914ca7970e8419883cca7931bbc18153c782a606e29e2c3830e454f0e2a7873a8e731a1c34a8fb484e709cc39c500b8b22402a9e0d11d0a3904460a384150a390436088800502194efe9c593bda13206b22dbd38b0b6e06b27e7c3a71f9d2c068538b0126a93f3e435887705e70bcc9ca4363827e3f3a139c36304e60bfa070c86d0e49037e07080dea777077c16f53b98daa0b8a9dbc117023e00d29dac33d0666296a9d9c333169d4ec684f81aea75f0cf450653ad86ea0dac06953ab953204bc4fb40df81be00d29d4c11500694e9e0dd90c502bd4e9652d8ccd024e2b929d1c90f122617724eac9d513ae17729d0c66b17c14e7e1548034a73b081c070828481a74344069837aa73707b4113534da69a45329ccc051080d0b1e163837aa72f0b4412f53958ebe0f320c8c123032146a633491a8a7270e540d1537d846209727a1c3ad1e850c4e0238312860b10a4182517d80be45f29a8c61326a14c461c19310a653017c994532b886a4caa99ec43526794b7e1c292de884310fc21052578096495a004c42f001149d63089274a50b08749424169887605a23fdc05f0ff54a261d89288a64717c49be46d389821b4a93cc03b264541ee2ca907a8947112c25141e5808e0792927c43124f1472602191c8a3cf012c92744f9809213e20ccc06523cd03e60cc80f889cf0f94273474f83361d3a9c5c59527153c161d68f04a55b012c95643f780da0fda98ac605262903de22080f694f7062c53d472787121c9a32ec5fb0cb9209603588248d1b0ee48e14515896a1a7c30b82710ca21a32166c6010a2903f616680fca703180c9c0523f80ae48fa121c391048534a62bf8d28883f01e420f514380ae450a9c7c3b3213a425c9c753918772286a9c7c595271606b437081230a354e3613890a6a7170ecc39d51bb840a46ea782c58d1e090bce2ca909d212e06b4179873a81570e640555389872602d47a88559034d163e2c7812703594e1e05a80eea28b451439d45b3877616ca2a8c4630ae215429c2c1bd02c13cee141828701223cea9c1c3830ed1477e2be81a48a2b013c12c81fa860b00fc2f28611060a020c3b287632206457c188852726690c16308803f0bca14fc29991df06210c0e182836106050d7e1af87de81fb03f428a517b80be45ea235d12b08d54e0602a8406a6ff012c2f983108a3f17f428f537d857a07aa9bdc2b10cfd1dae3b58200a6f3124433a537786a6088a432c06d10c94dd602585f322b54dce10e81f6a32300a48c8532d88a64cb29b2c61726c94776937817f23ba1ea299fc4a7267d219630f8864a6e309948e340eb8be603aa937c5f324dd4dbe3fc876d01094db631285f508a2190a9b5c46f26d317948b153678c3e209a9b2c4b522ed4d8e226935ca6c319549afc62b0d2544368868724a6bb12447eb535b8c5a447a0fbc04f0c0209640fb5359838206fc4ba5357826e483a8bec26b02e60bbc079918303fd16f62f9804b025745f48ad401783a21df434b820103fe03342de812b002d4d562ca81aea6a7006407153518bc218f29a7c07101c54d3684f83cca4ff01e493f534b8b2a4a5c84c914ca6934b143dfc7bf052d4aa621892a88f7b09b43de827a907b10d441e534782ea142408753458d46265287bc04b0be6042487b9162a687195432f53418c4e191200ac05f002a09ea94ed08b253a20b299fc61722ed45568aa80a0a56f014c95b533d80c245d4137533b861a08aa960c06125814ce603687ac9fb3019c7ec53378c56447a99ac06108214cce32a9184a6630f9c1f4845aa65b17fc996532f861e1bda996c49108054cae03093298312020a993c5cb0cf916fe3ac85bea64b1e9403e40ad815a07a2991c05d02ce01f2990c08b01414c7e03086a90bc210dc3089000a63b04dc040484d909a1fdc8b147bfa2561efa98dc271052d44be136912ea633460c0405317874a0f32930d261103d2826319807914114c5616981f4a62708141a58228a62315bc8648724a61f076c0ec8280a61743cc02689fea5c305340a98034a56f0b744c84237846e0a1a369c56d25b51b4636886d30bb94aae1de859b02aa06ea951c5cd0b821b6a8aec45f08ae18948875125877a05040db4bd78b36050c0dc4a1b8b36050c0dd49ed877a05440db47d58ac2157428d4225848e0b120b0c9ed044a05845eb81bf0faa286c149915c9ec308141ae4d29873a1cc25ebc22502c2) (ReplayFast.packedGroup 6 0x111471a54f584da305aa79ce5b0e12388aa78ce310e123a02a77c433087e38ca258c4b104c153b630286d4a9d71bbc42654e98e123932a73c5c10de953963148698a9c31c6c38c81d707ce181c2ee48498e36212470f9211231638a2424c3e90e36159438c855f0ab2075c42486bf0bba18aca7094e38e1238faa70d2110e1239e2a6fce69242238e2424c6010c0a2124309870f1c31212642494dd8e1e39b2a6dc7091c35536638987071c5d535e3898e2090cb09b443254d58bca178c71e54d38f42135c41d54bb872252eaa68c24922b50b1e2678669058d533e310862d044d1dae309876aa80b16541d8854b0d161e64a0254cd8d0e1bf2a65c3890cd60b1aa64c1bb02c150c61999430a98f16641dc81baa84f00fc2f583108f4b09243d2532185a6509a3d8c6a50f791dde0cc93210eee1ec224ec0b709395316174869723d5530e01c8080a98300f4040518980be0202426c61f231120a623c8045109a20a274fc1711d3d52fe3428a8ea97b2fbc3378d36a28b161c8a243d5871a0f5205cc0b904bd0f5e1c583d6965719b459554bb8e821cc2a24c29f289152e61a792f0a96f189420c543986fe50e2a0ec3b303610c160308304a65700f4995500b8762402a991c04726451ade2fb86b6a7d300f400352d987124b6279dd41d1e75005e0318016a60f0e0c98350ab875a42aa92cc39924b1098e037826290b301b442c42c78ade4432154c2d127d20b1a070c38301c1045608a82a8a96b18cc2ee54b38afe27fc16e94b0a733125c9cc54b1872e1cd28a2d1450b4152be2c392cea95b15fc39a54ab874e1bf2a54c3ed0bb2173c37b8516a94f4edc0d154a587da17642e786f70a41528e300867c855313ac15454a18bee17ec170549f872e4fcaa4ec56f0ad63402296d49d152e14b46ac549d8a72148c54e4b0d8a5614dc58649a18ada15ac4d0549983ae5262a4dc0b30069499e2e485d70cf90aa61549266a64f170499353a9809a4ea2a4cc1d90445525e2ff83fea73317fc9cc4a918a8a14ac167c53715210b1e16782c6a92b180c36a4cfb8a5614dc67d45cd8b9a13b2a49c1430a3152461ca939fa1a24e7c1bd53dd8b9a170436a41dd83ae07749ee548f8a8a523629b89f2a91714dc58951df816e477a9eec5db0b924f72864d38307064322a44c589074a444e2d09113035d521e2a29480a4ef150493b54858ade15b42b58d38960714dc58154838aaa040aa40c53714cd4ee6a0593b8a8ff15bc1c193830e4a28843378a7e9603425c84e823107762c02a3ec5d90b8e1b6a84fc1bf213d4b5669492d51a4d4956130805324a951ee1478b34a8f34a2486d91a8a8e7436c392545d853e51b29d2c145041a0c8a183c37b060e0a0258acb15274943b62fa90eca89f181436b53aba756517465253ab8d9651ca8eec03f23b91e9604187a522b52c5658a93aaa857513c65240bb817604640cf46c18d820aba92dd42b24b502f62be8119017940d62c8868520693d0e3658f42a8ef4a648d75475825e50daa0bc3ad282d16de1dd85b6a8e71b2464d54698cd651a2a38c37f058502f605e81a0a80f501c16153c398120cac60c4273a12e4f0c139546b87061c92a20c4731a2550ae1c390972882153c73746b9a02640448fa86b928554f3614183790acd1afe31786be8f2b4f343ca87d328d551be1c3907aa8db08bc1c2876ea8d71ba49e754698d961c82a33d34b18d54f3e14f832d279d51961c2907aa8070ecca019282a77f27fc9858120a3770eec10283b30b2a46ec9df831ea84343b432a91a4a4470e3c91153a1a742350c5fc866d1acd4e86a10866927415086a108bf6a8c7180c36d546184b61954a2fc6010ce951763668d5c97f7077c330825e87530ea45fd46c38d8613ac157509f8766427a160c29f0581516e10283bb21d542461d39090a8b317442eb868ea8af427484b8b00a8ab1b3c2b9810724a5514e3a190e2a8a30dfca1f52b5876a4ad2a0bc58d282d510614f9440a89f0cac66a544d870e46a29ead3d518ba512e3428c4aa7ab1a1c9ea50d78772435aa24c129286d0c861558320a88f184c10154458772510e1c683d8a8831ba4139543f874e50e2947c7e7212e4a0a83dc6e9075a0cbc14f81970b2a4e2c83d90ab10fe030411687d3251e0a02a1ec6250bb950ee10290d29fa70eec102834728761e64441938b214e1b843408fd2a8770d1c1d9859526aa06b406081230b660dd48dd543986720f32a1bc3ad0dde469c78254358bf607e22dbd09d212e16dc1ba8b00a86717dc32285cd0dad50c61d083cc96030ecc580542f8dc2146aa16c29f10fa21fc3e487d3058605ac180542b8b821b5aa14cfed252d491602b9244a84f013c9354ccd8dd23332a12c3a721bd0d961b293cca7a716541d981aca6ab0ecc9aa53b593ae1a144dc5137a76a509253bca770a8e44da53bca930a7629da9dad3b527a550969da8caaa13f0f3484f93cca84719ec7d854218cde350258ac129024a2c52a0fc68101820a12a0ec1db03b20a0a836d0a707661654836541ba6962ee2a0cc6010ced505e377873e89eb1c6c27a54158b9619da17bd09705ee1a0485342f78756065c84e909726aa0bdc0608013045a0a1a0a8c151029600d217bc3ad0b2a4e2c17b81aca7eb4fd46944d558a7e3552a09c6b921ce1b52a08c4eb0acd26964d289a90069)) (q (ReplayFast.packedGroup 6 0x18fc09487b5064a1a5c41f872f086e1ac402f94c3104e1c346d08dcb059a39b2397c1290d2e20fc3da83250f5e440c31f861302aa1c6438b872f1b5e36c46d9c60707ce1c6c2b2855f0ab2075c36385e31c961afc3838e7c8e5f1cbc6d7c6b129aa017c6d5803f08860c4429f8dce9b571c3471e472f8e321c5c6d8872f26c629563868e4a8e5f1e84211844d104e391a363c6c708921cba363c71b0aca157c2ac8e431cb21afc8b741298c7e112c0944465a34209ec72b8e430c9e36ba094c1550e321c5c6d8863f02521194422832514aa017c0aa863f02522114192883f22be09ec8d0861304060ba48bd82651c7636ac36391e51ba201bc3958e33109a140437d8081007636f2395c71b26bd1b1e71d871b29ca38fa232d4d500be09ec309820305d245ec13288270c7a1b1c3808db3007e0f7c8bd826700be09ec309820303a246243b2832522064da4232872a9b671c6471f88791c751b1e34a8e7488cb1b1c3f084650ca64ffa358c7190e2e36c2094c05f0c7e184c0aa827b0d6236d472b86ad02520b4c1688e751b8e178c01d88898c7a48048c4412980be09ec8d08db30c0e0f9c309820305d21c6c2b2855f0ab2075c4448e790d7e39246ec94c3010a36741668e6926a220fc8af884d0252375c0378dd49bb31d8c8af91fb1099222602f827b0e321c5c38088889bab017c16680911cd244cc9a880fb108a371c192920e9b97181c38d871705a607b47368da1092e19f26dac63f22fe45ea6d8c2d3289d1ac602f827b0c7e4684a7086b1108a0c94a618db10c5636d46d680e51b2936d6a70863f0c26468402f827b0d6220fc4228325298636c4314915f04060ba40aa884d0a02184c1fd84a304de37646e58db500de1bea6d8cdb3126703946ce46b180be09eca7086070c7e0554110871b0e321c5c41386b10c5239a4248867d0e1a4e6c444d44f1ce91ac6413805f04f65384444862b0d612226a70863526c639a2413c6a926a11ac6a70917b04ca1a5431a463f82aa08840eb8d7d1c26222431f914f07ce015ca70860b0c5618a47228e630d6237548ac87b5104e36c47e38932a2b3200c137514f82aa08846be8e37007e18fc4448e1312661ed419291889267017c38d89331cc61874100820304ca1a643158e4529d641de402876d231124ce38d87190c5221e434c82e904ca07fa31fc933111205541108d7d1c26017c72f827b0f6a0c9431f8e3714ab00fc8c4463f9c26017c72f827b0f6a0c94a618d99009e200c30c81d707ce181c92f8e45228212d41fd8db11baa3f1c31f4933911205541108d7d1c26017c72889331cbe09ec35287b50f7a0c9411e8081007e00ec71b8dc305a2450a499c155044239444448e1312662954315864f29c2117a52ac2211c8a41dca70813114aa398a83bc2211c8a35f472881d70b9e18a473186b11baa295402b88591f8f01bc01c803b1b3246d46e14a559c8a35f47288e37007e2162499ce130e360de41b982811b621a647e3862b1c8922260aa82211afa1fec2208e3690731c6c1bc83730c56208e32791588ff7108c3d0463f9c26017c72f931904f50a5611e94e100be18ac72f82951b32096472e84138d3e1ef214ad4e10c56397c11e805f06f20db404d82610f7a4d8c3528e5082ab08a42af837306ee158c0eb85fb287a0554311863f063e0a5428b9501082632cc286c6e71d01104e3748e80852b075c2fd943d0f4253f20aac1d70bf650f420995090a1a1c6c38c94e10bba208c719803f052a383c091871910721b8437a86f702aa052417481890ff622249c5859514a920e6707805f1c9a4c6442f4823904610ac83b89331072453aa82c6e9129d453ea808e1c92670de41b98e1b27de0a0c4998e78a0ef208c215871906da0dcc38b86f50dee1404174892129fe3872490d14f1099208ea808e4088275414a8481d71afa17eca1e8d790826538449044139ae6187c036837906e60ddc3118621063e36141418d8110460bc413687b51836305c40185010d0a104a490d43d1af235cc38d87190bba24846c294fb0263187c03687190dea04c437b49219ae61c6c1b983770dc20c7c4909076a87b1c6c38c83e92879545e38d85650abe156471f8e3307d21afaa8ac03900763622a89c6072a231c6438b86d4aa1f1c3c6c1550d8c523602a85d4e10c0e0f9c38d85650abe15640eb86bf0c561c2473c869b01194f7638b870127ba38aaa84d5011c61219613688652a0f1a1461b493384da2194342893292430de41b9868104da0a0c3748920aa0b18dc114550388f2458aa7ac71b231541de3478d809b9f110c83b4955a20603da286c37706e60c742af856304524f5c4aa86210c4a148428695011d011436385850c982f1b9c60b450d86f20dcc1418377063a382c6e78e211c520bec28694f4a9fb5404727898b9c8210ac6c3495583ae0ddc1b9831d045217ec9eb871b0e3253842ee855f0ac60fa4290837706e60c74a7e898b2a0625546c28e4d085638fa4aac95505e20bec6e755039ae6383c2158e0ca9fb0fa41bb8373063a108ca7e95011c3a157c2b183e90a423a0417889558dce2552a80c36d06e61c5ca7fc3d30e8953f67058dcf1c421ac4717498b8abe158c1f4852106ee0dcc18e894f13161bbc7178e1b05de3762a7dd4fb1aee10d471954fb884e11046bc53d78e324f5aa7cc43f29ef) (ReplayFast.packedGroup 6 0x17ec0b482e304de043409495110e2e396427e8dc7170a19a45c146ed82d20b8c024826f021a1e1c09487170dda1814474861116be396427e8b8516de19a48dc4b5fa2ae43d45af48e99ca2398423984fd16dd1bb60b485eb05c60124137810d07c21e1c094871b0e321c5c0eb88e91ca211cc5bb88e511c6458c5ba86630bba1fc434e860b0d2e397c3a891850c52384c73186ed23d523a60b4826f021a04a447484730d4e2dd2474c61102d20b8c13787870e321c5c35488e882d309bc086871b0e2e05a4a2f8e5291d346e427e86d51cb105a6137810d062a05a46e488e91cb9372638d871728bd05a63088dc90d5a05a26e4c2e3062a18443c385e909fa1ab48dc4b5f8c221a9c8b345e9825239b40fb8da085c717a45af82e29b8f2ddc3648b6e96bf014c0948b5f05a21a0c05a91fa96bf09bc09492a71cb21c44711429b87962d7c5aa866f05352cf602295028bd304a417192a704de043438d87170bd211cc59e85fb0cea23a62fd878702521c6c38c81d71cda23a42ee86270c4238546e0d1ed1cd123a627b88e8967b11d42398129254e2cf46e08129254e07dc71394dd1cb937066c88da10e1e366259ec12905660b443008683016a366a2f4c26f021a04a45b7812904de0434472878716c2102438d87190abe158c0eb84550bf6177431185170a4e2dc2171c26f021a04a46e085e905c62dbc094871716ee1ac48b445e9825211cc23a8dc503ee3622171c26f021a370459e87190e2e1b541378dc108121e1c094871b0e320db438b837703ae372417185e903f2008402785dd1ada11646c492a90c42371a59ec12906da1c5c1bb86010c0a502c6e28dc908e62dbc5bb86cf167909be18a916d1b5645b413784090f0e04a41828e3d09ee360a8b6c26f08121e1c0948e37062a398427b8e3d88b62d926f9c5071c353696030803b02fe020a59dd4c91be5273e98f808c90071c64318932e8bd32db45b286cf16750ace02982b284df36942fd81290c8a137438b87430c463a046d285fb2a2204a432284d91b96188c98c916d10c64b2432885e90abe10242b185170c161a7c13745e98bd617a471e426f87c2141c13789cf10061b8c3f053199cda1c0c04652c98f0e04a471d8e691cf200fc2f5826f0ffa440c2ad84f91cea4a9c6e3525f9b8a4a9c736520d9c7e023423c8da29b4b0db42ac8da501ca0692900c68b0d0e346a6d2c55f025217ec3bc83730f0e4e141bc82871bd2369413884b5185d45b62fd812922da360c32286230e0636128b6c5fb2a21372e38d87170ce91e1e21187a11b9653ea3bcc6210c8d126e02f8412821b04a42b28559093607dc24c40a39bc605e4051810d0f0e1de2717d16d1af610dc7214dcb9b9638ba8fdc12906f20db40f981f90c0209826e5cdcb165a112c71b8295965a075c3038e191c2604a414a923ea3cb1c243808e1f0d6238f28dace7922b31c0473a4e2f9b961fec6bb4dd58e02360a0aacd811ae60de41b9828302a9372e21f8b2d088235f2596c1d70bf650f20aac26d165904a60948dcb084644746e58155025208746bc844b1c89372e6ea8129043a05548ac8e45043638846e591731c9238bc90851738e3646028b7c05d02e6373a8acc129043a086c6e581d71c3218146ea914f007e3894730818926de156a8a7c71322671c347154dd5a2660554094821b043a075c7198e1f1c6e38643028dd4a2670554094821b043a075c30394e11c3243f63188e2129d239127e3c4bd0c6601e49644e7d807e455a717c845064a02140c18de09c331c6c38c83e92969375e70f8e371bab1c3c71e4dcb82aa04a410d821d0e361c640eb8d7d1aea35e41f486331b9617726e8c71b0e2e506433a825908de35a4022936882ab0554094821d1afa086c6ba87190e2e374438786d51b053746094821d02aa35f410d8d751b971814a874d6b8c5a1c6c254869904fe35aa37fd17308190556094821d0436055471286ff0c0a20963888e608dff04a410e821b02aa389420487190abe158ca888e610e0a214c731415582520554a7086310dfe1c3c38495131cf91bfe094815529c218c410d93dd1c5d0556094821b2a120c140aa43158e321c5ca76415582aa38f418a816502fe05cc6de90fd1ba10c5621b8611062a1bfc99a42dd85ba0b3237fc501025210dc4128dd129c61c64318831b0dfd20962808719104a483471f41558252086c0aa463f8e3248320aac70f2a1104a631f81291ae605547068db5060a383a6dac3e90e3615942af855903ae1c1c70d86bf0c0a372a0aac12902aa18fc6da8e0f1b73157c1f381d70c0e156438d85650d7e386c35887011c3136d6a708057025235cc0aa863f044210240308db508ba384435691bd094e385c31487071c3536d6094863f1ae636d401c803b1b1e36e424993811b971c3470c4db58252055431f8d7329c2088438c8717263e3854248870d264e38649cd944e9b631c649fd472f8e361c5c35686a91af64de46bf4129825218fc3978daf8e1a360a397c6b102a904a60aa86b10c7e04a434b883f0e5e10dc6d788270f6a0c9402f94c30e361c5ca6a8db10e0236846da8e6c9b6318fc0948697107e1cbc21b805f02aa36bc3d688270f6a0c94a618803109a14046d88dcb0df218a41a194df059a36726e5c71b0e2e02346d18db584b250626d8c71b0d1e04c473c4daf82aa))) (q (q (ReplayFast.packedGroup 6 0x164094878700c20b8c2898081007211a40fb8dc08a271d8ca628dd888d347b46ce42e380b204a470a8e1703ee4aa46c7429b8c6e016400594e1025218a414d82e31c2a386c0fb80bf26790b8e00594e10c52016422c878705c6462222cc6370016181c094803b017e07dc0468dc50e120acc71342e38ec61a5c8bf83f6817f002c30381290072545415980be8537002ca708629025249146c287091aea0b4c6ea40bf9b32368c3848d9080b3002c41d8129247e15942ac8661097a02fc24f400b80b20a6c5968fc700150a6e1718059165a0a6c005878708b21a9c2f084691c1a017c3b587ad04ca1cac71d446980160b8c3c3829b00b22cb422c86a71cfa440c42093511b69116671b8e13007e17ac239809d813a458a171c2e300b10c5630986ad11110436136866280b3002c25e810d00b21e1c0948e33062a11642348e4703ee365423a8b6088d301647198315001612f422c810d0f0e04a42398b60862b0a6c02c8e33007e002c3c381290bf6144c72385eb08e6458c3fa884b062a08f423488631c9111a634e87c2862b0164719800b0a26391c239829b007e1e1c2f591630fe21a5c2fd83df02521c6c38c81d708d2499401085dd0c46189c3598e4d1c1e392c42f82d31c410a6e02c829b0629144e00584bd021a372218ac0591af2144c6be800b097a043418a870d1b9239b2289c3e9001612f4086871b0e32075c30d85131c6e397c239862b0bba181473084f7097a157c2ac8de30b4e167c69a45138a2638ec0eb87190e360fa431588e30bb9144e00584730d4e144a30dc00b1aee11cc34e8513897a04340948b7480170164289800b1afa0a6e5968d788017144c14d800b00b21e1c094861b1c6639141ef85eb0bf61a0c13c86b11b7e392c8f887f10c8a1ace30586210c46189c7248e4d1c1e194435981d10ea11a0e02c8e210d06188c3858e4c8d0701642fd800b02521c6c38c81d70bba23c434f868f1c91186e596851329ea397c71b803f0536002c2f5878702520de41b988291b32186c341927f01ca0a1a341ce251cbe384c30c826d0312214230dc513165a53d472f8e370d621a0c7308e1300be09ec4aa87ae8a27016430d85131c6653d471d45138c36144c02c87ef29ae1c6c41c47ef8e361fbc41cd18b1b011fbe358805914a9144e14d85130fde18dc3c3812908b62daa3f7c6a90015144e30d85130d6253d43868e748ed7017c3b5451387d20a6c38d871903ae144c30585dd0c0a453a289c00b0bc21e1c3f791031082144a3f7c00b0bc21e1c354863d108a0c943c380f723de04a470f8e2b0fde4a9c6dd461b853620e4306800b0d3617843c381d70c3635dc31e883f0d2e21247068e1911c718146d5484984da45ea341c1290abe158c31991f300f24404187851b221d186e14d8839001617843c381291052186c3418d692642360c424910310824842424c7870252156c38080011b0a1eb490d8d728d071e1c2f088290d021984094803f242221044229103064a21243c3812906f20db413093151b4247c46c482d10d05186e14d800b0f0e1784414883902524844420883f108a440c34b832511ca238c6b48d91007e45bc9b48d8b0c360994136927f1b1d186e00586610252075c8bd8d8f1c32186c302920d0e063682472c29b00161a6c0948b8291c71e1c9088841220604a447187ef09ee35b49538d8291c704a43c3829b242200fc3408839108a0c94424c37906e603948c48081050e016c93f8da89073002c2f080590f0e38cc4148d95242221141928d79007e0394040805b1b59002e02c82e31c66002c723426f8e02392a005cd79025207dc6ca8045107239143c3871b001648447248dc9230211bc7079369013b04dc8c4400b825207dc6ca80450f0e210442291030eea0c941378081047a002c04e48398c021e1c6e58d791072383c26c910890731c6c02f91890ec61a5c13d91971c910b8e3c381290e361c640eb83e9165a0b8c71b8e5d03ee18046cc8e190bba0114709860b0c56397c1368d7d0cc7017c94a42e38e36462c17144fda23a20e2171c2e309f909be3c3812915f209bc01b936a89fb01640eb8e390c024794a8b42e387d21e1c38d85650abe15640eb82e329be48443008e190d7e212473c86b122b10b8e42091030bca1e1c17186011b923744237803f22c50b8e09487ef0e1a497a14dc0591c862cb4728816900b2390c5968e5107d21c6c2b2855f0ab2075c30286bf0d6253ca137c71b0e2e528a0b4c70d1cb10166137810d0f0e04a438d81691c6a13f46de92a705c638dc30894d50cc6364c0fb8e390d4e18f441f884322be1f0414d82b305a21704341823d052e099402c84a70d3238ea02cd1412346383402c82148537377c1b683730e2e387c1e9829a8ddb019c25491a28cc7026c171812902d213f46de92a700a647ec1688dd685c705a4137810d0e361c5c2fd82e30cea38e227ec16902520db42ac810509fa38e40fb81a689fb09bc0b48e350f0e04a41718e370d4e2dac171826f08121162171c16904de0434094871b0e321c5c0eb85fb05c638fc31185dd11e6239433488f085c704a43c381690bf64d0437486e7124238320b4c26f021a0f843c381290e361c6438b81d705c601240b485eb0dda17ec27e847316ee239447191630bba1fc430586210c462dd434e86631cf21b8c3a844fd8dda) (ReplayFast.packedGroup 6 0x4141f6838f0346154c91789c307d252a442143ed83aa263c1f389c307da232c0cb81050baa173c2e383e90bb225d44ff89db0ae60e0c4ea8457097a13644d4872f137246a42c9846310e621d43ed880d09e611ea428c84313850fb64e183e907da210c2cd94929087149c4e648398e2e15fc861482987064f2a412c9db0cde244a3fac6f50a191c26417886d235d093612685cf0b8e0fa41f387090c851ef626e86428e13137422b42f1a11e19da126c24d07d20f9c178845589ba1152178c1d512d226541788161111e0a44493424d8f7a0f6c0ea83e907ce09342bb84db233a11540b082f0849b1d043de824d0fea0f4c1b987088feb0db4384424d8baa171c33a81d507d217641f38455132a26644bf8669130e1b5436487f504991ef60ea85d50b8e0fa42ec83e70f7a11542d68741133226541788161233a15dc4c386d512fe19d4364866920ba1fd6356906a8f7b13743de47f3853e51d23dec1d50f7a0d4c47047bd83aa226c20780e50d1a22dc0b087bd069a0d1c49d894f0fdf0eac3ca47bd83aa23823d8c59921251e9612493748f0f0efc50d46bf8c2e1afa359d2490cf107561f383e90d6607543b5c4350896110480b4751884e10cc76d472f8baa173c2e385d913aa26a433489da8d67171c2e7842307d21cbc21386b28e5f171c2e7842307ce0fa476b84330c863b6a363c43f1dd11ace21f86431dd118d63648fac894f0efc0de42f18af61b1c17885a70b2e1aca178c2f10baa173c4ca857b0c6a129c34789830d0a3e7a31ac9950baa173c1f4868f13061a147ca44a785e226541f583ed094e18d42b344a78b32260c45b84a9094e41b2395c3e907ce115a363c4dd05e217542e789950d8e1c244c1868f27d51b1e26e82f1132a18d64c185d50b9e1a3c3428de885e318d417883e91bc210a40ea8de285e31b1c38483e903aa0bc2384c3eb07da168c2d285668d8f18d41f484271f3118d631a83e907ce10b47c041d58846075235fc06d04da1fcc13d41d58b9e171c32141d383a607543b746b380520f9c8ae46358d6618d41f385a30b4a377c86146b387ce3e0a358c38b07b11a0e29589be8c6b0f9c7c646318bda1e9230dc5c10b9619e2289c05d0a2517a634b915f242a080a095c061007a04aa2cfc5e70c79144e01e8173010514261c787d88a0f11d487b44b184be2f62251c5eb167911a62348f490a163e5a234c5090a0e3d3222cc5ed29a10bc61788f9b08663e3a178c445085a3e42171c3db07a60e443a141f78bce49d20aac655234a19d2094c04b0621028e2bc94ba80b32824005c0590146002ca708129248a07dc71182d31cb21c34381815483ef1c2c38981559cb6188c72840a38252002c303923f06f20db40aa800b014604a492282d3254e53843c38453089a0b8c005845305e21c5c3a181f685e304a43c3800b248a028c95382d309b63f5c226845329c20db41b9871705c653fc0fb42e39b7638946ba8e2129b218c4705851309450a6e71881f78e263992051c1290016491491f823d03ee181c15994d30f42114c41d846f0926028c38b870d052b1d0c73f40a38562370c7308d7d1b3213ec01d80a283ef002c0fb8453052a44cc7124295801607dc229914f104907de094800b06da181c91f837902ab4d7425840bf9c92141c73c40598016181c094829b017e0acc1718059052a002ca70860b0f0e39146df86210c4e00ec724810d1c1d016617181290016181c05f82b3248a0b4c14d84bd29c2182c91f823d07ce1e1c38d871903ae01647258dbf0bc600ec35683150d8e383c4218845230a1f041928e49052e4c6c93c82651b5a374c18691fc80b3075c00586071c3202fc6dc800b29c204a492282e303ae181c2af83e70ab21c6c2b286bf017e0b4c14d8059097a182c3c3805f08b2020419288451b6502fe14d800b29c2181c1f381290e3615942af83730ab20ddc0eb80bf1af235d470c86bf0c5635cc18f8d8505e2055205fc29b0016538405f86270c6643f205fc29b0252002c91f823d29c202fc14a8e451c1e188402f87b11c9102fe14d8059001653843058787025211a40fb80bf1b2a388470780390cc61c241368e4d0c52392205fc637001653843058129247e08f430383e70f0e1c6c2b2855f0ab2075c35f862b0d5a02fc2cf8e29021a382a2cfd4db00be1c243de8e7888d304a4005923f047a53847238e271c2a18aca85805f0f7a39a214dc2e30016538414d86310e360f9c38c8607230a189c234859f0bd239e43848e288bd3167c3568129094e2dfa2cfc0590252397472f81f725523662234c1290016181c159924505a60b8c38d83e70e320a6c8c294e10c4e11a402c81291cba397c6e18de303ee05e49278d9888d30b8c00594e1053618c438d83e70e32181c8c291b500c2016495480090bc617a2171c4bd00b204a46bf81f701dd0a6e00594e10c0e0a6c171872f0d4a35f43108d8085c70a6c02c800b29c21e1c09486ad0d4a0b8c72f8e6908d2385a171c00b29c2182c3c381290c42397470981f71b3200e48bf86628537002ca70829b0b3e016409482e30c4218a472e8e131cc607dc05f885885c70b8c02c800b29c204a43c391ed1cd2397c234c1f70c4611a473c803910b1167e1bc83731ae635f431082831b02129c1368c4c85371e1c14d859f1ae647b46c0459f8c6e102400594e10c6a)) (q (ReplayFast.packedGroup 6 0x382401e805d02ea112c04187630d2e200c6d88e1d05d2511a14dc29b1c620c749eb8e810e0a253c73f431d9c621c5c732870f29e2504c73f429b85360c740ec831f1c9e3864718800b1c12361c01e85f70bf239fc72080d10f521fdc07b431f80420c740ec8e310016382438d83790e320db41bb831f1cca189c2ee85f70bf217d4a508e7f131639cc12e82b904922e9a18fce31001638246c3803d086e179c18f8ddb0a261d94895892f03d50c7e18e831b29e10c761748e31001638246c3837306ee387418f831d220e393c8f587b5064a4caa4a7c7190e2e17dc36a492f8016382438b82b1057219fc73f48ed8c5204c2467c7170cfe37ac45fcc3523ee3222395c0ff218a0d9c0d145cf84620eec1bd42df86ea0dac16f4581848e4d22054c0210152526a262c021015e3f521f5c3e714060ce450043e786760cf459c424da732518c39a41d58042180499940039fb2000c8bb40299a46149c68e4021849a00a401081d511d900ce80590990a950086010803309b21caa019c24d134200a2010c24d0052008426283eb07ce1cac25e85a1105a427484b80330b9d11fe19c847e898b160412684c500510f9e1268029117e00840e183e6917f1604262c92f098900861268029004214dc4b845d581ba44922e3c37f066e0f321f4c59b094d00ce1d383e9259e1b8428e8123210e22fc86f88ce805f15ec2d54021806600bc2ea85c7016a43ec9248675005e171c010924304be0d4c1a781f8920715a48584649876a1922461c341227121461d894cc8d6742041368ff487b30e3443092d307b20dc492c4683816a096a019c24d005200bc05a90f90d661af42a983e9006519261a092a4805f00bc2c0c24d0b0200a2019d4a9006517663a192228b9f093401484c58a6e1a0a1f3c537118500be01783e7129e21821f3c5c70b9e214487d83e7049a137a1f3d0fb049a00a439584c50e56173c2e389690c920f9c481897520460fa481f872b0b9e17644bf83471dea1bdc2159505011925fe1f3890312ea408c1f4903f0e563bd4215838f1f3a0f4c1dc816092eb17542e3867892d317542e3867912061cac9f783e907ce40fc82d902320a610a49a249038e560754481495b868e2a9a481c90312fe19b44ca494f849a1d0a4a4c00b0492001a44fc379113d0bc617886749277436c24244c5898a26742658982898b1304262897e91130e2c44445af8b5e510a489d0730e0e4212476c537130d23a62f2804b24e5129e06e84a6919703740de48a587122286a3990a6913f002c12e48518c8a4cc2278c4f10f8920e61c191a88eb7102c25b447f88fe0f3238ac4c10b4116062a28537113d0fae2c28589117d00ce2a2852b114100a61f58975129e270c1c780290a4e27349c888cb10d6425c474402987d625d44a789c3005e276c3648028805f0e3c2bf84b928fa160439a402987d625d44a789c3004200cc0178029071e477c4d285d50b9e171c2ec8727274642348d7894887db1ba404643eb91da1c544a483c107d60fb42e385d91072232c3ad93590daa229408d874d1e8920e648988390b36214245bd1df249222da497c3e90b36050c95594a491db23b44ed871512920e5c36285d50b8e49242bf91df0cf252c23adc71512920f041f588cb09721d6a489c71512920e548ef85d50b9e171c2ec89d70cea0a4c14893a3125e209605a90ca8eb74d6445247159226276c15883ed0baa171c01980290042176401789c30dba1b3c38a81210d66216433e89a5104a3d0238ac91313b6270c367857307da0fa419c938324a621c414f875b12b6149c38a89cd0dc2052428e4913a492244c14989d68e2b0ce438a86371275253e4e1853f114924ee1f483e703aa116c4c7472f86721b2c1c190f124a621dc1b093948d6700cc0108399016a04840cf43eb87da17542e785c70bb20fac35989db07060e1c1c4897512924e8c87d80b50cea1cbc79a88f3a72e490a359c6b312ea275c0198029004200bc9f793b521f616044d292491f5619b448946b387d617542e785c70bb20e0492493a28b0317542e390fb0d650fae2ea85c707d643ec2c086750e5e23ca493c4c325b523ce4ed85c70bb21b547d688ed8d92270a2c0c021006600bc01483eb21f626941c789d70baa171c41c857f249227fc2c089130cf219b439a8de5256e3dbc147892f23264fcc11f8949215623b41a3895a87d725d44eb85d907d625241ca88f313b624ec43b875f2862249c4ad832927ee0a9c08d93b892771da44e148f393ae15fc85c93f7124e1f9c84b88f287d725d44eb85d50b9e171c2ec8339124e1fa4436893b274602d41f5924913b50fae1f583e70d9643c48d487210ad226a433084a09277275c4ba8339124e1fa443685d50b8e08f4a3489db0e96349c4058678924f17542e785c70bb20a44a1883cd262e24bc4ad839f11960a4c47693a301ba08148b548f3a84a26e2478d0db214d23a6917929712b5238e1dc885f8e860f621f6c85f07da05f4452485f87da229408285c70bb2217c2a985590afe15f4a0789db1386041c4a483950daa1b2447148e5a17a4c5a471c5d50b8e067c05a88250cfa3eb2470c34d07b5217e08283ed114a270c083885e916f19e469344f3874e13ca44dc39d034d22261a0922a90bf4e4c4a448598afa4bfa421d1a90cd221cc40683dc89e70dfc947943e87db) (q (ReplayFast.packedGroup 6 0x4b02145c021093e0a2c028800b04921aac6ff8df90892178493a861100c24c7c41f8845001246f401d83250a1a12a46db80851b4e024414d82271bea237c2f484d31b990a6e38d862d04fe1a6214bc169017e002c2ad8297093e0a6c6ff82491cb9127e0058d71049235fa14dc0bf02d2156c14b846508921ab4005911d053511964a48e52852f10240058297093e001c6bd803d08ca207a24fc2970016073c3568b29223a089a23bc44917b10a5e23b855b00161c6c6ff8e511cba35f435585ed007a456c3d3884b0f820a5c13292b908de1f0c9af8e5e88ef156c0e785650ab2127c14584b11ca239746cc86ab08ee2f8a258c55b051615642b2849f039e002c2df84b11afe35a423b85dd164a24143018e19044d12c6356844909611776356828b001612c42248dae8517002c2ee828b1c01177612482471b3516fe204800b000e35ec6cb92c508cb1e8c34b84651c22076470c86030b7d119602f84648ab7073c38d8717093317fc33b41cf80160de41b6825b0a1e227a0b4c0bf0016073c6ff8e511c6e17cc0b4823d1afa10f42de812b00be391488e8e1282d302fc0e78e371ca210e405f81cf1c6e002c6ff85f3009605a438d87190e2e126433e846f255a1fe43ac81eb05621b5c73084f705621c6438b86dd1a421b2c7304499817e002c6ff85f300961c5c2fe8e610ab61fe43ac8c3503d5073e0b481cf0e321c5c38684991cb116fe72c87010f6d12662fe86d4825304a46c041cf817e05a40e7843b0d5a1c6c24c85bf025246046c04129801635c402585e50e361c5c306921111d221042379103225604a49ba81eb047a19f42fe86cd1b0516fe05f81cf093216fc21d800b0e36157c6ee8161094e463431f8e028b7f02fc24c843b0d5a1c6c96085bf231a09fc07645bfa23a346c72484ab0c7e36b406e81611bc1126621d86ad00160a6e1138b6a839f002c6fb85e70d5a35dc224803d062a4b0414d8e0c82d302fc00583790aca0db42ac871704ba12640b48df71c6e38e40e785ed049217745ed8bcf12022c8c33282271aee200c01e8e3f103e183c37185be8bbb53dc71b41698ab2159424c80bf0bba197c36c81690db21aa4239843b1a251b66005837906da09746ff8e51049211cc3558be28cbf02fc2ee85590aca1264005837906da097436c865f0c1e184ca7c87b708e62f3c1248e07100637d23dbce5b1006384236cc00b06f20db412e80bf1bfe3944124847308722f3a32fd4f90d5217ac0058609000e11cc005871724e601248948db68c131aa42f5804b049249822eec00b0e2e394c7008e5d0d5a012c2f9843b0bba18248b3884122564dec0f546098c1e184c04688031c2917760108e5d00161c6c38c86091cda197c30586130bba076470a465f801638042f9804b22ce2104881912b02521b340f540bf817e0bee10f864a85374474719428b8496363205fc06b00161c6c1bc836d06e61c5c05f862505f60a6c94686d90e8a192c321828b069a17d412e87b70fea11040058e0d1bee38ec32f8e388feb0dcc2af9385119d1ede0058d731ae2360432f8d7e85f71894411429b80161c6c1bc836d0abe0dcc2ac871705f60a0c12e829b1b02395c734850d088e1aac5ec429b8536002c0038e111ca6197e124826d0d3e2e8214dc00b0d4a0a6c6b98d711afe09b41248ba08537002c223829b1c2a3804285c26d0c32135602f929329810a6e35285650ab21354a1e85f90932510414d44d5801623fc492824904da37d214dc00b1c1a38e46bb8df71c76092424d40bf8e36465c035829b0a16192c38b85590abe0db41bc871b00160bec05f83730506158c28b83290e8a18fc3db84d5069a0d4c32f40bf80160de41b6825d0ac6157c28b8d81017e143421a8bd48f6f1edc345868518b51ede62486871a95197e205865f04da37ca32fca3518265124601463fa402541c617450d8016380c1248e688a170a6c7078e4d0c3a002c6fc871b06f20db42af85590e2e35e401e805f05f6391c2f6824922b61e8c34b820104f6099432f8e4885f717d43a186770cea096c24a85a68537157c2b193d7233e0a6a035c06b05f6393c21a8d8685371c6431186f480d701ac280829b1c3a18fc286429b8a163994035829b1cf6188428087190fe90a6e34081fd05f6393c1bc837305062192035c50b1cca0bec727829b11da214c73d861700d620143db892f1c3a01b413d494f8d162d8a497c55f0ac6253a035c84d082238740358f6d1bb5214e01088ed0a16399417d8e4f0536002c704871b0e32157c38b85630c42214c46f8b6d23b2177473f85df0bf2390449787fd109a38744a7cf6d10061482497c04b220644ac09486cf03d5214e00588531c1123b62858e6505f6393c14d800b1c122d9c429c21f1c3a361c426803d20ed142e4a7829b1006387417d8e4f0a1639ec219800b1c12179c99c450b85f6393c38c855f0ac6142c70e8853129d142e4a7843311d90dde3748bb4863f10dc18ec6e916910bee18e8e810abe0dcc1bb8563063e39044978ddb0a36142c20f8e1d064e0bec65984411b0d24be18e8e810e0e4abc732431f863a0c7c312892e929f1c1c740492f925e3a0218fc31d1d020c7c497c7071cc90c7e38d87190bf24644890431d8abe0dcc8838b3b063a39943178fcd0e361c648c88d870bf21104720431d9b0e441c6ed829b0016) (ReplayFast.packedGroup 6 0x1c64337808d0d961ba449b47198d9624f2232c94d11a2258c49a8295870a065c2ca822f2155077638c871706da217c14a81dd0b921c6438b85d70cee1c6c41187f509b6277435584648e3717242ed87170dae1c6c73647f58b92176c38b86d703ae19ac3fa82491c090a560ee85c90bb61c6438b86d70bae24643db82950cee245473686690d56241426d8e58852b07742e485db0e321c5c36b87b70529077684a871906da1c5c0ee834f10c922364118919122a19a4482486591ce14fc4464853869a5262411c82313ba19b44d748238cde19ac4d5475984923f8238dc7590d961c6a40fc0dd0501200e0ec81d726ed1fd64a586cb13b91f0e0be818502e23a423e0c26d0e7d1dfe38b877e8f6f23dc36589188eff0e748684759929a1b344e3471b8d92250238cc38f21a107561dd8231050e0e641bd82ab055a029c0ea470789864822380c62524251b8e2ce86e3258e2a0a371c4c9099e29f236ec7511dad1b661dc91788577008c00c8718848315cc3e240f5998e03d41208a5d12ca43cc6368cd7199646bc43590970576402c60d42bb8e0e32b438d8cd30576070c5738ccb07d21c0215dc0f5048229744b28c6d199643cc66b91af10ea206438d8cd30ade331c2c285a1056f12f4077424199961c6c29c8cd281eb1c6c6698707195a257c07a8ae70482071452e80af016a02941b18bbb04aa0a3460d4255877e03740db424181ea2b9c1208c1b198e0efc38d8cd30e0e32b44af80b701ba129c65f81b70aa615b42608b5129561a04143939d06d6131407d81a284831c1c656828d016a2eea07ac71b19a61c1c65681c301ea15fc2be8cd7197e02d45dd866f0dba331a07ac0f5033a21641ca8c6d07322eec1ce8cd7033a1c1c656871b19a6070c1d28cbf0cf619bc79a931105760adc7d682551edd03d685880b7197e1c1c6568bbb0702068c38d8cd30b12070c1d28197013625844ae86d9105a20bc41a909d101221b43af81af035a121498b806319ae331c37184c1018a207436987350492090495b80070ede137c19e80f51d52108c01f87548db31c6c669856d0b121c1c65681c30db11c6e665857b0a4e333c8e784dd0a7632da38cc59906c603640dc470799961c1c669857b1fba473c2938cce8e0f14dc66546e5871e15ec17a86e503451c062918cce8dcb531c32f868c8dc71984669856d198e161426085a1105e202443686d3013651ac8798cd68dbb15a42bd857f0afa334c66b8cbf098216141c1910c83ab08c414090cb03aa096a36cc5a10982331a36ac599238600840dd46d18b2e424a33ed09d0a95199626e85ac861700f4218830a813b00fc21e809c8143092c050465f812201340104629888247ba307c1bd0bd30d9c0d245dd8af216641ce81a305ea4c2c8e181bb01220082094c167025116fe039841a85b346848c180f284ab013c12a82d91321156e2fa86468a4301449cc84070c061cd2269c657012a11b2010c02109a5143601094a689fb00849cf44b18042524224fc021275111de01093b682a300840a8436380420d8a06fc02101bd034e01080d2889300849d6437780423cea055c02101550c7e01092e0863b0084368429980421dfa053c021014d098e0108262852f00848cd4035804200d2145c43d27f909be309805f007a09bc101828b066a020a145c5e724721d92137c05f0bce00f43d787b522560c940f5833b0105097689085cb08d9073e8938019053105a602982a4826f4d5c18b412ba2c6492c1884129807a0174041406b80d604a45d48669176104a6337866b191d01ae6488bb30cda329a000c06b0002540205fc331213d00268e481372985000605f80011afa00244018e63223a39140058dff007a4cf2004ce130016089c6ff803d06f20dcc6f180090506397c13680150a8e2cc2004c55f06e613f47228435039d000600080bf001604a409582270896002438d855f06e61a3c34a8629119605840b4400986f20dcc1418b310012253c70b40098016017c004826d1c061e0c49941cfa70a058406e86948263017ca60412b825602fc09484fd06f20dcc141800b1ae6089c6c086a304da2cda095c297025204ac6b98d790dce1ba4490412b801635cc6b88d851af2179c09893392a1904a6401911d0256361414588031b0a002c6b8855f06e635bca649385061a071c6c086a3257a35a40e781290a1e35da0e7c00b06f20db412e849f06ed04ae88e88030256073c035836d0e2e09bc0b0831d21ae1d1218ec80304de0c742af85630a2e061453a431d84de0db42ac83730abe532418680750a021bec0d1426f900605a20e7c8030abe158c88e826f1ade04ac6f781cf061a1b9c2908b6684df4474401855f06e609bc18694c902560a5e2198d7884df200c2af837323e60a5c095938502c203748fe412b886e53bc726812b04dd0a5e8f988031b0a0c74145d4ef025637520e7cdef1ade0c7c6f041698e0e37ba095c7190e2e5252004c5650abe15642b1826b225d00060b481cf017e002c14b828b0ab600040038fdb1bfe11dc6b84001801604ac71785e71646089c2248841107e44ac8af881f000200f46bd8d790012468c6b58d80889311247298e430d521266308859e88931ab40fb859f0dca200c726412b9ca239746be8e450bda10c4095428b839e1c6c38b84990016119424f828b1c023974723829b8d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ac43292c508b2108c787850f011917b601e805f02623e5c22785ed110a3c7c135929f0eca1d8c895869708b2080404685b10a1e49c4787488582623e5c327850b1f6517b622385ed1f45198e13585f30cc611649ba808d047a22144458fa9240e221c7d98fa3087a142a445c05f088645ec34b8864910f04c49b68f96910b11bc24a809d1f45198e3d4832508824a7a2f6c1311f2e4a3413b80e6826304c421a8eb682633adc443861f00da00f40988fa3110a3c3c02186630bda142c132808d26863eca098c03d110e187c03691ed1f6604c431087650ec644ac34b845904024dc40464885807a222c3b1929f1109222e30f806d0d2e09ec100917f1f65221e0368fa90bce222c75b803d062a010c4438fa2911710cc7d448879e1e01b475b88650d2e4d9c442c0e51e3d219601e87630101214e8c192a090471c4c7be400980124774787865f1e6d1fd60c081751e6e197c7a647e3873a52b22f4c1b9036e154c2f4446b85a649aa006c03f01e20034235876501051ef601f888a880b110420241d587764c3c1188281041a1ef40ea43c5878a4c5a3dec3bb04620a048b9911082d3002c0b44751886a1d423b0c05f29851d6619694488ddb002c940469980164a12152c00b054917763bf85dc8d070ed4461442f885e1bb2269c59528390de61b88378891b1234269467d865e50b2339d3e5274d0c1e1dd83068a9f16443b0450d872a1432258c1c3291104ce1c294688087010c099444987564f3a1bcc37908910f162db87e6873719f441642ff873619cc8d9401f803e0a560ed81d704e70e64341401f803e2352016c759262d007e00f88910a7e242a00fc03111f6007c1e283c9005a23d4a4c834b06a223dc0ec88f9053e175c2e885db120e1bdc34c86e920161a2c73b8ff1110a099c3f1402d803e208c01888fb03b2075c01688f905fe22b40e181bf121e22442bd8c81044e23dc14f827301da473c060928b121909ce2e885c90f7900b601682ff115900b601888fb037e22441a59498803f5264411803111f6076c00f88f906860a5401685b305fe03044568907074a4c5c2c993b0805b007c47c834311ee00c447d8295104623d41d183cd0fce427484b84f3121a4aac4568027a71a4d5200fc27300620ba41ac801f11ea0ba42eb85d103b2176c37b86e91eea09b434c8fb2803f0ba42e8801f03b6009c2ed802d0a9e1bdc37483bf1bde12c2139c03111f60d2c1a888f9052a23dc01888fb28621f9c84b909d053e0e8441187f511ea1ba413947f583b20bfc3fa48238652526240fc04322aa456a3e8c4dd23391f3e40489268f8f1f3c3e887c711b91f461b385d70b9249248ef88030cf252642bf87350b921f423e3c7c70f9e207c2bc874a903f49241b3949923be175c1b385c90cf21cd42e485d70cf21f462ed87d0900723bc14988d48feb1a4445647c786ce1f1a3e8d3f30db51f3e92480308f8f175c2e488b68f830cac14f94708f6f0b541ac479583b2076c0ee945905051d663f3909d212e1a4239fd29927051c9e2b781c30e370e0c19c88e521e11b5e14f94548d6715bc9e24691a6aa507c853454f912223e49a588ac85ff07640ed83bf103d0a561bf838111ed08fe2bf889a83bb077447a8923052624c20eec15911f60a4448a4159851a0a3c4bb403183ba0edc01888d711aa0a3c477403190a607741da8031052a236a018c1dd076a0edc14a891f11f20564018871d047e17242ed86d705fe0f3ca4c42ff871207640eb8ff70eb209b44788720852b00c438e823f03ba0edc1da85d70ba217242ed86910dee1b5c2eb85c90e3a19dc14a88f5126219ac1f6429583b21ba43594159806208fc0ee83b7076a0ee41cf88ad116222cc457829f045e0e244018887065a0a543748158852b21ac39390fb117100c611f81dd076e0ed41dc839f006222b446888b1116622bc117829f070a22ac4018887065a1ba40ac87c7280d056684b87cf00260bfc2a787c0806308fc0ee83b7006223d449a81591006235a0acc3b5076e247c48e829f073e224c092832d02b21f448a84159876a0edc48f832d053e0e143e49406806307741da82950e361cfc018803312a100c601883b5004e0ee40ac85db0ba21bdc1cf8795112a1ba40928f4c8f2b065c14f946d0f2a224239fc8030e3607741da88db03ba0e7c46c81970f6d0a5638d819703ba0ed41cf829510461cfc2ed85c90fe9208e2e485db0fea2532232c68b01962e6214ac1dd06ce17242ed8465052a2532232c19703ba0ed41cf846510ca2184411486583ba0ed41cf83cf2932208e46d87b7853e51b446a473f923251744b14465832e1194a2e87b68e3716540ee83b5073e21f438d89370dd21cfc345893e8e3707741da871b03ba0ed4411887d0b2a07741cf8dfa904717242ed89630feb1b6c051471b90fa16540cb871b18ca4a244af42958afe1b6c14a87348e37243c38d89568f6f243c0e0889088cb255c0e08896847f08fc47b86cd121508fe23285db03ba0ed42e886f7047d0a562eb85c921f619e211fc6c51a520ee41da83b70d8a028c14a83cf047e257c147891e847f161c0eb86e90f6e0cbc716823e8f6f2474147894a847f1ba41c2832f215608fc7e04295918e255c495829512891c6e1178719870a42aa232c1dd0f6e119487d926688cb0ee41da83b721f6176c2e886f708ca) (ReplayFast.packedGroup 6 0x15c7b882791efa01540378f4d0312075c21a80a11e3e197c0108f0f011200e404287650eea20ec237809e8143015c7b8803b1f52000c02a806f1e9a1a647ba843504f23df40c48f2326cd01be001803b1f52015c7b882791efa0624091819300de3e5c28e8469107a3dd410e8a0a80df000c01d8fa900ae3dc413c8f7d089e1fb43888fb680af00ec7d480571f2e0bb4023405780763ea421a8061081201bc01e809d1eea015c7a6846902ea020c3b287632256457c1fd840d0c2e3ecc0868f1f095202847d1410d84fe4d0c22c808c80af02747ba81d9000600ec7d4843500c201bc237803d00aa03ec7b680751efa00d4995805701121d943b187671f6e1dd4895877d102e1fb42298fa3021a3c7c254810f019e13442d8828f22b504360ec865f250e3c3a037c00300763ea402a80598bf2101a02bc5f1007a4cac15c827c8077000c02b93810075015e0988f7500ae3e8c03781311eea016414d8f9680af0434211800309261244787808d00ae3dc4056816502ea07947a640578262015c7ba4131842204c4001809d1ee20b448479142842320ec0fbc09d1ee1079607d80550926123c85a4131821a108c7be8637000607947878131021a108c02c8f9700c21e0c03741e5821a108c00181f703ca016603c805883ef18dc7be81319eea08a41378f71254e04c20f4cf4d0cbe3c7a0f2cf7d021a18dc001845d09264e0409841b584360aca0d9c65f1e1d0166086844d1f4601647d986a10c1a18cc211800303660214389870d064a3df47db8fbb108a0b5433f863d0e52178404641b383b2000c02a818902ea3df47a680fb14f60c3401a91472232037c11b405980761c4c7be810d089a3e8c2118003270211bc02c8129a66e023202cc5e10d4e016410d8f71007a0924094845880b34a9c93f8f7104ca00f402c41298f4e44ac42588410ce216ec31e410d80061fb401d4047813a3dd2020d11d1ee900ee3868fb68007011c7b880031e3e010479b8eb7007604a40da8f970ff63dd475b8fa903ca06cc086862b1f65079675b8f7500be3ea47d183150bc2020404687630d2e2124432917a836b3adc0948f7500823ea479b803b086e06d47d191ed062a3ecc2f185e11f6e02341648fba836b01047d4843702523dd479b803b008e3dc40868fb3139e181c0208fa90922195433a870d1f761ca47db410d8c2604320d9c44d05cd04a60208fa9008e01be7b8805780ae1c343898fb71efa086c235404780063c7c0208fa91e6e011c046806f108244ac96293991e1d01be75b8fa900de3e5c21b81f700c23e8c3c1808b81ca3c3a037c09d1eea3ea4319808b036618cc13f91c6808f3adc04e8f751f52011c0ef86a908b21ea48958325108201bc7cb86330116167c094860d1e9a3ecc061933b038d022e21182e680df10dc24c40039d6e01bc21180031ee201047d4805b0f06022c2f68f0e83673ecc30686a30b3d01be0018f71013a3dd40208fa91e6e011c037808d0d521164895884100823ea403e86110866167a045c0411f52000c7b88f37008e11643d4832508964a7a037c0031ee202747ba80411f523cdc023806f04e23ecc31682650bce17fc2878f0f01164b14123881f0f5211bc19284030032085488c8eb7045649e41868f4c80df3adc02d8059011a143c78785810f0601bc351843700323ecc7df8f9680fb44747cb406f8bce022c2c08247103e1aa4237913d01190166354845904921efa001cf37000600ec75b40039d6e181c02b80411f523cdc02c817f02ce3df47a680031eea46843da83252312108c8ca4003861a086c88080750422085c7cb82650c1618b421b8003096a3eca02cc2d91eea01bc7cb80590436208a037c06f08460b647ba931f24f602349ad8fb280df03cc3b1915f05b23dd47eb911d1f2e4c7c217808d09223e8a020c0411f2e113c1768f75013a1e847b8404180de3c7c79b81b31f4609dc2298f0f008206d47ba80a11fae3adc03e8f70814306d47ba82771e1e022c22985f908de124404680a10ee61dec42787a90a2a3ecc3bc821d03d23dc20dac2771e1e114c30f809d1ee24d747eb808d08de092c3bb41b380de057e25e80ec821f10c4396406f9e6e043c037807300e23d3475b8f971eea00ec9a3410fa2623e5c0f28f711d6e1bb47ba8f37030200ec02f85f91bda37bc9a3810f086a3d3428085050a06020c3b1869725420fdc8f58fb304ca0ba43eb81b3036a057c7d184530ef23f5c110848f090e0654339415f80be020c3b1915f22821a5c8f582e907ee09943eb81b50366099c1f081d100ae030425e84a504a208840ca815f01e203bc3aa809b09161d3c33985690fbd09469329435072603bc06a825109f9079679b809d1eea142c7d18277251a3c3c7cb8eb700fb091c023818100c20c4c03e8fb70eca44ac0f286b71ef9142e79b84bd008e142c211844f1d6e03bc7cb818100c218c42f6d3990119142e75b84bd008e111c0c080ef010a143c3b2808d22561162098c70f1f6d027675b85ed1f1611044428fa90bda3e2c2f9803d00be04c47cb80431e1e198c78f928d1f46142c04e85bd1f6611bc239823d240e0232442c5ed1f1617cc02f81311f2e184c221860911161eb4046886584ca4d847d945ed807a017c0988f970bda3ea42f3886504f646847d98f1f0c9e108c22683151f45219601e87af0d2e)) (q (ReplayFast.packedGroup 6 0x440c02184a3011501268f081ba8087023475b80031f16011c420910301ee3edc2fe80471082440c0018f8b00123ea42f284f91e6e3adc01f8845064a4a7c78f912b00863dd40ec80850c521fd47be8f0f036a04247b8404780123ea40018f8b24223ecc0218f751d6e011c04687131efa012402d805d1e3e3d3418681c6809300247d4870d1f6e1c4c7be80431eea3adc0018f8b08423cdc0248f710c0a06d2024c03f049218c429f9256808f00240018039266e116a021c0031f163adc0048fa90bca017c3d68fb300863e5c02388270251011e75b80031f1600247d4809d1ee2075c02f883f108a1a5c19291a11b9e1d8478f87f51e1d010e00480030072102422d4041a23a08a201cc0091f52208c0238f970082000c7c580091f5200e404680430c123dc2021c0471f2e01040018f8b00123ea42f280491d6e01847db863d108a0c9401f82d32546015a01cc0611f6e00247d480031f163adc01f803922064da423780431f75018675b80031f16255401c405785ce4a7c78f404180123ea4309804080933adc01c80091f52000c7c5803f22064da42378fbb0e1a3edc02186a90119011e0048fa900063e2c1828eb680871ca428f403990821d940018f8b1d6e00fc0048fa924224a7c7d98f1f0c9e0c147cb402185564be2006c5d30cf1002675b80031f1611040108f7d00063e2c0048f7500863cdc0238f710442003402f81370bd600e2023c05f0be604da021c0211efa00247ba827903ed00e6910808c801b3ecc0108f7d00123dd402f800d1ee209e479b8853241d00860048f7500063e2c01f803900421ed419293288073000c2208f8a804300247ba805f00063e2c01f931d001a3dc40048f7500be000c7c5803f00423e5c0218f4d00ee449c07b8fa31f6e011c2d885eb040200e4046404780063e2c8b184f908e611d479b808d05ba3c3a021c0211f2e00247ba805f00063e2c01f82ef24da16e40ff861922c609947d99343011a11cc7d1928d22fa3c7a010c0091eea017c0018f8b007e45d40048f7523d60bac1fb8265104200347b8884d22820084046934327b1008602f80031f1600fc0e885eb284e458c0108765265100e613280091eea4d0c9ef40218b163d340eb80031f160f7c6f683f309f23cdc01c80530ea6022406380211e3d00e627280f90aa10036023800980063e2c75b8441001a3cdc0018f8b001208747b885f31d6e00fc10f8f7d03b200e47cb806100863c3c02b8765220644ac956845926ea0124237808d047a3e8c903933f1f65015e0018f8b007e4a7c28981e88093000c7c58009043a3dc42f98eb700723e5c03080431e1e00fc22c9375011a08f424a920701ca3ecc9b28f1e8073000c7c580091d6e00fc10f8f7d043a3dc401c8765225611649ba80d1011a08f402b8fb68073003479b80031f16002475b803f043e3df410e8f7103b24a7c2898f1f1e9a4a3432f80391f4500360018f8b00123adc01f821f1efa08747b8817f24de1ea419280f31e3e00347cb928d1f4610f4075400d88563692004c00d1d6e000c7c580091e6e01240378f1f00b601c43fc876d088201fa038c06f1d6e002479b862700063e2c038808d0ab601f42118f7d01d63dc49b980e680e33adc0048f3700063e2c2f5831680df01bc0068eb700063e2c0048f3700924a347cb842b00c201fc3b2910323e23edc2fb934080df3adc0018f8b00123cdc7d1843d00de3df40758f7101da01c41e182a480df3adc7b68f4d00ba000c7c5843d001a002479b804900fe1d9488191f10d6e3eda006ceb700123cdc0bf81671efa3db47a640099d6e01bc7d180031f1600fc21e80091e9a01740068f7104f24a9c7be8fb702e617bc03f87652206458c2398475011a4dcc787400d80de3e8c0048f4d00ba000c7c5843d007e189c040876522060a2c90e808c80130034280862700ea00248878f96801301d40b48f711eda3df40018f8b00de3e8c21e81d900c2002401d8f1e80df003431380031f163adc03784511f2e11a40308f6d1efa101489d8fb680df3adc0018f8b001a140420f8f970856189c2ad808d03b211a47b680751efa05a403781891ee23c7c05681b2801b003413c8f711d6e000c7c5804b1eda3d3402e807d0ff21db42208175010501f60018f8b0d6e03dc7db403b818203b2006c03b1e3e003475b806f80fa189c2ad808d00063e2c215803f253e1d943b1912b22be1e948a48f710b6a3eca01dc00d1d6e189c0018f8b00e2030c0b48fb31ee200ec7d1928d0ab63e5c046842b00c2185c3d29161082100ee0618fb300063e2c01f843d267e01f2006ceb71efa07640018f8b084600ec7cb845100f247cc7d1816905d206247b8806f0a0e3c3c314865f009a1d8c7a681930f120174006813480df000c7c5808f1f6e3adc7d18f1f00b618a42de8765047a440c145808d00af463c7dd403b9d6e018421180031f1600ec03880c302d23ecc7b886170be60c2c021808b1f4500ee2118f1f00763adc03084231efa000c7c584bd00ae10343fe880522061db407b932b1f6e4a9c7b84057831201840018f8b007e37b425784b30c5210143b287631f6e440c895915f254e4cd47b885b10c624dfc08484ef025500ee78f8eb700c2000c7c5803f1f4612a437f80808073141c78740039d6e00ec7d4806f1e9a000c7cb80772261000e001803b1f52) (ReplayFast.packedGroup 6 0xc1416c83df07c215044c289ff21e6202c175815103d210547c04315828e02a48794313815a43ca186c5f70bea1f8a185c53712dd06b60d683058a560c1210ec859016e15f405e811304390c1629b89bc835b14dc0d642ef823604544b280ad028e063a0d6c2d90b0e15bc1f283e3035a0bac4b793911182065c3ee886b21e2250c176c34f216d0bae0e188c105bb00c45eb81190226099a0d6c5870ade1c740ec83e507c606b44b78747021e37c497e41ad87ca0f8c9c888c1032e0ecc0d687dd0f8a048c435887d21e21cec94b89430dc219244a942d98a8a14dc44e42d3873248ea018c14314362f5c018836f06ce03640d1948301590aee2cd826703720aec307421b88921f4c10d42c98b36478c1dc90f313fe007c0dd42bb814a022a15cc3e107c6161425b42a589d6053408b91e8828b1a2c8058815097504ee09d8145015909fe0ec827f138215c44d3429b84ce17a213fc56b0ada267a10ec1a506ce099c0db860f027e087404e426781b2099a137d12504c6099e06a803484c703644f6421d8aba05620f4c39d0afe148411f80552702101c2ff87e283b308740f481d904c614ec4c442638a4e08760f489bd03b214bc4c2421b90fe4e2a10bc3e507c6086a0fbd0a709564d520f4c1e90af6030c2cb85a704ee3f7425e840f0136085c8b881f7043a22f20fbc1f704fe26ea10bc21704c6165c0ec83df1f1a16a42d6848f07fe44b44cf86031e7213ec7dc42178b2e030c10b80b11175085e2bd91f9020a1d040cb8595042e099c4d842638b2e085c2bd85a703d247e40618277020a098c4d888bb032e1654133c1dd133d098e207809b018612f41ef83e507c6099c2ba847d100e09bc13188cc84df0f8c1ef857508fa20340ec816107ca210c1af859504dd099e06189df11a607dc4dd41e98b2e15ec2d384bd042e07a40ec83df12ce25ac8b888fd12f225b4336829b12f643cc04d863b0d0a0f7413386ae85370f7c1f185751036121213bc5790e8216a210bc597016107a60f4853b03d209dc10b89b284ef07a429d89c483d307640f4897d04ee058414ac599016109de0ec81e912fa02c40ec8597131214cc2798276842f131c10b40e181c221f2145c0010acd085e2c883e107c6085a13fc57503b20f7c1f283e3032e16543ed87df10ea2034242847d120212fc484427d8a3218bc17341e984fa07a40ec853b132509f60f489c484ef2264640893884c7065c10dc5950fb901be174806e842b1ba407a41e984c60e940f4821b07be0f8c1f282630b2a065c3ee880704ee11f404d821521e609f213bc1d9099a0a4c8b88900842b0f941f1821484c7098c13b85dd077e0e7c0f48291125107a61f083e3098616440f490de84c7098c13ed1710526246a131c1d907be0f8c3348575070646a4439880d04c611ea13bc1d9116a09be29d88c084cf1f9442d4263899a130c4c04251a39e47042d641d989ba15ec8e781d880df1be403741d983b246fc4628527118107963e281e48497130c7d7422b89ba46fa10ec3df07c20f8c46988cd0aea19a4342859108f6400c25b41d9845608740ec880b133508ae26e822b0d0a42941f183e10b2a22043ae803b097508ae0ec821d101626b210ec1d90b2a15e40cb84dd239e08740fb89d108c221f40e38571138908762ca8197136a118443e81c7043715c44d941f78b2a0f841f181f6842f07a4a1241f7898642940f4c68520bd06b60cb83e507c606b20f2c87d250507761ef83e507c615cc364833e83b307940fb81d921f607940fb81d909ae472a0ecc19707ca0f8c2ca81d90aa6165c0f4896b12f207744b641e9832e43e48b8809b042e268c29381e8842f0f7c1f283e30aea1f74403886b09061214334891683bb15d40ee41f783ee199210ac5750cd24c1a108c7dd281907fe2bb911483ef0f043a241f1832e0f941f187dd0f8a21ac43e93c50e064e2a0f4c0b7133d07960ec859713a6149c4e441ad8f3606b20eec3b310ba437a0edc383278a1c1498b41d98af613742d341d78716461a0e8c3bb040a0a0c0168375065246ea013d09d212e009a0e3c3e307ca1f120dac399104906ce42a90a682d30ccc19a832f1485059e2bc873482b302b490c809882a3044c056409f8b32027c0dd41378922525a098c56f1fda3192095c71d05621b2c33f8f7a82530eec1a39304821f0e9c1c1856f079a1c2c3888f65295d0436395856682131a2c37e40f9a492202c30d8d2681ef037414240eb8d0a32c206fc26b00ca07fa00fc01f0cbd034600f82ba818f007c36a40c3803e1b92056c01f098902a600f80a88157007c28640a7803e127a050c01f08ed027e00f8150813b007c1b1408f803e037a045c01f063d022600f831c8107007c0534069803e02aa030c01f04c500d600f803480bb01a48cc4031833e06841b385530375007e018805d0e8a01840ec81d7044e17442e486430846007a03fc0b700fb1364077401f8b92175c14a805d0cee00c42e881d90bb6075c00f815903ba1e541b383bb23be1bdc446808d1fbe3fbc783861d09a901c62bd91ce80df1bac001406183b6075c01888dd04e6200a02ec7c70efd00c614a803080af0e548ef4047837e4532021d38310d6425c96840399eca1182004c1f126f9000e0048fa900063e2c21f80030072002422f8eb700063e2c01f8047108a0c9494f8f1f1082))) (q (q (ReplayFast.packedGroup 6 0xae220ec3ad083913262b6871485af1aac2da42cb85ae0b2a10bc585042d075e1da81d680df140403742a9869a19fa152d11b04620edc1c682a882630ce496c41098c0204c41528109038a070c4f742fd8a8a29f2084c2a50a2604242a282a5006628ca084c10909920a940988b06854b04240a9c4c1094904c63008153054a0bf40e292ab14ae06f452281311509054e300810909820a9417e81c502a628d2301c0f51aa6325c2478d4885fb0a9417e4601821215143004089872e0224398460194c6130453245e78cd251aa084c5450212141e29b8a3689e3279429c8aca848348f427891648213151408485070bce0904300856d006629f2300c5e70212141c12084b1019617ba120c9ef0ada09044f84519875e14622f9c28d144d17c62a28a3282a70e8c2b681528bdf214454645eb870250c2283c2a50bce0bf62ce8747037a141a084ca65145e298c2f3856d076204220a9d2ab0b3606f417e81bd2556166c2f580c1037205340a985ed815a039a2f5c5eb057229641958a468bd70a3415c8a59148e2a1c50f86cf053e0e6405a90bb24a50bf65478a5f14a20cac14f82b92016030443f81b90fa6048c17e45e7a90e070c0e2948d290e07142ce92ab054a06f40b483590e8e179c2f4c67f20221b2c3648a488bcf14dc54b42a58b3a179c15d41bd8b360a940de80af014a099c04581b8837b166c15285e90536022c13381bc8bd30e5408f819e8577166c38b8d270afe43cc985848d021a0aea2f3c59b0e8e46c42bf90f313fe4c2c15d8117021a00ae015848d09ad178e3748a528bc3319450b44af8d0e33da0dec1bd06e212bc307423f83f6014c027823e812700d40908093047d14562b685148bbb319452c45af871a16ba2edc6cd16250aa6154825a8baf1a1451a44fba38e13ea2e8c35b07a517262e290e68b7b44f43f6873489f713ec349414f882a01ea010c14f0041142e114850b0445154622091e68a370dec2a886c10a3516ee2e092268b7316d482986a320b516d634f86a920a9167e3d5825e8b0342fc8d6851c8ab715bc2b68a8484c30984300825a8aa3158c361837a813300d404180988a43112c21f8ed88a3f14dc67f4519819613ca28ac4cf10a10e6e1cd908a8a2714dc696450da35e43fc845427d8286166c13e86de8a1717ec3214507a55614161ac81691efd140e82c869b20c113f602a818e80b3117402c845689f708d413044f9874a50e2279c5892225135e25687e289ab196c04b846c82d3135c0b484d489df14dc61144d782d2135a272c157029e00d226bc33d0672290226aca530676318a268d1cd18fe1b2463b42f3874e20b41798834898b155493444bb8b0e0b1a259c2a7064d0b2e00582ca895f155c04c44aba23a193c875402b805613ac3ff4499828e1262254c53719e111fe1bf847f0b4112962a28537150d128e3a58d28893f14dc576447b88c64c0c23d4499827a00d224ac3af01960ae2249d3090069124612d825f0bea1e12247c32d0dad122e29b8d00883b1ba48d38c6481fb0e44917400d81fa10743f185c50019121e54d86851511120e5488d5515310efe1df85dc88ef04143e044758a6e2faa235c6890e0d11a61dd92e288c31ba466744538e864412226c6e91699012609c8113009110be3428cf2884315cc2ba8d32883f1b2c3648c9881770e6405d440da1b646ba202c56f0b4243fc24244038f22152a1fdc6e9182d0f963748cba87c719a43358bde87c31ba419a8f5a87bf402c6a34363a016352a047c08f0ead0d7e04787e085b7023c16d433f811e1d4a18fd2b9225a219a18ac58515110b1e1c382c686170cc49a64305871e0edc42f42eb8dd22b8a04fc3bd013e02448e142d993fe007c87942b98d161304825427f8b261a24065854b0f2e1c1a126c5870982118c2a580cb0d164372120c4c10d1652aa10bc4c9299507c63f3886b079a1c4435941dd854e0d0c8dd41d98e82438a0e3c79310fa4e2c9e986e1024619220d6c60307fd042e3818722811f07640d6808f1192270429f852711460b744e5408f835a07642ca81c71146023c4ec81dd12e607c42b989c0811f07640d689c1011e34a436290f313fe02dc082810a838f06b40ec8216811f07640d6808f119209044ec89c10a7e149c45189cb13fe12e40e381050226251c18a86cd021709fc08541c7835a07644e0853b131a149c4e5853f1146023c46483b30b2a09044ec90f313fe12e40828113128e1b34085827f211e02a4488841503260e1428e83290dc21cec43e87c9038e0b0c378829f12b1071e0ec81ad1382251c366853b131a0e742bf83df07c2093422d901d061a1b6a085c3df07ca071c085408f835a076412089d9138214fc29388a3139627fc0a1859b0232044c0474241835a076438e874703ba228c10bc53f138107760d681d907ca0f8c4e0852713964e4446481970b2a0774120810510fa47e494b938b0aaa154c92e8958838f065c10b408f83b206e404789b6828b0e6405a81a6811f16440ec83e107c603040478145125906b62c381ad05b227242b585390a6a148c454899713a60b744698197038e1e4c40989bb057226c405b84d921f603a44bd80c103864d5215cc4c105721a144ef42d98afe0b6418282eb061643e48fc85370a8243ec0a8898503d2051c20a924d08b6147418ec623062f0c3432242eb8a6e) (ReplayFast.packedGroup 6 0x2a8454f866900c6142451d868702a9053603183cd22e219ec2088a1d150619ac1c4828f14660edc17b886b0266053217bd097213a2a0c1db888f13de0bec17b85b714ad104603191710cf60f342088a270c0a19bc435909d212e030c4fc93d3252e4e2c0918a5d0dc2192454a867f0c6910461e691710cf6030c2088443090a21ac84b828f0b6a2792221c6690aea278c50990a910fa21b438f86c9144110465f4810501860e3c3348575076e464c1948411090a21ac84e909705f627844ad909513d24aec4f342fb8d22429c35286a31f3a3e9426e82fa8823030c4f189fd076e256c84a8a1728de28520aacfb102aa3ed21fac6870bad0fce231824a879b45c45148aa3079a0a3c51f43cd876e223c4fd8a111fa6425452f946514a10ef631c863b0821018e1de8063154229bc8b881d5852628a2031c3bd03aa29ac531917114321214435909722e2286403189eb111e0cfe1478a2e83ab0ef40ea8a8122e20c861498a1c83ab0e0c1d391a9052621ac43b8291212e1d7ca1283cd06520fcc0ea832107d20cfa190c3a705260e0c8d4886b0522425ca1288770ebe0f3419481d507ea45c450b832113c50fd64fb832114b507561f981d50b6e27dc8b889e287e728ec8b88a12877b2a0c5368a9f077a03d4551838322e2289c3028fcf13f20a344478a3c877b2a8c1c183a722e2289c302886b10ee1d7c14683cd147a0ca444785b713f1075651a888f01ba0754512433f877a3c1419f8a5a877b2a644478a38867f223c51643218aea0e0c7e785e685e752fc55142df953e2a8441c8a6a85b704d412a41d78afe43cc9248263029602940eb8253244a02ac26b42b9959e0a4c55a42338a6e2aea10ad4bd1abd082e260851883e302d41a181ed218e0b7c11980a1041649f20edd1b7064204820dbc3b5060e0b8a0a5c0dd0295069e1da82b882970ef40db8263029617b209ad30b236e27fa087c59d0905042e1c183a7021e07c43f4909710da042ca5741098d0a4ef2008c0110a8a14dc53f40f18cda3432022c4e10fb90046008859b094e0422008d48f002243cc04d8545008a03c433685f1094903c629b8a94808b49242c240118022070c2a2804514de29b453384f114c9033e435909700c74294532404588a60422010ca270bd603d2008c5450dc601142a285d9105a425c9c58011021200842f085e307020a4c17980f4808b15142ec882d002215b484e93550182042484b90a70d0244441b3828516024e2c30a93d300c616740ed874b0afe02d42a184a31a4e069c9f893810f6e014c0b4865d1ffa3c4c80380451daa1a8c2f28443200100462a28010812750449df40118dc617644168109105e20242299097271615b430180110bba4a7410a4011a1e6026c985909727161b848538615213a4d549e9806302461a441db94570b12065c2b682650a020ba4324820d012603c409a878b0f1a475400880cf253a20744538a9507ea0cfa008c01108ce1f7423e84810d6a139c1f9866705b5180e1db945704621612229c3b708a517662c4856d0dc616820edc3b30b12168441a875f105e21b48a285e303b61ba452f455b958219bc58e4261873208c405a82608a8708c41394539a246048206bc0d701b600d2289c20523a216ca24ac2a709ea1d2c165c57f1a4e186c0444237a7120b2c1394021a12e4e2c37090a70d0242749e9812326aa030434883bb0b6e08341029457046e0d741b580a1004202b426281a687d70d741f58f7e86bf0edc15cd10524921d0a152c23106bd054e05a82a4829b281c84a8a448213054c084814d057228cc0e08ac7059206f49558c45180230442478c3c8573042415c82c9057204242ce85d88573144c0a682b9249228741478a828573144c0a68109150a156c15c8a1d14fe0e2424a8768857302d47888a7f057212564359097201629f215cd1af148a23cc330913e829b05340a981090572133c24a92ab23c6030429c8a2d0a8628d229cd1e301824aac30185870d0a1c1c3ae8881106e14e460a46038a72311a2a1c3ad206912560848153029a0ae424a89e50a8643cc924809b142619b451a85f1a14a3cc436945b5a14a28d22a1c495029a28fc084815313ca0ae451b8a3509e319a40cb84cf0b0e15b423190a510fa0906404886d048112560a981c1029a13c215cca3d03822b3c16492ab037a318460d8c55091e302a0a6c109029a12548f180c10b0e0ae416481bd151a2a3c2da8a46892b523c24a84a4829b04240a9851323c6030415c83b90b3606ec0a692ab27ca0b240de80ad04ce1a543018f1100a60154343828f030a150c29c8edf23ce3b020ebc9ff0e2e0e3c1da81d722464efa289c51302a516d61c394788a270704a47408f811e1fe21afc38f016a09cc92a8f1085fb1fdc1af415382a604242f882fd0ad615bc69680330a8a2a1416489ee85fb0ec417e868b0b6a1bf20a9c1530a2516162a285371441144e08485850a26181c1c786090b3a238a304c5371595181e2c281090b3a1764289856d10a215144fc45078a8a141a229c59d08a5144e0d485128c0b289c2428aa28c0319a43368a288bdf19a43368bbc8b0b054c2c245b58a8a1b8a2c2c51305920422289c5450ada144c2da85ef105a13262c284c88b7b1a1456445b5a12e144c80585ee8a27279451a929d14790a5e02a85bc81330a5c04c42b98762)) (q (ReplayFast.packedGroup 6 0x2fda1e4c3c908ab0e6405d80b5033e039c08980d687931d2433d93a10792162a0d0c11903410f267d8859505260f2c1e4848117f20d2c1a8857511422ee45d786a31e850f1e25f8021078e114e6b38c5d08a642346ad8ca3235e14644354453851a2fda1e3c3c7016a16541d380e701de030425e8453070619a4a3c854f1895114e1d38c5f039635421e3c7490cf64e841798fb1078e114c2358454878f16547d8834b201a0f1c09d83390b6a51e4604413b92ca046c09d818c8b6b317c1478bf889c7138c42e94168b170a4c59345858182075228cd0972016353a278c74b07dd12fe0109249097d139e84b9425161112fe3a583f4894b0a3c613432b84aa037409c813f0106039a160c32b0581128e0cf81052521121e6b3874d1f622e341e5900d06960d4466980f7194512062338fb088fb130c91e446b86a2119e1e5900c88ab2ebc1468c0888a70a445cf8c5f01ee3062221cbaf08170a3c6044409819611aa1fac57f21720fbe693882b1a510d7e5f3827f173d0bce1488b3484230e1c45041d9865e496a094c6851141018e3658387007100ee2938a94805f165c01740218076018c0ec802101863f742cb821115062a544fc8a8d22e22a8c2b88a270c0a0e24337886b1142425c340868b271639c451e86e114ba04a450742118af21d042d540218076018c06181d90076018c01089ef14fa08448b88a1c8423084454290a510fa21b433583890e4a15cc53f42118b2e15e405082430e820fd451986610b5642a442a835e8043018c0ec803b004245c41de860100e213740b082f30c0215d429d821085e70bcc54789fb214a21540d2421193e62a1c1088a20877b165c13b41d980c645c401d8063018600ec03181d9150628744f78a7d214a21f4436828f14660284542838907dd076e1c48575114107660ed867b03b1084634288a483b307641088a9b077a27e2108c1d90aea18041088a23090e22944fa42118aea163437383bd011a278c4f889f310de0e2423186851cce08420ecca8f153a27ec54b84630b22065c1d981d887df1da453f43bd87660cfc2938a2087630ecc19f435f897a1374357863b14e10846271821086bb1a04450433f92764a0a190d34f044d0bee1468a1e8497402c91492ce844b4f84242403b80c645c401d41d588c61a1412541a5899a18ec357403b80c600ec0d2888f05f628f20d2c1a5111e0bec51741a5911e0a4c17d8a12807700ec0ea40cf8d0e228201dc03b00c6033c513857b14da19bc1c18575090a21c443987cb101a2a342318321097a120404d81a510ce0e540828a4f0d960ce411243218e3a472a067c03b064227ac50c80cf09090c8601d85750bce21ac84b94250526287a01dc03b03ab298c1908a82807700ec55181d514dd00ee010806300762a344fc833f09ba1dc40b0433f88c616540cb8a6d074e15e454a81d9239e2a6a0ecc57103b100ee0318021007628643368a6508c6130c34289eb0766437c7d788810182215c357863b02c21374076403b80760a4c4f1403b852627fc1ce8595074e15e450f84630986437c34288810eba12dc01d84dd02c20a5c3a88435084e0c348518ede8077287c1d384c30d0a118c01d8fae85f70bec2f98a6c85f70a441478a1883971a1c23184c3039507362c58463097e1d6a07bc3a5032e0a7c098406380c601bc1af806300de2a7c54080211516118c26180f68397032c7d740f7953e28ec545838d0d2a16441d8868907821cf47d788810182032c3ae89f7039612dc8f1879f15321d9c373840b141a021495a86f91e1101be17d80630a121d0c5408a9f1516130c2318063078200840e6879d22be1a5c17d83b721de0ca41328a250cda27fc03783e904aa052c54c86f90df61b9c03a808d01ee4384043406f8d0a16444fb83b3214a3ebc43f888101921f4c3ae8857141a12dc357895b07ee0ef4280806e85f7289454f82df851e28ea031c33f05f629ac54f8a81249242c416f855310d6129c84b89f7074a018a19fca6b153e0a4451d42fb94d62a7c1498a24808b16540cb8045271d05560aa841883cb0e549c98117015a06920ecc4e303c9009e242802710d502ae1468a3e80df296c54c8b152791018e86f8a8a8043018c055802103b20b240eb8a9900de296a0ecc02113ee018c5408a9f24922894879866d01362a2c852887d1012249c2b88a928157008454f8a6b00c60a4c9248a248043018c01081db03b202ac51e8741288a45e44fc8a8d076a110ca0240ab83b6076405541db8146090c2fe87410cf2174c88b8be881571d0417d40a18e8241fa010c06322e202845138021147a0a345364021814229b41df89f90042427484b93d326aa429c9c5812301821a0437086e914ba0eeca1d90d3041a15e44ff90f326160294055835d03b500863f3802128a2293c0ee8a0e814302841f7833f14310fbe05082930522284a050c0a11432223c4f58a630cda43cc04d83b30b2a299423184c321be1a1443e888110121d7442b83dd096e1abc1f784090c6e18ec22a8a6081430efc4ff90f3014a0a4c4f189fd08a61f9ca288a150142077406d8207142e0a1437490e510f2000a229d097284a287a221c6e914b9104681084411de50f3617380ec82ab16fc0aa42fb8d2a0fd47da42f78ed61b720aac62b223a0a120a6c45f0c4a115a031c063029a1d0a031c14d1502) (q (ReplayFast.packedGroup 6 0x3841c8806f01124bcc59380e101120e448c9832900de48bc9798a0516862d3c0d286e9075a05bc43e887f0f921f4c180812304aa06cc1f792de82df3c149c58b8727222aba044c16f011106ce5578b43169e065c2ca8718834b2d0c14f8b4e82df01bc25c80e100de03f61a982de811f186c90e406f81c201bc04783b9212a0e442bf880b03ca07a406c91ff00ee29dc22d831707a6186ca4f406f81c201bc04786bd24c60e448c990fb21e6527c04d8661155e2d3c5b98b810766165437485710e7621f4404892716f901be0378089a8f62c9a037c08f01c242541cf806f173e2afc87d80fd17c101be04480e1011e0d342bf90fb03ca01bc34a839701f20b6403a80ed0452088c25e863729660a3c3308acd03661aba07cc0f9030605bc75240f99da205b47ac40c986820a9ca5086452682188c341408f81c243ec04740c589b203b2047c08f00de14fc5f6408f81c203e41db83912326023c1f48255018a0d6c4ff823f001a1bec27a80c92739031604781d701c1023e070839101f2464c1db808f06b60ca403789ff047e003427a80c515b231ac1d98595024a1ba439d887f11061f4c3cc830309a607f406082850193533c34740c58e2e03841c880f9076e27fc047800d06f608b403783850192069434280c4834b0e14879809b0a8e069426180c5998a031458441a58cda0e140d28b0915ca164441b90ab10fa15343e741a58cda0e140cb90a70766165443e888103a61dbc85587b91012215c1518cc5049e249c1ee86af08c607840f18571062218e432982fc81932c1465e80c5832e1654855408f81f2023c34280e107224ad45be408f81c20e4495a8b4321e6026c1c8871716e619b41c28aaf11d62df40cb90a70766130c43e888107e61ee4404885701820324062892707ba06940db8571045a093c3b781e126fe0a8404740f981c203e40eb825301c203e41dc83910ba1094e070839101f20ee495a871713fe43cc006837b04a6135c91240f981f22afc1478acc81f303e45f08b9f075e03f60e58be681f351ec03780e107224ad407e839701f103f65d78b9f177242b4374887f0fa6112207cc06f01c20e4495a835f214e1ba443f87d30892110a070c32b057615fc1ce91df01c203e4229861b19560e742bf91370e961ba439893f501f903e65358cab18f60cb41ce857f0e960d64374873101f203f68fa901281c30e748ef80e1077612541ce91df09e1038615d84a51791022607080890afe06f40f2826306c9038604482c901c24e441c8922f06c9038604482c902ca038407e80dd04aa04fc09c80a901cd0b2604482cb05b60b241b242db8112075c165c08905b603f615d8c270e961ce2044c0fd05762f241c8808905964bcc59342cb81fa0b2c55f40fd811212e407e43658df2333400140fd81120aec07e8af107220a3c56692f3155d03f604480fd06560e441db92f3245e2d0c1c2907b169d0cae0b2880b01c103f607e947a847708ec129883281fb03f404483eb06a6102c34a835f065e0e5c7bc42df847e27fc879822302a201d40c940fd811203f41f5408981122afc51282cb28360aec5e48fd3164d0b2e1958b9e811302244fb853f161d0226044836505be0b2c87d806f24c64d2c5a7436581120b2c1b2934b06bd0d9687d802085bf0b2c04482df21f60f1ca33871707220edc4ff800d06f608b41e383b3032e0e14235829f06c911ae1e3853f19910f1e1db8a4d28ca296a16fc2cb05be0a3c60c87ef18110e5e343944a859702244ad90fb00de14fc5c04089857629ac57893e7078e0aec5788a6b054e0e5c15d857f07d60eec27a94031a061d2c69482cb011248d4379820f05aa44e21f5c2bb09490f1e15d8af114d631ec1e387ef19550f1e15d846b15e21d2c1f584a519ea1a1484d8fb5277a030487290e1024616cc1bc86f3078d11ae5788a6b2806340a1e4c53309050c2e1d081bf06150aee1e482bb10163502229c3970e6503a626c80e887df1b345c043c985760e7414991df17c10d7e1478c1885770f0423780e102ca0d7c1e4913707de334c15d8b1887df0f0423780e102ca0f2489b835f05262ee455f82bb8e961ba469482bb13fe1be43db901287930d7c1e0846f0e960fbc14983c916310fbe1e0874b06be11bc55f83c98afe098c0f283ee86bf0f0423780e1037e0d7c1e4934b19a50f261e0846f01c206fc1af829328350d7e1e483c108de1d2c1af8bf719460a341cb82a718ba0eec229435f87920f0423780e1037e0d7c1498baf03ba162a1afc1bf05260d7a229c4f505950f261e0846f056213c21e3c3bb0a250c9e6fe8326847f0e742bf92dd047d0736a0b8815039909f613e8bd6865700cc5f340e1804203846a0832b078e115462043c7852233aa195cceb1a820a4c5f040e1804212fc0708d091a160cac8d4886b212e0f1c57893f928f2309c3c385d51a063c1465543c7897e03846858d0900420cac334857527da2282195c387071231ec8468bc881c312fc01083c70792114c6b38b190aea1e1c2ea832b1ac2334c9d080e11e09114e229832b163615d42f384e710d5114e22985750bce21ac84b942505262f9a229c29317f10f2625f80210792114a1e5c3cb201d0f2625f83c90aea179c4359097284a0a4462543c98522317a04cc0b504ce0a6c09f8098878f12fc01083c70792115433d93a1090e) (ReplayFast.packedGroup 6 0x21c43e5866f0702029c09e8149028e02b433f831315c21b2c1d0829f058204c41238d9e8627167436483118cf62d4a17ec0492916053e165856d04c6029c008814f02220bf429b83110996130468b4311874a070c2c4847e85fb14dc176c5411905053e13180a70092044429b854115f504464ff90f302a24c2c0528499022607a40888493082a115c22d80e5063a087c0a742db8022012429b8ad68597004402480a7042e2c0c16585370e4e34e2165c537191506461d281c303210aee0a889fe83231214337886b26224274194819084c7098c008859d0a56085c3a3867f1f72107c29b8d58857319bc6b24263838601245864217814e00442ce84f083ef004415c41e583ee21aa053c04900222164405811304c6161ca4e80a703ca2adc5d28bc3179a2f148d7886b10ea427440c854b0b422e5c25e82ba83cb029c405826303ca0d9410b8d0c83cb098c053880b0596216408980bd016e035c074853503c9029e16d8263014e012405b853500fa0582053c0a718450b6e42c8113017a02dc17e4263901602dc17682db074a098c1bc80e701820adc2794263a3be0df442c8113017a202c05b83a50b120c442b780e70182035c0d7879310da1c8c14682630d9e09ba188c2fd05260a3463042db80920b6a17ec0d701cd0bb602481c305b7216408980bd016e039c06b8158859734041a08bc4857314dc5d541d1a14e1a040e8420b99de082c61541f7a13a425c0fb4217851e30aa0f2c21719c90686137839b18e9056615082b8823b0cbc14f841c814f2f141478cfe80930b7410e80a7034214dc67d8159009214ac08e8bea80930ee41c7804926160c4c13381e483430b74053853702b20a341b741598a56314208ecd5907be24ec69940a7894e095406e85530aba04fc09c80ad02b2068401a401180ae08b405382db0022047402b81c3059633ea15dc0ed01b602a4077411d85da43ec11640118562047400842a3875a075208ec2a30576047416dc2ef16190aee151839119be0c4416d82bb0a562d3215dc5890a560b6c15190b90ad2046c42c84b9072a168415d84c105f90e56417883510da1d7c2f5839486230a8c5028310873f2fcc1f18bf4872b2fac9c18bf487230d1409d43798ade15ac5f8436f8a5611d210bccdb042e338a1b2c51f042e12a21a0ccff042e33c2195c53706810bfe29b8b4a85ef14dc55542cf8a6e2f1211bc3bb046208da085c53702162a5a153c56f0ad62a5a107c20f09650a8e02b822c850f0edc17142538cd2249a117c2f70ed61d4436341c184720a1a087c3f9050a0a0487290e10c560de2008c52b0021004e008850115210046008825304de02ec15380130382043c84682ce821f0a9c0e0810f05460a9c0e084b9021f288c1478a9a802709bc12980110b3a004c087834f07b61d0c86a8371071648bc17f86f90006118428a83e4802709bc05d825300220a9c1d7819707160cac1b2834f097214545f98d65045e046c4b2809b00250d962a2851515350cae1378253002243ec69e828f17bd0a9e58b82a7051e0caa009c485071219bc009401184a600441a7818c86bf14dc2a08d1e868315045e9418d8236259405280af09320632008c25321f6004218ac01f03250c0e29b8b10849f1a2c3438b0a802721ac43980130f760a749dd824e84a70b6c13780bb06060c4418a8341038615b4105908d04a50d06846828d15790cae8468abc862b15b42a289f50386082c544431185b633ea181c2db00ae0bf629b8d3285e714dc67342df8a6e2fc20c8c191210d033e3358389019d0b6e1ca91df05970bbc00842bb8a6e351a153c54513e90a861508291051a2b02150caf3051e2ada137c26f0a6e3012137c26f05da0a82151c59d29710a8605d82a109de070c30442a1854215bc08584ee854309bc25c853718ad09be13782a6817702ec15082a3014e2ff49c882ba84df015c008826e85430b2c151811d01324e4416d828f05410b6e2958ca08547047415190fb0597047405d82cb05ba31e42918c768597047405d854514850b268c191ea823b029c08e41fd8d1612ba08ec1bd152102ee08e81fd01760b7415dc52b180d0a9e2a28a2a8177047405d82a3802215142958a4a83fb04740fe82dd051a0264150c52b175907f608e80bb0a8a291415082a324920a3450a40bb90160f042ce8747017607f40e28a4b0a4e29220fec54503f902ee1e092ab02d20d6428281c50bd2294204cc2d3216202ec089855701310a8e2a28a508543161c1c19479149d047608e80a70a0d09be2a2852b1471098e6238c5518ae085c5cd4253851a2f9208ec0a7023a08b2125c6e708c10476405811d045b0044548411da11e015c2a28011045a0474125887d10da51fa116c583062904760de852c814f42e44b280af014a029a07ec0fd023a00c20feca510ade042a0f2c13f23fd078e0c68113023209ba0f0c0b701dd075e1b49204803b007400c816282f33b3c7bb81791e79074e0e985210821074e21c8445088e3b6a0e5cf3302ea3a4a0dbcef308663b9a0d9c01b26a506969d5901082df2d6c1798b8c822b05941e441038766072a07ecbd7022a099a053c09d0aaa154c0dd81b906de036413380a7020501be924806e81c30a3459a4089984e2bc40198cf480df01bc25c808880df01bc5c682bb00de342407e808980de2a7c29f8d5a80df))))) (q (q (q (ReplayFast.packedGroup 6 0x4b60068ca30af604b465085970b520b3c0d0412d85be293c16582db034e0b7c52782cb025a31f465382ed80863272096c2df149e325c1c78509025a302c2328c6c85bf0034651857b037e31f41c78fdd05be16ac3ec8c970b2e302c6508465100231b216fc00d194606fc63e83b321f6323c16d8bb10e82329c19f82cf19410b6e006917119450b3e0068ca30af6165c7ee85a685970034651857b05962b6c0d08fdd239e070e0e18ca085970034651857b193a1f4416e8c870a4a3282163c00d149e06fc19e8ca30b2e15e40498561001a328c2bc859721622ec41c09317271e1f9a0d0cc9d0e8a0684650800d194615e48e78c9d09ba14ec64341a1876616540cb880b0342323a160cca70d92327215bc5c921d10ad605a945b07320a9a157c74517d21d0a156c1bf00590a9e118946121950a96152800d1a16165c2bd92fa854b341c2938d008513142c325426f86ce4902134c57b2725098e9e890df1e0a304a127c43b02c109360068baf17f246bc5f6423b84762b5c3648adc84771b2c2ed42338cda0fb20d2c00d0cfe0692116c00d155d082e7af8f2f03563e9a0fbc40d27150716006942a8113003404441c38a4e32720a7c14f1755068635d8c968323149c67f415f87764b349d28375055a211c1bb4153801a149c6ae410ba7c21c8a05dd4bd0cd619a45ee40ab8cd619a45e0401199ea00360c880bb001a042c0fb81c50386015c0558011049a279a055c10b0176423c0c8800d03ee07140e1815301560fa45118293047502ae08581f70386071400689f3021607dc0e2800d02a6070c0c8823301560e9c8d7886b212e437c4fc41538156054c0af81a10176042c847800d03ee071451b828d14410686006810b03ee07148d786cf10d621c484b87cb2016082a0afc0bb0216423c00681f7038a0bec51a4153821602ec847800d03ee07140e183c102be0a344f240ab8176042c8478153032200340fb81c50782068454e8a2907d202aa0fbc1f70a8a0034a4041fd83fa08b20ddc367037509361f48a4a848331bc4ad8b4681271c5c049410b8a8a042a11dc9f907d22a6a119c9f107d22a22085c15303ee0034153810b290d08b661486851841085e07f81208417064405d8a3910b24aac08287c1145907de87d80ba83d3189c19141cb883606be03980e6834f202c1fa41a194de070c4fd41918a020034548415f93c6070c50c4153901602ee006822c8023004405d89e6815b093c0568ace822316145eb410f8dce1132006c00d0b3a043c088811d8e860f62088d2490019043e006810f013242c484684552492423c2b48111023a147c2c481a105e60b1c1058cf8823b2b445798af509762baa088c00d016a42c42b4908f24921154846810f02a604740af8191034e09346a982b70221069e6268c6118aa1c2426441919886351469b8d31080646ba0afc26f191e093464b411d823a057c26784b10182039a0afc291188a30f42868c3a82a7003405a8399033e041485885692492423404c810f02a62b6c3978b1c82a7003422a809902a504462b783a50b12065c1bf84b10b4209a441788350ede21b43af93c5056a4c5a087c10f0222057c0d3851f0b12065c0069249211a1154858856903220bcc0d7848b289a21ac4088409095106be2678c2b184619a4a26886b10e6203423d8c20834f04440af849e832331cc5688c7f18fa31dc1378c750cd216240cb84cf08c61024120881282bf04440e18303001a11540e181538522182208ec29104dd044604c800c821f423c00640d38f86072a064c38b0191033e2b9929a814f45c40d3404982a60a92009c26f181100461588012801b012429b80111756029c2ce8bef001a2fc487d867b17ba19a433f92ea801b01240538011001a0caa056c24f0b79023e15780d280eb0c540ca40498022029c03a835306920ca4067800d009214dc59f838505ee2e1417f8197243e1b2c1d5829f17fd01d605390fb0022033c006867b0cfe064c03a85371abe3274a5e86cb0a5640246ab832f029203d203ac0a7019e064c091838f23260044006859d0e860644430812d023a0bfa006c38f21f61c5c4ff930b21e607a41fa811102260294056807506920d4c0c583cf001a0dec11d80d7021e116c03d8627062d01d64ff811321e602b40f4823f032601d403b845b04460c5c04792a30fc5033e0538537019e0d4c0af40cf8022012405390fb06be06bc29b82ed071e464c2a080ce835f0d7c05390fb13fe4c2c089859d051e14dc0d78541186106be06b828883230a3c13740cf82c252140c892ed0b120b1c0678c2c8323058457b85151589057e2a08b64829f0e242428769191504c669b853b1a25029e09882cf0262029c008859d029e1c740af866f0cfe1344188415f8262029c179414f8262122c0a78131014e044493b414f8022029c098814f0b3a085c33d874d01e219fc268907c829f33a42938ce681e319bc078413182be04c40a781f70e4e0b7a0afc131009208ca098c2cb0022053c09881910ada0e041d281c30b120ce498b87e70fd6427440c81af0b4203040af4191838616240c88537193d06460c8828d080a044c08c826f097a035c07641318596012416d82fd090a21c43e582f70262098c36590b3031e11dc5704263829e004433f82cb05fa19bc05383128263004402482630596053c16d82fd090a) (ReplayFast.packedGroup 6 0x22243ec81691a9104c669b81310a7e0082098c2df02623204096413182be04c407b8d3c82630b7c2bd91cf09ba04c20afc2df19da057c9c883bd160e351469b857328524bd465f415f9a7a149c69b40f78a4e14cc54a80f716220b6c8df84dd0a5e347a07bc533096e00ec8b884e3261643cc4ff812d02a2044c19c852701ee1fcc0c580f521662e0a07bc3390a022fbc3f9828d01ea057c62a403b8076149c6af403b896e138c01d9171078204b4980867b0cfe149c36583391a6e2fbc05d80f7201203d41a58b8289c7320402b8020896f149c16d44a7865a14a4447917118aa0a345f7432d8a520b6a15bc06f095104662758120820f030c03780670e9204641cb8695043a423c08342a387ea09f614884ae823301bc3a480dd00de019c0cd8119016e039a131c3b904571d0c358421d843a08aa083c4df020e4192115c4b905220df210ec28f05260bca0e6c8370915072682486a9208d050e147835e8233133c33d84df20c2041e26384cd093d019e033810681fb4aac44780d117ae050c07e827d01aa16042aa84eb006a4674018819300a60d5c113928d056e1472083c10725ca0464977819b894e154c858411981860a4c670410781860a44670406780ce030c083828f022345c45df41078522019a067c0d10b3215ec0a8811904ce183a066c6ab20c5024e02880ee80cf030c0334069a1e61d12033c067111e308c033888f052645c45cd406780ce01a414a802080d301a429380cd2556019c4479171037a00ac04982931729024e049848f05262e4a049c293174500ae0de857b0b321c5c40593bf012600ac87940cd911e45c41498b9c80d301a4955888f0a4e3092034c88f0b32303403481b9018230841518295183d01a6034888f00ce28bc0de8529184901a6033888f145e2ff40838c0d065a04d406782a480cf0874033888f00d20b7461f4069911e13c4292822b1859019e06890a1111e019c0618c0d052601a45ca4067911e1a5403380cd05ba3122066c88f0d2a019c0618c21075a4284131887d10da20e462785790fa214bc6174067875a019c08885850d19019e23185910d0a130c1d684f10ae205940d494250526075444080c10eba2f5c25b8067039a138c0cd8de703921e0406641cd81a2223c0348b9c82231a1426183ad09e2223c0e681111849073623185910ae207342718c1d09ba3952278c88f188e223c27890a1182a0eb42978c5117ae0a5406081d5187913c6278888f186113c6850888f0b3213740ff87d1187a30542bc85ad075a1d1434680c103aa311a277c06f0755139e05d8bf08993041406742e18bfa0b82235c5c12829060e2ad8b0682ff149c235417b81f23de20bcc17902fe3ac40bd8e9882ff05fc0c18f348187488c06184c180de1d0a1f2c7470cfe13447dc433d811200841fc833900ae0f92044c16509920224955833d09ce1052044c33d080a0cec1ee8165098213240c381dd0111139e293844c89af01bc3a644d386820d7c149831687b3124c9658c8485af0b5c2dc86a50d5a41a21b4c2fb0cd20bfa176c36927b5083e335837c834f0eec379820e82d3315423280f4825b0f640968adb02d2329c0d086d918f906860b48ca7025a2b6c1ec83bf2492069c605416982d232841ec812d15b6030c1768c7c82d332740968adb2556134c0d0871d07b2030c33f816906b21b2480844d38e3a0f640968adb01861d12006c00d27a90e5e006839682df00340b740e1801a0382037c00d00dd008600680208053003401444d1801a4eaa267c00d2741132e00693c28993003489b44c1801a4eba25fc00d276512ee0068a24897300345cf44b3801a2b32258c00d147512be0068c5e895300346b344a5801a350a24fc00d1a5d12660068c18892b003465e4493801a32d2245c00d1955121e0068cd488ff003468e4477801a34d223ac00d161d11ae0068a9288a70034664444d801a33f2224c00d18a5110e0068d5c88770034691441d801a34ea20ac00d1a0510460068d60881b00346b141c9801a0722205c00d160910260068ad8880b00345784403801a2c621fcc00d14d50fd60068d0a87e7003467543ef801a34221f6c00d175d0fae0068c8c87cb003452643df801a326a1eec00d18f50f660068ca287a7003465243c9801a2a7a1e3c00d15410ebe0068bb8875700345fc439b801a2afa1cac00d17cd0e060068be086fb00345e4437b801a2fda1bcc00d17d90dde0068a0c86eb00345c3436f801a2d0a1b2c00d16690d7e0068b26868300345ad433f801a2e3a195c00d17010c760068b72862f00345c64315801a3542189c00d1a9d0c460068cc4860700345be42ff801a310217ec00d18b10bee0068c5c85ef003462542f3801a309a16fc00d1a810b6e0068d5a859f003466942cb801a2a2a163c00d16110b060068c9483a3003458d41c3801a3462096c00d025a328c2bd90b1038631f487d81d10e820b0433d806b0cfe3eb20e8c00d1946070c63e8fdd0af614242d58c971816165c065868b19422e645a2895b18d9070e0068ca30af642c45d881a1149e0e040e180bf18d9070e0e881c3194107461d981a1149e04b464e833d21920b1c65341c3801a070c6058ca30af642c45d8838107660684527812d0b1e1e6444181d11689070e0068ca30af642c40d3c28d176106860e1800d194615ec2cb82cb0b51)) (q (ReplayFast.packedGroup 6 0x42c496785550aa650ba09ac573089104be15882f306721c74a14849901c202a61a580a882574bd4224947709310476037811c80930124096407589ba01d2091c38307120df206cc59b026a06e2065c59b01b24f1a017c2b7005e04ac16780cb0792123c16d402f825a032c1e48123005e0fbc0df8403037a0cb4208402f824604b403780cb079200bc0a74123825a048c037812f029f098c201412f81960f24095934b059d048e15b83ef02560b3c06583c910521f9c84b8e710625032e0658123025a0d4418b4123825e048c17d80cb0652053c1f7828d06f5048e09582cf053e048a097c0cb06a60c5a091c0cb065204ac1678183082250dc09582cf024604bc12a8402830701bc182878708060adc09582cf07de1cfc16d414f856e04ac16780b50732067c26482da8197060c0a781830196104409582cf031a0dec86c831307721194201418d82560b3c065841103060adc11290fb0261060e0c6806f0e920fbc34a800d03050636065841107de163409582cf0dde4b3c43e886d056e11541bd81b1044a04b402b8130819704ac16780cb05f61e1c201818d025a4a640d8c2b7235e0b6a0a7c28705f5032e0a780c117ae100c0658312829f0994006806f04ca1a540a7840327220fbc3a4818387960f820a7c06f20da04ec1f78749079504ee03792f08257060c09583b505c504ae037812b03060fbc0a78403037e0f2409d812d067202a20a7c3ef255603dc208402fa1f600ba095c14f036204b40c182b707de0ce409541b1830604ec1e4806f0361060e0a78217079207dc0c183ee83ef07dc1e4821786960c5a0fbc14f07de01bc20181bf0361053e037814e836312a40a783ef0112060c20183a521920b6a0c1d2ab094e10420a7c743100104ce1a98194819b023434f80cc824f1714a73411995622e0c0fb8b9080931b2c78b4039829e09d444780390dc243ec4ad804903060464093938b0e6e2aa2093c38710fa21b48d48133164904660c1895b04ea0edc8bc888f0232049c5594119876e0e3c01c90ef061213d413a840f015e0294187857b17d24bd487d86bd0b2e1bcc08c846d0d1e4f32093c039076e43bc18792f521f6008413a9179024e14cc69f41278dc24e2c4418799076616544378285018206c40ea81271a99060e13a83b721f6256c0a79179111e00e4370813117220e1c36585750e4621ac84b938b1561053e35e83b704ea45e417482410d7a43ec97a895b009200840a786bd04ea04b444780390dc24e2c0c1414f90fa21b429f814e80eb0c2c03a80ec83071cdc56a415386de0cec1bb4039830601bc01c815306920f1c29f84428307054c1a4818321f600820c1c3b722f200e40a983470a7e2e1205dc57900dd00e610b82750a12054c447871d068e0d2435e8049081e43ec157857b0cf602bc01080bb025a04c41c386cb0aea09f40c18039047109f633f91b704f908e6098871d0cde473c1cf40bb82a60d2487d8021068e012411c853f017508e611c86cb070e09d4284871d02a60abc08290fb068e012433d821707a20ca435e83bb011a1c84373886b10e2425c3e582c3053a0d8427a90df081e02bc052857b21f603b406b846d16f619fc2cb8e6d282109f67d681711ec508e613a8153047221ac84b834921f6008444786bd04fa14fc56b427d869243ec01086bd214a14fc64942398d7a09d410b8153068e012487d871d00d619ec04686e70e0646ac390859707122eb210bc153069209d426d850909ba00042d185a507a21c7435e840f055e029405780e5060e08e423682170acd09d60a98347069243ec0d2c0210a7e0caa0cdc53f06f1054e1dd90ee8297052c0a98b2b16ed054e33586691649052e0988b290cde2e4209fc3bb064d04e630c8274820f34543368bda81d30b7c281869d0d4241ba06ec3dd07ea1134247848a818b3214365924681531d1c0d24061818602a410e809905a602d406281bd27c6045c0738061053503160618099211e00840378749067a06941ac92ab022902a60a980e901520374083819b072a509443e886d107203141c040e98152030c0cd837c8153030c06e815307d209540838293082a02a41fc80e90296122a074c153018608943ac83f300ae0f72054d125027e04e4245822507e602a40744153818601bc1fa827d00de0fa40a9840c888b0a4c1d5430b89ba03ba0a6c645029a192a17ccb7f05f22ac20dbc1b7088e11142168ee885ef0bcc17b84af096612641c18593061506de0db844b086a40f21f0c6950e923ed20feceb302ea3d2a056c0ad037e07f20c0c59528f1034e3e180d3030205ac74d43bd84fe336a1d8c0f71a490b9600692be85bf41e483886a720c9093e13391d683232d545ab8b5d154a040c59741699f72419c839824f2075057e26291ce805f0b7c017816902be06fc7ee86d11a0900be0b481bf02be00bc4708b8902d206fc0af802f11c206442bd82df8a7e0b6a0c8d2d7062d00be1f7802f1a0905a60df81690a7e33fa0b4c165035213047ee86bd02d201c40ae416982d2057c26087410d7a03d40928fdd17d20b5403884611aca1be46ab86c91ecd05a626087410d7a03d40928fdd02d20f842e4941302620cd47aa917105ca19ec2038f5708e63d4a0b4cfdd17d2103c00f80ec82bf06fc098815f098206443a085271abe45c41d88bee82bf06fc2948cff0716) (ReplayFast.packedGroup 6 0x107484681bd004206fc2054175892a0ccc1d090c908ed02a61f586cb066602a20a2c48f08ed02a61cc90b1016a15a4251409982e605ac04c81f10639026604c840b02f61c741e083eb0672051401080a9063905163658339016a0e0c0df85c70e361fa42b487c910da051457e810502e9026604c92ab004211dc294841c82f70e941d1840b00c20bfa0bacbfb058905ce0b59249094905ae0b58bdf0a4e2f720b5c38100e213741208bdc81f303e40bd8eb302e63d2a099ceab02ea3d1a050caab04fe2b5c1508ae1053e0eb458880a116260a6c55d866b053a2bb41c2823b21820cbc37487cb0fa60c04161816b020a04cc4f942a196220a6c55d829d15da00e415040a196220a6c55d829d15da0284150c28f159509fe588847515560a74576926315960a3c13f429d96220a6c1498aba853745c423a427fa2e22aea13ec4cf284509d625f834084c749243a2425584aa3e440f08f8484ab085c1298f808103108c040408588460212001c4410005094e21f800284a3131c00142418a76000a11cc43d000508be2238002845b14c40014225886e000a10dc4350005085e2198002841b10c400141fd885a000a0fbc42b00050796214800283c3109c00141d9884a000a0e9c44b000503665eb80d882c305840fe41c78aea094a067c113019d04e603281388143028403740bb817652c20e1c28f052630920abc439000504fe0ab80db041a04fa070c0e106bd070617b84b082b30a840ac8ac283730a4c1488b1e836f14f400141b18b220b1a0d0c6850605065e3428b7882bb0ba437c80c302ca05740928f6921f615ec85882e90df2030c0b2815d0e8219ec09286e9066a086c0468f5b00d60d340a5418d804202dc207418381ae0a12080c5cd030503fe07f810101a5060e0018643083208ba069c18f01a505f6246846d012e039a0b0c18502e23a920a7c63b000505360a68106825f05d42a88f5c822301bc3a083da820f074c22f800281fb1334001406380c612ba075c1e1080d031622e81b70005019e03b921680c3223c022c061005d00ae117800280530fc400140278a8e000e00190fb0052000c670880b19ca015c63886cb01fa2ba40b084db19b6337433f91af03ca3e82001c029000605840618026800700a400180278056338a001c02b008a45c45ec80c315fe344c00183b5007245e461b80271a55000e01580451fba000a022c02f005700ac688802919c2030c959816100ce00ac0148ce1008a498c5b44067a5ca09fc0e14045805632140148ce1018605846888067008a21ac43887cb00de491c062838701d609d41ec81df0a8619ec09740eb8052338484b80c3256642a497240678cd2060a022c02b15fa060a015c02b020e030c0b08067008a04bc8b8867a8057053c08380c302c201142bd90b9004200ac57b811110da03aa015d171029e041c015857b21720084061816117d2019c022867b02fa21b40758afb15721b247d6828f05aa422456240eba696071c075417d890a1c7c3648bd2829f041c061816100ce01148b8867b1a4204bc29f84e2825f19fc45f8fac822300ac38f86c91a1d041e0148cd900ce33940228cdb005245c45df848510e6203443580fd15d2065c2ba8593098611ec66e40fd805204ba033c06700521d0407e812f02c103f601480670e82336407e8c1d025e0ef457440fd80ce00a43a08cd9077e2ba466e818d2561011603380450e8200a466c866d022101168b8804480cf45c407e92d500ce05840148fb50d0a18fc2848cda81fb019c0b091710cf63ec4022c1070cd219ac5e7402b8ae615d4687402980560a4c0a7804509c645c40158029174e0dfc8678bd0808b00ac149814f22e214fc5e9402b8052053c01584db0262346c23183b10b2e03f457f864d0042347c2b880450fce13e464081a081fb0ec40a780290782223c955863f0d2a03ac07e8a7906623de40de835881fb053c1e080fc80570ec40a783c104a100a6014816100ce0ec2014c161029e0b740158028829f00bc0a7829125ca115414992ee829f053c037924702c20e9c1e0833d219211fa0a7c06f00520f040a781bd07c900a60b0802901d64aac1e0814f0e8a1ec20a7d2470876010c23f402982c200a40d8817d037245c40a7828d03b215cc5e9414f911e28c416e814e8373223c61c828d22e22f6a0bec02903620584447917102fa30e41468bda82fb0dfc3748333074e1b2c33e8e6f0a9205f4948402982c200a4539853f08fd00a616e80288363058403381b109c606820d8c16100ce06c40de83b0836314fc64141a992261c343819074831b165c0d48161022233742b8857b1d7a336c671874508c619b487980450136201c493418380de491a0a7cc310a4e30ca097c06719c5034e069802081d7124c0758ca9025e32da075d0fb195e124c65b806702c22b7c0a78741197215d43349171176a0e2407588a0829f142460790fb195e019c56f827f1961000e0388002825f0a4c8b88bb4825711b432d81c080071be4918800282170d040df822c80c71b2c1c3871d056204ac17980630672053c24c812f05ba04d408582fc829f4aac17e8527089104be3a3849906b21ba435c412b818612cc0d48063025612c429f844880c712cc2ca838705e60ce403184b1037e0034848406385e6165409a90f12852018c097886b09320bf425c90970292))) (q (q (ReplayFast.packedGroup 6 0x170c01b8f871ed63dcc124849b23163e2201bc063000a087c2fd85f90bea170c01b8fc91fd200f40c28015231640ca01bc0050c82170489085fb0bf2018c02d818500ca001403b8f4f0356001403b8037000e4a3432084c123ae09040504065807a4c9422c4063800e0014946821f0bf617e42fa85c31d723b1476e8e8704920194209918b1dbd00de2fc8ee5006e001c002821f0bf617e43208feb1f96092424d90390146415a01bc5f90bea40da002c0050bf2018c76b86410bea17ec06090191f8a00f422c87a30d2e4a8443d901a800b19042fb85f50bf217ec03180c10bbe036c75c8ee11dba09240788ead01e601b43d7912b2646456c0f38e95006e0ac48db80051d4205c40c6406d80da0fdc13d826520ae3b7a002c61f00da0d6417482030f5e1ecc895878f2646456c74a8037000a46dc750817124a103ce2fc806301b617dc770834b0b921c0c77140f18bea17e403180db1dba1904017869f10f63b7a06dc6410435030610f8fe504363b12031c641000617ec2fa85f70bbe018c75d8eef1dd6026e02580f280c719040f040078bf6026c2fc80f1000e087c2fa85f70c82177c060806301b63bd4079c45909ee1ea43fb800907f9036e00180c18176408c76c8fe708b209243d187a90d2e0c9495090250c9e3ca40cc80f30c3a06dc8149107025d02ee05d8ed90436405205dc00303c23b9a051d28d043e21ec142406380063bda004c6410052026c2fa85f70b82028c03180bb018203dc00480db022100262fa809b0c8217041c9800920ae419434f811081ef018c1a685f70bea02ec3a240db8cda19a45f840638c8217d404d80c100c604a4037846f01ee11e426780b501b5018e2fd809b0182001c0518641005217e42fa85f702b603dc03184790cd219b406d81c302ba071c05a8bf0838f06740b341c3993e49245d5415d85c60af40fb8e9682b7030432081298b820f32060c641005211bc2fa85c101824a3409484df22424abc0128019049e02840e7815b0356000c751415b80063a2a096c5a5051504a6320846f061a028c01486690cda04a2060c0a30c8200a410f85f50bee0304336812d00de49241218167178a0d9c1b590e105220a0c5cd412d814611bc060866d0cd219040148129825245c45f841298c82137a060c5f50c820302088c3cd01ef40fc0fb8ef481b73a0c0fb8f148183000c0f08eea8147028c1a580f70c82009a051c641005211bc665802f0bea1724374808d22e20c3410a409b8bf217d432085c1097a0304051813101b611cc1e6809a81b719042fc80db045e07f476b40fd8bf6088a06dc6410b8212f41e640c1897a17e42fa849d0c82094407e80c1093e12f403840c18c82094407e849f0bea17042e286f501821aac04640c18dce00ea051c4bd0bf217d424e409b813607641068edc8137406411c8eea807715ec858803b01ea030487c80c30136028c08880db09c61af437c867b02b60e241f18421011a0bac0ae812882232f945ef8abd17ea454c0e340a38af647e48588243014604442fe86790ba6086206dc03b0182030c07a857b216219ec09680db12b61be40ad83e3011a0a3c1fd412d8af642c401d80f50cf603048fc81050186422401c83290df2056c1c483e3025a023437482d482b734fc1198cd0825b1be41f18421083e023494882eb025304a466140db955a2dc45a08b8b16660e140c040c181ea036c01d857b21622f1c674866d025a2bbc06090f3085e0752060c0db025a2bbc1d9803b01ea33a406080ed0076036c2bd90b1178e03d4674866d025a2bbc679868503aa0e744ff828f184a13740aa815b038507560ed82a4838715ec14b802b058a21ec780415b81b615ec8588bc7007633cc07a812d051e30945ac86850c36447c142820702a2056c0b08a68825b00ec06d857b21622f1c03081c2818303040ea8cf281eb136c40590fb2395036e1e080db09b6202c8e540db80760a4c01d857b074e036c8588be503aa030407684dd04822faa06dc03b0af642c41498bde8077355c29f8a9b01b635946ab857309c604b4878886b212e19fc367857b2162352c1b18e7118b603d403092f5162e34143a2930100764b9a06dc80b153615ec85884e31aae20c468290f313fe05445f9828d18b6036c07684dd04810bde380845681d701cc22b80c50bf203aa023c593008d073e75881d30006086c7d28f87039e3e4a171cf3f057a410216fd0f30cf50b7616e81d9041a3b9216ecef10472407a031c06320823bdc0fb90268573406c10d8ede807704c401d82b917e50b6e16d821703a63baa16dcefb0436411216acc690a4e319a169c0f50bde33043358bb684a70b4c76e82531df50b4e00181d320590b3e1628eeb03c23b72162c00304364062161c29b205903c600393e900963b62031c063203a083477040638472018a055c2a501562f2c33580f1026105ee0bd8eae834f069c07142b7a57203ba150c5530aaa467c28b429d843a00ba14dc25303c24112092c1d1024a121a13fd0fb016a124212acef903ee410a07bc02f031a0084017880b14da136c2bb874501ee4b5c54d423b84620eec7a88538813302641f94119823204b20f8ceff04a63b920bdc2531d5905d6325825482e702540b940639dde076477b401380c6004a0b9c48908d902a62df80ec813305ac0b98099092a02a40ba84770a4e) (ReplayFast.packedGroup 6 0x10c1ba4011844601147bf900d1daa3f0c7f1810b00be0192007c011211e004402b80110bf601148a181fb003600641e180b309b2039c89380e3050e01bc26b800e802301bc97880990c6e01bc26784d704fa02fc7f78f0708ce022415283f306fa15d42428873101a215c008802f08fa130c01f80150d5d0266017806f047a04ec26b8099015e0d0419f8669090102be09d927d047a026426b802f008a01bc0238033056a15d433480131fde0a44136840504220f72052c06f0b764872051c0b72269011e01980a307060114037802f0e92011c10e8695072e05bc14884b3026a228433086a906d202e417281ed0442132c8074047814600bc1498047008a029422a839a814b028c0178293008e00cc0528455072902961c1806f214a21f443691a908aa02944b2824c814b115405b8380814711340238011006615cc0228405091639c4a14887d07ba21b484681230ed1011e02380af07f10276037874909a60e6405a908f01420a9c807404780660e0c051804500de00bc14882930382029443e888310da1e6402381b50cc20272023c04509760e6c02383ae8147004416580330706011405140bf80de19ec267900c815f14fc22640819e0e4184106904c806701bc02281d1054a0c5404080af078e06fc019802f024a0422019c06f054a0c54040804503a202bc1e381bf006612bc0ee833e815f01bc8468445005d0206037804503a20a9404081bf078e00bc14983ab08aa0a8a040c06f07a6020418a82a5015e00bc0e290cc815f01bc18a804503a202bc03782a5017e0f1c22a84ef052600ba05fc06f07a6020402281d1054a059419b83c51ec200b2057c033095d029601794250399024674d8177026501ee111822900a64c32030c185031204ca028c83b04be17fc7de40018122000497a84d68003165c0588149031e44b40a48051015e02448598597016216948508001014a064c015834900c202fc011801900e645c401b83bb025601ea01bc695018e053c01b40c782b21a541058241032e2e0a05fd1210de61d140eb81672492186a048c6d102920244057c64b069600140574091805e053c03780a520e60e442684061861e4f0202dc1d3000640c2028c0bf0b5a02fc052814900de00bc07780ed01220184028805b079a01cc31281a709a205a2028c50f00a2474c8ca90e101d102be05781e90c8502fe0a480bf03260d2415091cf09ad030e11781fd02ae3b5a05fc149223a02fc191834902be1d2a060c625079902fe37983cc815f192c00290e8814b02bc05280bf0cfe1d040578597016206b405f867f029242cc92492a3215e12b434790a1005644741738285018200de17c8fd1006d03060dc8190817f3204057c0a500de19fc9618746814b029403783910cfd016e16e805a814b0c641a2867f0af23af2051c011062202fc163407b827e1394104807a814302d41cc854304c20acc0cf409f846212ac140409d92061c92007c67f09a2003a045c33707d90186955808b028201841a581e2813703bc05780ed031e03ac0a8408b822a05fc241406181420a5403080a10b3215ec0678867034602bc052809d037501860508061004209a408b811f037a099c01d80ed09ba08b2040c37f070e0fd2030c081018602d4030808b16422cbc1478b5c8117018404080b5037202bc04d809f01860d5405280df0af61664010808b23ae093c08684d51fa203e2045c08b0a6600ea040c04521e645c404080210186028c95580c08147219c2bd85990c1e035417a8367018e03bc26e8055039605d2040c0210186020405080a321e603bc26e80d9255608b401d40d9804203061aa80c08147028405780a501be030c04f835500c215ec2cc802101c21a541f380a305b2036c07c869f1fa1028e061802101420f9c1ce89ff06aa15ec8eb80ed01b203ec26e86f92812192c14b810f01463b4c0fb8ffe81b702bc06d826681c3028405780c3013e0d54040802101830f9c06040db821a123406d40df8af60dcc1b680c70345036e0bc8ecf003e05b47ab40c18cf61d140a5900c81473b2c7fc82251ff50286040809b81360184070409b81860d02040d171008901b632580050c85018e01e808080bb0a6c16182172031016e12a902a8097413c0f09038800f009c01040058c82012c88e86410bee17e4003800500b600142fc864100ba3b2c0f08ecc80bb19042fb85f90e22001a007c00f1e19016e001821b0e223fe2025c00501f900de74680031e59005e04b80910941003e81d81f720a10026004821b0006407a004cef103c23b92003c0071dc2078477740078436000c80e4005800e016c01b8005043e17ec2fa85f70c824abc00485c50bbe000c75f8ec71d463c0c02584f707fa1fc434b813901be017478082e910f20232003c05b006e001410f85f70c82177c031800700961e943d187a90f121fdc00194b7255e002428083fd09ee06dc7648ea723b609ac0078016800f001c036805b00c600dc00285fb0bee190494680031d8613dc9578e9d23ae06ac050406d800e001494680e70c8202dc26f4063806e190400180370bf617dc2ef8ea901363ad202dc0370c82000c01b8007000a4a342fd85f50bee177c7428e8b01363a3a01bc063000e0014946821f0bf617e42fa8641006e3c847958f251e3a017c032816d255e3c6a01bc063000a087c2fd85f90bea)) (q (ReplayFast.packedGroup 6 0xcc00581f903ea013c02980e704de00c404f81b2806b094c11380810295002e01a800b031d00d6011809d0082062c883807706a244748908245044e1704030813d0a224a8c01a81fb009e018a01ac1ef010600d40738097000a06a2005c09d03260d4400585c10c66089c029802d03f5002e04e800b2241008e15b81068017064c1a983510652041404e8023003201e411381df00163f5c129841900c200ec016823f03f601ac05582d30b860dfc14f846d057e159c3e684e1101e012414984e702d61b3405240498262012410a80a5805215c427f40a185b61aa434f904704363bf204ec0890025026615d90f2800b04b4002407180e2001203ac075000902468d58004811b138c002408b86160012044c31f000902168498004810309dc002407f83fe001203ec0d1000901be7ee800480cb475c002406390ce0012030c5970009017e2cc800480af1d04002405189ba0012025c4db0009011e2d68004808b16a400240438b4e001201fc5a5000900f62d18004807715ec00240398aee0012019c61b249216ea017c65702f900b68b88004805700ec002401b800a03d40104017800a136c07780ed018a02c408380730b2e125c90b82d6802b00142b185590abe15942d484dd0259004e22d802a801b018400681870121003609980611d3d001600a801b00de0034009802f008a01bc00281d1002e12940818314800b001400bd0fb0029001600a8005005e00b40538033070e060400b8145092900ce006802d005e0fac08182c0805b0114006802f0812102c1c381b128f10056006802f00de00b400a8291002500560168015000900b6002801702ca0e6405a819f21621564023854300a608ea00ac033008a10141cc800d07ba0e1c2ca802f05e651e48ef83f2802318ac007c1af22410036008800d02de005400281ed016a003a00ac011002a0d0c0234015802200340b74011800a0e4c037822b06e2004412d813b05a23c42008c0b50009003e02b8005072601bc12f82ed05c2167a006c005001e08dc023400580de003400282a500360052002c06f000a0c1400a4005802200140068341002e01148ef836b00ae0054091800d080a004403780dd089a11a42b9835c80230034017806f099e43ec10782a4801f0edc008400580de19ec0068005005e0114152840507e61d240918575001e41ba00ac29d005a00bc1478015027500b60cd8016801b0f0400b802f008a011c269821d052608141cd81bf03ba022c0064017802e0084847802f002e12ec016829307f1005e0168005008a01bc01c9237017a15f405b908f10b201f4089803d01ce035ca109057232a134c0fd8017064100f601c9237005a00f201cc02d000a00bc0378039007e133c33d84d720f21a8c837403f807200b4846803d800a00bc03784d709a219fc83986a3210500e6002806f007211541cc80b509f64e1c26f80510c56116a01cc02d005e134c10e802d000a4c4c023402da1f60084037802d02360abc969402d80de43ec010811d0cf6133c33f84d125d10046037822a801f1a8c4504005800a003c0234005800a004410f813a801f00440028205001e256c008c06f0e860014313921d241600b42d780050c4e0044016920b00da44ec90e803d005e050c01c80c907161f64109403980de0d6c01c8012807b00bc1eb83d502a602fc80684d90d564012016c0050c4e05bc322826109a500460028011005a00e4102845509a500b600892f5001f0014905802f001e0872008c4c1008e001443085090425003e0378399016a423c248400d8066048c022837d005a0e6a002c06f001a00140078015071e00f4110827f002243ec017803f0aea0a3c1c0403fa1f60d4c010853f00de43ec33d84cf069a0d1c194803f0e3e21ac43887cb05520f7c1bc84531cd60e1c96f83a8807f00bc365828f07d900f687d802f00de0cfc18e80a50cd200f41a781a4807b01bc19f802f06de50cc3658fad1e0606140a1811d06ed00560378365069a004a008c02f00de13bc14784ae801f001414e800d002a17d41cc80b5001e004200ac399016a097c007c279033d0016006806f001e0054110800501724df415a838d008d0016017806f000a13bc00d82930549006e2608508800b0054006800509820ca400d84bb10c20d2c023401b8a1201141cd8123055a0df2002c00d002a0884002800f005e19ac2608fb11fbe091c78c8f071fde099400d86430c42189414280e50101006e01e805f00de018c3b2876322561a5c1fb8201209a16c430e847103d6023481b82b1238a06143de907c802b003419480150982142404e400f865201bc2fa800f002a0284178809d21da196497b4015834200ba007c5f500de003c87686770cb24bdc00d400f80de003ca298046801f21a4a2d400d801e0054111800b0276003401f825904ae07bc073804701ae0aac2e7403f80de5004a0c8659003711a4023400d8276011c174800f268601bc3a480150446006c12c927d03de03bc0738013265a4a3401f8089001a3fcc785904f00960b24042403fa01e09b47f1401b801e01bc235867b00fe0a2200ac00f002a006c84780a4803701bc56980570cf5005600785f500de004433d846b00fe191a008c06f05e208d4139400f801e088c008923306be00bc147908906c900460078223068201bc19f84d700220cf413a83190656) (q (ReplayFast.packedGroup 5 0x3bf2008c05100960272006c001009600da003c0510096003c1ff80050022001c0198013001a1a8c00a401380963ef492480868023014412986a90009003e00290e1001e004400980010096006401b906e80330014351800521c2003c00880130b82014483c8137001a005681c81e5209d004e354869f20e100462e0806a801f43842e0800500960144003800d001e01b402e869f0d5200540f0902e801f442c0504009800201440084005800a0004004805500c50026002804b00a21002002c009001a0014009400d800201440074009809600140008051001a059404e81cb082e0234018400580d6012c31285c100a200141ff8008800b01bc034800180a200040278061000a52dc01e8008800b000401e80048003000401f804f00a2006400480218c4a01b200cc03f000b013c028805b03e1000600081730b96013c028800500da004a002c1730b96170c0259135005e025402780e500a2097488e841900ee0a143ea80cb21d2094c01a8019000a008200cc1610d3e01bc056400d80360144013400181ca0004028806d0c4e1884312804f004a003400586510052002c142801904363a1c76284b50d7d00667938241003100a602780510016012c09880e5050a00a40f080031d1200661388c54801b013c0288041001700640f082b88003000400d80530092013c072805104a6004c00582452296055403281610d3e01bc0568034801701440278013223a012c07f825300361444069804d024200b400680d3293e0b44113814a800b0bbc00280308003014c024804f0096014402280ff00f201f42768051009e004c02585110002064c00582ef06ad01f6028804f0026012c07f856300fa1444069819305de0f3c002829880fb012c07f84ec80f31714274810080d70144036405380a2012c0038044809f012c02892b88093014414540418096014434f92b9004b012c0288025000e0b3a012c0510011001e0038057005a19ea003c0250066525c00982e7000e098c0738041223a19ec11389ff05a20b32003c64b000e0594019809d224210640468004806f00b416f403582f6074c0018f84804b00cc0364023818602ea00cc2b900063bb200ac1c90d461a7c8224005803201840a38193031e02740d78417004a008c88e8001033a00b40428015009200d40c180a3000a13a411390e1006e023a024c09d035e006400081f3059a002a01ac061004600940a3818f013a06bc0ce8015010a00b400c8401032601cc03e911d0002089c01b851b245a00d201bc3cf06ad00d688e822700c200d401b4031813a44740189121005a026411380330112052c1294031813a000488e91210b82) (ReplayFast.packedGroup 4 0xb0036000c000809b0009000e002800101da022c00f8047000627fc3a240038006000404840038012000c00080c480070004001807301d9000e001801309fa0034887841b242e1704003800300220d3c1a992f5001a1be402f8009001d004e00392f500220d4c001834f001a1be402f8009003a01dc1228067221e1704007c4070116005c24b800e8023017c97a8009001a06540c983db01f600f40b180770189003e12580108007000c004d2f500120d4c0074009802a002402b800d0c960064431802121aa004c03f84d900be05340458497021e0042009c03b002600243258019004600f40a6809300b1008e000804280430f3c03a40198026192c2fc800108ad005600686f90c4600341a4922f032a064c1c6831b002a049c32240138042113c2288012802b1af403d4013801a0bdc0764011819a0462007c0750009003600080708017000403885330055001e02b8046800b000407780070126002c00280c5016e480a005c039257100260008046800f000c00080c100450016000804300c202a2001c10700030144001887b001a000c00080510096003c1ff8005059e1a7c005400180024a3407340038022003400380510096003c1ff80050012094c34f902f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33025 : (runProg 6 (evenMask 217) (s33025,get4 s33025 0) p33025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h63 h64 h68 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7706,(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R Z4939 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u106 106),Z5512,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3884,Z7849,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z5024,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5275,Z1383,Z1383⟩,⟨Z2189,(R Z5736 u106 106),Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R Z6874 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4559 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1502 29),(R (R Z5398 u20 20) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6016 u68 68),Z2382,Z2382⟩,⟨Z3386,(R Z7444 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,Z7742,(R u65 Z23 65)⟩,⟨Z1030,(R Z4959 u106 106),Z1030,Z1030⟩,⟨(R Z1817 u103 103),(R Z5534 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6500,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4100,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1260 29),Z5049,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,(R Z5639 u120 120),Z1975,Z1975⟩,⟨Z2846,(R Z6769 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R Z509 u106 106),Z4376,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1409,(R Z5316 u20 20),Z1409,Z1409⟩,⟨Z2241,(R Z5772 u106 106),Z2241,Z2241⟩,⟨(R (R Z3180 u61 61) u64 64),Z7085,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4596 u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5427 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2459 u64 64),Z6092,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3472,(R Z7465 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7773,(R u1 Z40 1)⟩,⟨(R u24 Z1099 24),Z4979,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z1833 44),Z5554,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2670,(R Z6568 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z300,(R Z4227 u106 106),Z300,Z300⟩,⟨Z1329,(R Z5218 u120 120),Z1329,Z1329⟩,⟨Z2032,Z5678,Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z6802 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R Z4442 u106 106),Z544,Z544⟩,⟨Z1440,(R Z5346 u20 20),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5807 u120 120),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3306,Z7284,Z3306,Z3306⟩⟩,⟨⟨Z784,(R Z4655 u106 106),Z784,Z784⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6204,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,Z7520,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7811 u64 64),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z5002,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,(R Z5582 u120 120),Z1871,Z1871⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨Z343,(R Z4276 u20 20),Z343,Z343⟩,⟨Z1355,(R Z5251 u106 106),Z1355,Z1355⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2999,(R Z6845 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z563,(R Z4499 u120 120),Z563,Z563⟩,⟨(R u29 Z1473 29),(R Z5373 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z5853 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,Z7388,Z3341,Z3341⟩⟩,⟨⟨Z900,(R Z4921 u20 20),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6316 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R Z7565 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z7724,(R u1 Z7 1)⟩,⟨Z969,(R (R Z4944 u20 20) u103 103),Z969,Z969⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨Z2574,(R Z6400 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z194,Z4056,Z194,Z194⟩,⟨(R Z1199 u88 88),(R Z5030 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨Z2797,(R Z6739 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R Z480 u14 14),(R Z4339 u103 103),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1390,(R Z5287 u103 103),Z1390,Z1390⟩,⟨(R u44 Z2198 44),(R Z5743 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3061 60),(R Z6879 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4567,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1509 29),(R (R Z5404 u20 20) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6036,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R Z7449 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7746,(R u65 Z27 65)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4964,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1821,(R Z5538 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4115,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1984,Z5653,Z1984,Z1984⟩,⟨(R u24 Z2853 24),(R (R Z6779 u68 68) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z522,(R Z4391 u103 103),Z522,Z522⟩,⟨Z1413,(R (R Z5323 u20 20) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2246 44),Z5781,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3195,Z7129,Z3195,Z3195⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6120,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3495,(R Z7477 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,Z7787,(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),(R Z4984 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,(R Z5560 u103 103),Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z6588,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z318,Z4235,Z318,Z318⟩,⟨Z1337,(R Z5227 u103 103),Z1337,Z1337⟩,⟨Z2038,(R Z5688 u106 106),Z2038,Z2038⟩,⟨(R u60 Z2958 60),(R Z6815 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z548,Z4452,Z548,Z548⟩,⟨Z1445,(R Z5353 u20 20),Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7298 u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4667 u106 106),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u24 Z1620 24),Z5459,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,Z7526,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,Z7833,(R u1 Z102 1)⟩,⟨(R u24 Z1151 24),Z5006,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1886 45),Z5592,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2748,Z6676,Z2748,Z2748⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R Z4288 u20 20) u106 106),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6850 u68 68),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z568,Z4516,Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5377 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z5956 u68 68),Z2329,Z2329⟩,⟨Z3355,(R Z7397 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z906 u20 20),Z4925,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5484 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6336 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3615,Z7592,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R Z7731 u64 64),(R u1 Z13 1)⟩,⟨Z983,(R Z4950 u20 20),Z983,Z983⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1210 24),(R Z5036 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6748 u68 68),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z485 u14 14),Z4351,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1396,(R (R Z5294 u106 106) u120 120),Z1396,Z1396⟩,⟨Z2230,Z5756,Z2230,Z2230⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6951,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4574 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),(R (R Z5413 u20 20) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6060,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3460,(R Z7455 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7758 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R Z5544 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z6532 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4202,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R (R Z5204 u20 20) u120 120),Z1307,Z1307⟩,⟨Z1994,(R Z5664 u103 103),Z1994,Z1994⟩,⟨Z2893,(R (R Z6788 u68 68) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z533,(R Z4406 u120 120),Z533,Z533⟩,⟨Z1419,(R Z5330 u20 20),Z1419,Z1419⟩,⟨(R u44 Z2251 44),(R (R Z5792 u103 103) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3207,Z7165,Z3207,Z3207⟩⟩,⟨⟨Z750,Z4615,Z750,Z750⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5439 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R (R Z7482 u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7795 u64 64),(R u65 Z68 65)⟩,⟨Z1127,Z4989,Z1127,Z1127⟩,⟨Z1850,(R Z5566 u106 106),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6608,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4246,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1347,Z5236,Z1347,Z1347⟩,⟨(R Z2053 u8 8),Z5696,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2979,(R Z6835 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z555,(R Z4482 u103 103),Z555,Z555⟩,⟨Z1453,(R (R Z5359 u20 20) u120 120),Z1453,Z1453⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5830 u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,Z7312,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4679 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R Z5465 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3574,Z7541,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7839 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),Z5012,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1930,Z5598,Z1930,Z1930⟩,⟨Z2757,Z6684,Z2757,Z2757⟩⟩,⟨⟨Z406,(R (R Z4300 u20 20) u120 120),Z406,Z406⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2144,(R (R Z5725 u103 103) u106 106),Z2144,Z2144⟩,⟨Z3041,(R (R Z6855 u64 64) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u44 Z572 44),(R Z4528 u106 106),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1490 93),(R Z5384 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z5976 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3368,(R Z7409 u80 80),Z3368,Z3368⟩⟩,⟨⟨Z922,(R Z4929 u103 103),Z922,Z922⟩,⟨Z1723,(R Z5492 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z6345 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z7628,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,Z7736,(R u65 Z19 65)⟩,⟨Z988,Z4955,Z988,Z988⟩,⟨(R Z1812 u103 103),Z5527,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4083,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5042,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z1971,(R Z5632 u106 106),Z1971,Z1971⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6759 u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4362,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1404,(R Z5303 u120 120),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R Z5763 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7030 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4584,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5421,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2412 109),Z6080,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R Z7460 u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7765 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1829 44),Z5549,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u60 Z2633 60),Z6552,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u72 Z289 72),Z4218,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z2001,Z5670,Z2001,Z2001⟩,⟨(R u113 Z2921 113),(R Z6796 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4431,Z539,Z539⟩,⟨(R u60 Z1426 60),(R Z5341 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2255 44),(R Z5800 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7201 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4632 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5449,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),Z6184,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3528,(R (R Z7487 u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7807 u64 64),Z88⟩,⟨Z1140,(R Z4994 u103 103),Z1140,Z1140⟩,⟨(R Z1867 u68 68),Z5572,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2714 113),Z6620,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4262 u20 20),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u72 Z2069 72),Z5708,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6840 u68 68),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z559,Z4495,Z559,Z559⟩,⟨(R Z1462 u124 124),(R Z5367 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2316 109),(R Z5841 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z7349,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4703,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5469 u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6288,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7545 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7845 u64 64),(R u65 Z130 65)⟩,⟨Z1187,(R Z5017 u120 120),Z1187,Z1187⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6696,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z429,Z4322,Z429,Z429⟩,⟨Z1377,(R Z5269 u103 103),Z1377,Z1377⟩,⟨(R u44 Z2151 44),(R Z5730 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6862 u64 64) u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z576,(R Z4539 u120 120),Z576,Z576⟩,⟨(R u93 Z1497 93),(R (R (R Z5390 u20 20) u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z5996 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3376,(R Z7440 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z933,(R Z4933 u120 120),Z933,Z933⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,Z7688,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7709,(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R Z4941 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,(R Z5513 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3885,(R Z7850 u64 64),(R Z165 u20 20)⟩,⟨(R Z1196 u88 88),(R Z5025 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1949,(R Z5610 u106 106),Z1949,Z1949⟩,⟨(R u63 Z2792 63),(R Z6723 u68 68),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z455 u77 77),Z4332,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1384,(R Z5278 u106 106),Z1384,Z1384⟩,⟨(R u44 Z2191 44),Z5738,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6875 u68 68),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z582,(R Z4560 u103 103),Z582,Z582⟩,⟨(R u29 Z1504 29),(R (R (R Z5399 u20 20) u106 106) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6020 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3410,(R Z7445 u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7743,(R u65 Z24 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4960,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1818,(R Z5535 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6504,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4103,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1261 29),(R Z5052 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,(R Z5643 u120 120),Z1976,Z1976⟩,⟨(R u24 Z2847 24),(R Z6774 u68 68),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1410,(R Z5317 u20 20),Z1410,Z1410⟩,⟨(R u44 Z2243 44),Z5774,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7087,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4599,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z5429,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2469,Z6096,Z2469,Z2469⟩,⟨Z3488,(R Z7466 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R Z7775 u64 64),(R u1 Z41 1)⟩,⟨Z1102,Z4980,Z1102,Z1102⟩,⟨Z1834,(R Z5555 u120 120),Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),Z6572,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z314,(R Z4228 u106 106),Z314,Z314⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨Z2033,(R Z5681 u103 103),Z2033,Z2033⟩,⟨(R u113 Z2939 113),(R Z6803 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R Z4443 u106 106),Z545,Z545⟩,⟨Z1441,(R Z5347 u20 20),Z1441,Z1441⟩,⟨(R u44 Z2260 44),Z5809,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7285,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z787,(R Z4656 u106 106),Z787,Z787⟩,⟨(R u24 Z1611 24),(R Z5456 u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2507 113),Z6212,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,(R Z7521 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,Z7813,(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),Z5003,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z5587,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2736,Z6668,Z2736,Z2736⟩⟩,⟨⟨(R Z352 u103 103),(R Z4277 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,Z5252,Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5713 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6846 u68 68),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z564,Z4506,Z564,Z564⟩,⟨(R u29 Z1477 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,Z7389,Z3351,Z3351⟩⟩,⟨⟨Z901,Z4922,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5477 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6328 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,(R Z7587 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3674,Z7725,(R u1 Z8 1)⟩,⟨Z970,(R Z4946 u20 20),Z970,Z970⟩,⟨Z1770,(R Z5517 u120 120),Z1770,Z1770⟩,⟨Z2575,Z6408,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),(R Z4057 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R Z5031 u103 103),Z1200,Z1200⟩,⟨Z1957,(R Z5618 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2807 63),(R Z6743 u68 68),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4342 u106 106),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1391,(R (R Z5288 u103 103) u120 120),Z1391,Z1391⟩,⟨(R u44 Z2199 44),Z5745,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z6880 u64 64) u68 68),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z594,Z4568,Z594,Z594⟩,⟨(R u93 Z1527 93),(R Z5406 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6040,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3424,(R Z7451 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7747 u64 64),(R u65 Z28 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4966,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1822,Z5540,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6524,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4190 u20 20),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1292 93),(R (R Z5201 u20 20) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5658,Z1987,Z1987⟩,⟨(R u24 Z2856 24),(R (R Z6782 u68 68) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨Z1414,(R Z5325 u20 20),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5784 u120 120),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3196,Z7132,Z3196,Z3196⟩⟩,⟨⟨Z729,(R Z4606 u120 120),Z729,Z729⟩,⟨(R u29 Z1565 29),(R Z5436 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z6132,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,(R Z7479 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7789,(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z4985,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z1838 44),(R Z5561 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6592,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4236,Z320,Z320⟩,⟨Z1341,(R Z5228 u106 106),Z1341,Z1341⟩,⟨Z2041,(R (R Z5689 u106 106) u120 120),Z2041,Z2041⟩,⟨(R u60 Z2959 60),(R Z6829 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,(R Z4454 u120 120),Z550,Z550⟩,⟨Z1447,(R (R Z5356 u20 20) u106 106),Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7303 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z802 u8 8),Z4675,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u24 Z1623 24),(R Z5460 u120 120),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2511 113),Z6228,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R Z7530 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,Z7834,(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),Z5007,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z6677,Z2749,Z2749⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R Z4293 u20 20),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R Z6851 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 Z569 44),Z4519,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1486 93),(R (R Z5378 u20 20) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z5960 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,(R Z7401 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z907 u20 20),Z4926,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6340 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R Z7596 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,(R Z7732 u64 64),(R u1 Z15 1)⟩,⟨Z984,Z4952,Z984,Z984⟩,⟨Z1791,(R Z5524 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4066,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1216 24),(R Z5037 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1963,(R (R Z5625 u103 103) u106 106),Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6749 u68 68) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4352,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1400,(R Z5296 u106 106),Z1400,Z1400⟩,⟨Z2232,(R Z5757 u120 120),Z2232,Z2232⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6991 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4575 u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5418,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z6064,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,(R Z7456 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7759,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4970,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1826 44),Z5545,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4206,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1309,(R Z5206 u20 20),Z1309,Z1309⟩,⟨Z1995,Z5666,Z1995,Z1995⟩,⟨(R u49 Z2895 49),(R (R Z6789 u68 68) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z534,(R Z4408 u120 120),Z534,Z534⟩,⟨(R u60 Z1420 60),(R Z5334 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z5796 u106 106),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3208,(R Z7173 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z767,(R (R Z4623 u103 103) u106 106),Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5441,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2491 49),Z6156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3503,(R Z7484 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,Z7803,(R u65 Z69 65)⟩,⟨Z1131,Z4991,Z1131,Z1131⟩,⟨Z1856,(R Z5567 u106 106),Z1856,Z1856⟩,⟨(R Z2705 u61 61),Z6612,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z325 u8 8),Z4247,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1348,Z5237,Z1348,Z1348⟩,⟨(R Z2055 u8 8),(R Z5698 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2990,(R Z6837 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z556,(R Z4487 u106 106),Z556,Z556⟩,⟨Z1456,(R Z5363 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2313 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7343,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5466 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6260,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7542,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R Z7841 u64 64),(R u65 Z127 65)⟩,⟨Z1161,(R Z5014 u106 106),Z1161,Z1161⟩,⟨Z1936,Z5599,Z1936,Z1936⟩,⟨Z2780,(R Z6688 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R Z4308 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z5264 u120 120),Z1370,Z1370⟩,⟨Z2145,(R Z5726 u103 103),Z2145,Z2145⟩,⟨Z3045,(R Z6857 u68 68),Z3045,Z3045⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨(R u93 Z1492 93),(R Z5385 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z5980 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,(R Z7413 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z930,(R Z4930 u106 106),Z930,Z930⟩,⟨Z1729,(R Z5495 u120 120),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R Z7629 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7737,(R u65 Z20 65)⟩,⟨Z1017,Z4956,Z1017,Z1017⟩,⟨(R Z1813 u103 103),(R Z5528 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z5043 u120 120),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z1972,(R Z5633 u106 106),Z1972,Z1972⟩,⟨Z2841,(R (R Z6764 u68 68) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z497 78),Z4363,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1406,Z5305,Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R (R Z5764 u103 103) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7058,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4591 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5424 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6084,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,(R Z7462 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7767 u64 64),(R u1 Z37 1)⟩,⟨Z1091,Z4974,Z1091,Z1091⟩,⟨Z1830,(R Z5551 u103 103),Z1830,Z1830⟩,⟨(R u60 Z2645 60),Z6556,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u78 Z290 78),Z4219,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1323,(R Z5215 u106 106),Z1323,Z1323⟩,⟨Z2003,Z5674,Z2003,Z2003⟩,⟨(R u113 Z2927 113),(R Z6797 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4432,Z541,Z541⟩,⟨(R u60 Z1429 60),(R Z5342 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5802,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7207,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4643 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5450 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z6192,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,(R (R Z7488 u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,Z7808,(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z4997,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5573 u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),Z6624,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4266 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,(R Z5243 u120 120),Z1352,Z1352⟩,⟨(R u72 Z2071 72),(R Z5709 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6842 u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z560,Z4496,Z560,Z560⟩,⟨(R Z1463 u124 124),(R Z5368 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z5843 u106 106) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z7351,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4704,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5471,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z7552,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3881,Z7846,(R Z139 u68 68)⟩,⟨Z1191,Z5019,Z1191,Z1191⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨(R Z2784 u120 120),(R Z6700 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z5270 u106 106),Z1380,Z1380⟩,⟨(R u44 Z2152 44),(R Z5732 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3049 u124 124),(R Z6869 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z577,Z4547,Z577,Z577⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5391 u20 20) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6000 u68 68),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3378,(R Z7441 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z934,Z4935,Z934,Z934⟩,⟨Z1736,(R Z5504 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6369,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,Z7691,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7711 u64 64),(R u1 Z5 1)⟩,⟨Z967,(R Z4942 u20 20),Z967,Z967⟩,⟨(R Z1762 u106 106),(R Z5514 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2557 113),Z6392,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3886,(R Z7852 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),Z5027,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1950,Z5612,Z1950,Z1950⟩,⟨(R u63 Z2795 63),(R Z6734 u68 68),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨(R u44 Z2194 44),(R Z5739 u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u60 Z3056 60),(R Z6876 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4563 u106 106),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1505 29),(R (R Z5401 u20 20) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R Z6024 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3413,(R Z7447 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7744,(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),Z4961,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1819,Z5536,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4104,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1278,(R Z5197 u20 20),Z1278,Z1278⟩,⟨Z1978,Z5645,Z1978,Z1978⟩,⟨(R u24 Z2850 24),(R Z6775 u68 68),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z518,Z4382,Z518,Z518⟩,⟨Z1411,(R Z5318 u20 20),Z1411,Z1411⟩,⟨(R u44 Z2244 44),(R Z5775 u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7097,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4602,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R Z6112 u80 80),Z2475,Z2475⟩,⟨Z3489,(R Z7474 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7782,(R u1 Z42 1)⟩,⟨(R u24 Z1106 24),Z4982,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z1835 44),Z5557,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6580,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z315,Z4231,Z315,Z315⟩,⟨Z1333,Z5225,Z1333,Z1333⟩,⟨Z2035,(R Z5682 u103 103),Z2035,Z2035⟩,⟨Z2946,(R Z6808 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨Z1442,(R (R Z5348 u20 20) u120 120),Z1442,Z1442⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5812 u120 120),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7291 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z796,(R (R Z4659 u106 106) u120 120),Z796,Z796⟩,⟨(R u24 Z1614 24),(R Z5457 u106 106),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2508 113),Z6216,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,Z7522,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨Z1148,(R Z5004 u103 103),Z1148,Z1148⟩,⟨(R u45 Z1879 45),Z5588,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R Z6672 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z383 72),(R Z4280 u20 20),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1357,Z5253,Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z5715,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6847 u64 64) u68 68),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5375 u20 20) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),(R Z5858 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨(R Z904 u20 20),Z4923,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6329 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7588,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7726 u64 64),(R u1 Z9 1)⟩,⟨Z979,(R Z4947 u20 20),Z979,Z979⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4058 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1203 24),(R (R Z5032 u103 103) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1960,Z5620,Z1960,Z1960⟩,⟨Z2810,(R Z6744 u68 68),Z2810,Z2810⟩⟩,⟨⟨(R Z482 u14 14),Z4346,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1394,(R Z5292 u106 106),Z1394,Z1394⟩,⟨Z2209,(R Z5748 u120 120),Z2209,Z2209⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z6882 u64 64) u68 68),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4571,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6048,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3425,(R (R Z7452 u64 64) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7754,(R u65 Z29 65)⟩,⟨Z1042,Z4967,Z1042,Z1042⟩,⟨(R u44 Z1823 44),Z5542,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6525,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4194,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1293 93),(R Z5202 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z5659 u120 120),Z1989,Z1989⟩,⟨(R u24 Z2859 24),(R (R Z6783 u68 68) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z528,Z4403,Z528,Z528⟩,⟨Z1416,(R Z5328 u20 20),Z1416,Z1416⟩,⟨(R u44 Z2249 44),(R (R Z5789 u103 103) u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,Z7133,Z3197,Z3197⟩⟩,⟨⟨Z747,(R Z4607 u120 120),Z747,Z747⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5437,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6136,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3498,(R Z7480 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R Z7790 u64 64),(R u65 Z66 65)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1845,(R (R Z5562 u103 103) u120 120),Z1845,Z1845⟩,⟨(R (R Z2680 u120 120) u124 124),Z6596,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4239 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨Z2042,Z5693,Z2042,Z2042⟩,⟨(R u60 Z2962 60),(R Z6830 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨Z1450,(R Z5357 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R Z5826 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7305 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4676,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1629 u64 64),Z5462,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2512 113),Z6240,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3569,Z7531,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,Z7835,(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),(R Z5008 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1920 u103 103),(R Z5594 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z6680,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R Z4296 u20 20),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1363,(R Z5261 u106 106),Z1363,Z1363⟩,⟨(R Z2133 u106 106),(R Z5721 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3012 63),(R Z6852 u68 68),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z570,(R Z4523 u103 103),Z570,Z570⟩,⟨(R u93 Z1488 93),(R Z5380 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z5964 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,(R Z7403 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z920,Z4927,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6341 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,Z7625,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,Z7733,(R u1 Z16 1)⟩,⟨Z985,Z4953,Z985,Z985⟩,⟨Z1800,(R Z5525 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z5038 u106 106) u120 120),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1966,(R Z5627 u103 103),Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6754 u68 68),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z488,(R Z4354 u120 120),Z488,Z488⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2235,Z5759,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z7001,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4576 u120 120),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5419,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6068,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3463,(R Z7457 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7761,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z4971 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),Z5546,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4215,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1311,Z5208,Z1311,Z1311⟩,⟨Z1996,Z5667,Z1996,Z1996⟩,⟨(R u49 Z2907 49),(R (R Z6790 u68 68) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z536,Z4414,Z536,Z536⟩,⟨(R u60 Z1423 60),(R Z5335 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2253 44),(R Z5797 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3209,(R Z7197 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z768,(R Z4627 u103 103),Z768,Z768⟩,⟨(R u93 Z1580 93),Z5444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6164,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,(R (R Z7485 u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7804,(R u65 Z70 65)⟩,⟨Z1138,Z4992,Z1138,Z1138⟩,⟨(R Z1865 u108 108),(R (R Z5568 u106 106) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z6613,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4254 u20 20),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1349,(R Z5239 u103 103),Z1349,Z1349⟩,⟨(R Z2056 u8 8),Z5700,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6838 u64 64) u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z557,Z4492,Z557,Z557⟩,⟨Z1460,(R Z5364 u20 20),Z1460,Z1460⟩,⟨(R u109 Z2314 109),(R Z5838 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4694 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5467,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,Z7543,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7842 u64 64),(R u65 Z128 65)⟩,⟨Z1167,Z5015,Z1167,Z1167⟩,⟨Z1937,(R Z5600 u103 103),Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z6692,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1374,Z5266,Z1374,Z1374⟩,⟨(R u44 Z2147 44),(R Z5727 u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6858 u68 68),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4536,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1493 93),(R (R Z5386 u20 20) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z5988 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,(R Z7421 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z931,Z4931,Z931,Z931⟩,⟨Z1730,Z5497,Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z7630,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7738,(R u65 Z21 65)⟩,⟨Z1019,Z4957,Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5532,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4095 u106 106),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1254,Z5045,Z1254,Z1254⟩,⟨Z1973,(R (R Z5634 u106 106) u120 120),Z1973,Z1973⟩,⟨Z2843,(R Z6765 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z499,Z4370,Z499,Z499⟩,⟨Z1407,(R Z5308 u120 120),Z1407,Z1407⟩,⟨(R Z2239 u108 108),(R Z5769 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,(R Z7072 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z714 78),(R Z4592 u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5425,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3469,(R Z7463 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7770,(R u1 Z38 1)⟩,⟨Z1095,(R Z4975 u120 120),Z1095,Z1095⟩,⟨Z1831,(R Z5552 u106 106),Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z6560,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4223 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z6798 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4434,Z542,Z542⟩,⟨(R u60 Z1432 60),(R Z5343 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2257 44),(R Z5803 u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7243,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4651 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5452,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6196,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3545,Z7493,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,Z7809,(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z4998 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5577 u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),Z6656,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4270 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨(R u72 Z2074 72),(R Z5710 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2997 u106 106),(R Z6843 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z561,(R Z4497 u120 120),Z561,Z561⟩,⟨(R Z1465 u124 124),(R (R Z5369 u20 20) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2319 109),(R Z5845 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z7354,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4714 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5474 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6296 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,Z7559,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3882,(R Z7847 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1192,(R Z5021 u103 103),Z1192,Z1192⟩,⟨Z1946,(R Z5604 u120 120),Z1946,Z1946⟩,⟨Z2785,Z6704,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),Z4327,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨Z2156,(R Z5733 u106 106),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6870 u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4555,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1500,(R (R Z5392 u20 20) u103 103),Z1500,Z1500⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6008 u68 68),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3382,(R Z7442 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z936,(R Z4937 u20 20),Z936,Z936⟩,⟨Z1737,Z5510,Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6372,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,(R Z7696 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R Z7722 u64 64),(R u1 Z6 1)⟩,⟨Z968,(R Z4943 u20 20),Z968,Z968⟩,⟨(R Z1763 u106 106),Z5515,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2558 113),Z6396,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4054,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z5029 u103 103) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1951,(R Z5613 u120 120),Z1951,Z1951⟩,⟨(R u63 Z2796 63),(R Z6738 u68 68),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z475,(R Z4338 u103 103),Z475,Z475⟩,⟨Z1388,(R Z5281 u120 120),Z1388,Z1388⟩,⟨(R u44 Z2197 44),Z5741,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z6877 u64 64) u68 68),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4564 u106 106),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1507 29),(R Z5403 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6028 u64 64) u68 68),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3417,(R Z7448 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7745,(R u65 Z26 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4962 u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 Z1820 44),Z5537,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),Z6516,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4105 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),(R Z5198 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1983,(R Z5648 u120 120),Z1983,Z1983⟩,⟨Z2852,(R Z6776 u68 68),Z2852,Z2852⟩⟩,⟨⟨Z519,Z4384,Z519,Z519⟩,⟨Z1412,(R Z5322 u20 20),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5779 u120 120),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R Z3183 u61 61),Z7128,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4603,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5433,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6116,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3491,(R Z7475 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,Z7783,(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),(R Z4983 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1836 44),(R (R Z5559 u103 103) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2677 u120 120),Z6584,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z316,Z4234,Z316,Z316⟩,⟨Z1335,Z5226,Z1335,Z1335⟩,⟨Z2036,(R (R Z5683 u103 103) u120 120),Z2036,Z2036⟩,⟨(R u60 Z2949 60),(R Z6813 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1444,(R Z5350 u20 20),Z1444,Z1444⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5817 u103 103) u106 106),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7296 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4666 u106 106),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1618,Z5458,Z1618,Z1618⟩,⟨(R u113 Z2509 113),Z6220,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,Z7523,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R Z7816 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),(R Z5005 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1880 45),(R Z5591 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2744,Z6673,Z2744,Z2744⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R Z4286 u20 20) u106 106),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1359,(R Z5254 u120 120),Z1359,Z1359⟩,⟨Z2107,(R Z5718 u106 106),Z2107,Z2107⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6848 u68 68),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z567,Z4515,Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5376 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5864 u120 120),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3353,Z7395,Z3353,Z3353⟩⟩,⟨⟨(R Z905 u20 20),Z4924,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6333 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z7589,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7729 u64 64),(R u1 Z12 1)⟩,⟨Z980,(R (R Z4948 u20 20) u120 120),Z980,Z980⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z6416,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z218,(R Z4059 u20 20),Z218,Z218⟩,⟨(R u24 Z1205 24),(R Z5034 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1961,(R Z5621 u120 120),Z1961,Z1961⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6745 u68 68),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨Z1395,(R Z5293 u106 106),Z1395,Z1395⟩,⟨Z2229,(R Z5754 u106 106),Z2229,Z2229⟩,⟨(R u60 Z3067 60),(R Z6944 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4572,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5410 u20 20),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2395 45),Z6052,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3427,(R Z7453 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7755,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z4968,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z5543 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6528,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4198,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1304,(R Z5203 u20 20),Z1304,Z1304⟩,⟨Z1990,Z5663,Z1990,Z1990⟩,⟨(R Z2861 u64 64),(R (R Z6787 u68 68) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z531,Z4404,Z531,Z531⟩,⟨(R u60 Z1417 60),(R Z5329 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5791 u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3202,Z7159,Z3202,Z3202⟩⟩,⟨⟨Z748,Z4614,Z748,Z748⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6140,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3500,(R Z7481 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R Z7793 u64 64),(R u65 Z67 65)⟩,⟨Z1120,(R Z4987 u120 120),Z1120,Z1120⟩,⟨Z1847,(R Z5564 u103 103),Z1847,Z1847⟩,⟨Z2681,(R Z6600 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u8 8),(R Z4240 u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1344,(R Z5231 u120 120),Z1344,Z1344⟩,⟨Z2044,(R Z5694 u120 120),Z2044,Z2044⟩,⟨Z2965,(R Z6834 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z554,Z4476,Z554,Z554⟩,⟨Z1451,(R Z5358 u20 20),Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R (R Z5828 u103 103) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4677 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z5464,Z1639,Z1639⟩,⟨(R u113 Z2513 113),Z6252,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,Z7540,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R Z7836 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1157 24),Z5010,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2754,Z6681,Z2754,Z2754⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R Z4298 u20 20) u120 120),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R u44 Z2138 44),Z5723,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3018 63),(R Z6853 u68 68),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z571,(R Z4527 u106 106),Z571,Z571⟩,⟨(R u93 Z1489 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z5972 u68 68) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3366,(R Z7406 u80 80),Z3366,Z3366⟩⟩,⟨⟨Z921,Z4928,Z921,Z921⟩,⟨Z1712,(R (R Z5490 u106 106) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6344 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7626 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7735,(R u1 Z18 1)⟩,⟨Z986,Z4954,Z986,Z986⟩,⟨Z1811,Z5526,Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5040 u106 106),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z1969,(R (R Z5628 u103 103) u120 120),Z1969,Z1969⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6756 u68 68),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4355 u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1403,(R Z5299 u120 120),Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R (R Z5761 u103 103) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7029,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4583,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6072,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z7459 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7762 u64 64),Z35⟩,⟨(R u93 Z1082 93),(R Z4972 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R Z5547 u120 120),Z1828,Z1828⟩,⟨Z2628,Z6548,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4216,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z1998,(R Z5668 u120 120),Z1998,Z1998⟩,⟨(R Z2916 u61 61),(R (R Z6791 u68 68) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z537,Z4422,Z537,Z537⟩,⟨Z1425,(R (R Z5336 u20 20) u120 120),Z1425,Z1425⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5798 u106 106) u120 120),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7200 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4631 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5445,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z6180,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3506,(R Z7486 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7805,(R u65 Z71 65)⟩,⟨Z1139,Z4993,Z1139,Z1139⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5570 u106 106),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),Z6616,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4258 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1350,(R Z5240 u106 106),Z1350,Z1350⟩,⟨Z2067,(R Z5703 u120 120),Z2067,Z2067⟩,⟨(R Z2994 u124 124),(R Z6839 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,Z4494,Z558,Z558⟩,⟨(R Z1461 u124 124),(R (R Z5365 u20 20) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z5839 u106 106) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z7348,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4696 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5468,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3585,Z7544,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,Z7844,(R u65 Z129 65)⟩,⟨Z1186,Z5016,Z1186,Z1186⟩,⟨Z1940,(R Z5601 u106 106),Z1940,Z1940⟩,⟨(R Z2782 u120 120),Z6693,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4318,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1376,Z5268,Z1376,Z1376⟩,⟨(R u44 Z2150 44),(R (R Z5728 u103 103) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6860 u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4538 u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1495 93),(R Z5388 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z5992 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7439 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z932,Z4932,Z932,Z932⟩,⟨Z1734,(R Z5499 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6364,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,(R Z7631 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7740 u64 64),(R u65 Z22 65)⟩,⟨Z1024,(R Z4958 u103 103),Z1024,Z1024⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6496,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4096 u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1255 29),(R Z5047 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R Z5636 u106 106),Z1974,Z1974⟩,⟨(R u24 Z2844 24),(R Z6768 u68 68),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u78 Z502 78),Z4374,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1408,(R Z5313 u20 20),Z1408,Z1408⟩,⟨(R Z2240 u108 108),(R (R Z5770 u106 106) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7080 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4595 u106 106),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u44 Z2453 44),Z6089,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3471,(R Z7464 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7771,(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),Z4977,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z1832 44),Z5553,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2664,Z6564,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z293 78),(R Z4224 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨Z2031,(R Z5676 u120 120),Z2031,Z2031⟩,⟨(R u113 Z2933 113),(R Z6801 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R Z4438 u103 103),Z543,Z543⟩,⟨(R Z1434 u20 20),(R (R Z5345 u20 20) u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5805,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7257,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z783,(R Z4652 u106 106),Z783,Z783⟩,⟨(R u93 Z1593 93),Z5454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,Z7514,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,Z7810,(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z5000,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5579,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2726 113),Z6660,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,(R Z4274 u20 20),Z340,Z340⟩,⟨Z1354,Z5248,Z1354,Z1354⟩,⟨(R (R Z2077 u103 103) u120 120),Z5711,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6844 u68 68),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z562,(R Z4498 u120 120),Z562,Z562⟩,⟨(R u29 Z1471 29),(R Z5371 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R (R Z5848 u106 106) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z7384,Z3339,Z3339⟩⟩,⟨⟨Z883,(R Z4715 u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z6312 u80 80),Z2522,Z2522⟩,⟨Z3594,(R Z7560 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3883,(R Z7848 u64 64),(R Z163 u8 8)⟩,⟨Z1193,(R Z5022 u106 106),Z1193,Z1193⟩,⟨Z1947,Z5606,Z1947,Z1947⟩,⟨(R Z2786 u120 120),(R Z6708 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4330,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5273 u120 120),Z1382,Z1382⟩,⟨Z2161,(R (R Z5734 u106 106) u120 120),Z2161,Z2161⟩,⟨(R Z3051 u127 127),(R (R Z6873 u64 64) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z579,Z4556,Z579,Z579⟩,⟨(R u29 Z1501 29),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6012 u68 68),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3385,(R (R Z7443 u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u20 20),(R Z4938 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1759 u106 106),Z5511,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3645,Z7703,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33025 ok33025)
