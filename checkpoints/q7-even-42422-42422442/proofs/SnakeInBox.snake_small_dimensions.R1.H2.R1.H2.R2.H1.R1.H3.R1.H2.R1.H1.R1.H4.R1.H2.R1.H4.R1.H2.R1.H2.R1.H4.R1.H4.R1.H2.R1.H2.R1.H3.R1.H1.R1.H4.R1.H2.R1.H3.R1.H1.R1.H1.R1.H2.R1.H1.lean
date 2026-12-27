import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297595318222876) (lf 8707538817509052563464) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1144037463741677664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 864786791201767470) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1130534357481406472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13490004101) (lf 139651064332414) (lf 8707538824106122330132) (lf 13490004101)) (node (lf 3691307031) (lf 864776895597117468) (lf 3691307031) (lf 3691307031)) (node (lf 16980386013) (lf 1080976072835170356) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 1130485979774369812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29139004465157) (lf 1008913530995081268) (lf 140748494864420) (lf 29139004465157)) (node (lf 8523358271) (lf 963869287578779700) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 7527172407557188288576) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1130538757407031332) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 954873077803057219) (lf 1108015258624950352) (lf 1351717)) (node (lf 13490503816) (lf 8264952087519248678956) (lf 13490503816) (lf 13490503816)) (node (lf 139104127590573) (lf 9371909871923351961676) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359067) (lf 118760544624710) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 89620667285532) (lf 140751984984072) (lf 1335443)) (node (lf 34637904994319) (lf 1008898685977493532) (lf 34637904994319) (lf 34637904994319)) (node (lf 65426781003799) (lf 9298077843139431333934) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 1130494775330652172) (lf 17114783959) (lf 17114783959))) (node (node (lf 9887652997285959254020) (lf 131954482970668) (lf 140751985082388) (lf 9887652997285959254020)) (node (lf 4362526773) (lf 1080976071224557596) (lf 4362526773) (lf 4362526773)) (node (lf 778327) (lf 1080987067951611956) (lf 778327) (lf 778327)) (node (lf 141304224686305) (lf 1130533258775068692) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 450583) (lf 100060793167926) (lf 1153052357631524902) (lf 450583)) (node (lf 17248559293) (lf 1008911880922333248) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 963875879145553984) (lf 7449927751) (lf 7449927751)) (node (lf 3277107) (lf 1130533259983028262) (lf 3277107) (lf 3277107))) (node (node (lf 6641602578041397330052) (lf 1008918477656555596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 1080969475228434476) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 138554572243022) (lf 140203907735787) (lf 140203907735787)) (node (lf 3260771) (lf 16845176912) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11074084997) (lf 1135014318951071772) (lf 140746884251660) (lf 11074084997)) (node (lf 167129056133164) (lf 6641611578635998052380) (lf 167129056133164) (lf 167129056133164)) (node (lf 9076798002144061472918) (lf 9371954891426951331886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16510779608) (lf 1130534357749841932) (lf 16510779608) (lf 16510779608))) (node (node (lf 1171471) (lf 107214061289518) (lf 891795194960723990) (lf 1171471)) (node (lf 2056383) (lf 1080987066340999196) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 7822320307239519846454) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 137998776270870) (lf 3449251) (lf 3449251))) (node (node (lf 153933104447496) (lf 1144021519950659638) (lf 108858631045188) (lf 153933104447496)) (node (lf 97926681115941660810297348) (lf 1135019267558703180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 197919140266056) (lf 9371954901322555981888) (lf 197919140266056) (lf 197919140266056)) (node (lf 3162439) (lf 10402725936) (lf 3162439) (lf 3162439))) (node (node (lf 127005875314855) (lf 138549404860494) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806791) (lf 1144008871808450604) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175186156) (lf 1144046261780856928) (lf 16175186156) (lf 16175186156)) (node (lf 3178869) (lf 138005219836022) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9597689991) (lf 112161461657676) (lf 78070694838286) (lf 9597689991)) (node (lf 7852171301) (lf 810733700068573212) (lf 7852171301) (lf 7852171301)) (node (lf 1810643) (lf 7896071253637961613364) (lf 1810643) (lf 1810643)) (node (lf 1711436586065690684) (lf 1130512367651176462) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5570207763) (lf 864790095440904244) (lf 90166933192740) (lf 5570207763)) (node (lf 4094009373) (lf 819750800967778350) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 131953609785398) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 90170355744804) (lf 3391773) (lf 3391773))) (node (node (lf 157236471513110) (lf 1008913531800387648) (lf 118760544010310) (lf 157236471513110)) (node (lf 1035945575395639430) (lf 138554572603516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590604) (lf 9371900862525073948744) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211601) (lf 10402725956) (lf 3211601) (lf 3211601))) (node (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 1513262256791060552) (lf 7896017207143898185774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329415221) (lf 1130494775062216712) (lf 68727329415221) (lf 68727329415221)) (node (lf 3506557) (lf 1130538762373087342) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 819744752848519196) (lf 74772159791112) (lf 1106053)) (node (lf 1062952877763674276) (lf 139654083887171) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650685190164) (lf 1080969475362652206) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2023543) (lf 1130538755527983112) (lf 2023543) (lf 2023543))) (node (node (lf 1006739467) (lf 878307491996762156) (lf 738671708118220820) (lf 1006739467)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803997) (lf 1008905279020580916) (lf 14832803997) (lf 14832803997)) (node (lf 17249067261) (lf 1130494775867523092) (lf 17249067261) (lf 17249067261))) (node (node (lf 99516339626117) (lf 1135006073083625524) (lf 140748495061028) (lf 99516339626117)) (node (lf 516143) (lf 1144013272673927220) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 8265042170506912530496) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 137999849750566) (lf 3260711) (lf 3260711))) (node (node (lf 10773348927598900822020) (lf 1008916280780783688) (lf 1108015265201700972) (lf 10773348927598900822020)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 1144046260438679628) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490139) (lf 1062958374113345606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 954848888547205148) (lf 738667307924226060) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 6641602571436743295004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248672278) (lf 131953072914478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 137998105083916) (lf 16577650871) (lf 16577650871))) (node (node (lf 13758472331) (lf 810743593928343587) (lf 6125057705276382412822) (lf 13758472331)) (node (lf 516157) (lf 1008892084881047580) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1144046258828066868) (lf 15101321431) (lf 15101321431)) (node (lf 17248952513) (lf 140747891441684) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782145171) (lf 1008906378532012067) (lf 6979878960) (lf 118209782145171)) (node (lf 581699) (lf 918844286421270600) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1144019866924728384) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 1130537658029604902) (lf 3522875) (lf 3522875))) (node (node (lf 8412526040113556504708) (lf 1135019267223158860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386436) (lf 900814488709169196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203907735727) (lf 9298167936022699835476) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211625) (lf 138004682096720) (lf 3211625) (lf 3211625)))) (node (node (node (lf 738671712145571973) (lf 94569274638371) (lf 5534689832924518449166) (lf 738671712145571973)) (node (lf 1466419) (lf 7527055294175667142684) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 7084369478396991160372) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 698139315632504846) (lf 1024123) (lf 1024123))) (node (node (lf 5301723143) (lf 1008901980485607470) (lf 140747555340310) (lf 5301723143)) (node (lf 1400987) (lf 1144046257217454108) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 9298059833138968330294) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 137998776467478) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 918839882200670272) (lf 140750776483908) (lf 1286173)) (node (lf 56630151012359) (lf 138549740404814) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040960235) (lf 918844280381472840) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 138004682096688) (lf 3342663) (lf 3342663))) (node (node (lf 127005338427527) (lf 139651063988302) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197556239) (lf 1080981569856520236) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986913395) (lf 90170356359204) (lf 7986913395) (lf 7986913395)) (node (lf 3211639) (lf 138004547862632) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10134610055) (lf 13087604814) (lf 891790798524825614) (lf 10134610055)) (node (lf 134702322573477) (lf 9371756723147742019612) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 9371810779537410097204) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 85221681463310) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013707411) (lf 900827139937992756) (lf 118758262210596) (lf 12013707411)) (node (lf 12953559213) (lf 95668786544686) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1080980471015964726) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1130512369127571492) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 131954483134528) (lf 118760544206918) (lf 1843357)) (node (lf 40136939708425) (lf 6715398563727063498796) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873101) (lf 9371954905720602493000) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293523) (lf 130852286480452) (lf 3293523) (lf 3293523))) (node (node (lf 11611234443) (lf 131955758227542) (lf 11611234443) (lf 11611234443)) (node (lf 102158438002440724053245970) (lf 9371756733043346669614) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 137997836648456) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3408255) (lf 140754334679156) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 878307490923020316) (lf 118756383162376) (lf 1597573)) (node (lf 1062952877763625100) (lf 774711505353801756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990910679573217428) (lf 900815588220796974) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69826975031351) (lf 1130481581190922252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13624254603) (lf 107213927071788) (lf 118757188468756) (lf 13624254603)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 9298167940976408625308) (lf 7896161325630509187124) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249067249) (lf 891797948303196180) (lf 17249067249) (lf 17249067249))) (node (node (lf 954848892909928580) (lf 1144021519816441908) (lf 891803990382641190) (lf 954848892909928580)) (node (lf 12953575599) (lf 100066833055798) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 918839882334961728) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 1130512369261789222) (lf 3391789) (lf 3391789))) (node (node (lf 125905692598437) (lf 1144024264971190339) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 8264961094718503436332) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1144030862041055310) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 1130537660177088582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 1008895937198424092) (lf 1153011673955860492) (lf 1409392645)) (node (lf 855780147877691534) (lf 7527046286976412385308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 1080980470479093806) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 137998105182220) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13758472325) (lf 878301994572759086) (lf 738672809240461334) (lf 13758472325)) (node (lf 1564861) (lf 7896161312436369653788) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 864791189248278582) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1130494776001740822) (lf 3187075) (lf 3187075))) (node (node (lf 117659959222418) (lf 131953610481718) (lf 6979977264) (lf 117659959222418)) (node (lf 1663171) (lf 1008916278968844360) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 9298113881832055013440) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 10402431024) (lf 3473729) (lf 3473729))) (node (node (lf 10847144912193109418018) (lf 1144026468625399884) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129757137707210) (lf 8265060173910305767468) (lf 129757137707210) (lf 129757137707210)) (node (lf 9372026984762366017710) (lf 9372081013107238862932) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3195245) (lf 138005219033168) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 98967322124340) (lf 6125057700878335901710) (lf 2617319431)) (node (lf 12148170899) (lf 8264925057125391384604) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 7896026217641687826484) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 1130493675953225742) (lf 2072827) (lf 2072827))) (node (node (lf 11745222791) (lf 131954482987054) (lf 7305658340891777351716) (lf 11745222791)) (node (lf 1548349) (lf 900814494748966956) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 7896125297933001785398) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1130534358420930582) (lf 3326217) (lf 3326217))) (node (node (lf 156134677913620) (lf 107215269249088) (lf 130849266335812) (lf 156134677913620)) (node (lf 98531217821732469624815622) (lf 1135023665605214292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 954873077803106376) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 17181925424) (lf 3375437) (lf 3375437))) (node (node (lf 8486322024707295297670) (lf 1008922871206674499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 9298167914032467279916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 698136016694919176) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 135250333057128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 123156577935456) (lf 1153052356020912142) (lf 13355901063)) (node (lf 1098981675319574692) (lf 819740899323330588) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 8265042163909842763828) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1071941932995690510) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 107214463942708) (lf 891802893152731172) (lf 1220629)) (node (lf 12685058205) (lf 1135002774884286510) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 9298122883533751631926) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 90170356203556) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 1135014321366990912) (lf 1107994367903989830) (lf 303139)) (node (lf 57729796874309) (lf 7895990184446622285868) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 1008918473160114252) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424597) (lf 135250333057092) (lf 3424597) (lf 3424597))) (node (node (lf 8633859947400709554314) (lf 1144031966183538774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 819750794927980590) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 137997836746760) (lf 139104664576213) (lf 139104664576213)) (node (lf 107215269134371) (lf 7305577260705321746440) (lf 107215269134371) (lf 107215269134371))))) (node (node (node (node (lf 1597575) (lf 900827138327379996) (lf 891787499989942280) (lf 1597575)) (node (lf 61026184060971) (lf 900812294920405020) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269854716052) (lf 7822338317239982850094) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17114783987) (lf 1130485979237498892) (lf 17114783987) (lf 17114783987))) (node (node (lf 42333143932939) (lf 1008900885470511148) (lf 891794097059708948) (lf 42333143932939)) (node (lf 1107989974220161174) (lf 9371846795140289593372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 8265105214304626065460) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 138003206012948) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 954862087519248516) (lf 878307492667850806) (lf 891803992664358950) (lf 954862087519248516)) (node (lf 17114325167) (lf 131953610522678) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 1080976073640476736) (lf 7986815079) (lf 7986815079)) (node (lf 3178801) (lf 138003206160422) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 7527136367765052981292) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 1144031961552699470) (lf 69826438291503) (lf 69826438291503)) (node (lf 3514795) (lf 140754334302278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 131951864864796) (lf 118756651597836) (lf 4630683653)) (node (lf 1071961176664227982) (lf 8264916049926136627228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 9298122879135705120814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 137998105378828) (lf 17248985305) (lf 17248985305))) (node (node (lf 95118293049477) (lf 918829986595848227) (lf 140747555078166) (lf 95118293049477)) (node (lf 2056381) (lf 8265105201110486532124) (lf 2056381) (lf 2056381)) (node (lf 193520556818512) (lf 1080969475899523126) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293443) (lf 137998776172566) (lf 3293443) (lf 3293443))) (node (node (lf 1543675913) (lf 1135007169977540662) (lf 140753461166128) (lf 1543675913)) (node (lf 46734412128261) (lf 954875282463555660) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621353597059760200) (lf 9298122889031309770816) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195205) (lf 10402529328) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 123151745400899) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472097464460) (lf 963864884029276204) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712696983726) (lf 1135039061855010902) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3260783) (lf 138004548747372) (lf 3260783) (lf 3260783)))) (node (node (node (lf 4764852231) (lf 105564391891008) (lf 738668411193950222) (lf 4764852231)) (node (lf 16308920467) (lf 6715425576528734748700) (lf 16308920467) (lf 16308920467)) (node (lf 1008925627905638600) (lf 9371765743541136310324) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072701) (lf 137998239137806) (lf 2072701) (lf 2072701))) (node (node (lf 1171593) (lf 1135014320159031342) (lf 1153012775078117412) (lf 1171593)) (node (lf 8389140541) (lf 963864889532268588) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 9371864823832450269238) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 140747555692566) (lf 3244303) (lf 3244303))) (node (node (lf 14832345229) (lf 963875879145463872) (lf 130856380121156) (lf 14832345229)) (node (lf 1035945575462789314) (lf 1144031964371599446) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478765) (lf 1144024264971239496) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359055) (lf 16844980292) (lf 3359055) (lf 3359055))) (node (node (lf 92919873962120) (lf 131955624009812) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 6715425586424339398702) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1130485978969063432) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 1130534364192292972) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1188989884648439812) (lf 16107503779) (lf 7305586274501646270484) (lf 1188989884648439812)) (node (lf 1098981675319459988) (lf 9297978754052024352796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1663131) (lf 918833285265195060) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 140747891392526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1946329093) (lf 963869287243235380) (lf 90166933454884) (lf 1946329093)) (node (lf 16980091037) (lf 900818892795478068) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 9371954895824997842998) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1130533259848810532) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 918844280247222307) (lf 17181638736) (lf 1351843)) (node (lf 12101424440460528091144) (lf 7084360466799689891884) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104396091597) (lf 8265096220299510841420) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408215) (lf 17181925444) (lf 3408215) (lf 3408215))) (node (node (lf 26941055082509) (lf 1135030262339436640) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1080963977804431406) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 137997836943368) (lf 16980549813) (lf 16980549813)) (node (lf 774708756574732316) (lf 8707529810309797806088) (lf 774708756574732316) (lf 774708756574732316)))))) (node (node (node (node (node (lf 286725) (lf 810737553593761820) (lf 738665111048454152) (lf 286725)) (node (lf 90673421238059478307651596) (lf 138554572243011) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1531287650685304900) (lf 7822284274044454305838) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664461493) (lf 1098963530357309448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 110512261111941) (lf 783720904101576748) (lf 1153003977911222292) (lf 110512261111941)) (node (lf 7986405415) (lf 7896071240443822080028) (lf 7986405415) (lf 7986405415)) (node (lf 15101304989) (lf 9371864822732938641460) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099733975230) (lf 738675560972320788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801187861) (lf 131953475354659) (lf 118758262505508) (lf 46732801187861)) (node (lf 4228309039) (lf 1008905283852566580) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 900825483825446976) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 140748495478820) (lf 3162407) (lf 3162407))) (node (node (lf 10773132750418740527108) (lf 954873085252239432) (lf 140753326932048) (lf 10773132750418740527108)) (node (lf 118760746303624) (lf 1080962878158569516) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127393965) (lf 1080987069562224716) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391835) (lf 138003206422598) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 85767142006812) (lf 9076861008551869251592) (lf 1597587)) (node (lf 61026184060943) (lf 131952670900252) (lf 61026184060943) (lf 61026184060943)) (node (lf 65427317907527) (lf 9371864819434403758126) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 85221546786828) (lf 17114783927) (lf 17114783927))) (node (node (lf 9887797121270128132100) (lf 1135014320024813612) (lf 9076861015148939018260) (lf 9887797121270128132100)) (node (lf 450613) (lf 9371864809538799108124) (lf 450613) (lf 450613)) (node (lf 8523604047) (lf 9298167918430513791028) (lf 8523604047) (lf 8523604047)) (node (lf 141304224686273) (lf 1071941933398343700) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 712727) (lf 107214598160438) (lf 108856349327408) (lf 712727)) (node (lf 140750441922748) (lf 131954281611328) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 1008911876090347584) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 1071947981182058534) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 9298023798844391161900) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 139654083887182) (lf 132507192090799) (lf 132507192090799)) (node (lf 3309923) (lf 129752774836304) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000375941) (lf 1144003926019784732) (lf 118756651892748) (lf 10000375941)) (node (lf 1369129474381430828) (lf 6715398554930970476572) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798001593970114710) (lf 1135039059170656302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181884632) (lf 1130537656284774412) (lf 17181884632) (lf 17181884632))) (node (node (lf 3154239499) (lf 963865983540813870) (lf 891795196571336726) (lf 3154239499)) (node (lf 1466539) (lf 9298167905236374257692) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 7896107283534492270646) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 118757658902550) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 900825489529700416) (lf 1062958370958917700) (lf 1286299)) (node (lf 97926681115943859833552900) (lf 1144026466813460556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 197919140249672) (lf 1135039060378615872) (lf 197919140249672) (lf 197919140249672)) (node (lf 3211591) (lf 16845176880) (lf 3211591) (lf 3211591))) (node (node (lf 127004935774343) (lf 138546787237955) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535523106831) (lf 8265096202707324796972) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541484) (lf 9372081019704308629600) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195253) (lf 17181638779) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134560903) (lf 112163273637964) (lf 118756785815566) (lf 10134560903)) (node (lf 7852171285) (lf 7896017197248293535772) (lf 7852171285) (lf 7852171285)) (node (lf 1810635) (lf 8265006135112823734324) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 85221681266702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422740499) (lf 864790088998453300) (lf 140748494602276) (lf 3422740499)) (node (lf 8389107757) (lf 864786797241565230) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1135007169977630774) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 137999715532836) (lf 3440925) (lf 3440925))) (node (node (lf 157236471513102) (lf 131954280759331) (lf 108858631127110) (lf 157236471513102)) (node (lf 1646665) (lf 139654084231294) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 9298122893429356281928) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244369) (lf 16845176900) (lf 3244369) (lf 3244369))) (node (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 8264952088618760306734) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 85221278351368) (lf 68727329300565) (lf 68727329300565)) (node (lf 3539325) (lf 140754334629998) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 819740898585133084) (lf 74773770403848) (lf 1138821)) (node (lf 1062944631225090188) (lf 139654084452478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007239381) (lf 9298023799943902789678) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826975260759) (lf 140747891343368) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5033271307) (lf 900827139401121836) (lf 738671709728833556) (lf 5033271307)) (node (lf 65424633258007) (lf 9371810766343270563868) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353229) (lf 131953475567668) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 85222083657748) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 117108525670533) (lf 1135014320561684532) (lf 1153056755543883812) (lf 117108525670533)) (node (lf 8523341871) (lf 864791195288076342) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1080973874617188416) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 91269867536422) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044026257412) (lf 131954817695811) (lf 1108015258624950376) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 7527091331768779194412) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368015970476) (lf 9372081008709192351820) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539291) (lf 1130533262130511942) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 954870333855924252) (lf 7305649320498383061004) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 6715389547731715719196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 1135002771931119662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310421687) (lf 891797947766325260) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112710479093899) (lf 810743601377476654) (lf 738672805482364950) (lf 112710479093899)) (node (lf 1007677) (lf 131951864954908) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 9372080995515052818484) (lf 17114603743) (lf 17114603743)) (node (lf 17248821441) (lf 140754333892628) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145159) (lf 1008906378532118582) (lf 108857020432432) (lf 118209782145159)) (node (lf 614467) (lf 109962437705800) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 7896161332227578953792) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 1107976778201088038) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 1135019264605519939) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 7822320301741961707564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485231) (lf 9371954912317672259668) (lf 140203773485231) (lf 140203773485231)) (node (lf 3228009) (lf 134150821412944) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 94569275613228) (lf 6051198666989325418510) (lf 1105927)) (node (lf 3691421747) (lf 783712102304301084) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 7379517383576880857140) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 698140415144149006) (lf 1040507) (lf 1040507))) (node (node (lf 5301985295) (lf 1008913530592428078) (lf 140751985098774) (lf 5301985295)) (node (lf 2056363) (lf 9372080982320913285148) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 9371846809433940754486) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1062934734277804054) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 918841539252813888) (lf 14496170052) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 139649252048974) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 7822338331533634011208) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 138005084799024) (lf 3375433) (lf 3375433))) (node (node (lf 127005875298439) (lf 963886874261880899) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028197523471) (lf 9298122878036193493036) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679251) (lf 129752774959212) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 130852286480488) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 116561320149076) (lf 118756785913870) (lf 11208351879)) (node (lf 103915996881045) (lf 7084369465202851627036) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 137998239596558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161191059) (lf 918833290969448500) (lf 90166933356580) (lf 14161191059)) (node (lf 12953559197) (lf 963865989043896366) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 9298113876334496874550) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 90168208523300) (lf 3359007) (lf 3359007))) (node (node (lf 15101075613) (lf 1135012667535654947) (lf 140751985492038) (lf 15101075613)) (node (lf 57729796874311) (lf 7084333445201925619756) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 1135039060915486792) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342675) (lf 138004682096708) (lf 3342675) (lf 3342675))) (node (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 7084369475098456277038) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 891797947497889800) (lf 16980549875) (lf 16980549875)) (node (lf 3473791) (lf 140754334695542) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 900805692213190684) (lf 74773770567688) (lf 1138823)) (node (lf 1433647) (lf 783718704608559132) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 8265042160611307880494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798732086116386390102) (lf 698139315498287116) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7453250302387237781643) (lf 954857684640227372) (lf 81370840334356) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 8265042150715703230492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 8265096207105371308084) (lf 1826911) (lf 1826911)) (node (lf 17249067233) (lf 85222083919892) (lf 17249067233) (lf 17249067233))) (node (node (lf 954862087519248530) (lf 864791188308672547) (lf 91264834371622) (lf 954862087519248530)) (node (lf 17114341567) (lf 954863187835650102) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156708) (lf 7822338327135587500096) (lf 134156258156708) (lf 134156258156708)) (node (lf 3457325) (lf 91269867634726) (lf 3457325) (lf 3457325))) (node (node (lf 99517145063557) (lf 1144024269602144328) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 1080963977670213676) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324303) (lf 1008923970718318670) (lf 69826438324303) (lf 69826438324303)) (node (lf 3440993) (lf 1107994370387132486) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 1008892084880957468) (lf 140746883989516) (lf 2483134469)) (node (lf 1071961176664260774) (lf 774704903049543708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 9298113871936450363438) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001717) (lf 118757658820620) (lf 17249001717) (lf 17249001717))) (node (node (lf 11611119757) (lf 864786790262095907) (lf 747680004737122326) (lf 11611119757)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 7822284278442500816950) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 85222217875478) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 131953609695286) (lf 17180524592) (lf 963870385950048390)) (node (lf 1728707) (lf 131954818482248) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9371900858127027437632) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 16844881968) (lf 3506497) (lf 3506497))) (node (node (lf 10847144907794593103878) (lf 116561319460942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960038027404) (lf 1080976072298299436) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080995317913796782) (lf 1080987070233313366) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3244397) (lf 17181139024) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 107214464679988) (lf 738668408778031118) (lf 4764803079)) (node (lf 16308936883) (lf 1080959578549895196) (lf 16308936883) (lf 16308936883)) (node (lf 15101272277) (lf 8264961099116549947444) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 747682759824424974) (lf 2089211) (lf 2089211))) (node (node (lf 95667109314694) (lf 1135002771930857507) (lf 747687703466000420) (lf 95667109314694)) (node (lf 4362575925) (lf 918828893258481708) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 8265060179407863906358) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 1130537656955863062) (lf 3195149) (lf 3195149))) (node (node (lf 156134677913612) (lf 954868685058244672) (lf 135247849717828) (lf 156134677913612)) (node (lf 127008023060679) (lf 1008923975550238806) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 1008916274136858696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 108862053597252) (lf 3391821) (lf 3391821))) (node (node (lf 92919941079177) (lf 1008922877850550356) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 9371954890327439704108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 1130481580922486792) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 138005219033192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 123156577386563) (lf 6051207677487115059220) (lf 13356032135)) (node (lf 1098981675319574676) (lf 7896026204447548293148) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 1080973873811882036) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 1130534357884059662) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1946329107) (lf 954862087988478004) (lf 9076689887159191650340) (lf 1946329107)) (node (lf 16980091061) (lf 1144009974139043886) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 9371909859828724056118) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 90168208719908) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1144019869408149568) (lf 140750776762438) (lf 319523)) (node (lf 44535120437257) (lf 9297942734051098345516) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 131955086180428) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473749) (lf 138005219033156) (lf 3473749) (lf 3473749))) (node (node (lf 1417261) (lf 131956429054048) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7822239238048180518958) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 118757658787848) (lf 139104664576181) (lf 139104664576181)) (node (lf 116561319460899) (lf 666607517010395144) (lf 116561319460899) (lf 116561319460899))))) (node (node (node (node (lf 1204363) (lf 918823944650850332) (lf 118756383260680) (lf 1204363)) (node (lf 34637904994343) (lf 918826693429919772) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 7896125293534955274286) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 738675560435449868) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217674763) (lf 1008900880973979692) (lf 118757188567060) (lf 42334217674763)) (node (lf 1107986125593821334) (lf 918820091125661724) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 1080981570393391156) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 85222084116500) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 900827140072210486) (lf 118758396526630) (lf 1237015)) (node (lf 1581121) (lf 1135007172930797622) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 9298077853035035983936) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 91269867831334) (lf 3211569) (lf 3211569))) (node (node (lf 125906229502117) (lf 954875284275494988) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 864785691690139692) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 131956428505166) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539297) (lf 14496784464) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 131954482839580) (lf 891789697402585100) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1080958479038251036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 9371909855430677545006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753999134936) (lf 1062934733606715404) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 112710479093893) (lf 918829992434565166) (lf 891795194289618966) (lf 112710479093893)) (node (lf 1564851) (lf 1080981568782778396) (lf 1564851) (lf 1564851)) (node (lf 23623114832) (lf 9298023804341949300790) (lf 23623114832) (lf 23623114832)) (node (lf 3326211) (lf 891797948437413910) (lf 3326211) (lf 3326211))) (node (node (lf 188437) (lf 1135014320695902262) (lf 140753998102576) (lf 188437)) (node (lf 97926681115943860034904130) (lf 963882481718313036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 197919140266084) (lf 9371909865326282195008) (lf 197919140266084) (lf 197919140266084)) (node (lf 3227973) (lf 16844980272) (lf 3227973) (lf 3227973))) (node (node (lf 96218610196615) (lf 123158389325902) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137707148) (lf 1008900880974069804) (lf 129757137707148) (lf 129757137707148)) (node (lf 141303419363565) (lf 1144046261109768278) (lf 141303419363565) (lf 141303419363565)) (node (lf 3285391) (lf 130856380489838) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 105564391104576) (lf 1153012773601722382) (lf 2617434119)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 778323) (lf 7379562419573154644020) (lf 778323) (lf 778323)) (node (lf 1711436586065756268) (lf 85221681168398) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1155209) (lf 1144009971319988270) (lf 90164517273636) (lf 1155209)) (node (lf 4094074925) (lf 1008900885806055468) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 954863182198456374) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 140754333909014) (lf 3375385) (lf 3375385))) (node (node (lf 8117414155484147122316) (lf 963877535526600768) (lf 17181638724) (lf 8117414155484147122316)) (node (lf 963880284776317062) (lf 131956429095008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792429645) (lf 8265096218100487585864) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408207) (lf 14496784452) (lf 3408207) (lf 3408207))) (node (node (lf 92919873962120) (lf 1135023662652096579) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750395977) (lf 7084360467899201519662) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 738675560167014408) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 1130537662727225452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342520455) (lf 16107724968) (lf 675621313334919188) (lf 11342520455)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 7822338320538517733428) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 140754333843470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3557007381) (lf 963869282075697204) (lf 1071946878650286116) (lf 3557007381)) (node (lf 1564735) (lf 918833291304992820) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1135039059707527222) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 1071946881670430756) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 918844288233209928) (lf 129749620686928) (lf 1368227)) (node (lf 119310502125705) (lf 7527082324569524437036) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 1080980472492359756) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424599) (lf 108862053679174) (lf 3424599) (lf 3424599))) (node (node (lf 59926672416805) (lf 1135030259721961539) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158341) (lf 9297978763947629002798) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 1062934733338279944) (lf 16443547861) (lf 16443547861)) (node (lf 878296495806578716) (lf 675614715459846152) (lf 878296495806578716) (lf 878296495806578716)))))) (node (node (node (node (node (lf 548871) (lf 810733699330375708) (lf 74771354484744) (lf 548871)) (node (lf 130303739076749) (lf 138554572824700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 7896071250339426730030) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104664330421) (lf 1130537656016338952) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13490266249) (lf 878297596391964716) (lf 738671705970737172) (lf 13490266249)) (node (lf 7986405399) (lf 8265006121918684200988) (lf 7986405399) (lf 7986405399)) (node (lf 14832804045) (lf 954862082686828596) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1130493676355878932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626131) (lf 131953476263988) (lf 1071946878650482724) (lf 99516339626131)) (node (lf 516151) (lf 131953476304948) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 7822320312737077985344) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 140754334023716) (lf 3211559) (lf 3211559))) (node (node (lf 10773348927599370608674) (lf 963880277192015907) (lf 130856380121192) (lf 10773348927599370608674)) (node (lf 118760746303624) (lf 9297969755648862617644) (lf 118760746303624) (lf 118760746303624)) (node (lf 9298240007368016167116) (lf 9371954907919625748556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440987) (lf 108862053875782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 107212853329948) (lf 6051171644292049518604) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 1144006674798854172) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 954858784151945262) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 137998104920076) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246859) (lf 1144008871808360492) (lf 1153055654958497812) (lf 10537246859)) (node (lf 532535) (lf 954848888547295260) (lf 532535) (lf 532535)) (node (lf 778319) (lf 9371954894725486215220) (lf 778319) (lf 778319)) (node (lf 141304224555201) (lf 1098963531162615828) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838921751) (lf 954863182198366262) (lf 5369266224) (lf 5838921751)) (node (lf 1597507) (lf 1135012670488936512) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 131954280874048) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 1130534359494672422) (lf 3391803) (lf 3391803))) (node (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 9371810775139363586092) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 1144052852273938510) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342691) (lf 138004547862608) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 140751985016844) (lf 11074117765)) (node (lf 167130062790702) (lf 7084333436405832597532) (lf 167130062790702) (lf 167130062790702)) (node (lf 123709622509781) (lf 1144046258425413678) (lf 123709622509781) (lf 123709622509781)) (node (lf 17181868248) (lf 1107970729880502284) (lf 17181868248) (lf 17181868248))) (node (node (lf 5301723147) (lf 963877534318641198) (lf 1153030366324899862) (lf 5301723147)) (node (lf 1466523) (lf 9371954881531346681884) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 8265042165009354391606) (lf 17248821465) (lf 17248821465)) (node (lf 3514795) (lf 138003206029334) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 900825483422752832) (lf 1071965570347876420) (lf 1269907)) (node (lf 1630279) (lf 123156577386574) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1144046259633373248) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 129752774836272) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 138551552344142) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806735) (lf 1080980470344876076) (lf 61028331806735) (lf 61028331806735)) (node (lf 17181843694) (lf 1144052859924365436) (lf 17181843694) (lf 17181843694)) (node (lf 3277173) (lf 17181925592) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208302727) (lf 11274928163) (lf 78072305451022) (lf 11208302727)) (node (lf 64324987297813) (lf 8264952078723155656732) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1080969475765305396) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 137998239399950) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5570224147) (lf 878307492533633076) (lf 891802890871013412) (lf 5570224147)) (node (lf 8389107741) (lf 900815594260594734) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1144014369366589494) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 90170355908644) (lf 3473693) (lf 3473693))) (node (node (lf 1288081174635397134) (lf 131954281570368) (lf 1062958370958999622) (lf 1288081174635397134)) (node (lf 44535120453701) (lf 1144052855092527228) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429720636300764741676) (lf 9371909869724328706120) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162451) (lf 129752774836292) (lf 3162451) (lf 3162451))) (node (node (lf 90068884478223274941366282) (lf 131955757965398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1080962878292787246) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 137997836484616) (lf 68727329169461) (lf 68727329169461)) (node (lf 3359103) (lf 1130538762775740532) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 891787497708224520) (lf 1204357)) (node (lf 1062952877763674252) (lf 1144052852273938499) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771093) (lf 9371810776238875213870) (lf 134704738771093) (lf 134704738771093)) (node (lf 65428660084791) (lf 140754333794312) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5033287691) (lf 918828892922937388) (lf 891794094777991188) (lf 5033287691)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 1135006070466002996) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 85222083821588) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117110136348821) (lf 1144013272338382900) (lf 1107976775717486630) (lf 117110136348821)) (node (lf 1040447) (lf 900819992307105846) (lf 1040447) (lf 1040447)) (node (lf 16443613413) (lf 9298059838636526469184) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 137999849914406) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 131954818703432) (lf 9076870070726705397868) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 819749695416352812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298226494919463764140) (lf 131955623100494) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3318163) (lf 1071965573368102982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 963859940924637212) (lf 738667310071709708) (lf 2483101701)) (node (lf 131403384971431) (lf 7084324429206577840156) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 1144009971320078382) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 1130512367516958732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537246853) (lf 819750793317302307) (lf 7305649325995941199894) (lf 10537246853)) (node (lf 1007679) (lf 1134992876326469660) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 7379562420672666271798) (lf 17114587351) (lf 17114587351)) (node (lf 9482770506746634698944) (lf 738675561106538518) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 100065692762246) (lf 1008913531129298998) (lf 108858631045168) (lf 100065692762246)) (node (lf 680003) (lf 954873083440300104) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8265096213702441074752) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1130538757541249062) (lf 3375425) (lf 3375425))) (node (node (lf 30239724199943) (lf 1135019269370642508) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124497688531386380) (lf 918828887218683948) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452463) (lf 1135039061720793172) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309929) (lf 138005084799056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 107213927809068) (lf 6051207674188580175886) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 7822203199355556839452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 7527091336166825705524) (lf 15101272279) (lf 15101272279)) (node (lf 1007731) (lf 1130485979371716622) (lf 1007731) (lf 1007731))) (node (node (lf 9961593105863866925062) (lf 131953072652323) (lf 9076861016248450646038) (lf 9961593105863866925062)) (node (lf 2056347) (lf 783720904437121068) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 918834384776822838) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 1130533258909286422) (lf 3227913) (lf 3227913))) (node (node (lf 1279055281468375052) (lf 105558351282211) (lf 6979977284) (lf 1279055281468375052)) (node (lf 98530627489893313900199942) (lf 1008922876038611028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 1080976074177347656) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 135250333057072) (lf 3457353) (lf 3457353))) (node (node (lf 8486285992611741450374) (lf 963886881576763476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465414) (lf 9371909854331165917228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896979) (lf 698134917183275016) (lf 7986896979) (lf 7986896979)) (node (lf 3277175) (lf 138004682096744) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355835527) (lf 117659019796566) (lf 118756786110478) (lf 13355835527)) (node (lf 134702322458773) (lf 7379517370382741323804) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 900818886755680308) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 1062934733740933134) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013723795) (lf 918841538447507508) (lf 891802891542118436) (lf 12013723795)) (node (lf 16980123837) (lf 1008901985317683246) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 8265105215404137693238) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 118758262923300) (lf 3408159) (lf 3408159))) (node (node (lf 1843393) (lf 1135012670153392192) (lf 1062958370959196230) (lf 1843393)) (node (lf 44535120453641) (lf 7527055302971760164908) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 1144046260170244168) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375445) (lf 134150821412932) (lf 3375445) (lf 3375445))) (node (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 1130512367248523272) (lf 16443662549) (lf 16443662549)) (node (lf 3506559) (lf 6124949611188743929864) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 900809546141335580) (lf 891787498379329544) (lf 1204359)) (node (lf 26941189349415) (lf 810740302372831260) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070630109332) (lf 1080973873409228846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13798732086116386390070) (lf 1130484879725854732) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1155085) (lf 954870334929666092) (lf 140747421024276) (lf 1155085)) (node (lf 855784546461073558) (lf 1080973872201269276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 1080980470881746996) (lf 6510338135) (lf 6510338135)) (node (lf 17249067201) (lf 137998642053140) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087049461892) (lf 864791194952532022) (lf 118758396428326) (lf 954862087049461892)) (node (lf 12819292335) (lf 963870387090407478) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 7896125303430559924288) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 137999850012710) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 112161125417036) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053954476615417994) (lf 9297978762848117375020) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438324271) (lf 131955757334606) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473761) (lf 140750777180230) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 891789696731480076) (lf 4630618117)) (node (lf 1071952929991475342) (lf 7822194192156302082076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 8265105211006091182126) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896665) (lf 138003205947404) (lf 16577896665) (lf 16577896665))) (node (node (lf 13758603405) (lf 864786790463569966) (lf 972868789043773462) (lf 13758603405)) (node (lf 1548459) (lf 1080980469271134236) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 7896071254737473241142) (lf 193520556818512) (lf 193520556818512)) (node (lf 3219847) (lf 137998776008726) (lf 3219847) (lf 3219847))) (node (node (lf 117659959222406) (lf 131954483052598) (lf 17181638704) (lf 117659959222406)) (node (lf 46734412161093) (lf 1135017068535447624) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 8265105220901695832128) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 108862053597232) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912192639614982) (lf 117653516173379) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756131049612) (lf 9298077842039919706156) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144046262788374702) (lf 9298167937122211463254) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309933) (lf 17181925456) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543626759) (lf 100066833752118) (lf 738668409583337486) (lf 1543626759)) (node (lf 12282388627) (lf 9297942725255005323292) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 1080963978207084596) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 1130494775464869902) (lf 2056435) (lf 2056435))) (node (node (lf 9597722761) (lf 1135002774548742190) (lf 747687705076613156) (lf 9597722761)) (node (lf 4362575917) (lf 94569274916908) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1080976072969388086) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 1107970730551590934) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 954870336271843392) (lf 17180524612) (lf 10537312397)) (node (lf 118210990497927) (lf 131955758006358) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 131954817744968) (lf 1941613) (lf 1941613)) (node (lf 3440973) (lf 138001997414468) (lf 3440973) (lf 3440973))) (node (node (lf 92919873962120) (lf 131955623747668) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523156041) (lf 1135039059036438572) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 698139315229851656) (lf 16443662515) (lf 16443662515)) (node (lf 3219847) (lf 17181925480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 123158389915744) (lf 6124994653782087483412) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 8264961085922410414108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 9298059832039456702516) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 1107970730014720014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29139004465171) (lf 954870335466537012) (lf 1153030367264423972) (lf 29139004465171)) (node (lf 12684992669) (lf 819754099502661684) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 1080987068085829686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 137999715991588) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1144019866924638272) (lf 9076861042636729712710) (lf 352291)) (node (lf 57729259970569) (lf 9371729710346070769708) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823949) (lf 1135019264605536332) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539285) (lf 17181139012) (lf 3539285) (lf 3539285))) (node (node (lf 59926672416811) (lf 131956428505155) (lf 59926672416811) (lf 59926672416811)) (node (lf 16309182611) (lf 7896026214343152943150) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 138003205914632) (lf 16980549861) (lf 16980549861)) (node (lf 92369916755996) (lf 972858892499451912) (lf 92369916755996) (lf 92369916755996))))) (node (node (node (node (lf 1335435) (lf 918820090991370268) (lf 74773770665992) (lf 1335435)) (node (lf 26941189316623) (lf 954855490448949276) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003847) (lf 8265060175009817395246) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1130493675819008012) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143932933) (lf 1008913530458210348) (lf 81370840432660) (lf 42333143932933)) (node (lf 1107989974220062870) (lf 7896125283639350624284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376054863) (lf 9298122882434240004148) (lf 6376054863) (lf 6376054863)) (node (lf 17249050849) (lf 137998642249748) (lf 17249050849) (lf 17249050849))) (node (node (lf 188435) (lf 918834384642424867) (lf 118758396723238) (lf 188435)) (node (lf 1441187619047702576) (lf 1144014372185554998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 9371864829330008408128) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 137999850209318) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565637) (lf 963882476215304259) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 7896071249239915102252) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538450182222) (lf 1135030259721961550) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3162467) (lf 16846094416) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 891789699013197836) (lf 9463472261)) (node (lf 35737416622125) (lf 9297933718055750565916) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 1080987067548958766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17181884660) (lf 1130533258238197772) (lf 17181884660) (lf 17181884660))) (node (node (lf 112711552966797) (lf 918841538044854318) (lf 82468741349398) (lf 112711552966797)) (node (lf 1564843) (lf 9298122869240100470812) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 9371810780636921724982) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 1130512368188047382) (lf 3350935) (lf 3350935))) (node (node (lf 188425) (lf 1144014371850010678) (lf 108857020432452) (lf 188425)) (node (lf 97926090784102505085681668) (lf 1008918477992099916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059760200) (lf 1080987068756918336) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293509) (lf 14496784432) (lf 3293509) (lf 3293509))) (node (node (lf 127005338443943) (lf 16106766403) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 131952938696748) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 9372081014206750490710) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309935) (lf 138004682965102) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 109964250382408) (lf 140747018207246) (lf 4764917767)) (node (lf 3557187605) (lf 7379508363183486566428) (lf 3557187605) (lf 3557187605)) (node (lf 1558312547588390986) (lf 7527136372163099492404) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 14020088513050675347516) (lf 137998239301646) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9530605704) (lf 1144021519413788718) (lf 891802890870849572) (lf 9530605704)) (node (lf 4094074909) (lf 131952939434028) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 963870381587415094) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 747687708499165220) (lf 3424537) (lf 3424537))) (node (node (lf 4228046863) (lf 1008911880586788928) (lf 17180721220) (lf 4228046863)) (node (lf 1035937878814244998) (lf 1135030262674980960) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930162339885) (lf 1080980472223924296) (lf 59930162339885) (lf 59930162339885)) (node (lf 3457359) (lf 14496522308) (lf 3457359) (lf 3457359))) (node (node (lf 11342758024) (lf 1135023667417153620) (lf 11342758024) (lf 11342758024)) (node (lf 1513254010252525640) (lf 7527082325669036064814) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007157) (lf 1130493675550572552) (lf 2007157) (lf 2007157)) (node (lf 3441021) (lf 140754334613612) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490004103) (lf 138549740724348) (lf 972859992816402452) (lf 13490004103)) (node (lf 7986405427) (lf 7379562406379015110684) (lf 7986405427) (lf 7986405427)) (node (lf 15101305045) (lf 7896125296833490157620) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887647) (lf 698140415546802196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5704491029) (lf 1008905283517022260) (lf 1098968476817162276) (lf 5704491029)) (node (lf 4362592303) (lf 98967321428020) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1144046258962284598) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1130534359360454692) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 109962102161480) (lf 17180721232) (lf 1400995)) (node (lf 14497161414) (lf 810742496161595436) (lf 14497161414) (lf 14497161414)) (node (lf 132507057627309) (lf 1080981572004003916) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490135) (lf 108859906195526) (lf 3490135) (lf 3490135))) (node (node (lf 59926672416781) (lf 1135030264486920288) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 9371765740242601426990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 1130533257969762312) (lf 16443547829) (lf 16443547829)) (node (lf 783715955829489692) (lf 675614716265152520) (lf 783715955829489692) (lf 783715955829489692)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878300893853155356) (lf 891787497708060680) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 139654084190334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650685304852) (lf 8265006131814288850990) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9298262528114529304756) (lf 1107970729612066824) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 900812293645844612) (lf 864785690951942188) (lf 7305649324896429572116) (lf 900812293645844612)) (node (lf 30239992635415) (lf 1080969474154692636) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353237) (lf 963869282075787316) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 747682760227078164) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670547) (lf 131953475477556) (lf 1107975676206317604) (lf 117108525670547)) (node (lf 8523341879) (lf 1135006073419169844) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 7896107289032050409536) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 91269867372582) (lf 3227943) (lf 3227943))) (node (node (lf 10773348923200854310916) (lf 963880284506996808) (lf 17181638760) (lf 10773348923200854310916)) (node (lf 14497161352) (lf 9371756731943835041836) (lf 14497161352) (lf 14497161352)) (node (lf 9298240007368016167084) (lf 1135039061183922252) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473755) (lf 138001997692998) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 954852741669879836) (lf 6125057699778824273932) (lf 1089541)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 12617996332616565440534) (lf 1008901980485697582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 85221546950668) (lf 16577781943) (lf 16577781943))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 1153056754470141972) (lf 11610988683)) (node (lf 532533) (lf 963856087936253980) (lf 532533) (lf 532533)) (node (lf 1040479) (lf 1135039059573309492) (lf 1040479) (lf 1040479)) (node (lf 17248952545) (lf 1130537656821645332) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 963870381587324982) (lf 14496071728) (lf 5838921751)) (node (lf 565315) (lf 1144019869743693888) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1135012667535769664) (lf 7986798631) (lf 7986798631)) (node (lf 3506491) (lf 1098969578946330662) (lf 3506491) (lf 3506491))) (node (node (lf 8412526037914533249156) (lf 131955087138892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 1080987070099095636) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178857) (lf 130852286480464) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 1144021518205829148) (lf 9076861010750892507148) (lf 11074183301)) (node (lf 167130062790700) (lf 7379481341585722294300) (lf 167130062790700) (lf 167130062790700)) (node (lf 119311441764553) (lf 9372080992216517935150) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056315) (lf 140754333827084) (lf 2056315) (lf 2056315))) (node (node (lf 3154239495) (lf 1008901980485435427) (lf 82470352060438) (lf 3154239495)) (node (lf 2056371) (lf 1135039057962696732) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1080973873946099766) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 85222218334230) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 900827140743299136) (lf 1107994367903711300) (lf 1269899)) (node (lf 47834058006599) (lf 16107503694) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 9372081002112122585152) (lf 7449960523) (lf 7449960523)) (node (lf 3293511) (lf 138004547862576) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 139646433083459) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 9371900847131911159852) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181843692) (lf 85221278965768) (lf 17181843692) (lf 17181843692)) (node (lf 3162487) (lf 129752774836328) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13355786375) (lf 11275624526) (lf 891790796914212878) (lf 13355786375)) (node (lf 99517816152213) (lf 1080962877084827676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 9298023803242437673012) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 118757658837006) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 900818892459933748) (lf 90165322743844) (lf 10134659219)) (node (lf 12953559221) (lf 918829992770109486) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 8265096208204882935862) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 891802896575283236) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 131954280783936) (lf 140750776565830) (lf 1581213)) (node (lf 57729259987013) (lf 6641611587432091074604) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 9298167929425630068808) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195219) (lf 138004547862596) (lf 3195219) (lf 3195219))) (node (node (lf 11745468587) (lf 131955757334595) (lf 11745468587) (lf 11745468587)) (node (lf 7718215763) (lf 9297969756748374245422) (lf 7718215763) (lf 7718215763)) (node (lf 13724936101522781798452) (lf 85221278515208) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3383707) (lf 140753864188020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 864776894858919964) (lf 74772159954952) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1144052856904466556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854716114) (lf 7527172397661583638574) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975162455) (lf 698136016963354636) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9597722763) (lf 918841537910636588) (lf 81369229721620) (lf 9597722763)) (node (lf 100617327796375) (lf 900805692616146972) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 1144013269854961716) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 137998641954836) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 810733704834072708) (lf 1144013269854871604) (lf 140748628820006) (lf 810733704834072708)) (node (lf 12953575607) (lf 918834390816620598) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 9371846814931498893376) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 891803996086911014) (lf 3326251) (lf 3326251))) (node (node (lf 95119098552453) (lf 1135017070347386952) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 7896026213243641315372) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 1135023662652096590) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375457) (lf 1130534361642156102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 963856087936163868) (lf 738667311682322444) (lf 4630585349)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 8265096203806836424750) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310192311) (lf 85221547048972) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11610988677) (lf 819750800632234030) (lf 738672807629848598) (lf 11610988677)) (node (lf 11585104751533025017898) (lf 1144000075715428380) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 139653010940118) (lf 7527136373262611120182) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162371) (lf 747682760361295894) (lf 3162371) (lf 3162371))) (node (node (lf 117657878806662) (lf 131953609588771) (lf 14496170032) (lf 117657878806662)) (node (lf 1630403) (lf 963880282695057480) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1080980471687053376) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 140754334040102) (lf 3408193) (lf 3408193))) (node (node (lf 10846928735012479320070) (lf 1144026463994478659) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 7822338316140471222316) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374758) (lf 1144046260975550548) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3342697) (lf 135250333057104) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543577607) (lf 95668787241006) (lf 7305586271203111387150) (lf 1543577607)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 819754093462863924) (lf 14564384969) (lf 14564384969)) (node (lf 1007723) (lf 738675560569667598) (lf 1007723) (lf 1007723))) (node (node (lf 11745222795) (lf 131953073610798) (lf 747687702660694052) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 810742502201393196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 7822338321638029361206) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 1071941933532561430) (lf 3293449) (lf 3293449))) (node (node (lf 156132597465100) (lf 105558351306816) (lf 129749620490308) (lf 156132597465100)) (node (lf 98531217785703672605851654) (lf 131955623788628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 9371864833728054919240) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 138005219033136) (lf 3293515) (lf 3293515))) (node (node (lf 8486322021408760414342) (lf 1008922875703066708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 1080987067414741036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986896947) (lf 1130480481410842632) (lf 7986896947) (lf 7986896947)) (node (lf 3342711) (lf 138005084799080) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208417415) (lf 117660831776854) (lf 9076861011850404134926) (lf 11208417415)) (node (lf 846776247694688404) (lf 7527091322972686172188) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826971) (lf 7822320306140008218676) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 1130533258372415502) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 98966985883700) (lf 972886382169604132) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 131953073651758) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1080981570527608886) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 138003206144036) (lf 3440927) (lf 3440927))) (node (node (lf 15033958556) (lf 1135012667535679552) (lf 1071965570348154950) (lf 15033958556)) (node (lf 57729259986953) (lf 783720898397323308) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 9372081006510169096264) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391829) (lf 138005084799044) (lf 3391829) (lf 3391829))) (node (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 7527091332868290822190) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 85221278613512) (lf 16443662517) (lf 16443662517)) (node (lf 3539327) (lf 666607516205088776) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 900805692213452828) (lf 972886380290555912) (lf 1335431)) (node (lf 26941189349391) (lf 819747501627588636) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269653364884) (lf 918829986730311726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798700558169410289718) (lf 698140415009931276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 24740957888523) (lf 963864884029186092) (lf 891794095449096212) (lf 24740957888523)) (node (lf 1107989974220161190) (lf 9298059818845317169180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338127) (lf 9371900851529957670964) (lf 6510338127) (lf 6510338127)) (node (lf 141304358904033) (lf 118757658886164) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 7822230220957683957892) (lf 864791188510081078) (lf 891803991053746214) (lf 7822230220957683957892)) (node (lf 17114325175) (lf 1008906383364194358) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 8265060184905422045248) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 118758397141030) (lf 3506479) (lf 3506479))) (node (node (lf 125905424130181) (lf 112163272900684) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 9371765739143089799212) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 1135024762163740750) (lf 69826438291535) (lf 69826438291535)) (node (lf 3490145) (lf 140750776918086) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 131952335355932) (lf 76971183210508) (lf 2483200005)) (node (lf 1071961176664260750) (lf 7895981168451274506268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 1080981569990737966) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 85221547245580) (lf 17249001689) (lf 17249001689))) (node (node (lf 13758734477) (lf 878307492130979886) (lf 1107967979624464406) (lf 13758734477)) (node (lf 1548443) (lf 9371900838335818137628) (lf 1548443) (lf 1548443)) (node (lf 23623114846) (lf 8265006136212335362102) (lf 23623114846) (lf 23623114846)) (node (lf 3227907) (lf 85222218039318) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 1135007169977434147) (lf 1108015258624950320) (lf 963870385950048390)) (node (lf 55531042086981) (lf 1144024267790205000) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 1080981571198697536) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 138001997414448) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 117660831105102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 9371864818334892130348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144046262788341934) (lf 9371954913417183887446) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3162479) (lf 16846094440) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 107214598897718) (lf 972867688995258382) (lf 2617368583)) (node (lf 16308953267) (lf 9371729701549977747484) (lf 16308953267) (lf 16308953267)) (node (lf 15101272265) (lf 9297978767246163886132) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 85221681004558) (lf 2056427) (lf 2056427))) (node (node (lf 1171597) (lf 1135002771931029550) (lf 8781397866791225835556) (lf 1171597)) (node (lf 4362575901) (lf 954857690277511212) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 9298077847537477845046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 1130538756467507222) (lf 3162383) (lf 3162383))) (node (node (lf 14832345237) (lf 963875884313002048) (lf 14496366660) (lf 14832345237)) (node (lf 127008023044231) (lf 1135024765116842070) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478797) (lf 1135017065582280776) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457357) (lf 10402529348) (lf 3457357) (lf 3457357))) (node (node (lf 11342758052) (lf 131955623100483) (lf 11342758052) (lf 11342758052)) (node (lf 53331750412365) (lf 1144046258291195948) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 698140414741495816) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 1071986464089030764) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 16107503651) (lf 675621311187435540) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1080963976596471836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 9371846808334429126708) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1130538755930636302) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46731190509587) (lf 963869282075574307) (lf 118758262308900) (lf 46731190509587)) (node (lf 16980091053) (lf 864790095776448564) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 9298167919530025418806) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1062939682415673380) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 1144021520621748288) (lf 14496366672) (lf 417827)) (node (lf 57729796874249) (lf 6715425585324827770924) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 1144026463994495052) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359063) (lf 17180876868) (lf 3359063) (lf 3359063))) (node (node (lf 59926403964941) (lf 131956429316192) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 8264961095818015064110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 85221278810120) (lf 16980549845) (lf 16980549845)) (node (lf 107213659275292) (lf 666607518621007880) (lf 107213659275292) (lf 107213659275292))))) (node (node (node (node (lf 1597579) (lf 918841536836894748) (lf 118756383457288) (lf 1597579)) (node (lf 61026184060967) (lf 963862689703706652) (lf 61026184060967) (lf 61026184060967)) (node (lf 47834326425623) (lf 1080976072432517166) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 747682759690207244) (lf 17114783975) (lf 17114783975))) (node (node (lf 42334217805837) (lf 131952939393068) (lf 140747421122580) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 8265060165114212745244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 9371909858729212428340) (lf 8523604055) (lf 8523604055)) (node (lf 17249050817) (lf 1062934734143586324) (lf 17249050817) (lf 17249050817))) (node (node (lf 188423) (lf 918841538581725238) (lf 9076861025044543668262) (lf 188423)) (node (lf 17248559295) (lf 900825489865244736) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 954868679756595264) (lf 7986864231) (lf 7986864231)) (node (lf 3195187) (lf 1062940781927301158) (lf 3195187) (lf 3195187))) (node (node (lf 125906229436549) (lf 963882483530252364) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 8265006130714777223212) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503516619794991923246) (lf 1144037459110920270) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195235) (lf 10402725968) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000343173) (lf 1134992876326379548) (lf 76972793921548) (lf 10000343173)) (node (lf 1369129474381430828) (lf 9371720694350722990108) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076770979996205891734) (lf 9298167915131978907694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999134936) (lf 1071941932861472780) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 7527046286980775231620) (lf 95668451000366) (lf 82470351962134) (lf 7527046286980775231620)) (node (lf 1564827) (lf 9371909845535072895004) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 900819986267308086) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 85222218137622) (lf 3416479) (lf 3416479))) (node (node (lf 172041) (lf 1144014369366499382) (lf 118760543928388) (lf 172041)) (node (lf 97926681079912863791333380) (lf 131955086917708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 9298167925027583557696) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342661) (lf 16846094384) (lf 3342661) (lf 3342661))) (node (node (lf 100616656707719) (lf 16107724878) (lf 100616656707719) (lf 100616656707719)) (node (lf 52232238784583) (lf 1135001672419491884) (lf 52232238784583) (lf 52232238784583)) (node (lf 140753663541484) (lf 1135039062526099552) (lf 140753663541484) (lf 140753663541484)) (node (lf 3482023) (lf 138005085618292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 112161460944931) (lf 891790796243107854) (lf 4765048839)) (node (lf 3557072917) (lf 7527082315773431414812) (lf 3557072917) (lf 3557072917)) (node (lf 1827037) (lf 864790089736650804) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756220) (lf 891797947900542990) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1204243) (lf 819754099167117364) (lf 90165322580004) (lf 1204243)) (node (lf 8389107765) (lf 810743601713020974) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1008906378532208694) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 1130494776941264932) (lf 3375389) (lf 3375389))) (node (node (lf 157236471185422) (lf 1008911876090257472) (lf 1108015258624950340) (lf 157236471185422)) (node (lf 8486466154191170060422) (lf 1144037461929738336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 9298113886230101524552) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178833) (lf 16846094404) (lf 3178833) (lf 3178833))) (node (node (lf 11342741640) (lf 1144030862041055299) (lf 11342741640) (lf 11342741640)) (node (lf 1513262256791076936) (lf 7822230230848925761582) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68727329415253) (lf 747682759421771784) (lf 68727329415253) (lf 68727329415253)) (node (lf 3473789) (lf 1108016360619688046) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11342520453) (lf 139649252352126) (lf 675621314945531924) (lf 11342520453)) (node (lf 4228309031) (lf 7527136358968959959068) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 8265060178308352278580) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 675621316220600340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5704687637) (lf 1008905279020490804) (lf 1107975676206120996) (lf 5704687637)) (node (lf 532543) (lf 954862088324022324) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 9372080996614564446262) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1130537657895387172) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 109964249645128) (lf 1099008059235991632) (lf 1466531)) (node (lf 118760746303624) (lf 7896017206044386557996) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127590605) (lf 9298122895628379537484) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539287) (lf 138001997496390) (lf 3539287) (lf 3539287))) (node (node (lf 59926403915789) (lf 1144037459110920259) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 7527136368864564609070) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443416757) (lf 1071941932593037320) (lf 16443416757) (lf 16443416757)) (node (lf 783712101566103580) (lf 675614717875765256) (lf 783712101566103580) (lf 783712101566103580)))))))
set_option maxRecDepth 524288 in
private def p35109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ada959c43325654bde27e92cb8a2e14f2816d003027e43dc80190ed027a42bc02990f906de422496592b5205a01e4368872b0f5e4be487e863922014b2e02990f906de4b2c87392f725094bee31b9100a5f313ec94252f7805e4bd63d686cf8f1a1b3c03c52f380e6478293ec6d124fa14f2978d27d0da14bbe38684d70e561e92976c32f00e210dc1af52eb890a104a3dcc7cd0f761ee290ec49924391ec63ea87b0a5d3141c20085e88daf1f4c36b52e783fa140c1d392d08e3305cc38c52e5807e021a966c05f25991c8e3f38723055d4ade0b992b6a5c701e429483290da21b3c395878d0e921c2c1a8812525754b8629083cb24d5474e0bd91d2883318a414d4415882a118420c52df85d2081a96ec629087d4b3695d927104f64b3487f52dba4d64b6606686d90e894b5e06c90548e3306cc12287190e054b561428616a5a70a040da52cb881a4b2c873527182e649c2968c5450ac94b3e27384e900494ac6194828d253e4aec9588746a59b10d409952cb8a0e43f2964c61909e91e7e3ea879f09ad073e0bd81cea58f1f04962c7d30f8d4b0e0b9805124e3149c93852c1864e00bc1a052bf8dc21bb295ec1ef059d49869308738a57705cc29481b4a5731e4425a52b7843a06ca95ac155008648d2950d2a10e194ace09e90aea5631e3438552af8a5618c4217c4eb0b7110b6217842d08f54ab6953853ea55714fc954d26b254f49143d34441843e06ca21fc43f08d21102952c07323dd4a8e1f5843c86bb0a341ae52a18e561ebc29d502d805a00a4816529f8a4a10941a8529d8f1a1b3a94dc063010d0a76298806706bd0a6e14d82bb053948e60b8923886bb05cc1ae52998e0e1b663e586d8a52f0034004812ca52b0024097435d8a3a016c0da4359865e0d6213cc06d06b909d613c82b304e94a4e3258499061a19d4948d19b02c1474e03991d2a51f10c41ac528da51a319c1718b78a51b0b6416982d5170904d6232845f062e1a0a098c135002a04c2945c62324214a260bc804503414a1e17f849b2449163e073810e8b17163c26d858a8e271efc38952858a3614fa941c29303ad4a0618a8294a4ff039c097527d8e561eba88bc51b0a3a445a0c3c171006607fc0c3527b81ce045293cc10d04e507460bd853303a149de18891e68e530abc39b872887db0fb42ed52758faa1f0a939c17d03d2009292ac05324a949c614181b4a4df005c27a526d8a5249ae194834ea4d30ca402f83508f8b1eec3e25267849e0b3a932c17b0a5e13d2931c5b70d911be603c86f924c31f54365525f8f561c763e5871ca4bb14f492dc1b324b316dc3d347198fa61c6292bd2450ebd4956194834f00f21d043e986c8a4a70ddc1b58deca4a3079c118524f84be3a9a926c7dd0ee31f443b847d989ea19542eb847a8d7f1f6435f924b8f2212da924c2d90cb9491e193833ea48b1f4c3a0524388ce11e41d9524185062c3291fc171030d1976324865ca47b0c9c27e8371067d48ee36a86faa473097c27f8037031148de302866aa46b039c088523387160eaa912d225096d48c624283b2a45f194c256862f0d0548b6182812102c148ae18480cb02c5481617e9204a4530b8c2af8660a44f12e4912c31d0f2e1e64399522386261a12910c4290d6b1b04377466d891619b208cc6510cd619b42e9850d09e9044e089800d02311ace00386b50d650d860388360a43f194c30c868308d2176a90ec4b90cee486e8cc878ea4331f4436e4361865e10dc2988360a42f0c6434352158a2e1502909c4ff030d484618b8680a41f185c266853ea41b095c167520b890a0eda904c5ff0c81481e1278296a40b0b6418e51cd82864732901c0e702651a1e3298686a4030fac23d47b78fa61eda738ce731ce211ea8ffd1fd0f511cf63c6873ca3fb1f5437c51fb81d20b3a380c0e7008e09b408a46bd8d7a1c02049c1470125473623d82b902b51bae8e686eaa3f30cbc1ad51f7865e0d728f7c32f23dd09a613485110baa181a8fac49b094a2eea8f5d1eb0dd547ce2c88236879f0f3c8f8c6c30de1196e324865aa3df14d41ae51ed82f607428f5c7e70f1d47a608581070049479e0f38236a3cb121420851e3865e0d828f0c32f0a6a0d828efc17b0a6a07428eec57d0769476e1f58416a3b31cec36ac7cb0da91d663f387588f671f2c3d951d78ca219b28eac7d50e71474e29a81cea3a3001400085030aca0cfc3d987cb0e751dde3f387768ebb1b843c846c38d861d72388c7db0e21473e8d08790a39b1f9c3eb477d8f321df2360c6c10ef5472e39e878d0dfd472624583b8a38f0ba48da46818ca61a028e2c005000213f419f853f23871ce43ea87a8a383079c11951bf8d8a1f828dec0950aaa46d28ddd1990fad46e614f82c3047546de0be817f059d46d60f3820ca367194417b85830cdd197e324865ea3631cbc370c7db0dc146be0c682ef040d46b6198833308f546ae1f28428a35303c42ee8412a34f0cbc296807106b94696127879c952f0b6416b8a968f3b079c17782ce8e6b468439745b78fa61c0a2dac5b509c616da363c6c70e691ac6358879d09ad1c563df8714a3470fac20951a18fb61f628cfc72d233b1f9c375519b8fda1bce3cc86f2a3331f9c3f25197812a08328cac2b3052d464e17882708dcf0bbc10446c58d8a1b9a8c8c2d702a1463e24d82ff02c1) (ReplayFast.packedGroup 6 0x150e3d385418a8613242a051b380ce47e28d2c391012546567738ee908f5464e18a91b8a2030b0c14f50ff8d721c2a87ec3a3248d43ee92384c924d5052e0a5800d00c604ba87ad0270746433a879d1c32095261692c904a8f9726143e550e7a09613f401c87a923aa4aca845c51b24d5421e02b92fca0af14740d9504b89fa14f2409c52d06bd0f7e28d926b24ae0f7a0a5c14b02651f9e8ca83228297018c043806324fe052c94181308297018c8fc88130fce415c06d814b07864164812904b0a3600c42a087a923aa414c205c3a32479052e0a584c108b212242058a8f04ea43dc63680fb2115415e06d90872056439c01890570c6e43d282bd0f121e614642a087a923aa48f487247e79026018c8fc87e721de0f0c82b50f98c8a174c32147e7a3f21f9c8774ef398c60a946294813902626161b5836521d5204e03191f90f9743c41b890e4884714a410e82218f96400a0a5d0f70652046c87090591de6441c817908b00b21494044803124d61d143a486d9019a085c110812f01be1aec0bb898508460584376870f05a2052c0ad8812a1ef146c2a087a70f5649143b1926b07ba016481283a320a543b627d8542a1cf0e8c87250df80621aca3f3d1030a3615043d3924524d6016482b47db814a00923ead0d30a5208743e547d384f618c23e6c0cd253206ca3e5c7490e1a06ca3dfc52f03991eee13d81308f4b14d41af44298a3a10a23d1c4f90a791dee28e877a8f4314749814799809a4bf23cbc051256d1e3602f92b08f170ca494f478982e2484a3c3c64924511e1632892368e6f0f5c919418582e206120c5c1710315060e0b88182831305c40c4433b864e0cea19ec32706790d0e1938342836f05cc0db41af82e606ba1a8c32906a106ce0b981b2836305cc0d846798c9619e233ac64b0ce919ce3258672869b0ca41a646618c92198233bc64b0ced1bd639b86f48dd31cdc374474f8f321d3a395c7990f2d079639581e48d771cac35d46d18e561b4238fc78d0e3d0e363c6838c8d731e3435c47478f1a1d1a3abc7bf0ead1d363df874c8e4f1f6c393470f8fb61c3a3a9c7db0ea51d963f387648d6f1eec35b47838f761f323b1c7cb0ec51c963ea8724849b1f5412646d38faa1b4a390c7d30e411abe3e986ae89af1e9426b47818f46135a3b5c7a109ad11763c5845c8ed31e1422e47678f0e11723b2c78108b91d3e3c4845c8e4f1e0c22e43e98ed60fa2392c76707d11c863b283e88e3f1da41f4438d8e9e0e32157c727055d1c3e39282ae849b1c7c12646b78e4209320f2c70f03c9001e35b80068d5f1abc00346b98d72001a35dc6bb000d434e294805f078649aa857c52d06b1422602c92e0a0ab017c95d4279865e09e21f6c65507d9061e2828186a007017c936466d8ca219b2775c4a524551f96329922281df051407745db8caa176a0f8c17d03e119fe329867e8d07194c34146858ca61a120e6c17b03990e56198839482b7050c0ad41a982f206a20d3c179034d068e0bc81a2834b05e40d245538cae154a335c6510cd519a632886688ccf1944333435f865e0d7a1fbc33307ed06860bc81a08cdf194433747d185ca197a3e3c53125d91d0618b922e8e7301cc8ef4703891646ca36ec05900be4142108c2c3057a0a5a099c21121da04cc02c86dc8697146c19492ad06950d861f5843884230844801870306f643da1adc5c90bd108461ad90d321f2400c87384fd06c61474108836121fe4c0c02b92d686b70cbc801821100c60d6c21990f68dbb1ce482a41b58a3a05cc98081b48423400c857874100ca084406c905500aa47bc0994211a15e43dc801836306f61b7402e90ec8417082c15a82108f8718a432047938a6247da3a0d0af21a6016c3a083632006434c02d813300ce04ec84481d725c91d0636e90f68e0714d4801806723ed1b76801813321f2496c14e90ff0a321b7487d861521a610a486f46dd86f6019c36dc52d23ed18561bd806723dd0a761bd832f08620a72099c13321ed0cfe18a91a4826743e4876861521f204cc92d90ed0a363bac3819303250a422409d833f21cd04ce87c90ed026618561b390e6869f1ea429d4133a1a61f0c87b92fb21fe440487683292112496c87c92850f4e1f4c3a0929f215e146c1a8841b200601940738133051e09ec3e3803f0c7243f42e48615069e4b9422a9235232604521a7d0f921da146c194908924b64a143d387d30e820d4420d900300ca42bc0738133037219c487c90ed0a360ca41a78351093a400c03b8eeb01b213140a090550db61b7497087e70fa243ec3f287930b6a19dc25d86a906020c2c60347c3a1a604ec85790f70f860a4c21a81308f8743fc88090f721f243b431c90fd04c64be42e487a90faa1f0c97490e68e1b1cac386525d883604ca381d25b200643e428d853f0f4e1f4c381902d215e018c07392cca4b743e427e90e68ef705cc90a821f24b51ce606c9002885305cc10f925c868312b490b433f80720ca43d487a70faa1f4c39c8741067e0d041a8834f07fa12741c5845d0ef610a2981d2712603496429f52d3870e47da947c531251d1dbe3ed876e8f5f14643d752b3864e0d02907c173036940b60b9851d25a51ebe3d787cf241d11060b98440a00740b487b9003256640b4801813d027e42bc844807124fd4bfe22e877b8ef61f443c252fd8a3a)) (q (ReplayFast.packedGroup 6 0x4d261278272a68f11ac1db53458c124d0e08d829aa6831cd4330533f87160ea2993c481264d4cf62d48319046601ac11b533ba33219da99cc1c501a208c23bac6e90ee94c9e3509326a66f12940658164a66b081c999c50f034d4cc6172932f8aaa1982996c18d04e14cae2ee8272a65301ac01253278af6475a992c7e126471cac259531b8afa02dc1065319a3e20f42985d19b02c54c262cd8676a60703ec0a852fd85860822956c0950299497e3a787eca4b3184433a518b85b6027c081814c8efb1df43f651758236182414c511f837208c2866c0cb1779416603891f8a08f142c8ec50238a5206ca3a2c6f923b1132e82c90230e8a014c26547458e8a132e26591748e8b416481192fd20b2408c8c5836f0a361d1436485b7248a411c1a850a3a6160b3a828c06b20a1411e20d90592046411c92f90cd027e49fc8515047a08e01ac034911f219a049482a515f805a1be498944cba08e01b48af84caa313147427f853ca30301b436d515f8a5a478c98d9188a26f100492c506f8d9e1c2a812c06b2049411e9819059204641bc026915f005e01e436591d5255a4c2489b84c92566491c1fc92b5208e0e8c8c05137a6064164811906f009a457c01780790d9216dc98c911f256e44da956d059255a408a990c25f03054c7e21991e2a6334c648c5531d808e144413681a6a6334164265852f263245d403991e323ee0e1c98dc43326114c668af905920460dbc837804d005e4c5e27e931580f24a743d69284a62713fc8ec531180f2421694e9084a61f1c74120530d8a360dbc016927d89fe49f2985c55103e14c2692f90cca60f13fc28b90ab23b14636014804d00f1132e98184cb208e46348c58517230243cc8af53058052145c93ed27d00f14c0e8c590592606408a265d18b20b2408c265930386ee4602974c397248d1d1682c80792045132e98190592046035c837804d00f2035c837918d2316145c364929d0f6e1eb489b853d09964ba43a25303a0b2408c97ec02f22bd4aae28b83c125554bee959924707ca0eb43ab87668883148c22052ed8836478a96cc26125b14ba61e29180a5c3142c92352d98a12062287ec50b21f94a7e2908029253d4b5e1c78552a59b093c14c52bba5664ac639f86d100f14ab609f90a2a54f01e493181b2a53f0f0492a525fa0b204f481151ff8a6a07328f0c36b0a79476601981f9247d46e602d8281241d440e21991b2a1f71dc43b45059a2be462c8c083710a821ea48ea840b20b143d628881a6a1df00ec1b3818923fe4a12875c24f062a0a62872c24124be1502870c45f0879437e26c91f6a1bb010404350db85de46d286ac0b7076943460328086a19f17fc1f650aba3fa1ea429e50858f5a15021efc3c307bd416606d9046930b1cfc35e81888143073c0e681a7067e0692003c0a10daa001a1ddc51d13090ed61da846307750886294805f043e0f0411050538afa1702828c22f0a5e47b2812c22f0f7d052e2f584f4819b03340a5905320b204cc1b180db204a4136205902fa3aa40ae3d48540819b04cc0a58363019a40ac875805907861d7c06d902ea05b0c3c191475f806a0e8c3af4761896e1c9c3c8475f87ba1d843af91d5248a43ea815c059078642aa2a1c0592112088c96c4423849e09ba122c2a5048903360a580cd06f6108c8728363026615043d491d50816150a814c25707d9033606690eea04f07bc27a47bb8a1a19123a4c5bb0a251d16111859e8e87146c27e92aa819b033403291e0884743c41bd910287330e643b240cd819a4144099814b06c64164829851d20961ea48ea840b01b64092066c14b06c604cc06683c300b2108c86a851b24d61d143b180db21ea0f72211c14b06c6033409990d30e921c342948059068a1d0c10e81b70f760484211474382960d8c066813321a61d2438690e100b20d143a1902d08451d0e869874302e60164194806301b640a4044927f025e421406f90de819b052c1b18133019a4344033904d21aa036c86790f5204e0f7436bd1b908150d362818089006a07f405191d9248d0336099814b019a0d322a1c0db20550d361b190dc819b0d8c06d806721b6150c10e8057069a43ac81780890746033436b875f07b9436e87090db2052147487090f3a1e6102a94cc4b102dd4a0e20781148f771eec0db50dda1ba150c878526d874248f2872d0e906f64392917c317059d44262408666a20f1b848c8510580c649fa87bc05b205942c63b286de8fab015c3ea4985930a421a2a1c543210d42b60aa8112a09b0f148f1852d21ad0d361e291e30a5a44120a5c133245e052c82c85410f52475406d90250816414a0a5c133029648bc82690ad00ca1e9485883c301b644241e1805521ee40bc883834d0e8a1d8c1ee83a321d5441e2129106a21343dc8815107a20e18dc884525b89f614fa858d0f101b640ac2a087a923aa4394205c035081542b603287a5215a01641e190b0a4b3141c959523782460484661504da45e052c91b904d20a2416402d851d03ae2cbc092920f0a8716dc2a15257a3860cea91bd22f029604cc8d981d7084648ce0918b2e884742b41e184228db31b64066522fa36648ae3e58132a45308743e650b1a16242ae28d926b254e1502211d0a900ae42b421190aaa44710046a552138992491a36cc6d9000d47be20891df88e20eca8dcc7630e75) (q (ReplayFast.packedGroup 6 0x1416400821307a2009c36793b1275e1414987d23f23a34c3c37d46cf85920afc4008233046e0f4415b820d008e084c01391d1277e1b3c9e281fd04821c6c3d892e7276d4f16713836927911b3e03c86cd0e3a09040fe8e270a061b3c71b53bf842638fc7b481fd1f960dd487251d1a77e013c02981451d46474409793c5279f04fc74853c5809e4744219813f1d2d47462a28e171d6e07f41d391d0a77f014c1b193c9278a4efc7c653c986c64efc71553c583fa090438d87b125ce3d4c9dfc53504f14ebe9d88e1b1df6090438d87b125ce3b92400c801277e4f1415b82c9041a0f449d793b103be4f229e6c49b271d4f260a38acd0446034c72753c5a7920adc164820d07a220049d78545276214140c386fb0f6615941d2871d278a051c0698e62a7934efc15b82c9041a0f4440093af2762373470d8505004e48fc8fe87a91c6e145c29e83751c4d4efe15b82c9041a0f4440093af27624efc70d85050a8a009c9e4923ea77f119c23c83d107720adc164820d10024ebc2a293b1277e14140c393c98df61ecc9dc8564a78b088c12053bf9dca4ef61d3807f15a54ebe9d88efb1c7e009c0c386fb0daa38fc23c8467275d3a8e09f8ea2a75f0edc7d383a508f211bc2338475028e2db405180c301a639c2400c3d1056e0b2410684790286119c02383b910023da471f8ea3074e07f45188ad303264c1607d8b7a9003119c23c83b907a2010415b82c9041a20049d7814703fa4c141d38b6d277a034c9e453bd96da11bc15f81cd0a661a1c5db859b17594c160fe8de7277a3c2c0e685351ea63d84029836f09f24c129dec21f159920060238041004e064c9d788011bce4ede09f8e8ca76b10c414c480183fa050c1d3850325ce28c45bd87b50e7a491c1a181031baa0dd474d43d1856e0b241068479028a119c0a383d1278a05e40c0888d277a00941dc93bf100207f49db93b51c6d2006197846708f20ee41648143057e38ec7eb8f651f124f341198f1f043e22f404f8800a79b148401a81d31bf63f1c1b48053279701e4978904aa77f0adc164820d08ce11e41dc93bea78b0adc164820d278a4f349d893bf910a4ee471d93bf1ec94ec69e593b11c754f3623c846707714f2e0fc81fd1ded4f269e48223043a3c8a9e4c47908de119c23a8e53043e39c29e3c14701a54f1615b82c9041a11e42338f45278a388a1e8c2b70592083423c846707a23d1471193bd278b0edc77081ff110a0e9479c53bd9c463d1415b82c9041a11e40a28467028e05e4446802507723cc419783a70a0600d479a93c512f6491c042873f1bc61b449de53c586ce3d026e5cf0b043a396a446c145028e372a1e8c3d1056e0b241068479028a119c0a3888d03f607f470d8179004a0ee4713832f09be38ac0d293b91c5e0d944bd93c1810a0e029ddc14701a6084c9534dcb834a05e426f8024911b0adc164820d07a2119c23c83b9277222160a28147111a223c01243d1828a051c1e880251eca0adc164820d02f23bdc71d81f908f2119c1dc93bf11190f4615b82c9041a4eec71d85911f8e3c7c1978f8900be14a47b280351b960b240a182bf06ce13f49e0873d0e8e4acc923840b24d60d441ce83e5093a1c9c3ad83d1018208741188801013e22129e0c5290f5a47847d153bb88f20514233814702f6009419784df07724eec71d8f651f1200d49e08ef7034a074c6fd8fc706ea4f0e0299316a7833d940fc888f277f0e8c7d153bd80a601e29ddc46708f20ee49db846708f20ee40fd888f27734ee471383a11c5d4ede26f832f276e07f444793b9874e0e947ab53b7828a050c7138e2b1c36140c0d281d31b9a38dc01783750a3614f43d491d525660fe409f81111c254ed671f8e3b09f20adc164820d1c46051415f81471c3e08cc10f93b303f6386c0bc80251c4e0cbc715805f06ce10a29d9c145028e22144418024a76307ec70d46cf828e0514713851702f64ebc012832f09be38ac0d2836703a614f46e687ad005e014c36753af8082011c6e6813f1c254eb6091815e8f0b121c1798784a757027c0a945758ad215d427a53698d364da29d4c69b05f2123c9c391d70bd64e6a9d3c6570a9e11ea9d2c17d02f608c29d1c4990c961c9a9d0c26d27014e7e0f68236a73b0cc41d8539b8ae6159c27a53998be6180c27a5397892a126469d53958eba12e29c9c35306f902ee05d815aa72311c4235843ca71f058c9c6d1eb096d40768a6901d06d2458a9c5c4890d3a17dc9c35389837208d2926c5e50cba49349c2538785f219aa9c2c3e5080d4e0e247936884070b5411e8202a70314440d442398c4212b4341423584720af411a5325a64a1e1a101c1e304054dfe2bc83b0a6fb0f943b2537b83720a6a9bcc69707e716a41f95377862a06e49bac21104650fce18c868481df0fcc077537385da475a9afc46108791f769af87dca6e30c342538676a657143c0d251f381e24caa38bc0c123e508a638b82288347143c0d1536f8c461a0a9b6c64b0c9235ba38bc6f30e2d4dae0dc8232a6d30be48eb53678d224d962d4928a875b0e2c1d653638d3a4d862fc866aa6bf1dc4203535d8c120a6a9adc1c525014d6619c833726af1ae43c053558aee15ac27a5353860219d29a8c2df0bca197a993c2f7264d029e05780a6a69f079c18c8236814f029c012534d831a07529a5c6290879) (ReplayFast.packedGroup 6 0x940138e371f3e3bb477880471f7704fc74d4eed86e63bb48234faf8bd6176a7a6c07924c6110279ec13f1d253bb68e590fc8f2f04e409b8e371bee3e7c78d8f6100a200a41d1837300f21b2c36491d50b6e491c264879703663cf47344eb784664f1a733c029005e389a6a5c32302dd028e91d80a2976316dc3cb8e688d9b37ac1b38de6827304e41a7c34f1bde0dc46f3434f86ea0ddc7ab418fa3fa0d3a09ccf4d210a3d347338eb708f2119c0a381451cce0ecc045850f02f23d346a5832f004a04e42a4858903e6063c776918d0d9a1c745d881369e7b084c9e34eed870e2cca09cc47908ce399c1d98f4d1a963bb409c8f5b070e0e8c6a641399e9a04e47334eed9f363cf47ab4e67826e3d347dd8faf1dda4c547334eed82663bb477d851721e63b92776c13702663bb47a68fbb1f5e463436591d508163b927ddc029028e146c029925522be04cc94f8fba9a9704dc7a68147210a00a46a58eb71f5e146c02992cf24aa04cc1e08fbb87863bec72793bb01a608bc76e4faf88f211bc2338475232a457c9838051009a3e347878e5f03be4092781cf53259e3b9275bc02908f2119c0a383b307023adc7a98f570a36495494f83c31ed2396c98793c49d6f00a475b93c31ef53ade0bc81450286051c1d190f312f62ca4546851b004a064c0238c6b01f63a426a5cf4d026e421423c81450286119c23a8147065e3adc7cd8e671dda05e40128f5b07660e1c02383a308223a5c54680fd1a95399e8af930700a201347dd8f17275e399a75bc1371e9a421498a8eb7146204f47564eb7811604dc7a690851e0604e61978145028e05e401280471e7a3a3451881391d6d3eae275858c9e7b0cbc79e87a923aa4ec4205813914623afa79ed2f72096145428c8f3d1fbd3c0e98a832f005215242dd852d231a1b2c94e91d50f5a3c0c0bc850f276213d47ba840b209644dc28c8fab0ba63eba9d8c145028e05e401280471d26102c746518d8052463403c8051009e28c475793af1c954c560fc931322be1bec026804f0e3a09041098a31278e392a842ce33262a4ee470d802d210a01e402793b0a7734c541978145028e05e401280471c2604e49d8ca311c2d4c56715851b00a6389c01793caa61b386c71592cf80a64c322a1c0890796150a7a6cde71be637346f78f4d21e53f5e20d812e9e9b145428c851b1c0e37ac79ec43123c5382e2dd8e0a9e0f16ec2c34e8b80a60d42711c1450286011c0884dc78a92499229fc5190a7d04de7a081371e620dc479c4a31828a10cc09741379e8228c478380271c4611e40a18467026e010401f8f311dc23a2c79c83b308160e8c39f86bd031203ec50d8083151904de7a08a31004e3cf47118de3026e371c03c4f0789fa3cc274fc199040d371e36591d51e62102c79c4137828a014c028804f1e6a3c1c7598433026e0a4c7988f391e9a0e8c28c91c494633d040a28147146200940bd8f070a3a3ce47118f31175f0dc48794a319e723d04711847908ce0cbc79883b31e6a0dc41d1897b0702102c39d876307460dc406c83dd0786395a282c145028e4b3a1e8c4e30b19062e1418af48117022c798808b1c463d141e8818b03fe1414770418b81160f440c585058082011c6f1813f1d15062e23384790772022c7118f45074e140c1e882b7059208340c583a703be2b4a0c5cee1028628c4013803f1d1603ec0a1818b0dfe1cf46e383428117022c1e88baf1bf6010477b8f651c76009c2828fc706e23e8a282d0470dfe1cf42824baf81160f447b280271c762ebc77b804707092ebe7e390470dfe4a741ba918d00f24c1c73680511fae4f1c1178f1e8a0b43f47d14385827e3a7a045c3d1056e0b2410683850116141423a8467007e104423c83b9262a07f47ad83a7175e3a5c0a18dc781fa28c2282c08b070a37ca121c0890145022e15b82c9041a0f442828385262a009c23c846727620edc6f780dd1bce07f41d281431462371c0a3850327720d8c923873b0daa1c7406982130116090c5d7831b08a205ba9dccba723020d946f553b1a62a11e423383b9276200fc74681fd27724c129d8c46708f20ee40fe93bca60b050c518803f00820adc162826f26094c560138dcd0082389c9d88e1b1c6e1e2437f873d24da38ba1c2c50507a20e1498a8e2b1c6e14b40138e2706ea13e4717926d23aa1ea429e851923c638cc2188e44a62b0e141e880271c6e014c27c836f26294f261d38375248d4f167b093c51e150e169dc83849763090410993c701b90e161c2847908ce0edc03b850507a2009c15b82c9041a051c06e8bb11f3e3dec8c0836301a608bc78993c580a214749dd4bb1818207f403b81471766171c9df8ba7070e13145d891f501a64e3c2d4830d176d4efe1b1837723023e121c2c47908ce0edc0fe80770a0a0adc164820d068a4ee406e80c1277e0db45d98ba70b8e0e142628bb109364e3c184830d16da16a45db53bf868a01dc7cf836f07022e9a9dbd2b1248d4ebe0a3930f845e034a400c07701b90d361d3834c8f6b1ed439e92468117030410980a304862eb404582ff05ae12940b186ed0dc21c9c1fe81508d9f036411b45058592200410983d1056e083428280270d9e4ebc6e680411c4e4ec470d8503261d4ebe0fe82410e361ec48fe92e7030e379c0208ee48d9f11e42338e3f1bfe07f41dc93bd1ed1)))) (q (q (ReplayFast.packedGroup 6 0x3dc7ab84fd1c5e04dc0a2814703a604cc8ec91fd0f5201fc012832f1ef6063e1b381178a36412a07bc0970da605ec09b8145028e03dc08b81d3031e0cbc4ca418f831e3d847788f85074600d40fc850b247e0d941eed1cb248d063e23c846f08ce11d419e818f081643cc39f851b0d7a4c4c8ca418f9ea63b9428d931309fe42aa08bc1170a0a063c19ec36b06e23d4a0c7c505022e1b4c041852f039a084c07b85910356063c7a9833d0a36016404483c325b5063e0a381450da605ec0c78025022e020c07b847908ce0ecc04582b702860afc1d1840b134e1cec2dd876307c212c46a5418f8a0a04dc08b86d3012e020c81280f705920adc0208207031e0e8c205873b0e7e1d8c35e83dd2626393c1e18ee68a0b1b4c04b817b010614bc0a28147065e2b54012418f80821e5c0408ad0822f1b4c23c8467012e05ec1d98083204a04dc07b82c9028a0adc0a38f610746045c1978025008200fc1038ef11d3607e498241179cd23d840a281471f0a0d941e189970dae352207bce370da6020c07b90251c1e025c0bd8145028e045c020818e822f05ec71383711c1e05140a38117031f00941978e2b02730f0c4344117807e384c70d82b7058a09bc12f808115f103de04b86d302f6389c0e98e371c3601fc01d84fd06e205140a18147004a0cbc715851b23c21ea48ea91fd2566062491c83f904b6045c7094083812e1b4c09b8145028604e40e9818f0106386c71b8e3f1c4e00ec27f837125ee1ea48ea91fd2566062491c83f904b6384c01f8116810704dc04b86d30272074c0c782b70592081c23c84670766020c28288850f2e1b741b880f6910b11e409b80970da6119c0bd83b302720adc16481d3040e063c045807f110914167c28ef11f963d841e081f907462eb2041c17b028a051c1978535004a020c8fb418f9c5e3d5c7d38f9f0266411c28b84fd031d04e604b86d302f604dc0a28147159a04e47178f9f0a0a0cbc8ff80250426010409991d12625141609c8f9f1f4e025c7ab8e2f026e3dec1b3854312f104e604b86d305920afc09c80410a0a22fa09cc137012e1b4c566847908ce05ec1d9808b05920adc1038885027214d456ac08123ed04e623c846707662b5409c8c6b074602045d3836506e23e12635cf5307823da2442c145028e009444284df09da16342c488910b8a0f5c350889c959b07cc6358acd117531ae020888c959b1e5c56683711c6e07e47784acd82f61e5c0a28147159a1b741978025004e00fc63581f91de23bec28b90f298d7050c70d8e371c7e384c285851721ce4bdc3d48e3323fa0dec0c4810314312b363cb8145028e0d1407b813910d22cac36bc081004903de0fc83a31de23bec36b80f6917f1b3c0e648bb9c5e07e40994797a31a389a39ec0ff24991b4e63586d28dbb11e4237846708ea38ac0fc91948da743f43698137117e1b743cb888326261bfc39e840b1b95220e734821d1e351e5e76e821d1c9d1b7645f82bf059208c415b90fd040e050c36e88830ffa027c92188ba8dbb1b4c09b88bf057e0b2411886dd056e43f4103809708f2051423381470766498c3cb8025159a07e477283711de12b3603f8acca4c71b4c15f82c904621b7404b8479028a119c0a383b30f2e0094040807f15c922fe15f82c904621b743698097026e38ac70f8e0f043a22fa7efc6890cd522fe1978145028e22fc282802523ee021442748bf88f2119c1d9808100fe2ba457283d515cd1b763698097026e0b240a282bf028e3f7c63582310dba387c70783c3043a2ba445f899580fe009236ec2bf059231ac11884791fbe0adc87e82070da6025c09b8467260e0ecc93183a3132a1b740fc8081174d1b7676e86dd1c9e14a41e18089043a4b6a4cac145028e0094442899503f20f0c727530786ca498e7728e5b1e1607e41e1821d16dd48a61b28f609d6f0b2415f8eb69fbf31ac7ef518d83f23b927efc2c908f2119c1d986d3026e0afc7ef515f8a360dac87950fd8da6025c09b84790592051415f8467028e05e402083b3004a1e5c6358fdf84623f7c87e915f1e36394c785836b078601643af515f8a52087472d836521e639a287ec8bd11820e8c842c3c31cb53f7e70f8e0f1ddb0f0c10e88c098d7036404b4797865e025c09b8e2b1ea60e8c06c832f1e1e0b2415f82311cbe087445e46d3812e05140a386d31ef60cbc3cb8a8d82f2010401247979e2638bc04b813705920adc15f8207026607e406c82311cc60874566807f27651b4e78980970da61e5a4bcc0d91cc51e5e7178097026e1e5c045484d828a051c425884d00491e5e294805f028e034c7318089256e48a438283cb23fa3e9c2a487450b6614147cf8041262604ca3a2c5bb1f651b4e16482bf0d67036411841398d6638aa04bc13702721e5c04b46b3878238fa19ecf691cb6409478540f787820f7204bc479028a050c23381471c6e37dc7cf8f8500520db419480531dda1b4c0fc8ef102f20ecc1c08f61151a25e44bd8097004a011c74d80f70d9601e207bd1d50d6603dc19e46d39c6e37dc7cf8f851dda0db423c81450286119c0a386d31de205e41d98381151a2e9c4bd8025008e066474d80fb18d51b4e776805306da00a40a3929f00f21d147e586cb09921b4c1218e692776034c1178f1a9ddb0e8c7b04797826e04e46fb87971ec2051c0a2832f02f6) (ReplayFast.packedGroup 6 0x4acc8fe85410f5a4a7403c804d1c9e193c72448018a92174c28692648f131b4c004864d00561e2403c8051009e3abc5188f168f13076436980450086003c326802b253a1eb43c4880100a22b52400d29d0f5a1b2c8ea832f00ea3c2c6358e870a9214b489b904b1e4e14642868f2b0ba613d23c4cee51dba13f437fc51d0a791b4e326802b065e05140a3808b0da60e5c37f878900f21b2c36491d50b6e200491e8ee51e1605e43cc802500da396a3c4c145028e012c028802502f23b7237fc1d90c9a1b4c015832f011621341cb86cb253a47543d6923d23123c2a369c02b065e022c32681d90286051c05f81f30da61e2437f929d109b01e4028804d01ae394a369c075028e050c05f8205065e022c7708edd00a2147403c86c9253a16dc3d6879920ae412c369464d80560cbc0ec807700ea009c017802d01161932369ce5b042622fa326c35d1dc900ae0ec80750c9a0004013802f00563d4c28d8f571e063a3410293a11eda035c72d925b07864aa2326c84d0da6025403a8143028e3dec02980790d96475445d80bf040a19347ab48bb872e372c7ab484d8da62134365807900a6013406b8e5e909b025403a8479028611bc2338475028e47548fe884d247a0e5c05f81f3040a1e243269194909b3d4c28d925501ae4212369c0450086025436986cb00f2014c9e746d39e0647f48ea84fd256619347488ee70c9f03fc0c4464d89fa0c9c029851b00f24954364929d248a1eb41a886d30c9a193c6e481710d6120061cb8f39247a3cc2369c49d0a3613f48f0924707164bea1c2c0510012009c9dd435d83ba25e20ecc083174e200403581d91a920d7470f8f0f1e464a7c789435d8106200403581d9174e35241ae80691b9a1474041804b00f21b242db9057070a087c79a884d24a90e160418069027a3b3a1aec08300963d0471b8f1b1f9600a47a641d983b201d42a48083100201a40358ba70da62b341ae8f851e363b1c3c683851fa10d765d388010da6020c025835d0e164a74733807886bb2e9c40081d9159a01d42a4808300d201ac1c288bb1e1e3aec1ae8f929177020c400806900d6012c6a546d391763e7c1b78f7a83b301d42a48083100201a40358ba70096383c0ec80d11bf50766041880100d62e9c00b801900ee01d40a1857509ea143c2bb83811a9207643698a1915a2027c5944e0f8a56352c7c28e2b1e1e3aec7bd8f9300520ddc837835c9a97383c0148e171a963c6c763878d1fa1385e1b793109c1f38dc70b8e1f1c8a0dbc3c64dfb810620040348dfb1b9b00a46e64dfb8106012c5d3880100d601a403a85bb1f2a37ec6a58f1b25c63b1a6fdc4e500ea16ec2a48083009611bc15f836f0a3601e494e87ad0b7214f434184fb0ba63f9a6e6c13d1c2d19ee73a852b0cf639e26e5c4fd248d19ee2a4867b0b7616c26a4cd4906de352e1b68f9e9a933e141bb8f7a974f020c03b8ba698d73c6c79192f71e152e9e03680dc951b473c3304979808a25e237cc6f91f3d25e6287820503491f3603e83e08df348a47c243e181b6020a1c2c52b0b6501d603a8fa2811705140a3817b00e6009203ac0751dee3d94233847907620f84736808b1c76050c0a386f91bf60dcc026813903e602fc02183848df30b2415b8143028e00f410480be8273142c01d86f9247d01d60458e3b028a051c0bc804502723c7c3e68075004a3d941978f8900be14a44bc80d51bf600bc9dd4979811638ec0a38045028a01d47a28179004a0cbc7c481391e3e0b2415f8e6d04623bb203ac0751d962a347a2407592f23e243e681391e3e046c1f08e6d00ea3d12546c9791f121f3409c8f1f00d21f54736407585920afc06083c3043a01d4118807d182125e6038806712f11f3654687cd1bf52a36546806718d52a360458e3b008a05e40a281471a92009209cc139174e37ec0328a8d1a930cbc635cf6506ca3e225d3c7cd027304e4032806f12f33b2c09e8dfa8273022c71d804502f205140a38025065e3e241f08e6d078625fc09c81d3070104e60a3814502f2022c71d8045004a0cbc7c481391cd90f8604580d71c75022e4bc8dfb174e39b404a808b00d20f824bccba71cda02544bc4a8d828a051c5464ba7812a2e9c6fd8c6b07863e24033808a98d731ac78f80c108f2119c04a83b705920adc0a182bf041a3d14118821d1496305c04f8b6e98d72e9c6fd809500ca022a5d3c0c1012a20023e6c3771f8d148e1138523078a1f3256ac3770a3a49f2566c0d101052656253816292f3018404548bf80da4f1a45dc36d277d2236023888c910b14c41af486b85ca1982426cf3907823cd23cbcb2b01962b923b1ce6906d6397a3a2c6d7078a0f0c7c6473180e647fa36ec7130e611b5e23c846f08ce11d47318e710782397a1efc36b07bd1b4e9868e368a0b0db494f43e1827a3b2a1eec08307ba37440368deb00d6377c2948dcd1bee37bc1b590f31bcd09060fe824087bb030406e41378d2a1a0a07bc6210871025e01d850b07ba411a041c0f71f3e025c369817b01ee3d5c0a2814707c2020c0208025065e3dec1b3832f028a050c3fb885d06fa04dc4358447025e21bc0918ebe826f0fe407e8e231d25020e07b813701060f8404b8f570116152423c846707660b2415b8475040e22ec4268ad3007e02045688745066a162456b850d082d0f8604b86d302f6)) (q (ReplayFast.packedGroup 6 0x4ba78dc45f02b53c5e17892789e270bbc1618267040d3c3e8ce8eeb1b353c2e04a8dfa9e070b0c15a82c91d9d3bee16182b504e13bde0918cec9de3094c2ed4eed84e209cc02381a49133226444e84f493e727cc4fb84f49dcf094c2f7921e868318841a04ee584a20092770c5fd0c7939a6177879d236e094c27a4e57890a395c20742299dd60c24114462d8c5a39a2765c2331d9608da767d1b7204e0b3a765c06b039d3ade34885c49d47094c1674277865e0df2107c20f04ed3a6e0cd820a9cf31e9c92290888f831f042f44e75821a056a736c5ad09e939a631584f49ccf1f4407885dd0829398e17f8162817b0bd405e820c9cbf16a42df4e5b824e12840b04e5788e20ec2729c2ef021a02f40ad4e4f89ea38fc0e382969c97093c703420f8586083a722c5df0f3d38fe30e862709e938ee0ca81d69c6f06340ef4e3585de066c0f382089c67168c2d384f48ebf0d943af4e2f8c964872132c36b04c9148e02b85229c5714743d14e2786d64aaa70fc50b21dd386e28d91e08e870d9c3a14dd18bfe374270bc49523551be628b87a28a7f13ec29f433d867a1be239ec2df0e790eb61eb83ac9c1f12849d64e0b85ba4c0a703c2ef265900de01b93209c07015c95b471f865a1c7a390c32d0e411c96196872487d30cb41f446b782ee1ada126c177049907960ba81e4871b0cac1c64dff85c24eaa6e4c4a71b912e9e1838ba68ec70bcc3b14dfb85ca054a6fbc03b25c137ce02f90229bdf123c9b44deb807244da6f3c32f251d1e2e02e878a9bc7123c9c347a580e61e926efc30d233a46642538dc902c2182408d843c9bb70c642d681bd23813756085815a9ba3093c93c4dcd894e1f5c3f1919d23321b1c0b19371044648126e4c30d0ce9352e17286e1234205448f987d09a9303f4635c2e502a12ec60dc9280974f127c92c4ae987620ed42388095082e03c40a64ad58c3a189c2ba4acd89560c5c3414a3188fe131a4c2c4a7233a46640b082850ce925f624c84b6917f17fc20948bb8242463a441c495096d213671a8e3308f5204e91081609003128409181608f9b12dc3ccd21b0ce91e5e18a911e8f130e2c22e47638bf219a2368c2c305660634104408f846608dc04793288d9b0bbc0c692fd26591b2e2c1866c8cf70c642d486808c9f187c964447981660bd40c691af03be0b0c03d807f04de041493943dd8a1a371a1ddc06324050d3e0a281470f11099602f92aa836b182c3cf41b3a60206ca045c281036900ae2fb866a804f00ac013808b1be508867c08f5b06ca3e6a013c0270117088403383e080eb02dc2c2402780560d3c1b182211bce37dc19783bb01160f740218dd5008a376c0138dff10024bda013c02b07ba0884197834f0776022c058814500e605ec053807506c6379c6fb84fd004e010c6ea80451bb60994701850d0a92382c2c443bb9bce37dc6f183631bbe14741dd904b1ba21e9c03685b708f214b445f91e3042610cc0d9805b1bad11e60368eb6869f00ac6fb834f005637dc01583dd1bce378c110832f08f2022c6ef80d70776374223cc4fd0012193c3d492f70a7a37fc28c88130862381a110c22100561e6436883dd0d9a379c27e8deb0a3637bc8f087a90f4e491423c864fa3fa475427e8027008601149598dd50c9e376a23cc02b07ba11e4025867b24d511e623c867b87861b2a110c22107c111e60a2814712fa25fc012433d867a3dec1b38f5684431b443cc82c9057e0194030823104423dec72f833d0ec508863cc86d10f2e0afc03282c900c208c4237847900c601d423384750f9a398c7298e4b06d608843c6867b1ce11f363cc86d1057e0194164806104621d8c1b3836b1ead1e5e15f8065059201841188f351e72395c1b5876380f61e5a368cf85005637dc7a082c9057e3e7c1f0806500c21b443b1823111060f0c03d8ae88f331f341c046d180ca018478d87d51cd1099689b826513091b2e06b8dd08c9b00ec285923e870b0f2c7bd435d803249ba0ecc0d7010504e623782bf0d1a1a12015c07700560d3c0158f6106e63e7a015c02b1e823d84017864d1e361b2c7c281390a52014403c838517621b2209cc02b0c9a3c6c02881d900ee01d409c835d1de11b2e015864d1e3601440ec8f411ec200bc03a8143028e1b44004806d027239a403c8ef10d961b2410291d50b6e02fc95b839724251b46197802b03b205140a386d11de21e260bc804500491b460ec864d00563c6c02886d08c9b00ac0ec8789065e193404547899ec200bc03a8143028e3e1402987891de2081402280bf072e01e47cf86cb23aa491c06b84c91cd20f0c92a478980a61b4609c864d80863eea09ccf610a1600bc0a1814700f204e436581f323aa4ba405f402b8c9a00ac0178f568057193401586d10f32012c0368f390f123c4a3ccc6d10c9a3c4c0288f390a3a4eec3c4ce6320de1e62369c05108511b460ec802b065e022c0218f3d0c9b00ac0ec864d0da6002402180450f121b449d7884d11764bdc75148bb80121eb494e8079009e04fc73e8a311d2d21367728e8d09fe3da428b853d10031ea48fe92388da30114021832f00ea1b447728e8d1cb613fc02680790d964a748fe87ad031214f413285190a2e3db47b888011ed11b460228043109a1cfc8ea86d10f5201e4825804d009e14647258e7505264a5a426d02b09fa) (q (ReplayFast.packedGroup 6 0x2b8aa2ac4e109de16321e8c4d907a1514e1588686a8a305ec0ea544f8dc237fa315c3170c564feaa26c2d705aa0b6451e544ba3d60582a24c49b271a0582917c653049e48baa23c06900d647fa772d1b71dca0b3aa22c49b09711cd616c873520dd510e24d82ff288312e48f58162a71f126c17f938ea87f2dac1718c0a8e2f46648ce81e7062a1c5a9d0d3b9257e396a2f6c5ed274146c66ff91b125c14f6624393d8a87b0ac4341543b86122002a1cc50d0b114a260d192890769500617286e1234237ec3308095280146ee8dd86609def048477b5437837208443cb54358a1e06a2851c01b04aa428aa19c489082150c60bf8021002e04bc14f4dd58b0217d433440b989120bd405c8dd4a85f056c98e8206a5fb0c1c97e53f181f64fc29e2c315278950b6314812ea8570bb418793e8a8530bb40155427844e443aa12c047040d508e0b992ef0361508616c8660a83f182431d541b8c36506aa0ec61b0c4a4d52a0dc6250ae91f6629887d8a83303fc9c25417a8261bb2a0ac305061a33e2a09c1e305b61c3a05ec57d0179504616f865ca81f1364287929e885f1394217540d895e11ea8c9c0c123253e0618a81b9061a129c5d88f81052d502e31484490c7d1b2e17b86caa8130bdc2f5866aa80f0bdc16753afa75e1bb2a02c1910415500e2878584a7cb18849f254018aaa082a9ffc3130d2a0c8a9feca21277f0c4417493bea7f7095c14b53f983720c548e043f587ea176a9fbc4e909de16ba9fad19d23321c5a6c9c49f0946364a97ec49f25f94fce0a887d127ab03c49ea53f181fe2aca9f7c60927754fb69dc91bf26a14fae0bc817b03ad00ae243802aa7d31a7c19153e78d520c8a9f2c44925454f8e2bc8666a7bb122c9ee53d183ae4f440ee53e1894236da8c9c11b0c1216448c953df8b2208ea9eec57f20af17d4333466d862e415a0a5c48b0cda19ac2b6857f02954f6e1598298a7b317dc33353d7862a06e49eb86f30fda37249b886090b224dd29ebc30d094e26540b080c102364f4e9e98796826f0c5c3118136a7ab17748ed47e7861e1a5431187e6a7a70b0c5d853af85ca4eba9e8c04127014f3e0e28230851f0a3c11853cb84aa0b3a9e3c25707db17b41f653c5a33a46647bd82c30e2d4efe0f393b30fd21bb438b53bd8aaa0ed29ddc5dd0c7d17ee2fd85ed1cd94ee616e810302a14ece17286e123424eca38bc30d0e2d396e1828e5aa76737ec8de8660a7631b840a853af8dc246840a882630fa14eb61888322a7571f843628e0aa74317ec27a5387894e05829b7c045008609ba9b4c2d5040139b62d58e6ca68f13fc0c4532d80120442994c2f3255a19ba990c273008e09c298ad19b21e54c469568668a61f129c1868160a61b0bcc30284870cdd26561868994a6174c04020826ea10b421459040ab83da02ac8d253098b22030411a5307888e0fac8f2419f8a1a161a084c109033e09d2982c17d02f608ca981d371061a129c985530184de4b240d250fda1fa43ca97ec6110cf14ba612785fd0bde393a95ec657257948861f58447090a103a0f0d1992442192c182919d2332265497480c10e46078411b52fb890a476a974c307094e372414581609d47195475141cf846e08c429781ce9fbf0bcc2fc8fdea403121490052e38bf21a246f140bb891a0bc405d4fa385e204247d152e185aa0c724d0c9a1134a009295bc5ff09124ada7bdc4a7061a46748cc8f7aa5b70c5c9b752c984de144413952b7821a476a956c2710a1e3bb2955c7ed0cf14aa67e5863ca53f075c0ef806523d94a5e24585790cdd4a46180831ca51f188c14c47358e6a0c72940c6e32432050293ec6c50fd949e61898699064549be2d286809fcf16847f3481387ca1284409526385ae496607e8150a49b01840328230a487139c27685aea47f00440118110a473129c186824f052e47fc7c0c60902363e02914c6a30af616fa910c59126e148762ee8270a4370fc430d85ef1de1484e18684a725224dc2901c367202947fe1278294a31b02548c651f3a33a43ca7b2c2e51ec9394e2448e52a3c31bcc3f68dc8a3a312841868ba7024e4a428e5c267059d46563f086c51a9146363628dfaa31319d46a587e8a2eb093c3118296a26f08dc118852f223f01940e741d183be075c03281d0a1fb466c9b84e69863239a271ac5771c6939d62448e74a1e7129c91650ef874a1982811c24f1e9a0cfc32a9022a15703c49565085854a2c5a837c2d90cbd415e3178686a08f17e4815c69b1bc5409e2bd869b0ec5408e127833f062a195c7274fe78ad24b5a7e8c52b0c613f2e30485910cf13f1e0c6820a9cd316b42d58e689f771a2431181350cd53e8e0c9826e9f3f15543318201030209c27c9c5790cd93e3625193089f1306e414b4f8582360a527c0d2911b913dee6e4917502c13dc60bf8ee49edb079c18c85a90cf63b2c29991c09ed3071c8e04717a6e21c5c4ca4f658cc246fc6fd4f618aaa436a7adc45f268d3d4e32b81eb059d3d36177819b1e8b17f41384f418b22170279ec72f06393ce6348928a9e6b1bac32e4f31a33e0582795c18d03ad3c9e0a282510f391c4e172871302a102ee08480ba8e2746fc3e8420384061c4c3724f239a961bb278fc06f03993b9e082810900490d7618b824f0d223b9c94586231dc21d042d085a5052e0a641ae92650046) (ReplayFast.packedGroup 6 0x3cb420d86310a563c941e08f14848b06b40e98eb1058e0b0414a87090f1a4b1416582450a6214b479682331e4a0a1478c837b17da088c2b242458776019c19786570caa05e427a85111e52091479682850b92185c20d835f06f63c621ddc519048a3cb20d6c1d30a821ea48ea81ad0a2a14741dd94de835b074c384878d0b6e195432981ad0b9e421c907827b0d661b0c29884370c611b0e92285b70882483c13d908708ee195423684650ca611cc36186310a56036473846c388360d4406c8e608d671c242db927101b239da2e7c1ad03a61c243c6924505820b1c2e78f1106a2106c36186b3052e04c2359c65705960b04329852b0d6616e2361d4dd0ac9173e0e991031e310eee16382c103a6091414b832f0082195c32a846508e605e427a8f0d0a2206547948deb1d120eec07384332505091614e8f18835b06b412280850f8d09160e987090f1a16dc2e780d90489173e0e98f1100b2159606c8e54835b074c384878d0b6e06b406c82451e22016472a4245a10e017c73041ad81b206b210dc085230106b610d81d30e121e342a087ab0e3a0b2c1608231048a06b42e7421b858e0b040e9829700021c243c685b70cae0b2c329821b046215942e79087043e133473945cf8cae194c72a8223099a3c9210dc32f058e0b040e982970e1215043d491d50b6e195c165865502f2086c0d88565046614b427a8f0d0a1e3c549368f208acb02145f6421b83a61c243c686570ca6084c10d8f2d043e3f84266c52d0b71086e16382c103a60a5c329821b010a460466594e91e49086e04281d30e121e3410a821b043e0b1c1608297220603041a285410f521ec496286470ca2194c6648ccb0c82177465f905909460fd420d87e90fd6185c8d086c309a613342e783d30e1e0e2c17185650cb51e362db8f0921ee3ad43c68f4f0506415479b8f3f22070dec88154e98b3632fa3c6c5b721ee3ad479f92450b6e194c14e84351e6e37cc82a9003042609ec9578f4907823cea384c7a70e1215047a147098f4e074c16082c70a823c743848f8700be53a4304878d24e20a5c764870b0e8e49a420d8130a9d739ac1e18fa0a9d31e9c2a08fd31f6e539e31b8fd4a9cb14ac2dc47098e123f4ca11c29d1f6d1c260e98f63064e0cbc78e86570caa0b0432982c702f218242938283052e538c27a84f70a1e14447e48fcf0b92508c7e6870925db084c2dc47099e3a0a0c293806703621c243c192ed0c2d508e10f85452845538e78e828305960b0429682331f9a087c5f6921586f63eda876c32f0cae19540bc90ed09ea1454296904b242a3daa876c50f0a22538428e90ed1e5153863d1925b1fb5537e28d851d1e21537692285b7210e3c948448f10a9b73e1c7b183691bf113ee27e84fb1edd1a9617686a480af015c10e81b2a9b31aa49d654d786ca0e84281926b0002491a8efc48523be105a0d9c51d03654aae253830b1dd6166c37992aa851f0b0c147522785fe126c9134e698ca639a29b1c2f309024d8aa6ac72b096d534e07e8c6b29a31d7444150a180c64b92383ce0304861b543835021a04204fc850516ba2d6456c1b29178a99f02d41da54cd90aa21641508850a5cf014403c52698a5249a23dac3a7006a1ed497354cb868e349aa64d3b10fd1531ea6386290c463592a63ccc30c42332aa62c6e118d54c8e24c932326a5530e23e840ea98311c4231840ea97f11f420794bd88d2131aa5dc0db07691e6624c8798a65b005499654b99bbe1e3a9cad395029d52de1739483064552d60908305289152ce34e8de28d4b1a9433554b18906056a8d1c47d088a468a107c2ef031a083a8e7c4b3239e1f42a57c7910dc246846fd886b012a4ef2a56cc6b257e0582a55ce0b257e2002a54c49905b212e43c78791233246849a9865f0c12177432054858bf25212a53c57927b1529617686a31f2550a634f9428a9470c6434053d98d364f62a50c45506f9527e2b692d6a93b032c98c47dda6a217943ee547b85ba05420b2c30d02c94c1618587cca017402c1ba836f22453e363e4861687bf01641ef4dd585ae51ea6e8c2f71ba9364e24c8d9287eb0c2c7c642c985e2374212cc25907e90ade16480270aaa0adc106408fa60a023aa4dc6290871373617e8dcca677126499d84b6a91310cca445011a0220dc480f549985c6197aa4bc2e102a552561588298a8f70b84a3d54938dc23522a48d1bf0f0d523e17f8800a91b01bc93f548b8dc237ec04a82ef041a0b0c6a551979a9637ec1619196a91301c41af544ba89612e2a37c53509e944a67bd87d6a02f0c34717500ba2520da48965007a8de404480b901ea00b402c8028367200d521e1708150a90b0bcc3375323a6461fb23ccc79909714cee99d878ea9070aec1588270a9031264180922681d703ac088547182f251c2a3fc48f0cdd51f61808e2ea8f70b945d147398e72077273ac2f11ce9433e12990cea8f30dd48a55477825a10eaa3ac63904e551ce16b8152a8df51bc8ab836922d151c60be8208a02f0d9c80b546f86de0dd489f529185b24a42a36c50f0b1951ae08d843ea8d315540135467861a4f32a32d19f25c1518e1808734a7330bcc9cc866e8f9b12643e6546189160ec27d5c4dd1f55517e1788f7104e609c40bc8ee6a8bb12341d8545b86125122a28c17928a1516672d8956a8af02c40124ae38612))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6427a85150a5a10dc025807100da019c1ab8dd9053e08ec6e98de11c123804146822702e62fd45f88bfd036e164c30592ee886f06441ba836306e210dc6f8405b9c02378416582c10466016c6f244378052437213cc19106ea0d8c288850f09b213f419382c1058e09e486f804b00e201cc0338dd91bc237d46fe8e051ba6147476b8e010a8a089c21b8e09052a013a21bc1730b920a3426b870d036d064601481911bf20d8c0cbc06721b906461b98fa080b7087c570404f8caa194c298878c80533b440148363254a00a4290805b1bda1c247c340298a4200a40278f7e805305e47688565032a065c288850f00e614d421b804f03221c040148ed10322013c0bc85650a2210dc29a8073032e06543808e4c805339c4014813d1da500a62a087a923aa3ef46f58029027a0fe474090ad1c311c067d08fad16f63a542a08561a38637aa21bcf59009f14847688179009e14442b28f5502f23b4402785110aca148421b8f8b1f0e064432b86510ac20e5c1d1858d040a38b22b0c4fd005e40bc92344379da214840bc804f0a22159402d865708ee1954232855507620e047aa83a112f6353493285c0809f0644768805b02f210dc2b087010aca13dc6e5804f0a7a1ea48ea85e7027a3ae2027cf631d9200bc1d0804f276d372e0398535263e14d403992d296f7119423980e7263e4a0a380c5610aaa10dc0c885211f0e53843d491d51eaa179e017926c8ac3158421b81910bce143c0cb81951ece3f6ca7087a923aa3ef46f5813d07f23a8493d8ecc8bcf158421b81910a423b4432b865102f215947c88f5524b600bc5d787a91c5a475491e83971e4a3e2a2b2c6570caa0cbca3745618a423b4432b865502f23e1c7e4832f0a6a159221bc1910a423b4432b865502f2145421b85611f0e3f2419785658a1e13d22b0ced10a42064428a805b02f210dc32b86550a32145c264850f09ea0cbc1c08f8f131a16ec7cc44c9899604f47dc86c91d9910de2648f631eaa14647b9813d1d7210dc82c44c98a2a132401783a1248e47543d485411f0e01cc09e8fb7263e3b220c8c5211da2016c32b84770caa11940bc8df91bda0cbc29a84f51bd213dc2878511032206541938dfd1c0a15043d491d524ea37d46f883b124da0e84001833b0ac2149428c85648ac30ae4160865109a615842f38d8727ce0a9c68d45618bca15645bd45258f6239142b0452180b614846f485251be11b2621a90588acb382431b8e0c8a4b3b4402d85211bf213f4292851b1c362ebc3d487a71b9e475492286c91c021c04a6b85650a1e37f2380c52f0cae194c1e185b9045e374a2b2c51b0cae194484594d7000237f42b28dca8d93016c2908df909fa386c3d392450f52475428d8baf1b9e149432b86510782389ca6b80011bfa3cb46e54565840a3f82292c05b0a4237e41a292531be11486380852106da3e82290ced10e02014c1a28f63005e3b043649245255e14947e685210aca49aa292c053220649ac29292a0a55f1c047db52a1a9ce3f4a881c6570ca614bc2dc822f29d53f861cb858c8e033f841b7851b00a6191c380802f027e063c3a187a90f4e47549228fbd1b963a2c1f284070716127487d50ff831e43de8e18fbc8e033f847b7813f027a3d7c7478eb9081a1c0282cc6550ca614cc14986309fc30dbc28d8ed11fc2496c3d392451d16106c09f813d1d1e523475c4fe186de014c01792f525f13ef627e837525813cb61cb850f1e4b08142c64f118a7a4bc497347d59e3a3d0c32b82cb0582194c1188e6b0b721f542968f869daf195c16582c10ca614b48c082310b713b4602d81dc9d83016ca6d80789d7b4a849614029805213e49e44eb5874e491a738c13d1d99393609e8ec88f1b10c4318470986ea3d52266cf7906d2383210dc6111e5a0a0476b41ad9ebe0dc47ce405b843606b43618709043606b40e98067065e010432b82cb08ee0b04329817901b603641188093004a037c02d84cd0f19016e19383711d823c547188e6500b643dc0b98035011243fa3c6cf0d1c523d6472e8f6b0112148a384c1ad06c61c243c68e03886641623c6c1ad06c61c243e3832f0436074c32b865502f2190428884f50a2a14b478c8f3f1f823ef47af8283043e13f495081b08e13086c0d686c38d860dac1b88f548d873dfc1b38f588d673e0c1b58f9c8b9f18dc7da421b835a086c220456587823e82220cf87048b3d8c1b28fa084373d0c0e98f1d035a0d8c10d8245043e08747e691811cd5091606c8f1d1d920a0416382c1052a0b2c11882450777195c32984cc8437074c78e81ad06c6195c16582c10ca60b1c3e38fd3052e0a0c10d80d904621334122cfa11cd63f341e28bf084373d0c0e98f1d043e08747e6821b1cd506b60e982c1058e1c242db81ad1e3a3d0c1228ec908823e1c1dd829d06f63f4c14b94e3291111060d687090b6e074c78e8f43248a194c02f85291be6415493484411c06084c13d86b308364abc7e643bb835a3eda122c6570ca6016c8dc8281088214540d792ed1f9906b638492450b6e074c16082c70f1a06b414a82450a3a0eec8dc8ec48777421c28e90f71c9a0eec76b828320aa06c475e821f06f6460476843bb8ca60a7475e805f1be649a4220821308364abc768424583a60b1c16081ad052a1c2492286550ca63ac412294df1e2201743c5835124d6) (ReplayFast.packedGroup 6 0xa5c1418ebd161a37c41bd8f9c834f3d6401c8f7f1f4213f411d8191005205e40da8e31048a3e941de91d50f52069c7d685110aca38ac78a41a79eb213f41d3832704ca069c7ce42658ca22d02122c6570ca251b20dac0391efe3e840148045034a14447d689791f4a3d6427e83270476064432386510ca63e740d38b3516ca2d041bd845708aa0e6c2278df116ba2d445ab8499027a0fec97f8426834f3ed40d386371f61069e29f85c90a321e9c0d38ad31092155c35841a78ab2157c42f86b0831f195c16582c10ca616bc2da852f0461045e29785b880b301641e1875e80a7195c32894028073064401480391eb2045c747931d1ec6146c27d80531c5214f43d39245031e035c72e418f80b20f0c845405380723ccc04a80290072045c747931d008e064402981f303fa4cac7b340539ede0b2c15c8f630a3613ec92d87a7248a3de40c78b3300a62b442dd820c831f3d8c1a2837d070218dc2278f73048a1e2c032927f1d71045e01c823b068a064401486570ca2045c7b389790a1e16147148f33034e0e040c78f6b0a86036472e41a780a6063e2dd8f7880a7014c7ac411781e200e411d81910052195c32a86510ca605e42aa8f630a3613e429e87a7022e217459a8b291666157c56885c1031e0d5c9328f73036a3c320c7c1910052119432884730a22066c20b82791edd045e01c8f6309f2146c0c8853d0f4e16dc07883450caa194c1be811709b2063c7b981a71e1a415422787d2834f1b2409d8eb8831f00e42888f6f1ec613e428d81911eb214f43d380f1047600a415c86510ca60b1c0da818f1e1a409472e92c90786098c57e4117868a0e04020837d00723d8c27c851b032214f43d38555047600a432b86550572194432982c7034e045c7b9818f036a3c34932887b28ea171a0dad2450b6e0ca40b9905524d2183430886b116ca155c5a1418f89f2146c7ac853d0f4e1edc3d483291ed60f042a2859d069621940da411780723d8c27c8f590cae19540bc811709ea14cc2958f0d04ca3daa08bc34506fa1554014887b00bb18dc2e340539ed60f04595403980ba014c01c80f104760644014846508e6063c288841706a2146c08b8fad0802439a08bd26d2386045a1a8cfa11f9e0e842008b38831f017411d802906a2063c26b8fa0831f0d4402e823b0052063c26bc3a1167d063e28d835100a60d140c880291666439c1be8401031d0d4602e85030aaa014c01c819106a2146c29e90e70f5210048ea85c724da3e7431c8fac86a30174281855500a600e411d8345032200a432b82cb0caa0ae47d083a11652218c92383810e7601043d981a503e64b447e69265041a03543ea405d80a6064402e8fa10a36439c2008f9d031f3eb431c8fb480bb01747db802908ee11b4232847322be022e7dc897910990176029823b00ba022c0c78fc9005225e471c418f81e200a415c8465012a0e8c0ad8b3901fa286a045c053011606448af818f0ac21d0a045c6391faa457c7ee802912f2391a02ec23b032200a41a880290322022c1eb805c811711542298b3080bb1154595405384760644014846508e6135c98e808b081e014c02e83a306a10176029802909ae4c7423984650116103c11d81910e0200a498e87430e120fe4290845500b914862908dfd21fe3f22290c191005225e46e785211c711d0e0148fdb12f2390a384c4fd0a0e3f3a380c3a106a3115459440538052135c98e808b07f208ec0c88fad0a0e0d446f88053005e4aea290d0f725f1022e0c8808b0a4237c4029802f262e3e82290c08b09ae08ec1a8c35100524c740c88fa11f4a3eb4283851b29c21ea48ea83bd01b638c21dec0351d690d4601486570ca225e428785851c623cec1a88fa90b763ed21a8c1910a860364732408b89ae0d441d183a1005206440458b2d066e0ce402e83bd1c724f0c6e743bd805225e46fe813d256a3b3202ec0290322428406d8e3900ba3862045c3a1074600a498e8047068a06441c08521077a48d406d8e431c723864283805d80ba022c71387011c42409472047019c7238441e18742877b0e8c014931d008e0ef426f81a502d202cc43a80d91c7238441eb80590e8514860238029034e143c1dfc0db1c790d4611d80291672135c290823b005219445a0819116524c74023834506a2179457d844f08ae2cec59e94d314360e0443183bd859611dc03e945f014a0364049435189ae00a40c8931d0c8e3f3c28d83511fb625e45d78e4286a313f428d853d0f521e9c8ea924524da535c00083bf077a0d44305c3e521f64e12290c02904760644594834506f9135e26b8e9507f23a7428d8521175e3852290c4fd032200a44bc8ea10742495c3d144d784763a5426b8e990a4218e47554521868a064401482b90ca20b1c753827304f2069c020838089af00a415c84650ca20b1c239850f0a224b247508ea7082e0e8459c8b410bca2bea21bc59310ee39145a74357a48a16dc32b86550ca6217459b84f50a6614ac7868f6b2006166c6f94279966a2cb42f28af8848b3c3402f87a0847700a423b8465076625e41d841b7a4a637c41b78f7e832306443618f8703221b0c12241979ebe3e0c1b28f9c83230d8c0c881b70052065a0c8c1911ec606441bb8f58836f37a40c8c32f0cae0b2c23b8655059a11b416084650ca60b1c0bc8327032213f41ba82790aca)) (q (ReplayFast.packedGroup 6 0x13041a1420f84ca090c4bd8245029219240118011041e0cec4c183e50222352407e86a70dbe42541cc909e8677083c132847d06761bb40b6948f128d0d0e32984ab23590cee19986e1234231ac3e880f10bba105a107c24312f609141074265848625ec1228987089a083e4c484b70f221b848d08c6b1bf637fc3e8886b01e2025444585dd0aaa382c474820f10b909161328987089a0912132c49d12fd090e121823b08fe09164c4849712fd090e11d847f131252bc25b4241a4b2260a11dc331273a0ecc0dac555036702547b241b1a45a246a0d3c401068506762a4854d046d064626c84e30b1105ce07f80fb1439035657f80fd1429025e805900480f307e401983a5030e48ec121405b8746025a02bc3db07b235ca029c03b256500e624086a4805f0a5c704828300b500a60a4816e80070f0c1e08e72800300e4001802923a601cc29a800100ee0b0416392a523c60e1c21993b48007000c01c800102e6064401784f900a63ccc7868051036210a410983bb1ed5014e0b980030322000401c802f0bce47543d490ec805f3d8c78e802f0a060e840d39246800700040c880031ece3f2401784fd00a63c8428e8f1080a7000c0bc86550cae00e419780531fb214b427a85111fb600047b3802f1f92064401490251cde013403c929d0f5a14fc264405380063d9c01c8fc909fa0c9c0c880290ca2194c0bc85910a2e014c79085650a223f6c7dc85c120962ccc5b18b610f524bcc5a38447086d014e0018f671f9213f4000819100a210a47a34003800600e4197800102e608ec0c880290caa05e44bc850f00a609149aa85650a5a015c1d18e391c82389471084fd0da5015e0bc80390a1e159400081911ec603547998f0d00a21dea001c039047600a416582c102f2015c7b380d50a1e16442b28f330466000c786405780720cbc000823b032219540bc802f00ae3f242878053048a4d542b28f430a2a14b478e8fcd043e067202bc001005e01dc01c817300ae0e1c0c884fd247a47543d481b3259606d20d9c4fd032206cc37f8f20836700e4000819102f215942888fdb0a7e132c3648e7080af08ec0c88029165100e6000807702e608ec01c819100523d541c080571f1625e471683a31651015e01c8f5502e6000403b83810476064401483a11651000601c800100ae37b202ec3c51cc1015e01c8029032205cc7aa8f8700ba3e2c79b80570117036c716405789fa1ed41a680571f1e4094730405d80723d540b9823b032200a44bc82451c5a07cc01a83a308161cec8ea86d50f52090c7308057204a4bdc7c74057a9be2eba000c1730052000402b805d1bfa37a44bc81b51b9e145c5d7405d811603540da83bf0116035402e81b509fa05cc20591d50f52019c0c885390a3a06cc79041b5865e05cc01486570caa05e44bc850f09ea14542968baf1c81035619786570caa05e47b38f6b0a1e14b427a408b847606440bc808b1ece143c12285651e6607cc786821f21c9022e28b8173032213f402e85390f524754205802908ee11b423284730115017603380410052017202bc001065e05cc11d80290cae0b2c32a82c102f23f247b189790a1e38e42b284f51e860e8c78e852d1f9a08cc001c21f15cd00060c881b5000600047b180d91cd6036c7a1834d1c7100060008f6b09f206441328f0d0a3a14e43d5871d1e6613e402b8e5d0776035410982411c510996014873104263ccc0c890e503fa036c7144001808200a419d800100ce06ce0bc85650a2200a48e985350f86478a000c17307421554197823b032200a432b865502f2099429684f50a22000478c8f2900ce1194239837b25ca3a2420b92228003147429684f90cae194c29e87a923aa49b400092ed03650cee033805d86f6021a001c1b50aaa0cbc0b9823b032200a432b865502f237e47008de909f214b419383a109ea1444702805d0f461ea43d391d5258a49b419d8003000237d429284d3068a37840d9821307750d1629691d300e609ec8f1841b0862185c704405d9bf214647048b29167e01741c341b582e606d46f483a10b22155411d802904cb170459f41b582e616442aa823b032200a40da82650b82135c27c859105960b041a280d5046e397439880571e190d162aa82cb0572083471483a503fa2eca132c19102e608ec2c885551e6617041d08d4d06f63cfa0dac1730aaa3d8c1d08591047606442e092151a9906c602881b2834f4984973419d80a24a9a0b9c039032200a432b82cb08ee1954166846d05821194328865302f208ec7bf8f59065e3e840d381731f4a143c2c293550aca1f6479d85150a5a3c541198fb11f52087c97b8af315ca1e9c1a985b715d618440d84173834e07cc7ac80391efe3e8427e8327065e0644014865708ee0b34236846502f215540da8fad02e63ea42a285170df21ea43d387b10ac6170443b86b10b9217847d88b0503361f620b9c1a702f2195432b80391efe0cbc29684f5033a066c7d081b503e6064401485410f521e9c79d81730a3a3c54398821321c905ce7d68f5923aa37ac74a81730b9e3e720b9cfa11f5a3d6427e83270ca23ec42e4826523a63c540b987a105061ac48e285571635099616082c7052e0a640398b7a836b00e47bf8fa1065e3d640c880290cae11dc32a82cd08da11940bc85110aca1f6427a85151f623c5427e82c1058e) (q (ReplayFast.packedGroup 6 0x228a120c99312fe0f0c1e09302844311fc9ce4197841e00c40c3c187065e0cc419981970922131425e84c106ca3e547cc847a832f0cbc0cb82210481065e197819684830cbc1dd916a830f0cbc1988333014645ac26184bf032e088423d40a3898a12f42608f791eea46b2018c515041e1964197824100620dcc1a5836506e2061c80c837106ca13b426f832f01b6036426980a303a641a481e917322320224291803522de10040f981fd1e0e45b2200c32f0e0e149c31b917081470d941b884d301b2036c19784010076142c05144d3865e44b2200c32f21e1028e834903d011207e405191d8830f0904107803106e20d9419791688063090428a8031030d0ffe1b39176830f083c197818701b640740d3c3752405061e10780230032004400f8187066a26841da8555086d061e107832f0802061c37487e310d60e9c81d8367207d061e200851509da139c26f84f118d637fc07888991c1614444804031841e0cbc25d87910dc246841ff8c6b1bf61f444358031012a141c2aa83b5034e1cfc35e81870266382c476818d111e07f489583672261090628b832f227a083c12080db09a5090628b832f227a083c12084d3a01e0dbc8a642418a2e4554197913d01b2418426982410aaa16ec43591510fc20f2c39584bb137509062698517224a40dc8aa8515229e07f428184bb0f221b848d087d10bba40dc892914f03fa14541728e0b24b2090444a86cd11e9090681b914f03fa0ed428a824111223f1c47845038a0614f2269c51709da139c26f84f109a61b843c8853289a731ac28b8521229e083c89285390fa2140481b81fd076a0cbc89e851505ca496470580f30a7a26fc4d3834709a514f627684e709be13c444c8fc7120114e627684e709be13c43f0872b0a6712ec4f9452185ca196427684df0aaa161443583970fc21b1439584bb24b2100228bc515041e0b9432c84ed09be0cbc1988521229245041bb900d01b6036481a85170aaa21ac3f086c50a66161492c83b3090a2762299c32f0a6616ec8a24517865e40d41079143076a0e9428b89968a670cbc82f8089224645041bb900d0b220f1429189bb22220f6c0e989970f96414c0fc88908a43083c1b5836d0292008c00883312026036c06c9065078626ec1ed8997076612144d9811101fa424a28bc0230032004400f83d507b2268228ac20f06c600640088087041e14541978517201e40541b3901c8a2f0cbc28b836506e2406228bc32f201a0dac8094515841e0cbc43a85150f2212ec1b9836d06ee450228ac6e1234214546fd886b012a15541da88628a2b083c197835107fe44f41b7901c8a230bbc0c691af058609ba1a2c34518d5140e35484fb854e258227cd4911bfd135e17493fe8853468443585552915090610784bb0f22090437091a110d61f442808c6b01e6382c3ca874d0f1e192424b842909ad134e24b84bb0f1e192426944d78892267c269c38b0eca172c39087c088530d1c09f837886af05d40bb870e869322c434a8e5b0472231219dc2e729b1083e1ab833b0692102c07089d30292008c008811101fa426a070c3490676102c4e980fd0676102c1a489d301c2083c324832f18d61b7c374844f0fc6278c43583e5085215543b2839b070252ec4d2440b86ae102c248c4c5097a13047d98fb52359102e1ab84911f3a3e6c205917889230d5c2619178886f4654435440b897e46b21cfc24f1a950e662ee871281ef0cbc19980f686770d5c1078399073e52bc19d439f81c20e7c3c883ff8dc246846fd83a710d50e7e1ab820f073312e4249839886770d5c25d80e1041e1e4419d84d7133508eea49879081c3083c172832f01c2102c1be40e186ae083c1a480e10476117c1cc94af09710e661978333092a125c24c89b709a627221a4c20f065e5282070c32f06ae44f47ab8f5922aa10dc0a486590c920c9424891ad092612e43c787910dc246846358dfb0fa221ac0188501073202642ab839f0eca03842e584f907fe1c7c1f489b30fe61e041a486ba89f310748a986372295135e22a824089a7113c07b44c9865e4f0221bd1551eb23d5c1dd43bd898a45521abc20f05ca09dc1de83570817113c22b845513c6102c4e94429893a26ea205c3e524b203f41dfc6e30ee210121abc277077e0d441ab43bf84ee0efc1abc791089e0d5a1dfc6e11bf602548d0886b0aaa0ed413b8d4908510ef6107827706960efc1de840108161e448d0886b0dc237ec04a8555076a10a622a899a881712dc1ab8497088e26ca1dec27708a20ef44cd440193a62694242823a877f0d2c107827705ca0cbc19d8791077e113c1ab89a524b21ba43f1886b0aaa0ed406d838086af0d5c25b43bf88ae09da1dec47f04750eee25f84c323590e666a4899a86af125c24a89b686a30b9437091a1069b43bc6fd4245937e0f5c4d342418dc246847338c6a841f09144c4820f065e0ccc1a682410972124c24a8499130e03dc4c94241841e0b943c886e1234231ac3e880f10bba1054120434d848a26241a6879112fe125c25b434d85ca1b848d08dfb10d602548778555076a25ea1a5c3a307423d921a2d1bf10d50cee37091a118d610043e84245841e09144c1832f066605b44a38d490dbe4674a478987054a12a46ef94c708710916199847d048a1044132c5dd01e21c4a122c3332985083e107898c8487) (ReplayFast.packedGroup 6 0x1a24311831701421ecc1078653096212b407b8449089e1a1c0b785e709da139c00c8011093616cc12284b70f2246840f887d5010e0364a1b41f191d2263c9a8898281431ecc25880a105e205ba050c7b3041e21a4432865309da139c26f80230032004400f83170c461c84903824f025e03dc224863904e609c471180a103e248ba434c7b310ea0c5c43448758046006411c812f0e4221be3d98869841e21964b48863854a24d242fc9690f4227a23d9c3130d2a1dd4107816710761a54189832305da008c00c8239025e21340cb87b290bb0cc41d8824490af1a54429c3130ee92136189862305320acc415484985ae489a41ac2d9244d20ae34a902c900f065c41d471f85ea1c7a3fbd35111c91f5619787d5203a0d9c3f9c36f201d1b2e34486ca8fab0cbc89e81a722c51f2e3d089868f630c6c0b7420f841e1ec43e1c31b2531107e4bd898712fe0e2c20f87608f631e8c3d887cb05f21f0a3e5c7a30f961c1c3e1c20f09360bfc3ea87c328911f2e10787cb0f861f6617f94488f97124c3d18691041e1f2c2ee8de30fab083c3ea83d7041e1a443d089ed288612e406080cb0f1e1e44462919d234216a49a788bb0f0e4a2c5c747a18f42523a3eac2ff133e1f4e09194488f971e8c3e5899f291e1bb43b791a10fa6411c01588ed2832266a3e9d06f13591f2e249845f07ae12e401180110f1e1e448ce8753234241bc3e5904700564e0c08a855502b602541d647cba91e27b23e1c123136d1eb618c87ac8f83247c9c488628f6f0f5c25c44b585ae12d43aec75d24b11d0e3709258880320940cb89c4841f083c261820f0d32008c00c8313047204bc3a1840102ce1eda200c69909ce10042e285a9253d1ede3fb885710de0c14a558852841f1f044b887b712a2083c3298561892e12cc3c7919d0ac2050c3d1894b264a2224a5a8eeb12320cfc45b47c18f6e1a2c3e0845f1fbd1ede10787b68f83254424b820f07e622dc3d08eea8f6f25442a187b70f62256c4aa88e500460064008812f022a03fc091907a8f6f0cbc011801908aa11244a3812f12b60d1c09190c08f6b0c4c3d682b524f11ece49d82a312151e868f584b48bcf050c24691ac841f008c00c820f0bce1a643a0812f0e870c5c31193db2059179e3a1853d0f46179a1a4c3092955083e3a1853d0f46083c2f387a3069220941ec881909921fda1a4c3490546248a1a4ce0b0dbe46741898eb70b523bac1a445e7902225443d08970841f083c3a187a310220c4c34c85e70645083e3a187b312a20f6429e820f12e11ecea5284c311e2242c3d0c3d9041d1e3618983228e871d0c4cb83d912f61324431477585ce0c8a3afc3130d321cd23a1c3db07ae25fc26488688e6b0ba4191454d8a9a252a38fc0b32369158e2bd8dee89e315e46f744d789e227dc2b1883509ae2584153869b0e3e24043c2923e8dff0bdc2bd86688ac71e344fb904709e114f6245853c89f74ee43ba840689e321d427d84c90ebe25842b189010dfe116427888cb054a24b40dc83150f691bfe3af896109f6240426489890f6627f43d0874289e313c43af896105fe13ec48089fd05b2008c00c8011003e065c39a9205106a177439787a32342268433085550d9a1bfa278c4fb09921d7c4b08563120227f416c84ed09ce137c27887b7119608f444c818d253e093c70385dd0bfe18e422c87411402373432f47b78ebe258427d89010992158c4fe82a5032e24b441a82c903720c5422c87b58c52481a3d9c32f1c6e025c0ee889d047a232c0dc82a51259158e19783ff0ac626223d8c32f0046006419986910e8212b4310812d088513ee3af84fa8453078c06582288f470cc424680b507651d7e26b875e8e7702d473a471f854a0a9c49689010cb3093c39d44d789ae27f417687a312021c7c191830f054624b226bc65909ad1eb62d482368f570bb419147a38f460b9c0a480230022044438f84d70e760aec19147a3832e50a44fe43bb865e008c00c8333089e0eeca3b47a181b639d23cac48d016a056a3c6c901054e059c4b0478b866650ca3bdc2f902b51d7e0b388348e9b0b9c9a44743806220d239fc48b1fbd1cee2fc82f304e51c861278317251d1c7e34f84d68e130cc42c180b723911c1e3288143091e46b21d3d155074e4102380c30f05291bfe4fe855f11391be61eb93248dab063413a46d38eba12ea35ec19701fa2772358c0c102bd03860c38451131e038440c46a593ba065c415468d86021f32306d19d02bd179e17582e7100d173e3c891a126a107c60c681b903e1172e18b91748b6b046c8c7459d81fa4e522b1c085070515860cb88108a9b0f5c4a8454387fe09dc4a3453f8dd21e2229ec33126fd14e61fa88d88a670c34a554527890212ac34684c68a43050c2418342881726c43c388a684830cbc1be83ff065e008c00c898d0a4e14840b488190816263c35084c70952261c0978123218a0904864452787fe1a5c25584c70a4312042418517931e065c40c4515934e157c4504511832e25c2283c31124a1135e0cb89fc87ff0ffc26b450381b241aa26bc32f227e45a41b8916089a70064008808687ff134c1ff914a89a70dac1b2915689870b9c93c440189be004426b93ff05ce06a21e1c9dd066a26b207bc4ad01ed0f0624d830528950eee197833329350d2e07e833124b2053c170809523ba)))) (q (q (ReplayFast.packedGroup 6 0x190a0cbc2ed27d10176445897b0f0e263a001c05d0006059c3fd81a5294a065c45141a59142000e02e816d09ae0cc400183b3076a48c4259848d0916155424d86a5096e1e4437091a1074e0d2c4204003812a05b426b8167000620ec4df8497292e0136370924a800705b426b820f00ba52940b380030d7a100400884df099206941b1839701ae074c25d81330f1e46748cc80db132a4dc41e5804c83a705b426b820f00ba52940b386bd061a074c1e293cc83a721bc35e405fa8ce27c2026c32f227a40548338df700760134958400380ba000c02f84b303a6222c04a833102ce2064170819702a6263c36f848b28c246742aa8027235a124ca1581b083a7017c28a81d30fa9145602e805f01b612ce19883b30b0e0ed20e9c16d09ae0f644df405f814614440e9805f02da135c02e94a51162155402f87d501b6074c0b684d700ba529419883b3090a126c25987910dc246841d388a310822774269c2e124b10e9e330886b05c61fea0e9c7a300b9017e02e94a502ce145a02ec16d09ae017448f84ed09be017c290858880bf017c02e832f22ca453c8bd83670a42263202fc4d300ba028c2aa85150b7a26343ea83a702da135c18d84df065e00444d389610dae04cc0d481d3261a445c4ec833522a244f4889805f043e1c62269c05d0146155428a85bd131a134c3ea45bd8d4616f228ac5210a29144635485c2874f0174290914d226214542aa84df0022269c4c688a1066a07ec4ec8133261a06a202ec4df065e00442f3838100ba04cc04281a480bb13b426f85210b12179c02e8511074d1b5e0fd88a08a231a7c02ec32f06fa13b426f85210b12179c28a86d722ca453c8bd863900ba45fa1d3c011003e4e0c8c180bf074e144482046d789da137c2c485152305179e0b684d7048a148605184ed09be17142e086a30b1912460fd8f3e80bb098470f400388ca1944329816d09ae028c197833109220ec42aa80031f523dfc02e8e65079627244e2889109320b8c54684b280bb0174248400389221484001805d8662119406b83b28007028c001805c8a431944232833109220ec42aa865302da135c4e489c511d22242288c1ff111d12460b684d7092213b432884df0b1a028c2e0449189da194426f858d08ca217428a8fa488170b2c43b43a386d60ddc806438580ba000c7d483cb1cc90176051832f1f1e01747bf422181460cbc3a286d7070a3e9a051c40b09ae05a429080a30816135c110857d0a7a0e8c198847f076615540138343012a179a1d1c3a30a42028c20584d7044215f423f8555004e0d0c29e859110222104423944d0602129c8dd86768147028c1d1c40b114d028e05188110816135c29083a30b5222dc4a88eeb0dda1b84444932712e23c2c43a43a3814625dc20584d70a4220444a5897907462224993851087470c34253864b0816135c12085910dbe1ba48ce919902c219e44a883d50716251c22e844b0842256a051c40b09ae090405184908487090426080d70741028e12180a28743006404191ad05720b2c00082068147102c26b82410b22061c0518457132625ec40c83a305ae4dc493e8152848725fc290840b09ae4c9c4bc8697103e260c12083a1004e090a40fc81f032e26b24c1c2411eea090a4bfc40b09ae004400f80bf10eb21d412049798816135c2488240925b0bec191491f9202265c1ed897e92030f5c1ec897a88172404205491b889e09da43dc49b065e0df422787a113e1102e290891f041e102c4bb86a302ce1af2205c521041e21ec4d8891f0b76246c4c9892d07b61f5425d80db0f2246842058fc711e9102e205869b141d246e290820f1235258619783db226244941b3912a925b0064008899307b6021c3ea491f8a42083c43d89b1123e0f5c4e4491f8a42083c434899312371324440491185ce40b2485c1fb206123d615389108da71b4c705487b8a420cc429e887b28ba0ed486a88f51215246606093029217148410788471203164443748f5812a148410785e78b22179a476d1bb26e121ee43d85210afa155429e820f0f46211c42087fb11d3126417188e58d7e1982458c3d9080121ee290853d041e164443d886f141d21ee25880308bcf052435e9371032e1fa445186e1292d1486198852109ae21ec458848b28c20ecc2c18095016a126c2f3883a916322c443d87a3107521ee29084d7048a21ea46cd38f1295179e25b87910dc2054c17088a08a43490c29088d90bce20ea46cc47f044251a41a145e78bce490c4d388d9131a114c29089d9247e03f419a8e8d04852366290802300321144225923f13b204bc4f480fd024639f41214889902222246ff894a8b0f13b426f85870b11232e41d88b1832e281228ac5151409229e0b684d6913b148405048998166056a43dd24310f6028244ac481068521ee24885e690eb12ac3298019010621d243bc001041121d626091ac8e6b0c4439a486f861a4cea434c32f22aa459c1b3917c90cb03c404a814e90bf0bcc9b04807836e536a3d9c2e103fa054a3c6c68f05da1e321fdc3fb0e4d1af65078197108d028605084d68bcf090426b80a1248516ce176868f0645161e245858689cf1af48c841f1854a246a07bc2d924490286437820f09da139c0118019062e188c05082390d0204bc2d9937b10f502863d9820f0d120284502880709361e8c122885e8143) (ReplayFast.packedGroup 6 0x9ec02780691e5e0a54038820f9f32415438291fd1f8a09149a38fd480d3012c0008f0500c638340168653037e01cc0e28f991faa0dbc28d8b3715ca028492a404f85820b1c14b806f0531012e0318e0d009601bc0f8404b80963fac0348f99009e3f12034cf2f0a52012c7f580011e0a018c706802d0caa194c7e286351fd24b6437b85b71be646e476d8069086a39ec31882270a563f8a025cf2f0096018c938870b0e8e083c03480711cf63e6426690d31f69083e0318e0d03e304f476d4063859611b416082c708e63d44107806100ca019c0318e7b04623cbc7cc8edb052a087414081f11fd6110c2128bf4841f3f140008f051faa083c14e8f99048609160008f0504c218d47f442439c3e3de2107cfd51f8a000478282b905820c8c1638feb0c7a3de410782430532091470f8f990a6a5222122c0011e0a096c12f8eab007e103493d42439ef200047828f510596195415c8651048a3aac01f840d0486096c30381150a1a039c7ee82091db607ec14282a71711090e00082431e0909160008f0504be090e70f8241a54a3e62107cfeb00023c1415c82c1058e3cbc0eb829705064b94755826f04be2bd20f8c00103a22b820d8c2c1058e182414b9240829f03f40a7418780060c540f3824f067e3c9c0a382b726de0094a2393ce82e70b0c15a826e82af000c0549456815b000c05687da81ab05cc06a41398006143c6e340f780060d3c04140e1801a4a5202bc0571a9902fe001862b1cd9028e1ed83d71aa902861fa919b1dd500ee0b8850b00764d5a02fc24f1ef501763b88754803f1a6c7c940198602126407b4011a20e1e42001c019113a0064008800302de090409c80e08033006400884490022000c120816f0f16043400f88f512ed007e001824109ae126c1ff8019003e246c4a3401f8482135c197801f00471e3c25b401fa33a466421f40198022000c051801f136e129400c802309ae05bc2578143091246b402f82c10596030406582371189008e2288187130d007e25080190022007c22984d6803f128425b878f233a523c00f4019804600640978011000609040b784af028612248d687a304ee191c12084d707fe0cbc7c1841f1d89007e001897703a6256a008c01109ae0284107805d003e000c24d84b70f361b1c3c891a10f1e46644a889c913662714180929126e24d4c9c794b528924d4411186091246046c47890eb1181017605080a300631a6c2e2401f8022135c24b8331003e117c2368157096e1e4437091a10062139c02e87a307660ec442080b70aaa0e9a02ec0a10022007c23684d702ae00c424b820f096e1e448d0878f23320cbc2578243017e405c0d88539271e52d41e5893b227a1c5c48d83c300b906c605080a305b219842aa85c08063135c24b8003096e1e448d08971006220443d1834282af004426b80a1092e083c001832f064a14f40ab87f112aa25dc4a5854d0c960e2c25d878f233a405c2c98597061a2654a24811f023a03143b283cb0361055e050801109ae14f424b84b70f1e466410780030146055c4d883f5117a2364a5a80c10f81055e00884d70142125c1eb84b9017e055ca3e41b187ce4d6489e415787ae0cbc9c783cb0d36459a05fc78f233a028400884d7041e028c9c78eeb296a030446e89412712220200fc0bf003e119400884d7092e0284107832f06661c1c3d181b1096e1e3c3c8919d23420d0c121815708b207c42da844283e318a431b886903e1055e050801109ae007c23287070f46083c24b84b70f2246841a1815704890d0e001895512e215342b087f6848b135c24b84b70f1e4664121824526e221ea122c4d7092e0cbc9c783cb0792425c7be913d0ec20ff41dd87a11399090e1eb82ff271e26c4110c3c5267506c626b820f0006150c13b83ff092e0ccc4c989010f9652e425c401f8142028c27684df017e050c38387a3235a007c06b83a10b1a170205fc011000605ba02cc59b2675004605080a309da137c198824102d2131426084bd002246b43288401003e035c2e182430766163200fc0a307090046011801102d20444050832f0032007c0ec8221104a10044d980fd0a7a4c9c7248e911d1a3a4c05f80591c25028605181b10142090426284c1097a0d0c15f8684814302840d84139814604e444a41b1804600440d8824102d2131426084bd0222091441d80fd13b109167558ea9235906c6001896914160914001816f091e0be4383814309ae126c328802300220cc44be878f233a46649a986090d7a12bc4688517085a113c0d88795022a43ac43141b1800605bc24786510662050c21684d7123e0be424784ed09be008c00c80110e8a18e433785890166079c0ad8207022a063487580870faa06c23a2c8691319091612284d70e8a126c50584b7296a1e3c9e289348e8b1d1446847e585b24a1a3a2c2fd1416281438cc2d90e134e3c94386d784464cea29cc539138916ce255867e8a2f0cbc21fd3530c1216d421f424592d2000e28b800314160c4c0b385b31195000e28b830d02da135c24d82450006028c25c878f233a46640b180c124ee1af446842458a2e000c0b684d7048a059c38488ca8d7b0fd44df46a5861e4b322f3d05d284e44e22c3c3112381148605982068a2f1aa405185c48a2b04841e044c981e20542259c68f0fc90d2e34f876283a70c3440041a58d52)) (q (ReplayFast.packedGroup 6 0xcce01593d905660ac490f86810b4a022a198c6a70b890cbe2548360864b126ca2540918a9602441ca40038006517a160c003273109e60018f7084ef000c772424580063b9a121c0030bd90906001941a844f000ca0e414b8006052a10dc00325d1083e0018e6c83f7000c2fd41f9800639a20f8c0031d9d076e0018f02836f000c81141b1800618b2047c003011d06b6001864e831f000c56a418b80060d3a0c4c0031b8d05c600183dc8267000c23c411980064d5208bc0031c9d039e0018e3281bf000c71f40a780064ea2045c003273501e6001857480cb000c8f440638006029a028c00324e5013e00192648097000c08c403f800613d2012c003004900be25686210cfd00b6028802d0c6e012a016c063009e00b401f806501b2147400081b7230200bc1bb81331f6213fc75e402f8002075c16382c1005d019678a837701b23782031c03f00a2012c00082cb05820b1c31b8639052e075c118806500f2000416382b904e2018c57a82a7161501e616582c10462000416382b904e2194c76f8f091e52395413084c515ee2c2456f8b0306021b5a032c2cb058208c400081d7058e0ae413882970d522c640328edf1e520984582406580020b1c15c827100c700041418f4f1e023f9473b8261043a2b7a027c03f0002075c028804b00c6194c01f8b370ca22cd4028804b00020ae416082c7093212dc3c78791233246840278609052e2c345d38b2f0c7211241388078809f194c01f8b37093212dc3c79199009e0b2c16093050ce64f7c572404f8ca600fc000804f03b62cdc3288b3500a2012c16582b901ae081c568803305c615540308063898a2cc2030c49911c9013e01f80510096000415c82c700c2075c972826f15f218e401b403f8002018c0ef8065007e194c027406380ca00fc0168063254a036400080df01163e3c77e84ff01b64a1472087a923fa4c4a045c0010a821ea407391fd1dd24c4c04540e780021ea43d391fd248a4224728931301b6384206fc0011dc63d2479b8e5909fe39e4942406996ce032c5be4065a54a07c2031c6570ca6045a01fc00300c6195c32a803f24ca4094028804b0c72063c0008748807f014402584c500c6000416382b90c7209c401692a505960b0432982370182036406b81b7040e0194568803f00d20622032cb0928ce2c0a031c00105960b040ef86cf0006195432b817b037a13d40dc804b20a2018c2dd818e80c70004028804b0c72144a029c7d723320fd2028c06500c600b47af92a500023bbc27f86550ca23e0c70f928504b601443d491d523fa014c32683f90c0e14342488fb880f32be49a88b2c80c700b403181fb0002018c0ed82b9058e01e41388af91f7e098477740798002018c0ed804b05820b1c3198297161a037c354807881bf000403181db166501e61528b1e80c7012c01680630002075c03c8633035a194c59b82c1058e0a54586846d08e610f410d8b2e80f30b04163802d00c60a5400081d705721194328847304e2103c0328b0d04f23ca41408ed280cb06b401640638002075c15c82c7214209bc032803715f21acc3e3806280cb428423984650822000416382b904de0b2c23b865508da1944303850d04124a6c01e8033077247345678ad715a62b44508833502063a3a031c2c700020ae413882c705820a5c78c818b1f81016e6538b830abe3202028c2611f7d00fe0008ee304c23d2a01bc001006e3bfc1318e84806f098492740338002018c7718e2503fe3d1a016c04b00020ae4163802d00a2075c02d803304de036c74e80011dea3d0c1658477057211b423286510ca611cc71c8207239a07e401b8b85170e28a437e813b01fa1f147db8ec9098a1b245c08fd3093212dc3c891a10fa214241ad403380b600b4000805103ae01949f58f43000600fc0008ef502e20b2c23b80d901b639ac0498e390112009401981f901be039c0c18ec90dee015435783271ec5016e016800100a2075c9f58ef51e8609847e78f6300b6036406d8e6b1c723e840f880790aca14347e4405b80023bd406d8e3900b63e82028c02d00023bd402881b115f2098412f8fcf1d3a00fc107808683630144016800105720b1c138826f007e021c03281b080a307c401680011dea019c113805104be4b9474e422780ce000415c82c725ca09ba028c02d254a508c78e82c1058e3f4c14b818a805b000477a82b9058e37e40ef802d048209c47e7826125b22be437b85b700a24a9440340519bf23c7402892711fa6089c40341b19e3a06c43198fd2848318e47db42278f8e3932107c03f002a04542068fb683f737d41bb8f9c83e31b0c2204189800204cc6ee8ee91c3a141477e406983f238e46e792cf1c59018e000806900c63be2034c1fb03f238f2031c1fd1c39013e59b8ae501422caa025c0631c1a3f54025804f1f321f1c0f8404f80023c1427f802d06de4a143d48fc523fa0622025c0011e0a3f5427f804f0096018c7068feb0a3201a49528f9906de4a1409e813f0f4e3b6c755924501ce497474540699fd63f5400080631c1a3cbc0ed81b106ea3de2027c04f04823f540318e0d00d207c20c4c245031101a628d80011e0a13fc0318e0d06de012c942813f0f4e3aac92280e71fae3a2a027c27b00023c140318e0d005a0b041638f2f052e0a543e3820e8097000478280631c1a00b416082c70096) (q (ReplayFast.packedGroup 6 0x74c486436390060a74479865102fa05fc0cc82cf24c62384187833d84da237a163c2b105a20bb447082ff058e1d0c37642c7894205ec0bf8e5b02c23e1446f429d801e00849c5810f05390b162fb91da853b1a7424085f708a60a06a5e841284ff12b49f2426d8042005c096826c84f30a8c15288e084db00840078267021e06640bd817d02fe09b413c82cf05f60a8c15288e106220c4c455890d0242129c87990750de60a0c3f69077043e19e213cce8905023a02136c13b04ce06640bd817d02fe05e413c8eb121520b3c12f82fb100603f485a826d11e509e6151827f04ce066440182a501fa2384479826d02fa05fc76282cf063e432a136c44908a623e43e988fc833305ec00780170042050c133810f033204b41368279100604847578e7d050604fc07e8ed51bae3b0c479829d08aa3aec75f8ec706d6239a13cc021002e0664096817b02f209e412f8ead05023b7213cce87050239f2136c0210332003c0a18267021e0afc0bc880911be03ec74182a704c224547528e970c720c8a0ccc2bf02f6005c010817f0331099e007802102fe05e4138826f0bfe044211fc1430ca20be48db420589560fca0ecc49b094e12946cf4199852a062ea168296811f2424153896c80e7187c30c808b27b101b62b3806d0d0a117c23591d7056a154a036c2b1057a475c231855280d706c490840458372481a021c145028e00940ec93a4805b00b418882e70646084c0f981e70086011423a82c508de0adc137827302f206340c58187249a01b4319816d016e035c118806f0886073c0358b3d1dee2d141ea8eb321ca3b1a035c06b07ae52d4588406ba96a2c3a022c06b016e00b418882e7236e079c0cc86e703363a8c0358f27008a023c07381f90b2201cc19f8205047e0f5c6c490fd19a908fe6d190fd19c108160f3802d00d60c4417391b71e4e010c06d80d700c608c403781cf839e3ff409f907a839f04ec09e8ff2833301ac18881e705ce3a8c021820504ea143406b8185846e0624118407386220b9c191869f0622079c016879d00d601cc36886e703363c9c022808f03f205b40b38b5f27fa2d72039c06b016e010c035820504ea143403983110b0a035c0ce407380d60c440f382e71d4600b48db8e3501ce035c93b406b805a0cfc188879d03ce0b9c8d78207033201ac13c80cf039d01ae17381e706223a8c03580d108e501ae93b806b0b0d010e0f3802d05ce0c440218f13056e0b3a036c06d00e608c2021c31103ce061437382e7005a099c167818d04da119c23a9471030e010c793815501ae05b41188111081e474c22a833d161a52d4598418583ce0c4417382c701ae08c426c84f7005a1554013833f00863c9c04783230b7608140f9825b0426061406d8e36830b0c6c88f91d307020d8c11f871b23fa06149158b3286c7025c59942c7862200b42aa802703ce0b9c75180431e4e023c2a4804f01ae141a0cfc34f06f900b617382c7000209c42ff802c8067075c425402d86220b9c1918167081a0b1c00082710cae0b2c32894d90c7218cc016840b00ea081a016c2c7000209bc1388657059619440cf802d00664dbc95a80db01ae044496681df002a073a016c02d06c6084c79f90e51f6d103616380011e8907be127935a8393192439341af85fa08f48d841598dda1b84931409b83de527a003c167197205640038ce91cea1032003c16919ea338424b84b70f1e46747758bf902ce32e40b48cf519c2125c25b87912342001c67d935118aa0bc483785df0bba50842aa82d90c921e3c8ce815912620bfc9e68161250e030402a811d013604f45c98b190f0e07f40fa8cd50e461e54055824d048a1c1403d81bb035e3fb2003c167197205a467a8ce1092e12dc3c7919d05fe4f34775948f054e03045fc8cef18aa056417c848f02b605a467a8167197224c4971921b290a33f4003933b19aa16442bf856d015600fc12281c9046905660b48cf5093602cc5c980b519aa0564266c4b907ae33820acc167197205640b4879123421e1c1538cfb18aa001ca4244c18abe0ff2257d19f1dd5124608d8591242511e602586828037006c00a800287fb0b649a0831c81371b3458c4035a70a0eec400400799ea33842aa849707ae12e43c88753075a4684a108cfb07160ea401a878f233a026c5c980071dd62fe204dc095006a125c1eb84b90f1e46648ce8933125e026c3d09443231e032467782a7023a04f462a8b190d7639d49718ce919fa0cd46e48cc70f5e0214227901e800f155424b84b90f224684a108cfb0f1e46740a48933125e07cc2c083fd08f20c6467e864b132a463c0648765011203940034479a3ce0304a2143fd83ce0be4328814312621644a3e8cfd0632083c16785d50cd619f41fe447383ce11ca23bc1e723ce11ce11891b50272081a220c6e123424fca21fc0f1298910d6256867e885b123c9c18de306de50e2212c7270dda200220fc4a9098d10462ff863e881b0a9c62a44018dc2468463591a90cbd0ffea4e8eea87fb194c16785d90d121a0a1eec10309f50f0e091881287771dc43774285850a0a0488643b9a16e0a0c85943a78cd6117c2338683236e06b21d0c2f30bf24c421c2c4e3049e139426c811686df0bdca048dd123ae15bc01f404b8a56475c2a4804a86c3188c566435b80da47e21a7c5490a5a00fa1a1c4570c75) (ReplayFast.packedGroup 6 0x1944a03421982f205f4273807505de0a9c0c542158aaa05f40bc857b09ce007410a88d51eca21ac04a87e1040e1b141778363031508562bd817902fa139c1af82fd0af6007416b855502f605e4324886b0fae1f84362843f18d6062c12e825f0e46085410c90d90b76435a276c555006613b404a84f712da3d94059880c89ef15ec4b244ed8aaa00cc0be8179040e0bdc17a82ef12da203411f88e088eb11d4019817b02fa05e427b82e909da141a27bc17902fa139c40684fb09ee25b227dc33d02dd13de0bd817928021fa4376840b12e609e44b24475806605e40be84e727d60a9c23a885089eb0c6416744ed81ae081a273c2f50a4113860bd817d046608c42c8891889af2654111937087c31bac987407589de13840be8179040e01d4a3843a58af651c213cc17b02fa09e219ed363011d062e0c588e084f30c641f0421f854e062e0c58017003a23f44848279043e1e3c3c8919d0dc246848c8906f01e217741d2948f11f1087e26b821f0bba1c4c19e906e89af003c010810e843f09e416b821f09ae054a10fc279043e135e36f919d074a220c47c43a587d611248ed862908be16d421e421f85ae464419e821f10d50cf63eb919d0276463a10fc88311f24fcc242821f067909e618d8278843f0e94a22418b803a087c0c591910dc21e4414ac49b096d087e00b801d13f223f49f689ce802f005c226835f003a023c12d821f27d6135a10fc01d002e023c13382b105de139c18d808f0d4e1a4c10f829489cf13e425493eb146221821ccc5dd0731137e9af84c6852b05e414a8a0689af2144425843f85de135a00bc0170d2612ac27384df0d061824047843f09da13ce23e84c689db0bfc4f283c313a9137e15884de887f1a4c255843f287a099a21fc00f004205e421f44e7802e1a4c255808f001e00840bc84df05620bbc34184e7087f114c088843e89cf1a4c09694550b8d137e133808e887f18d413a43dd87ca0f7200bc01706bf4fac43e4017802e023c00e93eb054a0d7c42a421f82f605f410f93f704650a56a3192910bba1cbc21f8274802f023c13382b102f6005c010817f054a0a5449e44d782fe05e4221c27104ca09ba1afc4a706020b5c0bd817f24720d7c158860923110d7e0bd817f02f20a6c14b811b0562058413786ed01e24ec214ac12f052908169d78160825b12ac22140d389564de200ec83d106e1ec4274817b002e008400e808f0d4e135c23f84df1086172c2558205101204b426387fd0242113422b882d102a0d7c41080d301960d1c82744df811e137c3fe80a11041135e047817d02f2206c26b884309be1ff46e6878728421fe42aa86e689bf05ec1528809062a48e226bc17b0b960a94404447585de099a231c6a71461110e34b8a308827097c02d440d893648b2205c99526124dc21f0c5a904650ee62548445098d0e6607891a286d3126433b43639c161ff219ec81b1c1623aa163c2f12961062e205818b11e50a7639692e0850b123c3bd427984f2237c1538914843f233c44f823d12c90336066830f0562087c0b3826c85030a141dc421fa7d60334187885483ff16442f38223043e416a0fec6ed21e506668f986de819b033415c83230d524fac43c40cd819a00ce0bd817900650336066819902fa005c0bf83e1059d066619080cd0502036c0bc8199121640cc0ccc17903fe07f487140cd833251440664199864605f40bf832103320b3a140c027236e4fac066423fa75621aa066c2eb0fea0b9c428816d10e2382c24d86df233a48b40668854831703ec41340cd82f6005c010817f061e062c0bd817f0e01023e0b4808f0816023c0b4816d019a008400b833d01f623cc2298281025e23e409190ca819b023c0b681690d4e0cf407d8904811f05a40b6833d02d205b40478021001e043c066823f054e25b44a98c6b08fa1b7c8ce829d0d261c4c4b985dd061a476ca558956853b114c14082c712ae0d84400830d12e50a0623e841e84c311f422984c6847f033447988e1121211f463586df233a523c47c839923b5023e066817b047e1a4c19e808f11c2242448682ff094e52b413c811b0246237c20c88f8811f4fb4047423f89c213cc06683f90c0e0084007810f047e200c41e85e5214908fe11f88e124c61b7c8ce948f11f2098446f922d094a23ba130c2ff053908fe066823f0bca023a11fc4e109e603341fc86072149033611f8453089a115c1408369002e13a41af800f09e600841fb8115090219440bc8169097a05b4097840b06c6036c06c80cd010611ec1c4833d04c223e447083e524c6128409186df1cfe1d92130d3b90dc60a9c1308771270a255a19ec33d1005102e07e80ff10050da6473816d054e250a1b1c36306d2425c1b9908c86d30da41b6908e86c73fc47f783651fe50a0611f8453081a23ca11fc169047e003c010810f05020d8c205840d82da0a9c4a9440b8d3a12040b6841f0206005c010812f20fa048c153895686c70d8c11f42818d3a1204140436382da0cf6153880c850317dc14042c7a8b2245211fc23f02d205ec0bf833d0c520b1c14b433d91be09b41768278858f1a7411f816905620bec1b186df233a0cf414ec17b06c21064486811b270d08fe14e88f302f6005c01088f9058e08fc0b582fb025e09e41e1935d11bd0b1e401829d11e61a7416383630dbe467472d88df06c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20bc6a486df0eca12944da44e189420cb419581c90a3511d6324848302d6131c24984ab13de25d409182ff0a7111b629e85350c920cb419584a70a82048c23689cb0eca1b7c6a4850488db14f42a081210246249c253852108ae14d423e84c7136a1384461850508de11b4324832d06560b943b286df1c1611d447d899d067e37fc44b4541894e0c3429a86490a7114f629084570952131c241846106be12a429a864908ae0cb4195853d0a2e1d9422e86df0dea48b42a08629087a046c98789df1a9221122a0c80b1a92249229ec4a90a6a192429084570e82023c11c862105f610f408d8539094a253c15289208a730cb4195845d0dea058229ac52108ae0cb429a89eb0952131c1af847f0906276c4d5883f01fa05b44b791910dbe1ba48ce89c3094a1e24916864b12721d0450645358a6a2834255852108ae05b4263896f02d211f4a47883f02b2276a29ac123242616441988a028a4314843538a028a431a4c28b86930a4205a435388388a5305a441445218c920cb419582e50eca1c9c36f87d70dda31ac705865f245a1774290813b261e058417f89748a4303c409d930f121e1d3449f451b8ef213ba051c6090bba028a28cc2ff09aa13443f486ed1b924b540b04517894a129c4e3451382da25d2285c4ab0d26131a284c32d0652049c213877f0dea396a283c77f0dea074a282c169105d13be19683290246109a270c32b09c2129419681c889c31bb477544d785e617e47dd415582aa509408a4233862a06e411982c31f01107e226841e88b746748cc84d6885b15ec345938281af079c3d686910cf6035c30f8619023208320e8c18d03a10e8617493e6870b0cac196872686df121438987d101e21f848c691ee86c34d443ee87e108b653521a7c57d238d0cf634985b285830b0407d80ff15210b0652e80fd18dd003e00784ee80e7003c03942b7801e0d82146c00f056d07fe00781fe80d7003c0354279801e0d3a0cfc00f033d012e007804a848b003c1b74243801e10b2120c00f0709061e0078186815b003c0564157801e055a05fc00f017d089e00782c08433003c122420f801e090a0fdc00f048106de00782268297003c0a541b1801e08620d6c00f041d063e00781fa82ff003c0db417d801e06c20bdc00f035905e6007818e8233003c08c4117801e045a073c00f01cd037e00780de814f003c053408b801e022a03cc00f00f10196007806480c7003c031403f801e00fa012c00f004903362aa8f408043166c114401da08e05ba00bc48b27c5003e9f58017001e2164066801d10f1003e00b817f0636008443f8179001e08f40f9884f10f2138418a94cd0d360e820bcc02110fe05e417f817b063a1cb48ce91990816213c05088668043005c0bc82ff02f605f418e872d233a0cf4344802110e2443c42a918f051a396c89d862110d905f6007823d109e09e443c417982fa05e416a82d71096139c3fa4021862e008200bc01702d221f4283885905fe142442588790a1608f4427827910fe138415285048a1721f428388590fca21c200bc50710b2005c0b7450790fa05f40bc80cd0a0e0ba404a82090aaa059c7b287f48a130b640bc81f3001e0ff418e85550e5e51c4a0082f50fe9141e0be817925be0332257c4af240900863a086230041080e04f82031bfd141618a885489f746648ce84a709f6058227fd19d23324c3c27dd3451b9113de1f58445087913be121848900ca476a276c48b0cdd13a62e285490b8d107e353841e89671a74884404183ba01040eb447980aa022436c40ef84aa03ba23bc61d04ae0a6223ac46b08d248c485591e4887f17dc34d863a877317dc81543af85f251fa1d6c04121a10ade0a28063056d0e96a688e0a86c704ec0a84361862a079c11881c50ca20bdc1b08063028a4f2a1b0c2f70ca20c540f382b7241a11da199c4ad0c421a2418c868280e71a2403985f706650d0e18a82c304ae0612051c6a70685015e0518056834f0dc40d3428f85760a3a1afc47d077101b6345806c858b121c162432f888a0cba00dc00d00350c7e187920682cb129c0b241db857a076a136c00714ed099e349836081230ebc048425f85ca4fca10fc48515d1045e18a8116843b0514851421b85ea50ba10cc3150435076e16581da83ff0bb4189868f08f212ca0c5c689005502f63458f92811f0c4c34a823880eb079c05e403385fe2b8a010c17b2861007617b83a4801f00cc27784e902f605f40bf817908ea003c1749471040e15540138075003a15ec12e85b1061e0c7c01080d703fe41c410e912080430ba40be8179115e139c136401d85d205f40bc82070166008400e407582fa05fc3298313059d00861748266803b007441e890905ba05f40bc82e9040e02540a986e50eae05f40bc82e9040e02dc4d4809528e21554010816d13f100861d689c0803b05f40bc82e9040e0254a3885551eca200c16f80750cc21f5c8ce82e90d52023c8168831081a2022007c03302fa05e400e94710dce0bdc17a821f02f2082c04a947105ea203417b896d1bf61ba43f1817d0dce062c3e885dd27da254ca008791011e25740078021021e220c4ab82158892105200ec475006605f40bc84ed042a0ac4103801d01b6514443c401d82fa05e410380950aaa15ec0be817909ce00747b2835e842b1554013817d02fe097410a821884bb) (ReplayFast.packedGroup 6 0xca6253864b065a0cac194859124be4dc2194c2c7065226e21c2c7b90c2d0ca616380a1065223221a6c5550e3d0ca6163887327120a94495410d87d61224302810d082d0a0e24b86f8800b10c41a682c7000a0a0c194838509e62784047895e870b27ac047896e86530e144f58a03095a0b1c4fd832906561a441f9802f1386235c17f8591092e032c1e991f102c50e16163864909e627844fa84ad058e0ca4195869107e600bc4dc88c90b22129406583850eb60f4a141c34d086200141418a0c864f0cb4195849b0ec10a0e16384f313fd001614180050d120ee44d789ef05f20c9c4ef92b70a250c9e16389ff09360c9c19684b70f221dbc20280f10f2900161419383000a26bc2bc8a08800b0be41418005133a02f44f340059bc600149c143b98d3e1a244ba428387720a0c3448a0885070ee416393831bc6282400289e1093611b2002c5eb0a1a1354193800509a20ca4310802f04f205c48a391110c261f3c3868283241d0ee61638327065a0cac6f783b92056029c34d85550bba148420187730eae0ea428c89e10a2e27fa290c9cb0a2e277a28cc3db07ae26d428b8991089e4e4a28bc5a5005d10c61638833086213be24c84ee88630d3441782c710660cb4194832b108a12b424d8517101e0c4c28c883f0d1e1a0c3b08f9708623f0a28cc2c709e620ca28bc2c7106621141a6882f095a20e4279883f0d160fcc3ff8823058e20cc27bc0cb271d13ce24d84f289df192c27744f386560cb4324876089df0cb4195876088db0c9c196832b1eee1d820ffc48703fd109617c818a869b0cb419584a1024613bc3bf86c10dea05841568768858f0d34163816d12b21284212897509de1dfc37a922d04ce245a212c16d0849118e37a8800884b0c341a682c712b2127c325832d065610921a6c44d058e05b41a6897508c6253c23688b501a6259a236c3090a41118e0b682c7069a25d42318949025a259a231c16d058e11b44a283d5129d0d36163816d065a0cac3258463129213cc4b38169101e129c3b286df0fae37fc443932712de0b941a644f382da0b1c23189490c960c9c196832b02d2203c25387670eca1d5c36f83a9075637fc7058555012a221c4718fc710b5118e163816d0952118c4b343c5a6e20f144ca44cfa16231aa1ccd1a10dc231ac1cc87d0877f12a427b436f849e3e02163c2c702d20efc279836f0a16133c4d7436f858e11f423f899906de2072279c44d08a613ca267c47f077e15044f7841f14110efe0b482c7099e20742a0836f077e26744cc89ab0a0b1a741af44cf82d211fc26784f3083e152a279c54113960dbc2b244cf88fe05a4267841f06be1a7441c83bf1405133e2a08565077e27aca5389e6877f129c325832d06561d941df86df24c511d62e183798bd6039a163c169058e1a4c1bc847d058e12ac29e84c686f3152c16384ab0d2e0de429e846d098e118401786210b4a10f421c807123ed0de6163869706f214f416385270ce211d42b04379858e12ac34b853d09e50b1e29e82c706f2133c28b8a08899f0de434e8505099d145e35085f7297d141629e83790d421412267c2c706f21e141538906877f0b64195832d0c961d3c3f0865f06021c9c37684d5099e20041538519258e17a21bcc46d064e0cb4194832b077e262c50489bd0c960c0425383d50a721d943a5813d06f10efe2368327065a0cac2a18991141a271c17f851702d219241ea85210f121d9c42288db0dd21d5c6ff8e0b1bf60ea41df88a48a8711b432583010a521b7c25385430a7205a440b854d827646422a1c5290fae1b7c2a183d5138605a416c90ef1bf6208a2a1c4a70a521d44193832b07521554325832d06561d3c3f68f4126e114a6325832d0656153228dc6df24b10b1e2a982c70a3614a4253846d1302192c193832d06520cac16b87650e4e1b7c3a587d70dda51cc6ff8995012a224c060932713b6037403b90ef06f1146e1638169065a0c9c325832b094e1d943b684030bba1c9c37686df0d4e0c0429e853906360dbc090851b101618a431f42c793be0b1c1b78844858f277c504846d132214f4193832d0656150c5068649138e145c1ea87650ea21db41d58403080a02542f280f1058e243a2a1c327065a0cac3508de30bba100c7ae876d0a2e1d9229ec44d0a8614f42a089ee8acb1504417453d88a6131425592db02d214f41b782a5124915862a089ea8aa705a42a5c54b1071153625387648a970dbc4eb454388a611342a084a70602192c193832d0656272c1b787650a7220bc3b68121054e100c202892711f6177407882f1269101761d4805d0805150625084ef0d6a523a29ec2a510151486065853c8a270a9c48743bf812a3d84487436f864e0cb407e83bf24c506ce1b785dd1cae53042aa81b3246113862ee86610aaa395a236c52109c211b422b85270a25148623684570a4e148229ec329065612941e781628a430bfc270846d0902115c290880113de12a429ac69d098d14862708169108a11b437686e124c6277c34e8785121e03ec8c8451b90022564931882e89c3115c23684e10a0b120426384a902da05a442f8505101e0a9c4024505894e0c34325832d06561d9429c86df0246382c47d44e18d3a11b629e846d0a42115c29a847508fa131c25589ef0246124c324853905fe144a23ac649065a0cac23a84e11396)) (q (ReplayFast.packedGroup 6 0x126c25c878f233a1f8c3c891a1245a1fc665d878717111f8e9168cae8fab126c25c878f233a1f543a08eeb0d2234923eeceeb1a491f6e216816e8e8f17ac3a347d5893612e43c7919d245a1f2e7758cb08e8b0c243a247b19b4a1ec45df44c1847a13023e3c2a7054a2f623e2c44924111f061528c548f730a9452144b588ea12d43d9c57b0b8d12d656484b51b5d1ebe17e87ae8f630b5411e94808f5f08f497042c5835e464493180f1058a2f1a380c4b90f221b8438092631b191ea61528a7a8f470a9c64047a197b6409c5b5459d813e16723cfc5550b8d04de224813727b11e7665882a318bd1e2e031820c8f0301cc31e477f98022dac5ff849726491deea418779a43617f401f464da3424cc4326466d895a19b23b9d4b519b11db65b28d4b144907ae10685c103d6539239cc37b0e7103be09480ee8ed70b7c533476983ce0ba499a91c6833b0c440f382e9238e1d340ce8584828b05148fd4767831a3bec8d7475b8b8a13a42dc475589761e3c8ce849b245a2f645f9836117f51d4608d83a68e9f01cc321474d841a143c103474b838a04ac20c474987161cdc8de83a88e8f145c131803e8e8b032c37a423b847612da3a1c04f04211c6e2b787628e1b07ac7f3470b87d610e403892a28e0f112431086910c751c1618082fd1859089e245822684cb488413293068e0712b434492da8e0311241f584870dff17dc20746fda34e10e237bc57b27b113d632981e709e9082e952911a80a30834105804700a11bd624d94408dcf04ac09480248db3063437346d7860226143c746d186021b3e16c80cc8d931184870429f849e0a7a361c5f90e0518ce31982728d7b00048e546bba03a069c3f9913c8bb70a941538c5886c303fc1b043f187e2176a1c2c51f284241bc15285570bbe0e1235cc2d929010dfe2d4834086ab0d541bf46b3831a46bc10586631df50246048940c8c3f05f433d4115802a002408a40e98286079c0aa80e904b911d617b802a87e71a6c2bd86ff1ba211d2036c5a900da0fcc22f867b0c3e1864357808b20ad1abe0bd94a28d430484668468585ae0b4c531458184aa0092235c6891ba20914a0481ad0c3e528a1f7c3ef08d515be2c0856f007d1a0e2fc8e4a8cff376c2d483190d22397c3408619023119f618a936a8cdf0b740a943ab866a0eaa334d19d0c9f3bac6904385870a167a2fdc69907e517662ec85fa8c9b1b848cb46478d4e171a31cc2a5171d17a62f487c50bcd18b632a920c8c57164419846138b9211e630b87830bcd001600284788077001401d4525800a1492303c0050d7517ee00287808bdb00143cf45e7800a1daa2ecc0050d7117561528cee8b6b30dc2d9ceeb1b2916c622b86448b0f0ba41934575a45a33722b2c0fb01fa32422b0c5e52821154e18883a08a970c14090854381fa52b22a0c4570a1514f664d8e0b157514e635487748a5316a479c8cdc89c3138432f4527917633c2290ca731c16314228cd3c50f1d144e352948d063d14262ee906e89e7187c2d941d183a2190a277c49907ae135e1c58eeb0196166c98c444385de06341278442819b0184066933a89ab0f5c2cd947c89a30bfc11e94651dd50f4e173824f1a960f4a267c6a9034a171c87c85c50a560462236c6df0fae1ecc435446b820e479222ec6090d4910fe15e8f7a882f0ac47bd43d38dda1fa46e4930f06c7182408d86a4864f1aa4816405f861e017a155c6df0f1e1f5c6fd90ef097100a620b803e800b00a424d8005064e12dc15682ab0f225124370836284f309e421c43a78c521a92196c20f0c790cae31192db08d20cac09a928b0b4a16840459057007d0cae12b8fae858f19447ef876305e617e4230845f0ae6159c1d3817b0576176c33f85a501150a860bd8682826f10fc2b9856700e7189430d803e80530b1c0398029000901ce163807313fe192c002832d065626e425182a1134604dc22e86df0dea3bac7058dff119223fc016889a85430b1c03989ff1372128c3258005065a0cac15080f101f623fc17383d313f604dc22e86df0dea37ec4ca8eeb21e6025406089f5119224ac1a793d7049e4c2c06e43d3858e0f4a150c2c700e627fc4dc84a30c960a844fd83d3a94a27d2150c005065a0cac2674137858e01cc29489fe80e70b1c09b89fb00e61e344af4073858e0bfc15089e1094201cc4e8813713f60014344846b1256135c47f89b927721b7c8ce81611dd60f4c464446b858e0a844f084a10a1101ce163813713f601cc4fa443185da1a3c33542a1858e04dc4fd86890541105e1f88ef08543188425682c70d060ac4189831912be232415082c7026e27ec335848b134619a400282c7026e27ec2aa820311361bfc4fa42a1858e188425686830626257c3a0892b026e27ec15085f911fd098e2d0806c826f0b1c4dc82c7026e257c17f800505ca1924196832b094a1d9439386df0e5a1f5c376947318d63bac04a88c920de198418e82630aaa1ecc47f90db11350f4e18c811b058e08e44f081271256188c9bd8872826f001432482c7065a0cac047869513c212843b287270dbe1bb44dc8dfb1cb63bac04a892b119204dc31181350e6a11ac44d8dff0766268a1dcc2f51131090e17c8689005e052c053854904850ca6a6083b2800b001427780050862059c163895f0c960cb419584a7065203044ca87270dd9) (q (ReplayFast.packedGroup 6 0xb6c55585e1177a0b5438445e1891e113c2f082d31916486ca4293930add17866148da30e0a1c2216dc2a7035e0a946458bbd05b63382063c44f07ae18843818689018e1766a5a8ce08ba30a94626455d854a333a2adc2a519ad155e1528cd4896b0a9c63c8d730d360ce202cc2a717ba016464142c585fa0c0461140cd803a03341628d1107b23402162c3db07ae340a13fd4b51975033613f801d093603345ff8d1104034e3477540cd821a033424d83d71802349c227841b058a34a425a8d1f256e0c2425b94b5260a4cec3c885950b32468410044b598020c241b084b7296a512462f878f0f2232c408d91a125ba13ec3c3873102662e6a162c6910c4200bc28b87410c7616843bc879c819b043422780cd17fe346c6888a7f1dd60b9437686e11c16496462e8d130bfe1c1c0508d1c819b126c08683d71a4e3004540830905ca0b140668d28858b1a44310802f0a2e1d0431d85a119621de4090820518bd09fe162827f1a2234740508bfe84ff00741eb83db04fe340c94c844f08134e4c05344078c12190a1fdc2a319610ce62fc921b0ec618ec312808a858b007413f868b0e820b1c16283d7195e0a8c62e42c58d161d043ce427f803a043668c83d71a49031e31d85f50e8d00ee6ff8ba4803b106c13f801d0076031c086849b09721e3c3c8919d234248b415382c528fa4c8c28f833917ce22a45ee942120de0ebe2ab855b0c250ce6991947d0a3e126c25c878f233a48b43c891a108364adc19c8c2111723064a10906f0a8a178c2e485251f190ce6991947d0a3e192c17f849b09721e3c8ce8161023a0a9c91687912342106c19c82d9284241bc2ab855b0b92185c3e4824d0bda05d43914339a56e4c8ca3e82ff093612e43c7919d02c20474a218055245a1e4420d88d318660ce45b98c2b075b147c3258753071603142c987270b9a185c07787c9267e15742f6433982662bc2162c49b09720a9c3c7919d245a1e448d08c2317fa2fa4623824f264a41bc5ba85dd1c0e2bca086c49b05fe12e43c78791233a1b848d08161054e153452a8a4914821ee4992906f049e289c2ee8e071425031e01d801d04fe4a6415380c717d251f42c8803117c9031e17f849b09721e3c8ce8161023a510c02a8791091e411c08694850aaa3114a3e93231852307c28f864b0ea60e2c062933f0b26233461887270b9a03ba01dc01d04fe106c606849b17fe22cc1868e2f0f3212e428f878f0f22467437091a1245a05845f5811f023a00ec6058099148a0b145ed82df0cc2197c2ab80c6858b2ffc9928b6b05ea02cc18684b90f1e46740b0811b0f2246843a987990c12192c95b8c03259a0af41068c010aaa0e2c99f83fb0cb502663e885c91bf621ac04e80990aae156c2ec403b803a09fc606830d09362ffc25c878f233a058408e811f0f221dbc3a986e10f3238bc28f86f51166302409b8c03058a2914823902b17b6177460080ff080e0f9c01d42c59bfe4ee43d0403b818a164c077933f0e6e155404a83af050a17740788408803b00ec13f801d058a1264a3e84b90b361e3c153845b0d72323435c947d0b361ec4258816f066f04cc5a442c5803a00ec17e827f0936510c25c80cb0f1e1e443cd919d0dc24684363922d02c21ebc153854d00d2323c5e08133169501a65658a25147e29ec534906f031a093c177921c803b00ec258849b288612e4065878f0f364674363922d0f5e0a9c162845b10920cdc00e816f0ac601a219bc26d19162ef416dc683168d0b1601d827f093612e43cd86c7054e1ebc3c886e105b61a6c1628b870ac612d2162c7af204e411c5db82c5147d0b6e01d827f093612e43c7919d0f361b1c15387af245a510c0658c8f177a2d2c3418ce4812f289451f868314f500ee24d841b09721e3c3c8919d2332468419b830b1c5e1e641fa85950b3248b401d8097040325346888c5f1a4e0b7c330865f018f156c2f08478812f00ec19b849b09721e3c8ce930f023648b422d830b0f3218248cc83f50f221f2c6888d27049e4c9420c92cd17360ac415e8d4b150204cc273873125ba113c68183ad012d00ee19b849b09721e3c8ce930f023a0c2c71786f5044a030c063845b0b3216548cc83f50c961e442588d25026e00743b787110dc2347c62f80ff1c162a042b18def20562e6c2aa85dd05b6504c20484070402174401d433784fe126c25c878f233a3bac69440ef86720cdc2ec40ad81de02b221ac0b31f8d09fe3ea849b05fe09fc21a84b90f1e1e448ce91a102c2046c45d82a70e520b64a10865f0aaa17743e38bef0e422f723e3c2a70e524c943e387410e421a445f247c78f8e2da43668ae08e532fec3908be6886b09fc3ea849b288612e4065878f0f36467436387af0c4222ec15387290d22145c3a0843504722c445c68c4f0b420aec3bc8e068e53126c25c879b05fe0a9c3c7919d1176058408d86212886032c67083170e42329c324883505b2085c39487db84920a62380c2a5199909fe3ea82ff093612e43c78791233a1b840b0811b11760a9c380870304fe2f645f992e324c6290a380c49b09721e3c8ce87d511761e6c36394430962032c3d787010d161f6c3a08b8c8e031f5424d84b92886032c153878f233a22ec3818701189e4b8c53844c185fa13023eac7d5093612e43c7919d245a2fac3a0869118111fd608d87208fe7) (ReplayFast.packedGroup 6 0x48418282048b7b00742de85530d52023c24d84b70f1e1e448ce91a1245a1e1c5158099147d17ee8ce93f5245a29ea2dec08f086613e4354833b011e126c25b84cf8f1e1e448ce86e1245a382c5c3809916ed10ce174858727661bb43c8849b277e48b43db8ce487b712b42fd428395962abc1418a3e834b486c2fc81a50e350d8e65482a319f9015622780548697297c1518a6e864b0f6c192428ba54a10cc20c41fd8bf2486c1a5808b034b189431e40558c52069200ec28b03fa015400e8353811e3622145c1fd00aa307c0fe8055014235ca0fec055003a0a2c0fe801d00aa0d4c1b141fd80aa00740fe828b899e0a2c35480991222059c36f85b197ba382c52441fd83fa0b8c00e805506a6023c6bb86a91dd61bb48d0879f0cc114260cf86a9013224440b386df18f2382c54d4363811e362ca15877283fb015400e81fd06c62db2267c08f18450d8e2c3828ba96a2fba0fec01d00aa07f40478bb70b0e1dca0fec01d00aa02845d68587033f52d4666405583fa067c145805507ae00746d084f90c750a2e00e81fd03e6067c04786a9051507f602a83d706c630a41b18055003a07f41eb808f185907f600e836300aa0f5c1ed819f18562dbc608844f02ce07f21b1c05507ae00741b1808f1b460d8c02a83d7033e00746d083d709760d4431d44bb8932492a1b1c055003a0d4c1eb83db011e35645e0844f099d0d4e185801d0d521492145c5c707a21d6a0fec6a9011e161c0fe85c50b8e1d6c2c881b706a651ac90941fd951e32fc1a881fc81c70a2c3c380e2851752d467140e3a96a2e3202ac01d033e0154071808f188a00740cf805501c6059c1b140e3811e126c25c878f0f2246748d080e3188e1e1c9168b750b0e2ff2071c6a9093612e43c78099233a1e442de917908921d5417387750576352c0b390f314850266187902d05663dea02ac5b10a120074047819f00aa0b9c25d8791296a1ca467d864d04d901560b380550b3a52d4382405586121bd4a2d805509761e448d086e1260a4cec380859902ee0a2c0718cfb013209b22d8c01d02ce12ec3c7919d1dd60074354808f0b6212ec3c7845b2265142600e830f0c521af404781670a111c0625d878f0c964cec11287230e02329c3698ac68e030b943b546bd861e1aa419182b30532046ca2d46b9a54a51aa309c5771d3516f6a5a8bfa8b3b52d453d457b85320a6c161825504ae07040df81190f1510be2978f1e87532b3c3c38b0686531a8c17685f90ec6409c3ba82bb2559067e00e842f033e0ca41d483db0d460bb4816857b296a332a2bdc6a3061a149699d84b58b2217121d4c01d085e067c19484bb0f1e46743518167075212d477585b0896b059c17686a3205a12ec3c79199233a50a418583f526761644914849921e6336c538859d17190ea6351861309760ea42bd878f23324dc42c885bc87530bb4351902d09761e443a986e10f1e46648ce94290a4a4dc435c838b0b2216f42aa83a9066a43cc5f6442f803a50a40cf8329085e0f6c3808d5d182a059c24c84b7260a0c2c54a87910c1252d4a2480fd0dc2331c08d947b0d4a31ca217c4bb0f1e467400e832902ce12d41b1842f04f61af2394c4bb0e0f1e4437094b504da37fc5c947058da63162380c3db1ad90d8e25d878f23324674529832b0da64c3c6e4836317c91af625d878f23320fd4670830f0a1111067758aae833f0ca400e8441089e1a7c0cf83d71b4630a424c84b70f1e116c89a463b82ce2aaa220c329003a113c0cf863b2856126425c878f233a110235cd0f317e510be24c84b90f1e46641fa85d8833f1a7c2e385c50ae610bc0cf463b9b46125c25c878f233a12d2309c40914ae24443698be88b632abca5a86d319ca244464744b5896a3112292ca4b1bfe2dba284c4bb0f1e46648ce85088a2f125c3db4509896a0fd455586d31ef6093c64544b59dd6368a220c5d91dd60caa204d4b517f90caea5a8bf88653023c00e42db85aa0b645da401182760042169c485065109ae13586bc858f1a9c2d8406d8d1201b2162c689058d0906348851684031a2c195418783ce1e5a022c3150089033618a8240818f0b9422040598a021492021c2bf0085015e1778186803b031c00e805900ae03341008c1705fa0b146ba82d9296a51243848ccd02360a9c6bb872118f10b1617e82c51aee1c2416a82d3175a409c63c42c58d161d043804201818e007402c83d9092e080460740c7819a00741ed805907ae304417e8057018e355c16c82c50e123562162c6910e8252d465f40c7819a00741ed805907ae304402b81371aa2126c25b87910f361b843639263054e1ebc5478c6d175204cc595405980b2031c06682c51aea113c6b982db0a110b1602c80c7019a0bfc162833918420b6c3678c228673125c10042c589ee307a02cc0c7019a016422784b480b3031c066844f08121a6c19c82db058a0162204c4970402307a19bc0cb2799031e22780cd003a0f5c063840905b60cda2f6c2a719190cde19b850985fe126c25b94b50d9e1e4467291a10c521424320433785fe30ac6d2870905aa0b4c16b8bbf191a0cdc55642db889e0b6a204c2ff07ae30a46d082d908121c246d1440987ae10222f0c2a71915102617f85d9054e51243fa8c8a85b718843488642818f113c00e83d7019a031c16d840925310b6e3828da31852)))) (q (q (ReplayFast.packedGroup 6 0x34e45ce842918c10f6e354809886a70c3c35187aa85b752d4679419fa45a4674155417f9b7a13e45e64129892e3662074ca57015b0c243e940578e5a11b4970405582fe0b3402b401d815a0d4c074801d00aa0dfc1a6837f025101560748353015a007402a834d025304243d1405581d202b41a9812900aa411c1354055825203a405682ff0ab614240748055015a0b6c1a9841b093209ac95b819f0aba12dc99d87cd00c21e4415285930b2e468448e8b8b29320cce2e4805980b23e32135c2a70ba104a600e835306660426314831502860bc4066824f243643ac3a592bd007e04a40d892c90212009413881ed04d50cce07480ad003a09a41538c8284d314644be4055803a0d4c02a833306fe0d042d583ac80ab00740f38353016602b402a80e904d202e41ed42698912079c05984b10d5a0f6c0f382f503ca00040a183150c520cfc167838504d218f2244c1e70166042c1edc2a7054a31348d78b0e815b0074074805506a6126c056938d0fc502b668c862906fe042c0538d1d1732346c18682e307b602b468943db86c251241ed8c5c815b0fac2448449015a1f5c32f85dd081d1b4ea5a8cae8023126c17f84b700225122284c2a519b10f6e08d90ea86a7015494c42218d3e217a02ac05501d20d4c24c801d00aa03a40118311233a4fd491682c31ef6335202ac167003a0f6c074822115460cec6418e0b0dbe4674369849b245a336402a8d4f07b235da110c6d301d21424186822127991b4e0b3801d01d21aa419d83db0e4a2a8c3698c828e4b126425c878f0f2246743708099245a1c6e6268e0b14dd19e62c885a30cf2083ca0f427d84fa1c3a30bcb930c2e125c9928cfa8dff0a8c63246b187c61d920c9c19303bd196e0268dfe8c2f338c27c8a708bf71e4428b4585854a28aa2c0c1b926f60a5c08d86b1051d139e18a9266875b0bd405991b504ba16121a6c2a5000d097617a81e701661d320f2c1e709cd0786022932882170c540a182f503ce02cc8da874d0c5a04640738f68820f042c0838163819e034401240e98bf6078424d816301d207943db8007054a34920f2c0e902c6126c2fd878f233a48b400340e9893612dc0748163003a1e3c8ce918f054e046c314937b21d62c12086c1b922021e5a074c163093607841a6801d0bf6079405c81e102c61c0c247841b021a03a412e8d44875306e4142c08503b909763c8878f2332467413d849b261e26549b88dc9023e047469289631a5e0eb45d040e987d6112437f40b981720be43288315028602cc19f80e9050902e618a814303ce0adc12e80b9019e03442c041e582c6126c2fd81e1003a0d343c891a1021a350c24d81e5062a050c17a81e7016618b48da874d0aaa061433080c105521bd21c2c2f503ce02cc05c84e7236a1d3499985850a924fe21a6c7b71a4909360868d4303cb4c945d041638bf6078400e865b014e0ea424d84b706fe126c3c78791233a4684916816319fe1e1ca10834d172d058e3c7919d231e047408f82ff054e126c0b1922d0f2246843a991990426106c32593711b92147c38d838507160f5c06285930eca173430b87c90f9e1c9412681e5126e315c1d680ef05e21d245ca41e5a3420b643c381e50e1d0e1666d838519c51c6e22492b7189e315c1eb94a88753126c31484b705fe126c3c78791233a46848c78163054e046c060937b21d61c141d4465b8cb6029e053869b0e0f169c2e2465b893612dc1bf849b08361e3c3c8919d233246849168707197a1fc44898cbb26e2372438f851f0aaa198432d82df0b92312430b92b70f0632cc2f18cb10b26179a383c79123421e3c1bf81430e0e05fc9e28d470f0e2e92383c79123420dfc3838d4718d21e1c16f8ba5069a1982383c78f0936106c05687170e0e317c63386f916f11c1e3c7919926e2372428f919d261e047408f89950c96126c91687910e0e0e2c1eb87650b9a185c3e4872506c22e8c4b583ac8e0f349c1b08d1e8e0b0c540a182f503ce02cc38f862d0e9a0612056c315091246748cc93f508160ad40f681c500ca02b40ad45fb83c24a622a6c49b03ce1e3c3c8919d0dc246849168705231e0a9c2a68a590bf629e415d82d90cbe17747038a168e0b079c65e8cbb14d64fd415893b28d7b1b845458d471c164ecc1778c68807700ec54541e182ce078231dc78f0f224674370922d1c1637fc5bb44cd8f1e1e448ce86e1245a382c62b43639c1637fc5c241e183c2007435e808f099a0c446e2869f28561dd41b144cd89360c44266863b03ce2b1ca158707096d133624d808f06221c1434f942b0eea1c6c8ce93f5245a079c26784cc8e37126c011470589360c44382919d27ea48b41618f7b19f51c1636f8e0b1bfe329c0168bd48d7b023c0f0801d0d7a1c14565942b0b391c1624d86a90676023c38283f3099e12da382c49b011e32ac380c04d1c151af600e81e106221af40cb8701296a29e2380c49b0d5202643c787b715591af6188819706760c442de82b527cd133e3c8944f099d16f624d831127ea1b7c3c78e0b0f6e32320f0c5bd003a0784047849b0d7a1c048ce922d04da4f1456447018fae1e1c51d46bd811e0c440f38ac90c77126c9fa878f0f6e2aaa0f0c2e509f2023c188849b0c762f5c15593f503c20b0c7bd8b9285570b94155463b8936023c17493b3277e1e443db8da28c4b) (ReplayFast.packedGroup 6 0x6d438240b9803a318408580b91a720e141b08d2a80d300cc01d801d0aa601a424a84b70f221e3c8ce8135036b030470741358dc2079c0f987ad07820fcc52d406980d21b842fd8d20806700ec00e81b502ce0c94059862305ea0c5c2668f390d2216942d08135065a056c08a87d3006649fc2bd432582ce0c920dac1b50aa6125425b87910dc213bc0568e0b1489154e0b9803a836b00ec00e81b489df02b45ed44cd815a3022192cc0509360c94334878e8983032c69043c19c162a1a0dac1b509360c963db81731a4106d63c886e100d205ce174882a812f2a9c7058c8680d32a0c7058c6080a307b4273403b80a200ec00e806909aa025a034c06900a200ec00e81b502e6135412782ff16b22ec41d4811b064a35920b9c17309aa2f3461d84c11b7a411c6dd41b5803a00ec02884d5036905ce26a82a7193e2d64094c0b3031a46bc0b981e9043201ec0df934c80d3007401d805100d2135455f8bcd0252196a034c0690bb6025c24a87a9078212dc3c886e1054a17e42668b1c878312dc3c882a50aa633fa04bc2a519e501a61e084ef092a093c13d81f300d2025c25b87910dc215d2034c4b70f22468412d81f300d212dc3c886e105de4644078826f031a1db2277c011157d0f061e084d5892a12dc3c784bba33a523a1e0cc9f157e382c37087910a2e36620dac2a7193d01462448050814f1adc2f3405180a2029c01d801d036a17541e084990c720a948238cf1264a0f5c66e43c18c720a945398dff0dc212ea0dac0a7007600740da84d50b3a029c01d801d049e0f0461b868d09de182424780450bf24ca226ac59d036a135482384ef92fa1e448d0868d0c1213bc0228ad90f0e2d5a277c4ef16e113560da87af06021c2416c904717950f063d78bc8836b06d4346897d0c121e4437083c1008a287c6ff8ad8836b13540da859d8e661cac4be4575a32203c432c43af96e230e427c8a4e836b1ebc5dc4051814e00ec00e8051036a0ebc346861112fa1e4481386e1163209b42fc84cc875f409c2ea439d8f6e36520dac051014e007424490270d062d52028c0a7007600740da80510baa1a34308800707390146053803b036a007424483af016636e44be879123421a343048050836b029c01d801d03690e764be87910dc21a34308855314f22c6c1ce84cd0bfe33aa2a9d1a105b241bc33085dd0aaa1b34a458a16836b12240da405185de0b6483786610bba15549a4801b041a014415e821100de4b320dac5530b3a15d41528cf117ea2c5453981e70db206d48d7459d89aa15722bac2a502662c522b1c13316ad15761528cdc8aa7154c2ad83af875e12ea2adc10b02662baa2a9c97d0f220ebc09983010e322d5a1d7d1a10dc2093c17783af031a09c413785dd01e241bc8c88abc875f0bbc5ab864d143d029e01d801d075e122405345258d360c0429240a7854e326c4be87910f361b8436385530ac62dfc3d780a717c1154e3428a631bfe49645bf86f7192115362ee863c875f00ec00e8489075e0f5c1538c86875f126499184b928fa147c3c891a1054e23dc64e82d9054a19841d7865e873b1dbc37083e501fa053c9d1839d08091426a148c9487832dc46ff8a4e807700ec1e085090a7b059c6a245158a2a32d2284c509007600742448d368a13059c1e044ef8f0e30e2267d22d17e910ce3c38bc8878300ec1e084331a8913360c6876710ca09d2219c01d1592126c25b87910dc2382c6ff8433195200b45eb44339b7602b462243c18076007425883c102dd0fce6328ba105de0adc9d98d42878312241a8826907810f6e28c84b6878330dc24c84b728b64c143c8811b0c121b84352853c86a352d467742db9b722aec27c8bc881d32ee43c38d968077007401d80e902ce4e5c16d84b70f2246840b3835109122e943c380a71a8d0d460b3810b07e61c7c13f85550cc20aa43e942db82ce4e5c0b382db173a059c0538d3905070a0c99242db82160aae65a812107820a0e1eb8d2081d300ec00e816701d1067e6938787173503a62ad848901d105fe03e80dc81d330142778d2080770074074803b0aba00742a9817f0aea1224141417f8aa60c440cb859c807705fc0cf82ab11061e3c3c8919d0dc2074c01d42aba72e196c5ce419f87e6067c441878f0f22153438b86bc833f4e5c69d8d390556467438b90f3196905fe354833b093610cc0bf84cf110505fe0cf817f06a60b6a0cfc49b0676067c1a9863b096d067e24d86a90676067c31d84b906a214220cfc49b06760c9c1ed82b50f6e067c27c8bb88867126c19d81e70b0e0fcc219819f099a220a0cfc5bd1b7903a600e819f01d1174653c93251455167655e8abf154e28dc24c86f88aeb0d4c244859c8abb2a2c2448a8281d3157424480e88abb2afc52784ef154d067e00e819e88db1a6c3d944098c1e17a20cfc49b033e11b42ad835308120b6a2adcc0d015a34ea236c48908da12dc3c78791233a1b848798e0b1bfe31448138b8e88db12c41a9816e833f126c236855b033e10260568408833f126c679819f1b79156e2ad88830f221b8470587d3015a0bec606853917d1156e69d858702fd11b6236848991061e3c8ce81d288db11b424445098fd212d49b84489896e1e3c8ce922d17ea12dc3c7919907ea46742ba446d87b612da1a8c6e106a20d8a1edc78f0f221b847058dff07b6)) (q (ReplayFast.packedGroup 6 0x40b2035c5a500d507c6019801d03e207fc441878f0f2246743708e0b043907fe0088d1483e3080404c83170ca600cc00e868f05da0a0c13b88830f1e1e448ce86e11c161f4c0568e0f055216c4060925918f607fc243846f08624dcc2f88601056e0d0c0c881f084ef126c13b428386a6080213bc70118f909be0228b3e8403080494c425da91e3462126d48f015a2ffa10ed48f18b9080600e80330132080410e824f05ce220c3c8824d1a962a8434c93ad015a2922126cd870d324eb40568c20843b007401980990402220c3c886e10f1e46740568e0f0b6203043da821d1c16320210ecaa10d324d92100cd7f153a126c3808c7d05ce093c0f4cd4b2495026601981e9013236220e5c1cb1a2907ce2438605265107a604c8489006600746be41b598fa0a9c0da4099803a00cc0f48d8111061e3c8ce8099291e347204cc167013107a604c81f30a4a07a20f9c033003a07cc10084d51b0108060f98033003a122418084991afe0b641528cd1096e1c243c793c5183507e61538c7c83e700cc0f98d1d0d520264175801d0066360405693ad184507ce04c81e98066007424481b582ce345204cc01d0066026400881b51539072e1528cd0813302640198883036a1e3c3c8919d0dc2382c0e588830f1e46740e980ad1a3a0cec61141cb83a6320a0dac4891545026600e849b0066360454e8d15003a00cc04c8d7f06a652d466840998d52026463e891105ce1dd466882bb1e46103204cc30d1c1603ec36f94ad01321a820d0d28b0b9610bc390415b8432056a0cec49b0c49049609286112355066e30883c282fb17142e384e90ae6037c31e85eb02e24f42074c5f90ec615cc2b3809781be18f2036c35328520cec2fc83290c8a116439c93c080771bcc3f692fc8067007401d8033012e066c03681b5003a00ec01980970336135403681a10f2246842198db903961a246f185eb0bea06b4945835080db0674396872f0e6646748d0872b0a2e220c07488bb040201b40be419d89aa06740e5806d0b523ce41528cf083970a9c0cf92e316fe1ebc5f0419f97961ebc61c419d89360a940ce85290b520f5c79c9325171d0676152849b033e05f20cdc097006600ec00e819d0336123c971846b09aa06843c782a7233a2f847758c86836b1cb4399919d0e56523c0d0c49b0739066e26a80b305ea126c1ce878f0f2246748d081a1186e0eb48da85ab0aaa50842938653062e188c38280d10335068624d839d0f1e46742d9419d812e00cc01d801d00b6067426a82a7054a2f842ad817c833b02b4153805b085a126c0ce819f054a05f20cfc6910c4618f42ee86bf20dd06762b18c9c8337485c22f81e705ea02cc0f280cf02b6011c0a2802482a7169401f40e38d22171a04bc7c30065016e34885a90cfe3ce47b64033807600cc02d92e3012e4a62019c09700b600cc01d8653003a4a6417880e3092a12dc3c891a103360c5c12787210c46172c070806f24fe04bc980804500d208743c38f391741038e5ce8d3909361e1c3eb8d37233a48b41ae8cb4812f016c42b803a80b700ec019805b012e038c0a9801d0d12378c9c185f50b12152494581310fa6048c17d90cb0c6a1a020a9c0e3012e00cc02d816702a5066ea5a87f082a7125412640e3812e016c0b3803b01c6125425b878f233a08040368153054613ba071c0970066016c0b38495096e1e448d0803b033e0f5c3f980ad1e7216a43bf8068812f00cc02d8167007600745ce80971a7234dc24782f90d16098c6f191d70a1a348424d83d70f6e14543c7861f233a3bac602409789360a0a02dc4b102de00cc01d878d003a00ec04b80e3092a02b43e984b70f221b848d0805b14a61e3c8ce8e0f01820ab4a5a875915560e2c1eb87650c2e1a542c5862325162134a1b859101c2163c0d083cd083a442c2658413214d016e1b18e0b00b621aa071c2db0d1e038a09ac56514c603fc55840e385b60bb424d902d0269025e04b878d092a12dc3c891a1033618ec07183d7296a17420cdc69909621f9c3118f39109a14bc33d85a10173038478f832d0c8618f422c9381010a077a04bc49b012e12dc3c7863b233a103453940978f1a126c34c86230cf60ebc25b878f0f2246743708096806700cc05c819d039600740598143007606d469b92e30336079c18c825d075a46bc0fc84e31d9506d615581b5033752d40cd41cb8172067494c41b58ca60c6479381e705de1eb499e80cf051a018c74f8276833b00ec18982ef06461a5401d417d97ea33741eb8744817300cc01d801d01720aac0be819d296a32e20cec1e7092a12dc3c7919d036a1eb20cdc0ad17d505f62778495096e1e3c8ce82a302a71f2c5f540d78aee171a05cc033017205f401d878d0076035c24a84b70f221b843c7919d0fa652d470782a90182067404a815304d905f600e849b02ce04d625b878f0f224674370922d0a41035e17480d6817300cc00e803b01721d7c056832a8173059c14a849b0f1e1e448ce86e1099e025e7758096806700ec32984b1006602e4016833f028605ba05cc033017204a401d83170ca60bbc1278143059e07a409a87210b9609bc78f81cb043104d609480b3062e194c177824f02860b3c0f48f53033605f496692071e3e072c29782191e361a1a05cc553253101a60568c0a806700cc03481670172125425b878f233a) (q (ReplayFast.packedGroup 6 0x7d624d84b70f224684a5a82ff0fa62ff40fa8bfb115a2da4346933b284241bc28f81af8ab20cca02cc14d09360e5c4598c0b181a0e146018649061a122413d84b70f9a4cec9e6878f0f22147c0d791a118020f242c9931b0ec22daca1f83e729320164030439d86ba0e1417f86910fa652d45fa8621048200bc2d087790c790e16a5a8bea86b34a640da835905e21e5408280bb093612dc3c794b517f231145778363861a022a1acc49b096e1e3c8ce832b0e42046c8c78c0886a70b842644221891608821a1c1d7008250d2196c44f0e9d0bb66938d491a3d0bae3ae84b685b7166c69242c5890a0946063924a840702dc2be83b483fb0c040a686cf14a907d61528bf283bf126424b8aae838718749e341a587120eda0cdc5ff25f506462be85c681db06e418a8623286e4dec14b80cf01a203b4020802482230c2406583f50b361fac3f687150de608ac088817d86124cda0bbc6910c463ce431e85a10b4a083a0b2c6910b521712092c30d094e192433b88ed0fd207d4387411183564d0a040d011203501f6040807d004902be092877d25f900ae01580af02ee05940be87850222409c0d288530eea0bec67a8b5f169a066c5a9411185ee063419182bd022246ba0bec69f015d044606d81de815f05dc8428165005617e436a8e070ece094405980af022205f43c2418b8a5600fa0bed30d0c0a1acc703806304a601ec2b781c3269905de01581650d06409c5ad41658056059434f87b3068505960b2846d005505960c88d3c805705dc0be802b029b122c2bc948481d30c3432581e30b36032c38781650455022e8ce81af09f626540df80c102ae4694012406da94a05ba015c17d02ee00ac351806c805700ac0be8177173e03a4196402b82fa05dc34d802b00db07f4036402b82ee05f4074802b0316345a015c2c502ee1a6c0be82f30056022c101814d054a34b20a6c09f05c2022c07e814d0dbe1ddc09281770d3605f43b185730ace17e43c082a51a69049624f812484070b14045817702fa411c1528a848117192c0bb869b02fa1d8c2aa82f30056411c0748cb719ce29d493182030dd22fdc66f84a305b6486c383808a858b05dc34d817d05e600ac16290471b0a36ac562809f05c203f40a686df233a0b140748cf904c7076491641f383e63502113c2f31f3d0786245869b0af2199c2f58f9305624f74131817b24de00fa0ccc0cf273d05f60be8199044e2e020ccc17703c25294176942906a61e341ac8a65194a0664175435ba57e4c3a1acc2a305db05dc0f094a502fa334c17686a306a629d46ff86df275a46745fb8eeb19bd0d4e0b381e182fa3bcc0be82a703c105f60bb835302f90ca654f8aa907aa2a4a0bec32902fa2c821a5c23d15d90ca60be82a716050436186919d2332265498780c102364e247e5810c856f129c26b417d82ee1a6c0be41f38142348a0bbc3291b822f3c0bb8d3d06b20adc1a583291b8205dc69e8bcf049e07cc6d3824f061e059c56084d31ef61b7a15bc3291b822f3c0bb8d3d056e0d6667a8167158243cc37686e109a650a46d3434b82ee34f41a1cca10d3e0bb481682a319e90ade1948dc127ae0ada194c1770f1a34f2192c311032d0bae2698dff1af10a760919212844f0a8c5c841e1854632da0bbc325044e37040f081771b06122c1948190844f05dc6c1809b03c32f3c61e82eb05fa0a747878c3c835b17e412780df03c1052e25393e0818703140618c2681370c6434493dd044e052c1598243035a026c01f42438d1217ac90f422789c616b4357418b854a334a0c0c57f044d05de0c08bcf158237fc36f919d06360bfc4008db3031637040bb90f3261e33d408d862926f62d6a0c5c7030649060619282ff0316370417c848f179e06442fc9485049e0ca42aa8271187a060417581e30f5e1b749b44191854e32820c5c2f9072e1a24971818b2706378c6508da70322090c2ee80ff006a36ca196c2a517210ca612785f906de4ca2192c2a519e9043618a810c85d708f45e741858586094c0c242db99ce33b41f2878919bd03a634d80e8856f30f40508d9a835f0b0c21f4177979e06bc560417582ea05dc39141af987a06bc69e42ad893a4df2143c38b07aa0eaa0b2c28702c90aae34892da855304c485c4295a3160f9429f4283862a06e406f93fa84ef129c32586b11bbd00ee01d8e5a84d70b94200425d86021b7c370845b1e79087610e8358849b1a5c2d284f2804308f4010421d86b614b495282348403050c17a84f483ff188419e41f982360efa05cc62302e64a2c2d285a90b42213405c87e68397077c0428458836b072c0f881b50066220c3c7919d0da6048c8c741cb83e206d4019801d039507c60ce8857013106760ce81b5006607e40da801d0262026401984b10d1207c4091816f2852044c84181ff069506760ce81b5006607e60b3826b0da507c666882a318f906760da8033003a067444187910dc252d438d419d9afe334454e819d18f901ae26c806a836b07c410081b5013200cc00e8721023608743ec8d1483e306d41ae8098836b007401981f103f206d40b3821d91061e3c8ce825c83f30264019801d040207e4441878f233a188c348867b049907e60fc8d148403059c0f841ff81f603f463d41f1840212c40f8816f01321a3c48841f18402026401981f114be0a9c53f82ed0d1e) (ReplayFast.packedGroup 6 0x29ca0a6c5010d1a4cec28f85c90a8a11e205ec01d0022037c12d8019017a06040cf801103020bfca5a938f0fa65124060811b015608640a681ef19fe0dfc6784181854a053453c9367159502f612d801901be007405e819f05fe52d4346938f28924cec30480c1023616440558219053e053411a81bb163502f617f8011296a1a34a248609023643ac53c94a7029a0a2200ec49b0302037c12d8019017a52d425b878f0f221ddc0d782210e76067c0f693670b521cec8d08b8919660b8c1a08661196a155400e41ed85e2050c65e8d3302120d6418a83631a7607b409182191c2e07143049206835f126c05e84b70f2246843c7919d296a06041cb825b00320c34244933b0f9a4c3c4ca86090a3e046c08e80c103fa1cec0cf80ab04320a7c5c4891319660b8ca4c81af00c107f6304825b21d60a8205ec18101be07f416280bd06ba09fa162c14d1a8d07f6a5a81fc854346843708b8914d6029c6fd81f710d507f60c080df0442067c08280bb061a096c00c9449279a1f3408d80c10c1202ac01281fd053f0c540e2829e83fb07f465d425180f216fa110c181253106b637584e0814f147c8d087d10b92468432482e510d61f441ab87230a021514053418181be096c19d801881bf06d40c0819f020a02ec17881430292096c00c94b504da0c5412792bd03620d8c13881ed004a07149ad85cb240e046c30480df252606545b1419ba96a09b20c0c4b102de096c00c825105ce06040cd81ad04422b246dd8883296a1e441cf8cfc8443122455d83d306a106b66dc84891b89066e12d801904a2060424d819b1b8a2b2411d82c51b5d066e0c0830d033606b4a5a94490ea209b20d6c49b07a60b1424d823b296a33a20cdc49b158e2f5415086ed0dc2134ca43819b1b5906060da848b0302096c00c82f30bf213b42b681ad044252d4003422184424a62054c1ed019e0e440548092830b03440c24369957a396c53c418189b2136c0c04363849e139c000827086b303342fe85ef0362076c03c80e725ad0136026815083933bb40e48ee0869b4c8400142518d2a0942195d2bd0361064ea5d81dc80ff01fc0c942ed85860ad4990427d843a4582128c2e7275907f61798579252e180c2f980e70b8107a60f382ef1d3d072626e84d90c61006600c81a5815a01620cfc2f10f29007624683e5039202d40d240198032067c00e81b504a214e200ec059003200740cf83090936067417384c303fa1aa43ba82bb03d2512408d8dbd296a1f3422e8cf083fb016400c801d033e06740fe84c306120b9c51b8abd157e078c32482e3064e29cc20681210dda09f494941fd82ce0062019c3970065067e02c801d06124f340658d9480bf2b240508aaa803b016400c8167033e130c00e86a90bfe1124322401d803a529418493cd0196126c25b87910f1e52d4176805f03fa336a176c49b096e1e44370878f296a017c0fe8d4914e1017e671805f1b490a860b0922d02360e9c67d419f833e0162144c49b096e1e4437094b519d62e542698a78833f059c047819f0612126c9e684b701961e3c3c885d903fb0b9c187824f1ef6352c557419f833e032c6d082210039067e18493cc833703c40cd4019836a07f402c80190512067c16c8309279a512438480cb0236366439094b519b9067e0a68d97029a02847758dbd233a1a44396819f0afa02dc12886130e1a3d6c1504289861213049e64227851208aa074c3f50fd21fac3f687150de603a200cc1fd0406089c0a68059005e0062120cd8f014236c200cc49b271e12dc065878f0f361b1c3d78bc1177e116c00c402fa4361a443108241005e1684770803e844f07f402c8227029a0bb41f58449090a0c2424d93cd096e032c3c88a8104d6349a176c309093612dc9e6879101961b841768a80844f016411392b705aa0534101830909364f3425b944901961e3c3c8894d1a522e6c69391992342192c1b494b5023a078c17194990b32165439185e30bbe029a16acd1f014234ca128c2bd05624c6a113d21b0d22090403c85c6817b0bcc05e41fd80b207f469b81b5044e36e416c82fd296a51243848cef02361c846dd422785fa0bcc2fc848b0d861cfc276866b179236ec11e81e305aa1ebc325872d0e5e1c8c3888249044d07f600e805903fa094427b80111555094602c81fd04a20cac16c82fd271e512438480cb0236368c390834c865713dc6d0425180b21b0c128938f047a4332128d38f250e032c16a8bbc83fb0c2419b8d2483e32954a148a4c833b52940da405983e201642588be50d5206745f08489296a2fa405c8bd8833b01640f8819d17ca52945f3849b02ce290411d82c517bd07c602c8bdb03e201640ce8011148213c45f382ff0fa62f841528bd903ea1b3c5f441f5895a0aaa0f8cbe500b30164195825103e205340b381f509361aa417384b7296a1e440fe8a430667352c15d877483eb126c62381f500450cae02c84c304a307c4110885702ce310c24d84b7065607f63c8878f05ce0c3c127839f1ef6295a0fad19d081a017c5fd408b86c61f5a02cc1b506b201640458011054a290c1ae81fd14ad022e24d81b5029a302c522838504760d746018c0d090a12241288c0480b306d4101849b036a053439d84b70f224684178839d00b20e5c0fa808b28421554a67408b8f1e0bfc05d82f1188e1e5457881050115))))) (q (q (q (ReplayFast.packedGroup 6 0x44a148d4482bf001c64f82a7285234ea0aac019023f0ce408f41459956040c6d8411f800e36440818c8e80db03b408f80a1028a2ab40da84b100d90516076800700bd047e0768019036a001c5658a69023e52941ac411f800e2b22076c0ed014200640da811f028a13c42f64145814206d40b384f11a4d047e05080190bc2059c16d886e81db059c1848019000e02b415380c9a79a032c64740ad8612001c19b8d288137059c00c8007013602b203ec0b500f902b60038d4481370a9c654407985b20a82019c05918160d846014007803a00cc0b2800680d352d46244007800e016403c8069006606940da80070d22064404d82a5015a07d45bb81f1189d02b65bf81f1190d026e64e82a503ea315a03cc309000e063c9e680cb18bd01a61c68033803a001c03487c1000e00cc0768b0480d3001c0c78c6480cb047c064815e80670064003805900660bf424d80650022329c32482d9015a0a9464d826d0c420c5c25b87e5271e5124395821702361f6c1574065803200cc003805900ca2e0c2688c8a80cb1b2c0da4033800e063c00c8c64800f087c1538006803f0bd41dc81e7028a0552007c31708ed001e0da801f000e188425681430ca60fac900844908720e3c1c8870b001e019429694530f29001e00f81b5031e001c1bf81e10d2207d411c819105f601e2003c18f000e0d846974007831e350c00f825b031e1c0c003401f803e109404d818f00d21a440b280328137063c69b818f099a52d465c80ed1645007e0c7801f093612dc3c891a101364d4469581a51a5d026e69c81a504fd007e0da818f0d120be400f809b05ee34da03ed23107224c1c22383ef00fa0d5403241078772041c382421fa532063e3c6801d04be0e5c1b4808f09361a540b3821f14ce326c3e9823b060a325462a928b0c46063c31e4397843e097c00e8ca684bf126c25b821f02ce023c1b4878f0f2246743708e0b1576396c12f826c86d300641b48059043e023c0568c9a86d3059c1b48397043e023c55d4397811e382c36f919d06d2087c2da4369843e059c1d280ad14a5087e0b3819d011e007434c84b1093606d40d280b902ca06440048b01043e287a156c6e10cdd087e5ab8625162901e61fd8079030a192410f8eeb0dda4684a09824b19661e7c2b04185854632ea03cc2a3171100ce0198d391a2a06445ce80791506382c36f919d030901e63248c05016a0c240c286ed2342504c1258cb5055601e47ad8d2b0aaa15820a3c2e50c92048c1f280fd24b252b436f919d0eee0ab40a38e0e84bf03b451141818f22097c370818118bd06a615994948013171c2e283430a5e4a7c1a1940f035200248f6425f8f1e1e448ce86e11dd6097c52242f78032106c00382f90f2a109408a927f270615b46f1850d02f617ac94581890535001e37f8006843f0a8c5f5421b816e160c17b91b4834b01a410d81650349086e034801d092a12dc3c7919d0436059c26a81d318d1086e0348495043612dc3c891a10dc200740da848914d208ec17287d110d6325c2ee8555043d086e10d8069003a06d42788368843701a400e821b033a0da62448caa843701a400e821b091231a210dc069003a00442448a6880d301a416f8495096e1e448d086610aaa038c03482df036a125425b8791234219842aa94cf00d20b7c24a84b70f224684330855504360d5e35485c684370e94244835880d30d5c1c6821b02ce059415380688437106c1ab838d04b606d425883a502460a9c544869902ca02e40c88a55026229e41b48a3d06123b6410d438d83c206d21abc1b5071a059c278848906ad0e361d281b5054e0e340ce848915950e365448579070b1a6c2e34359854e2a2a1abc2a71a8d0d461538d3286830a9c53540798d223ce4155862300d616847ad820f205201e203ac07503720d0ca674005800a0f2406480c50eca181c21085cd07d10c6618a93748517113c14542f3894a0ffa01ec03d07690a0e26e82828297126c0a5406b89c601aa162c05917c5006612d801883d746d40f542a185fa1c220aac1550225040e16e8103009b126c026427f84fe34ba14fd3c50fad09fe13f8d428513151c2cf838d0f7909fe2e7888284bf01649dc8c02846b0c343258e2f09721bd43c7879107921ac413542218dbe1b840fe92b88437092ca0b42198dbe1f5c12f4201981a343c0c98d2883fb46748cc83c483e308f425741ed94ae2abc0c98a9883d31f7460441938612032c1ec86f4830b193c6024181a772347a0bfc1f11489057620b839e824f34e40938cba829b126c25b8519093612dc36b826c828f05741e3842681bf3724987840b0c121ae2055c2ff063901460a38050803b0074055865304b6006418c8f27036a037c10082ef03ce02dc05481e9041a1d340c28024815706d400e82ef04b600640f3931b0962096c00c801d005a06d40b78e53003a06d412d801905de079c05b820d0ae21d348d784b1005a1b0c35680df091a086c05586450f02116206fc25b00320074258802d02dd007600e81b4817b4cec3e693cd23265122055c0a9033e02d410c80d102fd007606f825b0032126c00e801105fe02f432482d9096e52d49c787d328921e44060811b23420d5ca10906f0aaa05340c0819f015608640f78193035f16a434885be83272c740dd8192830306041279367176228920c0ca7b06fe) (ReplayFast.packedGroup 6 0x349c2528d3f08ae1a9c03a88011a621bcc3f680811816101c955408188a21a9c19887070cf101f607381db046d01d60008d3f00ea05a45444075800201e46a3806d1a7e01d420f8d3880eb000407e830d00ea34fa03cc00100da150469f406d8002349c69f847f090611f468d8a891a6201f469c806d1a8e034c60580fd061201e203ec0011a4e34fc03e8d470d2e034c6058eeb0dda1b840008d3f09062a24225847d1a62117c230814f2772496404a8c671baa486c30985c50b8e13a4039827880fb000469f84831512112c23e8d3108ce119422f84611a4e02846ef8c0b0dbe4ee492c8c671baa0cfc65d81210c56484a03cc0011a7e11f469880758786028c01a406d87ca127c325830d08c61e22034c4810a690046240801080c312741f28347084d01660008a9327da356a026c49f0602192c02b84f9233a466498789951b924dc430784210eca02341e4828880471284775838b068e0f5406583ce803f0764731401d810200748bb837322ad00761bb9478803300040f98c0680231a7412240078002367a002c6291f11000600e8001002206d4011800504ca121400c80070892031c3f486ed01bd001600c8001000e1264011823b05ca007c10980051909004600080070932008c11d82e5003200440d2801f0426321c002c22102a200146fd40078002008c17281b50022069400f8007193e126c11d8c8f192e12141328c7707b201349ea91ce804700640da801100b20184a528001003e084c0038cab170a126c1708c8d05d608840a89497000b03e40798005004500460348499000206d400f8489002208ec64d8c95090a09946458c7307b2112411a401180d212640088001036a007c00c8ca704362e0c1708c8b044249642844069803e02b2008c001003e004463240018002007c0038a690032126425b94b50f1e4f1452c4061816e0d3a00fc01f00d201d403c806d061a000499d94b50b2229e416f806103361554288406d8936000403684b680f3126c00c821305ba040c02684b7020203d43c78791000a0ab203ac019064a0162036c78f233a10341a04069803e05140008007054629ea002d199233a192c1868995261e4dc46e481750009007e00f8269003101660009298803f05140008019000e016455f81df096e1e3c314919d003e289202cc007000206945644001800201a403c86d10002007402c807500f20a9424c806d18ad01e600e80590002006400382ff271e512403c80c102364f4c58440798002007400385da80eb001c04c84f100d3016400e80ad000205240a68018800300040b38059003a01d4633800718d2026405a801900f2059c0038099091a041c034400182ce016400e807518ce001c6348099016a00640008079a51a4ef4030400182ce001c04c848d00020c540344075803a059c02c8007013213c4632406d87b6006202cc2a702ce01b416f805900c2155400394cf013101b6036807900ea061203cc059093201e425b878f0032016424c810d164901e60368075800e13c404c406d80da0a8c65c406d80b20c3400c80bd03722c8a02cc16700b2007400c8007013252d4593807519790166003853c803f0c542c0400183ca000400f403388aa190200cc01900b200cc16f8137003201b4019807d061a1f4c02c8079149e294c04d82a71489026e2248a4b000e1aa408f8a4707b245e203cc1b5003201b4019807d016a01e41f5805905be126c2248061096e15540af878e80f3059c00c806d061a1f4c03c407d80b20d8424d8c250442382c03e8a4c8067006402c81450136006401983f900b20a9c0bf409b8032016415381b502ce302c2788c0880fb059c1538c02806701640198a55054e29140ce8a528067126c0b38059036a12dc153878f0066467427881e880f301641538c0480db006402c800700f2311c16f806d026e295a03cc019000e01b452b8011181a0674622406d8032001c02c8167054e303200cc49b061201b403e801905ca01e4026933b096e52d498293cd01e61e3c3c88225014d01e600c80c900d9006603e80a100da006404d80ed00f2298416f815505422a020aac48901422a9c22483090d524cec9e682232269047e22493930eb501e600c806d00fa02840b38079036a02d400c806d00fa03b416f8155023d057e7ad8dde82ab0c24224930528920184304811b0aaa4e44905411f82ce122405082a11a4103b605080ed14c20d8455240ed8142059c076807980f2317a076c00706c20a9c16a409b80fa028400c8c8b00da01f400382df00be02840b382a11a4901f60368019036a001c04d81a500fa047c0648c9f191e09940aa40c985ca04da03ec09b034a06d40368019000e032403e8a69157e07b422082df088e06b203ec1a5003206d400380ed054e327c647807d02ab064c63b40ed82ce06d40038d3b00fa0802064c01900da001c064836101da2ada064c309000e0322076c167000e0d841a8409b80da006404d82e5026e02b204dc00701362b22056c007195101b600c81b500da02b4050815501da529c0a28c8c81db03b403680ad02aa028400c800702be067412081031919057e008849b030212da0aac0190142322c0a2c2dd026f03ec02640ad80da00640038155015a04dc6558e0b0dbe46747758da4826f069400c813702bd02b60038145036a529400880ac82ab001c0aa8dc5000e)) (q (ReplayFast.packedGroup 6 0x2f545e48061028e1aac1a98bc50bfe19120a3cbc90402114c5e2814700c206b60b48200828f12841008149032e01349b18bd5028e2ef20cbc061035a11342298bc9178a0f742f294ab054e2f5417d8197174106b603081ad178a4ee436f919d03fe2f249d081d31726099c5eb41ff83fe4fb45ea41ff895201a20d6c06101f606b45e481ff17ae0c342538239295a14145ea4239823604841df8629172507fe1f584a908fa1a4c31081ff04720cbc29682bf081e4e9c10741ad835a2f5c13382a3172506b609184a100c203ec18694ad17aa50a41538ba080c328ec1cb8391145a06b4226845708a628dc5178a351466048c030948e872f0e4451681ad072e28d423e86a7083e28dc2858a3f291e1bcc3f682a71b9228a43048410872f0e5c1c88a2d035a1a9c20f8461090228f41cc8a3f03ea16121ccc1ad0952377c15287d7145641bc31493ba872f0e4451682ff035a28dca4783c30dda18248d086a7072e4d8c1538a28872f28f4a2693bb0cbd018635a8060872305b40d6438f86220b9c127832b04e10e36863813b213904fe1c69081027e40021c6c13d02763fe21bfc38f01d900260b6927905ce0ad41bf800901821eb41c682a3071f032c162438d81960bda004d27905ce05b41bf816700120a8c175808f1c1612941ac860d0dbd002693c82e70d3205b43af81ed02ca00221bfc14d054603b2014c19500510da680381dd02e9086e152821a866b1e940ee4223821a3bac0aa40c38c3202762f7863c8137040c775814480bb0e2c19a83d500b90266078860a809b026c53382230186319417f804d013a326c34e8ca7013232541a9c4a10246150a04cc223009a030c34e8ca70d2632a404d809d1936128463282ff14ce240c1fc81231002484c37686f323421fb443587d126a615142e485010811013604d8a670186319417f8223009a026464d88010dda1b84931845319290266111844d009b088c0618c650136299c0268c9524c61b7c8ce948f193612a404c8ca9261e43cc08d8c550c52137a04cc0c318ca026c533804d192a498c36f919d291e326c3a08c55013248b2026c223009a0d7c64d404d844611f404d8a670186319417f84a110021bb437986e123421fb41bf8ca906d22e0c6ff8c81098e322c2348021009a329c2fb835325d50dfe11184ab098d0da623a8ca726a64fbc83740c382da088a000c00101850d8600093f086530004194434b80020d2a015c00100550d660008ef686ab0004a0a4351800242121a7c00107bd0d1e0008cec86830004494433f800230fa19cc001118d0cde0008dbe864b000456142f9800235c217bc00117ed0bae0008a7485c3000462942dd8002334a16dc00119890b5e0008cb685ab000467b42af800233e2156c00119cd0a860008d2c851300046174287800236a213fc001157109f60008d3484f300046d94269800236d2132c0011b6d097e0008d3e84bb000468b424780023422122c0011a7909060008b808477000463f42378002324a11ac001193108960008c628447000465042218002328a10fc0011949086e0008b90843300045e8421780022eea109c001173d08060008bce83f300045e141f380022d4a0f6c001160507a60008aec83cb000456d41e180022c5a0efc001164106d60008b5c835b000451c41a580022a120cec0011589066e0008a928327000454f418f800229920c3c001156506160008b5e83070004510418180022cf20bfc00116b505d60008b3082bf00046ce41558002366a0a7c001155105360008cde828b0004691413780022d12096c0011839049e0008a50823f000461a410d800230f2083c001184d040e0008c06820300046c140f980022b0207ac0011b4d03ce0008cf481db000464440eb8002359a06fc0011a81034e0008dc0819300046c240c78002370a05ec001188102de0008bd2816300046b440ad8002354a053c00118e1028e0008c12813f0c3425383990fd21bb46e481610c1207e204ec001194212a45338c650d3a1a4c2268ca71952027464a847d07d6377c10c409d94ce0b5c1528d4918aa1b7c12e84ff17ca06e4582409b800205a46504099894a322a03ac07503720772046c4bd08f502068478079a13a0d9c84b407581b2061a036c5772809008e0008d3f004601b42268d3880db01e465d83050836049c250802300da343440086ef0d82532c03a407980da3434a6580011a7e128401182671a8e048c2838075800234fc21383e508a634c2011cd43000234fc0118d1b025a351c18680751a72349c24e806d1a1a0d1c0b48a891002048c37786c100c210ac698860929561a9c2088c66804701d469c806d1a1a349c1a383d5004609f46054075800234fc254806d1a1a05a454480791a6203f404080751a360cd481c9091013e0274089932d011a48d4075843b0f2610f2046c25b00da34346988d1b066a011c87481830df61c74123912680eb000469f847f01020ecc2388169151201e4698807509a62e8c1018d4280eb01d436f4081800234fc0b48a8900f234c407e806d1a1a025406d814f0dbe1b8c3b8808108fe02c403a83e301d6101484d83731fe901d60008d3f095201d2040cd31151202540a786e50eae346c1438d2680f3000469f847d083e350a03acddf0a16351a036cd4300da34e403a80791a8d01b6000806d083e34fa03ac001061a) (q (ReplayFast.packedGroup 6 0x3841c84139965e2b945968b3715a202bc11e80bf28562c7a097c5510e85043e2fa8378821b189c2d381c70a6d03e615280be81ef066c07b816d14f903de07b8a99054a02fc54780a1054e291c52e836f143103de0cd80f5854a099c05fccc705b603dc66184a901ea32b405f844d083e531c6658461067a1bf436440f785b605a453680f5195a0bfc07b8cc906a6330423e80bf08a6142c66540f785b603d46569363054e312a07ac16d05b503ce1c582f2817f0b6c05f93710b220cc466340bf85b60a9c625936319921fa43f686e10de64c3c09d8c6b017d034e0a482c118d631d205fc16914d9020e2c3804880e30634129406fa77246fc2b0406385b20b8c1094049808a01240ff802b05aa018c151822080c700ac0da82e700560b5418284c30646059c06382bd064a129c87986ed0de61b843f6802b00c6086471b80db235d018e01584d3050e17fc95485c4809300ac16a8047054a008a023c6a9008b011c02282a301e5011e026804705ce4ffc0698063057e059c07c82e5261e01243764063808a04840794049857e468433086e11bf6011407983050c92352c124870f03ee10a41004047808a03cc1528244808b0124023816f008e091417f82c901ea018c13c948f07864674304872d02fe04a402282010f5e0432031c06301a6042408680a102a9018e1788143049e0c5c917862f0cda084414c852f0086154403781cd00531de40148270808f00ac0234049809a01240b3802d01f2382c36f919d0445012602682a70489011e0b380f9005a093c17383371a961bb4111403d86da0dc41b590ba806704840918cd0805b05b4016803d006618243118629008e08d410f91e103a5011e0b38183030a14cc0f9403d807a06e40b38033005a4f5c0ce821f01f6382c371862924320994091814100ee077201ec1b90fcd00de240802a806700dc0b6803326ee05fa01bc6a902da00ac0198319038e07149bb831502ce00b439a868106460acc16882990236170c2aa804704a200dc2ee803d0442087c79a930e807b00ac01e4047808e012401ec1b50306061407d81d9061a52b2019c31502ce00b4019832302da0acc14b8299037208bc01e4049831e08ec10f835b1bfd011e10c8061048202dc8fa830d040900f608d818303da382c36f919d261e06143da817e806f0fc412c812e8067010c01b8321006500de18a9338806705b4015804302ce00cc0068037007a01240dc8046809305b4015831502ce010c11880d903ba011e0da808303c9010e1168210807b00cc006815700861e5c0b680dd007a16ec0bf4043806600340ab803702da00ac0b3802d01b208bc02183b503aa155402481b5065e060a021c1dd251100de0b6802b0b220c540b3802d03ce0a34031862d236a081c3a684730aaa16ec09c80bf01824c0c07c83ab018d00ce18a8167005a00dc161825704aa043c0128163015208c41478797038e011c01980630ed100ce0b6802b00e2010c04380f70065010e09f804281ef00ac07b413f8b76162a019c21900c24fb401981f881ef06d4041c18309f20602023c16d005643d40b882090086036c0498393008d01c61108241031e13e411d40478d2a1aa42d74043827e06d40f2855f030100de021816d0056164418a8167005a0a5c14c81b9045a046c2c782cf0ca6011c01b85dd030603ec1c14047a426087a016c02d05ce059c0b6802b01ee03c4038831f008a011c116832b0bba0e0a023c071063e071407b85130d4a093c173831503321b9c9b7804701060e3a038c91100e20a4c134432b837207141278271111a0d8a038c0f702da244418a91ff0c5249fc88280710c6e0da207bc2e71222093c31982e7049e09cc2118315063e071407b832a870706d4389818286d30e0c1b4426984d21aa40b681670d2a034c1e980f884d31a940b6802b04d21a5406342698c120c346e487ed0c521bcc400826881ff013407d80fe80f30e3403c908f027642f203cc36706e201e409d90c0876f0894185c2a305ad0bf617e81030616037a17ec30105fa02f20cbc197014d0ece15182ea846f03f411b43af8c96192406341a5844a069415093ed04bd0eb615382a505c10eae11f821e874f0a9c10f43a5854e0b821d1c2a7044101a6254844d00d10bbe6838a7d0942048ca56425385de094c2f78270873f040c15282f6872f2bbc5a3859b16c50dee1bd91b28723380c94d8158834f038494d415982b21aec0d383a286db431c8618365217d09be7f78ff306e23fda0acc6bb02b20dcc1b2901882b3404c1b6914080bb0f9402e4101820205640b68d1882b309bc0808391020211342298d7d1af60564a47426f9ae60e5c6c48101073e0e940b48aa100d2361c04f826e874b0404254826f9afa523c37987ed09460a9405082a726a6335460f804d0c1209ba1cfcd7b1ae60e5c6c4810102d22a84251830124c61b7c8ce8eeb245a05840e98c1f19aa046c6be862921d60e76153804c873311f428543978202099c2ab439182d22a82197c0f1068903fe02680ff15690afe015833684730a9c16241ff80560b54152825e835b0514152814c832f0a9c123415d849e1cb40ae872e828f051c5e48201094206b403081ff17420bfc091948f032e1bb402686e126c6498c5ea8bc5295a17fc078841483ff080435581ad032e0134173892d040206b40cb804d26c6) (ReplayFast.packedGroup 6 0xd6407880ff030502be2e28555015e09cc31e80f10c1206dc1ac80f301ff31ac36f919d01ef4c3c07b40f3830e204c13f40af8b22177407d8187033a0bac07980af089e09fa07dc2e50cba1f5c3f0919d0d8a352413182ac81e7064c0a78127065203ca07cc2e505c6018207bc265287602f207ac5d3031500ce1ba803281d70f5401940e186e600ca06ac3710065034e1b5803281870d9c01940bf86ca00ca05cc377006501e634a807881631a440614005862a0012056c371209901962528064814f13ac14140a3a6c600aa04dc695017102061718124805f02040174097844200ac153825e811f467404d402f805e12b40478097044a0114155830a812f00bc04b827b0759025e01780ad074902361a581e4805f02040178044810f0a9416e40818c421a4c226864280fb1a74015405f85d60a8c0c740318b82011200ec05f14a5004600e83870065003601593630d3a11d40b4806900224c9c03e816902260034298864308ae00cc8d980d500610036089800d0066115c1be407d80564d8c34e807d0c8614c4089837d001a00ca03ec06926c6115c0898033001a46cc19a400d81fe003203cc02d25161f9c217884c80b317f42f7807c807b0eb41db403987020564019403585e2056a019c035007a00e412380331a1e01646838445073100e601a803d048e00cc6878267017e341401c80f700f234342a584a51a05016601a803d0066343c1238267017e00f401a80791a1a0c1402c4033807a00d40408d07006602fc18380791a1a016602c8d0a810300d401e8247010211f420f8d0a810300f401a8d05094e00cc05f803901ee01e42a58d0c806700f401a82470066021c6864079806a00f403c4033807a00d418684a7048e00e407b8d0b0d4e01646838629089a00cc1af811b0a86341202cc41b007203dc01a803d048e1a9c17794ab06a603c462d80811a09013e0c694b6807b05b4023804f0dda0164488803d017d016602787e9008e011401c80f7014e03ec04680590e260d1404b80bf0bba502c2aa85bf0c7a05dc2c886090162364c33940978546029a027c03901ee1b840278e0b014d013e023803901ee0b9c4888333009100f6051922c807305a401a8167048d00d601e8039012e00d46b6841b089a1a9c15294c70c85012e2b585a10b8500f607a80968073012c005804f05b2025c01c84a900960c0415280bf01c203dc04f82a7089a1a9c314803d087a377c08d86df00ae4c3c92c80d30dda10a45d540e182d2025a027c039012e012c0b48a9701ee025c254844d0d4e00f41af8ddf0a36357a01cc097009605a435380391ac6048c25a9212807303dc04b804b00720d142aa8646807303dc07085dd054a02fc0258097009e03c416080fd027609d40ae8b2d242606342c8803881c31c4c837813b07c1013e25380970d4e0c0423e826108a611a413587e90dda37240b086090c7e177409d87128097012c6b5804f012d012e04b82a5017e2ccc153804d06de012c60a4097812e02c407c82a7014e0d7402240ad83ea0112051c4a50159025e15280bf063602b405080a3032e0dbc0ba408d805603aa043c16d00f3002c685404f854e002c9b1804c807308cc19881470f5e305201ac0b1007203dc01a804f18ee0b2405f816b054a343a027c079010d00d603c8d0f006a0a9c63b40359aca00e407b8d61009e35bc03c8d0f05b24db41f280b109060bc407c824f0942523c6b686ed0ede46843938389006a03c413985dd0cba100c2aa839b0762353a01ac0b10d4e0bfc09188130c12153401a4079807203dc0b580b0809f02c49b18c77054e013a01ccd65016201e46b7936318ee02346b083dd0bba00e4043408d81624d8c63b9429010f0a9c6874079816201e40b68d0e80f301e46b2408188fa114c01e88be80f301e443584bb0fad01e605885550c8e35b2027c16b1a1d012e050816901ee110c5d4815d0f5d00f623094bc806712a426f403184de00c48478377212500c61ba83732139005e0918121162900360068080801700c4005802a802b077c15381ec80270d8411b818e80171a6c0058481070a004c332804b0c85004e34d86450017114c22b8069264e4d8c240869b001652cc259866b022615cc2b382d10026068c857801501ee0b0400b80970261005e22b81510dc64864919907920fe41cc9678140802b004c22b806902b2069c229800b26c652cc089806900f2003409a81230029004e34d800b002e12cc2b3857326c652cc01c8069012e013c043813100250036006909906ca424a009c457043a00542298113006601e41ea80130aba3482006c36b0019005601e8014810f115c00584b300d2013c10e85730d36159c04b845326c652cc0899327058248dc1a190510262017683d907f20f20d3c824404f8d36002c25985730ace120433582b105664d8c99383430a5e062412185b8802b431c85e83672181004e091803c801b0dc4846400b801601a422b85eb0bea18d42ee8453264e4d8c34d84e90b8e00fc02785550af20d0c126800d165e2cb459b8b2915f22b44595864b09460a540b480f6801b038414d828116262c44587805d1629002e03484570bd617d4857810f08a64c9c9b184810b221a6c32884e90b8e00fc02785550af20d0c126802702720564005808700260054046400b89021944005800d011b0e541fb808c81c3)))) (q (q (ReplayFast.packedGroup 6 0x3b200cc1670056008c00d8555044a006413e873d054205dc00f80ed0372042c1a1401982ce001401780188037171c01886a90d22164404b8035008e18a400280570206037c9b887e90dc246840208065044a4d4415081c3028a006c02f40658b8e1aa43488097006a011c02b80310b22037c9b887e90dc2010400281030c5204cc0a2805f8426078c088404180160b947059259044a032c15040058c5200140dc943704aa01040b140578b8e1a4435480310b220092023c5c70d221aa40188591003e009600389190005007e06f829d04f9000e0018006803702cc17a806d03d604ba003c185006a001c00d80bd062a076404b82ff037201d405b83a7049e47fc08d81610dda467400291a100ae0774063800b220a067a00dc097006a061400d80b7054e087c02381290015006e0f880968007011400d809702de00d400f930300060a9c1bf400385fe076433b87ef0d8e1fb437987e92342000c08380590136155421a808c8007093c178921302360b640508123023e07a4476906f0c5210647d181c1037e15542ee92cd005200c400182bd0a9e0294049401f8036025c0b782d905fe00d42c8801f20a600c42aa8025033e02ec08283fd0cc2022c0304059820e01466e69420804b08e4050805e803f164400081071b9a50842aa8030800300942c881d905b20bfc01583af0b2e164c1c580a1067208e416482890062155433087d70fbe46748cc81fd0eca1d5c00f816100ca372499f85cd01ca00040774025825a028417c401b82de00d43828315028601ec00a804505e2093c066813909ce014402c801b255a0bb40128031092207ba03dd43727a60a447c0402183ca07a40c28021026d00d602982d701be00d48e8827c806b0d44022805301be04841f080a9010e014c06f80ab035a025c01a825d01d61e1c03f82b70426155403d403584060b5c03182130cc203a42aa839f006200d42c8822504960202054c1ad00a6037c251812105ae0d5404b800b05ca152ca5681150cbe0a8407885dd0429021e1a88085089e0e1a03fc7870cc2084c16f81330449014e029835080f71c7c1cf405382de014c03d821b01663f1c01e407b835a05342518053012e0d5403d80870f0e1f5c8cc86770b2200c203dc0ab047a0e7c07f816e80a7014c0b740358152123405a819f006a041403d807e80a7014c05580c5043603fc11e839e81ff00f4054848d016a00d406880dd00f60d42062c1ad029a155401e83550946025ca1087d7233219dc2c985970cea1f7c3ab919d010e0e2c01583af054a0d04a4781611cc61d941a383c500ca047406285cd256e4cfc07782ac80a7155402281ad012e15ac07f814d2842014c1cf40ff812e03fc09fc6ed2342508207fc1e705ea025c16c81ad06aa053425186610fae466433a8609054a523c9fa834708160aec1a8803d037a00a2055c1ad06a2025c05582d905be018c17282250266002a055c14d09460d5404b80ab05ae03fc3eb93150cee1644997803081ff47cc16b40ab829a128c1aa82a501fe0c74055872d233a466409f840b1cc619dc1e5813d2256402430a912e8243048416b413f835a0a940fe82ae81930d6415440c7816e1e1c064409d8c3a027204bc02b0046031c0af809700560a9416a80a1036a0dbc19f40978056025a03fc1dd00fe04fa0a7c5ff0541053606f82a5055d039e0ed80e68293523c0e980de8283087c15182ae825f04bc106413f8376009209cc65705960b3415c81b106c504d62538624810713a404141158fae467415290f301bd03fe17b814d01420aba076c0df028a166c08140e3844a08fc12f400f801e038a04dceeb0f5e085a007c00f06ba003c34880b10132214c1a840998d2205942e284e9281e054a007c00f026a016c0b3802f01324d9c79c859101360a9c12080ed058a049c114409b854209f411281450206048c2f29419077605f204cc05b02ce00f202dc16f005e026c01786990226004c1ac81312105003e02d8691001e00bc04c803d06a207440c681ca8133003c004406b82a61712007c00f026a192401782ab06ba05cc07f814508be124c0b782a104fa089412e838b0772179404c400f8d220c6c0b7835d0556117c1dc8115005e49fc0358f390b42035c007803e826b00bc09a804900560d741d141358056012412f84c30135049e162823d048104960908cb481c3431c07090be81573cc4055410f88be1184226934a81f300b40b740cb8c521f12046c137030a02840f44061811a077a02fc2a701d9011e10f84430309002e0b78047024e002c0c7833b0089002e00583b2808f002c1758047031e092c02f8061060600ac192864928261bb408740478196011c3ba40cb80be01840f1800b05d60c0c015832501f21924189819d21e61bb4378870f0e2a053c065859b044e4aaa02fc05f009e011202fc00b00bd043e775814e8017011418786a90eea161c0168127029e060c18480cb1dd61bb437891a10e2a171c03081e3031e002c1928555068615840d58187045605dc2cd819c81ff1a440c840f585460782073c0e70cf903ce0ee87a5007102be21486ec809f1aa43ba804f06ae15ac15d8f4d0107191432180f50b89013e35482e90eea0af498d816d0106059c15d82fb0ebe161c19d804f015e171a027c6a905d21dd40b6808302ce0aec3af8587067617fc224804f04e6) (ReplayFast.packedGroup 6 0xcc2aa801f003200ec01280330aaa2d840d9803b969e10dc5b04029814601f40898029204100e6019801f004a0e1c01480db0cc60b4a019c017006500d600c8a868067013c1da4029802e036c8bc915b230e02b48224027802e432a008c0170082021400840218246049200fc0170081006600b8041002b00542e38017008600d200bc019004200a40138047006600e43d2813b027a007c002932d110a005a014c02106f600a200bc0f3002d00a600c803a803f073c7f780d51fed005e019829b002d003e014801f001d00ee00180490075011e70180470093000c02580bf01aa45ca023ce03000600ee01d804722f900ce02480e1006602e485e404b80764524069915c808f030c8b3404585ca484c9b8813b2991010600880410a06004402080d920da035483140418022010403380470096013c02280890a461b6c8c280d522b1013e06d8010808f012c8a581ab0182011c2db87a722ee147427e853a80970104105804100960354952911c80970104952911480933ff47fd80d51ffd011e8bb912f20d6421c88d4045a072035482140438a1a020a020c041229644fc0699156808301048b080c322ed010605f80d522d100060878000807f01a4000403d813e000201dc3bd000100d616380008063142c000402d86be0002015c267000100a62548000804f114c000402588a20002010c44d0001007e2258000803711f4000401988ae000200ac6a70001004e3498000801f131c000400b897e0002004c47f0001001e0b68000800b05a40004003898a00060228005000200540038005000600d400786910096035c0bd90cf00d5000e1ae800300020232003c0050006001c000802103bd001e0038001000a000c0308691005e0684064400780360016000800500f20022002c6a90b8a001400986a902ce002c003804f05ce1dd415d80010b8e07242aa801e800f059c00580010026001c0244013800a1aa448881670016000c00081f303d20d240f6400580060004002830f064e18a415981a9052e04ac3df40058d520d5c2aa801302ce07ec002800b003e18f2009c3570a921aa40158005009e1dd42c683d10a1e1dea002c167001601240008006800700140d7800300260cec01a810902dd004e0008015000a00040d7802d0092059c005800783c2061409a81ec800700140d780010006006401a4003800a001c0d7802d0026093c0128003019e034407c82f106990096003801300aa00140d7802d012e09f410981490dda1b84012800b1bfe37ec12e8095076900960168005035e037c186814305920bc41508363078600c43048042802700b400d4007800a06bc0038025006a0cec0094025800a00c42d18001005a06c400a4007800e00b412d801b80020052003c00101e90016002800102ca00d40038019867603d4009c0350d520b8410f8235096a00ea003c0050002059401a86a902ce002c18880490aaa4eb415a85c50a92169c00380130c8a18f46f3803901b244da009c5dd041e03ea003c44f0f760cb2002c02d26ce025c00280070aaa0a7ca104005805a077c000c01b003200041d480a70372001410e81d7021a143c073400180260c6c0138097000e006400d85550002189c0e0829b050a046c0128343049e484c27f85910fae14dc924886b0bba002c3208f1705161162012c01900020704009831b004e025c003801b0aaa3cac012400180260c6c0138097000e006c2aa8001023201c4012c05104710006009831b004e025c17f801b0aaa0ff401e80130636009c04b801b0aaa04ec1a2800b054e049c091802900260c6c0138097000e006400d855500b20004012402980320bc412780130636009c04b8007003615540bc856900520164012859b023d00f6009831b004e025c003801b0aaa04fc9874027803205dc007401980260c6c00d8053007a02c404c4013803600640098027006a003c04c8619219d009e00980190092006c2aa816709860b9c19d86a90eea002ca0784e90576007c31e827300e603c463586e10dda0d6407b401f809217742ff80fa80270064024801b0aaa007c354816700160b9402080130c7a177432e87d70fc246743628e0b008d004e020816700161aa427485c50092006c2aa852b004e3f4401f850d0c8a11240098c6b0dbe467402382a300de0ab2023c21f21e60b82013c6a90b8a059c00d861b0bae174c1ac8131008e0d0c013905125e6004c089805c808f0d64020804902ce002c35485c50b220e8417d814b040a0504170803b0469009e35483590caa01040b3800b0b8a012400d8555004e00ac1a18fab20a2121404891df01ba03c403b928118d5010600d800f27fe0264159861907d9007e01e80198036155401580190016007c02080e3003600b42c386a90686171427481c102e218f431185b88083007c00c84e5014e070c02d875b00561aa40d2401f8032002c015835d003e029c0e1809d24361aa413e802305fa0d4c150401f849e01040238f45003d011e00c82e702dd0106127835d003615540158195003e0ac416882e70046037c8948660803f093c00c800b00361554013802b064e008c00f804118d6023c36f404181e203f40a79348803f0c5495e81168033006c2aa80270032093c178801f062a029c0dc92bd1c76045a00fc02b02ce008c00c813300c60d7406f801b0aaa23b40b3801906ba)) (q (ReplayFast.packedGroup 3 0x52b465c811b0001004e003802f0056004c0108131004d005e00b82a500222d8c0158b18802f005c01f86710012040415382a5009a004400c84f9008a2b7458c8055072d00660088b60802f002408082ff002e523ca5586ed009a1b8405180111bfe051c0578b60802f00445aa4009803a00240038017004600cc2aa801900520d1407e8d2e8053002400380170046007400f80250365005e00b8039000a00a200ec009000e001401a4009803e005401d800500661554004801700622b240208abb007e2b1ca10801d054a1f5c9e2826c8083523c15386ed009a46840519421158d00ee019803b0af2028c1ce403b8022) (q (ReplayFast.packedGroup 2 0x192c18681d329561bb402686e10e4e37fc1f18ba1001a008ca5680f100160d4c697400b8036009445f40018002000e00b801280030004001800b002e002400381011a4a34dc6a2838b04ee1b7c6ff8ba1001a008c01e8d491a5d000600b8007003e349469b8d45094a003c016830d006e34bc01180fd0a96) (ReplayFast.packedGroup 1 0xf8015000200140088a2280030024003801f002e000409184a1000604046928d450716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35109 : (runProg 6 (evenMask 217) (s35109,get4 s35109 0) p35109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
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
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,Z6774,(R u1 Z3 1)⟩,⟨Z1117,Z4708,Z1117,Z1117⟩,⟨Z2156,(R Z5534 u103 103),Z2156,Z2156⟩,⟨Z2989,Z6016,Z2989,Z2989⟩⟩,⟨⟨(R u72 Z180 72),(R Z4312 u20 20),Z7183,(R u72 Z180 72)⟩,⟨(R u28 Z1368 28),(R Z5140 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2358 109),(R Z5621 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3259,Z6172,Z3259,Z3259⟩⟩,⟨⟨Z476,Z4452,(R (R Z7545 u64 64) u104 104),Z476⟩,⟨(R u29 Z1557 29),(R Z5346 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z5708,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,Z6396,Z3496,Z3496⟩⟩,⟨⟨Z883,Z4563,(R Z7810 u104 104),Z883⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5438,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2778,Z5806,Z2778,Z2778⟩,⟨Z3733,(R Z6574 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4158 u103 103),(R (R Z6868 u44 44) u64 64),(R u65 Z31 65)⟩,⟨Z1156,(R Z5083 u20 20),Z1156,Z1156⟩,⟨Z2205,Z5557,Z2205,Z2205⟩,⟨(R u124 Z3031 124),Z6052,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4356 u56 56),(R (R Z7277 u44 44) u64 64),(R Z268 u8 8)⟩,⟨(R u28 Z1414 28),(R Z5161 u56 56),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5643 u56 56),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3304,Z6216,Z3304,Z3304⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4483 u103 103),(R Z7629 u64 64),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u80 Z1648 80),(R Z5368 u20 20),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2587 49),(R Z5726 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3559,Z6432,Z3559,Z3559⟩⟩,⟨⟨Z930,Z4602,Z930,Z930⟩,⟨Z1936,(R Z5460 u56 56),Z1936,Z1936⟩,⟨Z2815,(R (R Z5833 u56 56) u103 103),Z2815,Z2815⟩,⟨Z3771,(R (R Z6608 u104 104) u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4184,(R (R Z7015 u64 64) u104 104),(R u65 Z64 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5102,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2240,Z5580,Z2240,Z2240⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),Z6088,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨Z300,(R Z4392 u103 103),(R Z7362 u104 104),Z300⟩,⟨(R u93 Z1492 93),(R Z5183 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2474 80),Z5665,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3333,(R Z6264 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4512,(R (R Z7735 u98 98) u116 116),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1736,(R Z5388 u20 20),Z1736,Z1736⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z5746,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3642,(R (R Z6470 u88 88) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z971,(R Z4642 u103 103),Z971,Z971⟩,⟨Z1983,(R Z5487 u103 103),Z1983,Z1983⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z5865 u56 56),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3842,(R Z6648 u44 44),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4278 u20 20),(R (R Z7129 u98 98) u104 104),(R u65 Z115 65)⟩,⟨(R u28 Z1322 28),(R Z5119 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2314 109),Z5602,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6136,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R (R Z7506 u88 88) u116 116),(R u1 Z415 1)⟩,⟨(R u29 Z1508 29),(R Z5328 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R Z5683 u56 56) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z6354 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4536,(R (R Z7769 u44 44) u104 104),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z5413 u20 20) u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2755 u56 56),Z5773,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3690,(R (R Z6546 u98 98) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R (R Z2056 u8 8) u56 56),Z5515,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2953,Z5980,Z2953,Z2953⟩,⟨Z3878,Z6696,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R (R Z6821 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R Z4719 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5538 u56 56),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2999,Z6024,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z195 1),Z4328,(R Z7207 u104 104),(R u1 Z195 1)⟩,⟨Z1375,Z5146,Z1375,Z1375⟩,⟨(R u109 Z2362 109),(R Z5627 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3291 124),Z6184,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z502,Z4462,(R (R Z7556 u64 64) u116 116),Z502⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5351 u20 20),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2531 49),Z5712,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R Z6404 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z907 u20 20),Z4572,(R Z7825 u44 44),(R Z907 u20 20)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨Z2783,(R Z5813 u56 56),Z2783,Z2783⟩,⟨Z3739,Z6582,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4163,(R Z6947 u88 88),(R u1 Z36 1)⟩,⟨Z1172,Z5089,Z1172,Z1172⟩,⟨(R Z2212 u44 44),(R (R Z5562 u56 56) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3035 124),(R Z6064 u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4369,Z7307,(R u72 Z277 72)⟩,⟨(R u29 Z1468 29),(R Z5167 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z5649 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3308 124),(R Z6230 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z554,Z4493,(R (R (R Z7646 u88 88) u98 98) u116 116),Z554⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5373 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R Z5731 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3596,Z6440,Z3596,Z3596⟩⟩,⟨⟨Z934,Z4614,Z934,Z934⟩,⟨(R Z1945 u46 46),(R Z5465 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2822,Z5845,Z2822,Z2822⟩,⟨Z3794,(R Z6616 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4253 u20 20),Z7037,(R Z87 u98 98)⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨(R u124 Z2271 124),Z5587,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6102,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u15 Z318 15),Z4403,(R (R Z7376 u64 64) u104 104),(R u15 Z318 15)⟩,⟨(R u93 Z1496 93),(R Z5189 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z5670,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R Z6272 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z671,Z4519,(R (R Z7740 u64 64) u98 98),Z671⟩,⟨Z1784,(R (R Z5395 u20 20) u103 103),Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z5753 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3651,(R Z6480 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z981,(R Z4648 u103 103),Z981,Z981⟩,⟨Z1993,(R Z5495 u56 56),Z1993,Z1993⟩,⟨(R u49 Z2895 49),Z5899,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3852,(R Z6656 u116 116),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4284 u20 20) u103 103),(R Z7139 u116 116),(R u65 Z125 65)⟩,⟨Z1342,Z5126,Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z5607,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,(R Z6146 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R (R Z7524 u44 44) u98 98),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z5689 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,Z6368,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4540 u56 56),(R (R Z7776 u44 44) u116 116),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1822,Z5419,Z1822,Z1822⟩,⟨Z2763,Z5782,Z2763,Z2763⟩,⟨Z3704,(R Z6554 u98 98),Z3704,Z3704⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4680 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2107,Z5520,Z2107,Z2107⟩,⟨(R Z2970 u60 60),(R Z5992 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z3882,(R Z6708 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R (R Z6841 u44 44) u98 98),(R u65 Z23 65)⟩,⟨(R Z1147 u88 88),(R Z5073 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2184 u98 98),(R Z5543 u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3018,Z6032,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R Z4340 u103 103),(R (R Z7250 u44 44) u98 98),(R u65 Z227 65)⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨Z2381,Z5632,Z2381,Z2381⟩,⟨(R u124 Z3295 124),Z6198,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4468,(R Z7588 u98 98),(R Z507 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z5717 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,Z6416,Z3528,Z3528⟩⟩,⟨⟨Z922,Z4587,Z922,Z922⟩,⟨(R u109 Z1906 109),Z5449,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z5822 u103 103),Z2787,Z2787⟩,⟨Z3759,Z6592,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,(R Z6958 u64 64),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),Z5093,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2223,(R Z5568 u56 56),Z2223,Z2223⟩,⟨Z3051,(R Z6072 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z286 72),Z4376,(R Z7314 u116 116),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),Z5172,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z5655 u103 103),Z2435,Z2435⟩,⟨Z3318,Z6244,Z3318,Z3318⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4498 u56 56),(R (R (R Z7661 u88 88) u104 104) u116 116),(R (R Z561 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5377 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z5736,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R (R Z6454 u88 88) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R Z958 u20 20),Z4620,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5476,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2835,Z5852,Z2835,Z2835⟩,⟨Z3811,(R Z6624 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u20 20),Z7082,(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z5110,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2279,Z5592,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6116,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4408 u56 56),Z7492,(R u72 Z332 72)⟩,⟨Z1500,(R Z5317 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z5674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,Z6280,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z4524 u103 103),(R (R Z7744 u98 98) u104 104),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1789,(R Z5401 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R Z5761 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3671,(R (R Z6492 u64 64) u88 88),Z3671,Z3671⟩⟩,⟨⟨Z988,Z4655,Z988,Z988⟩,⟨Z2001,Z5501,Z2001,Z2001⟩,⟨(R u49 Z2913 49),Z5958,(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3861,(R Z6666 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4294 u20 20),(R Z7169 u64 64),(R u65 Z129 65)⟩,⟨(R Z1355 u92 92),(R Z5130 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),Z5612,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z6154,Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4440 u103 103),(R Z7533 u116 116),Z459⟩,⟨(R u93 Z1532 93),(R Z5338 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z5696,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,(R Z6378 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R Z7785 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z5425,Z1830,Z1830⟩,⟨Z2770,(R Z5791 u103 103),Z2770,Z2770⟩,⟨Z3710,(R Z6562 u98 98),Z3710,Z3710⟩⟩,⟨⟨Z1091,Z4692,Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R Z5524 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,(R Z6000 u104 104),Z2978,Z2978⟩,⟨Z3930,Z6755,Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R Z6850 u116 116),(R u65 Z27 65)⟩,⟨Z1152,(R Z5078 u20 20),Z1152,Z1152⟩,⟨(R Z2188 u98 98),Z5552,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z3026 124),Z6040,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z256,Z4350,(R Z7259 u116 116),Z256⟩,⟨(R Z1409 u92 92),Z5156,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),Z5638,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,(R Z6208 u44 44),Z3299,Z3299⟩⟩,⟨⟨(R Z511 u76 76),Z4472,(R Z7599 u116 116),(R Z511 u76 76)⟩,⟨(R u93 Z1594 93),(R (R Z5359 u20 20) u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z5721 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3545,(R Z6424 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z926,Z4595,Z926,Z926⟩,⟨Z1925,Z5455,Z1925,Z1925⟩,⟨Z2805,(R Z5827 u103 103),Z2805,Z2805⟩,⟨Z3763,(R Z6600 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4175 u56 56),(R (R Z6994 u44 44) u98 98),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),Z5097,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,Z5575,Z2236,Z2236⟩,⟨(R u124 Z3090 124),(R Z6080 u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z290,Z4385,(R (R Z7342 u64 64) u88 88),Z290⟩,⟨(R u93 Z1488 93),Z5178,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5659 u56 56),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3325,(R Z6256 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z567 12),Z4507,(R (R Z7684 u64 64) u88 88),(R u12 Z567 12)⟩,⟨Z1730,(R Z5383 u20 20),Z1730,Z1730⟩,⟨(R (R Z2649 u56 56) u60 60),Z5741,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3633,(R (R Z6462 u88 88) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z967,(R Z4631 u103 103),Z967,Z967⟩,⟨(R Z1975 u98 98),(R Z5482 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2839 u103 103),(R Z5858 u56 56),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3822,(R Z6636 u44 44),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4270 u20 20),(R Z7089 u116 116),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),Z5115,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2290 u76 76),Z5597,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3158,(R Z6124 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4416,(R Z7500 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1504 29),(R Z5321 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z5679,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z6291 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z712 80),Z4531,(R (R Z7750 u44 44) u98 98),(R u80 Z712 80)⟩,⟨(R Z1812 u103 103),(R Z5407 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2743,(R Z5767 u103 103),Z2743,Z2743⟩,⟨Z3680,(R (R Z6540 u98 98) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z4660 u56 56),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2035,Z5509,Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z5968,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3874,Z6676,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4298 u20 20) u56 56),Z7179,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1359 u92 92),Z5136,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5617 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R Z6166 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z470 12),Z4446,(R (R Z7540 u104 104) u116 116),(R u12 Z470 12)⟩,⟨(R u93 Z1536 93),(R Z5342 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),Z5701,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z6384,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4553,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1840 u44 44),Z5432,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2774,Z5797,Z2774,Z2774⟩,⟨Z3718,(R (R Z6568 u64 64) u98 98),Z3718,Z3718⟩⟩,⟨⟨Z1107,Z4702,Z1107,Z1107⟩,⟨Z2136,(R Z5528 u56 56),Z2136,Z2136⟩,⟨(R u124 Z2985 124),(R Z6008 u116 116),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4130,Z6759,Z4130,Z4130⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R Z6798 u104 104),(R u1 Z6 1)⟩,⟨Z1119,(R Z4715 u56 56),Z1119,Z1119⟩,⟨(R (R Z2157 u44 44) u46 46),Z5535,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2990,Z6018,Z2990,Z2990⟩⟩,⟨⟨Z183,Z4314,(R Z7187 u64 64),Z183⟩,⟨(R u28 Z1369 28),Z5142,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2359 109),Z5624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3260,Z6178,Z3260,Z3260⟩⟩,⟨⟨Z478,(R Z4453 u56 56),(R (R Z7546 u44 44) u116 116),Z478⟩,⟨(R u29 Z1564 29),(R Z5347 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z5709 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,(R Z6398 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z904 u20 20),Z4564,(R (R Z7811 u64 64) u104 104),(R Z904 u20 20)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5439 u56 56),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2780,(R Z5807 u56 56),Z2780,Z2780⟩,⟨Z3735,(R Z6576 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u103 103),Z6876,(R u65 Z32 65)⟩,⟨Z1158,(R (R Z5084 u20 20) u56 56),Z1158,Z1158⟩,⟨Z2206,Z5558,Z2206,Z2206⟩,⟨(R u124 Z3032 124),(R Z6054 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4364,Z7285,(R Z270 u8 8)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5164,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2396 45),Z5645,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3305,Z6218,Z3305,Z3305⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4484 u103 103),(R (R Z7643 u88 88) u98 98),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5369 u20 20) u56 56),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2588 49),(R Z5727 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z6434,Z3589,Z3589⟩⟩,⟨⟨Z931,Z4603,Z931,Z931⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2817,(R (R Z5834 u56 56) u103 103),Z2817,Z2817⟩,⟨Z3773,(R Z6610 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4186,(R (R Z7016 u44 44) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5103,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2241,(R Z5582 u56 56),Z2241,Z2241⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),Z6092,(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4399,(R Z7364 u116 116),(R u15 Z314 15)⟩,⟨(R u93 Z1493 93),Z5185,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),Z5666,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3335,(R Z6266 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4514,(R Z7736 u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1737,(R Z5389 u20 20),Z1737,Z1737⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5748 u56 56),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3644,(R (R Z6472 u88 88) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z972,(R Z4643 u103 103),Z972,Z972⟩,⟨Z1984,Z5489,Z1984,Z1984⟩,⟨(R (R Z2890 u88 88) u104 104),Z5868,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z3843,(R (R Z6651 u44 44) u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4280 u20 20),(R (R Z7130 u44 44) u98 98),(R u65 Z116 65)⟩,⟨(R u28 Z1323 28),Z5121,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2315 109),Z5603,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R Z6138 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),Z4427,(R (R Z7511 u64 64) u88 88),(R u1 Z420 1)⟩,⟨(R u29 Z1509 29),(R Z5329 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z5685 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z6356 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4537 u56 56),(R (R Z7770 u104 104) u116 116),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1818,(R (R Z5414 u20 20) u56 56),Z1818,Z1818⟩,⟨(R Z2756 u56 56),Z5777,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3691,(R (R Z6548 u98 98) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,Z5516,Z2083,Z2083⟩,⟨Z2963,(R Z5982 u88 88),Z2963,Z2963⟩,⟨Z3879,(R Z6700 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4143,(R (R Z6823 u88 88) u116 116),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),(R Z4720 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2174,Z5540,Z2174,Z2174⟩,⟨Z3011,(R Z6026 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z201 1),Z4332,(R Z7209 u116 116),(R u1 Z201 1)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R u109 Z2363 109),(R (R Z5628 u56 56) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3292,(R Z6186 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z503,Z4464,(R Z7566 u64 64),Z503⟩,⟨(R u29 Z1568 29),(R Z5352 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R Z5713 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R Z6410 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z908,(R Z4575 u56 56),(R Z7835 u116 116),Z908⟩,⟨(R u45 Z1873 45),Z5445,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2784,Z5816,Z2784,Z2784⟩,⟨Z3741,Z6584,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4164,Z6950,(R u1 Z37 1)⟩,⟨Z1174,Z5090,Z1174,Z1174⟩,⟨(R Z2214 u44 44),(R Z5564 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3038,Z6066,Z3038,Z3038⟩⟩,⟨⟨Z282,Z4370,(R Z7308 u88 88),Z282⟩,⟨(R u29 Z1472 29),(R (R Z5168 u56 56) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),Z5652,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3309 124),(R Z6232 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z558,Z4495,(R (R Z7652 u88 88) u104 104),Z558⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5374 u20 20) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z5732,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z6442,Z3613,Z3613⟩⟩,⟨⟨Z936,Z4615,Z936,Z936⟩,⟨(R Z1946 u46 46),Z5466,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2828,Z5846,Z2828,Z2828⟩,⟨Z3795,(R Z6618 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u20 20),Z7039,Z88⟩,⟨(R u29 Z1255 29),(R Z5107 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2273,Z5588,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6106,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u15 Z320 15),Z4404,(R (R Z7382 u44 44) u64 64),(R u15 Z320 15)⟩,⟨(R u93 Z1497 93),Z5192,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),Z5671,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z6274,Z3352,Z3352⟩⟩,⟨⟨Z688,Z4520,(R (R (R Z7741 u44 44) u98 98) u104 104),Z688⟩,⟨Z1786,(R (R Z5396 u20 20) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2713 113),Z5754,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3652,(R Z6484 u88 88),Z3652,Z3652⟩⟩,⟨⟨Z982,Z4651,Z982,Z982⟩,⟨Z1996,Z5497,Z1996,Z1996⟩,⟨(R u49 Z2901 49),Z5935,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3854,(R Z6658 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4288 u20 20),(R (R Z7145 u44 44) u104 104),(R u65 Z126 65)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R Z6148 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z441 65),Z4434,(R (R Z7525 u98 98) u116 116),(R u65 Z441 65)⟩,⟨(R u93 Z1529 93),(R Z5334 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z5691,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,(R Z6371 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z819 80),Z4545,(R (R Z7781 u44 44) u64 64),(R u80 Z819 80)⟩,⟨Z1824,Z5420,Z1824,Z1824⟩,⟨Z2764,(R Z5784 u56 56),Z2764,Z2764⟩,⟨Z3706,(R Z6556 u98 98),Z3706,Z3706⟩⟩,⟨⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),Z5521,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),Z5994,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z3884,(R Z6712 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4149,(R (R Z6842 u98 98) u116 116),(R u65 Z24 65)⟩,⟨Z1148,(R Z5074 u20 20),Z1148,Z1148⟩,⟨Z2185,Z5546,Z2185,Z2185⟩,⟨(R Z3020 u60 60),Z6034,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z244,Z4343,(R (R Z7251 u98 98) u116 116),Z244⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨Z2382,Z5633,Z2382,Z2382⟩,⟨(R u124 Z3296 124),(R Z6202 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4469,(R (R Z7589 u98 98) u104 104),(R Z508 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5356 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2574 u98 98) u116 116),Z5718,(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩,⟨Z3531,(R Z6418 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z923,Z4588,Z923,Z923⟩,⟨(R u109 Z1917 109),(R Z5450 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2801,(R Z5823 u103 103),Z2801,Z2801⟩,⟨Z3760,Z6594,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4171,(R (R Z6981 u64 64) u88 88),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R Z5094 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2224,Z5570,Z2224,Z2224⟩,⟨(R u124 Z3079 124),(R Z6074 u44 44),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4377,(R Z7320 u88 88),(R u72 Z287 72)⟩,⟨(R u93 Z1485 93),Z5173,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5656,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3319,(R Z6246 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z562 u76 76),(R Z4499 u56 56),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5378 u20 20) u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z5737,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R (R Z6456 u88 88) u98 98),Z3618,Z3618⟩⟩,⟨⟨(R Z959 u20 20),(R Z4624 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5477 u56 56),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2836 u103 103),(R Z5853 u56 56),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3813,(R (R Z6626 u64 64) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4264 u20 20),(R Z7085 u98 98),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5111 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2280 124),Z5593,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6118,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4413,(R Z7493 u104 104),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1501 29),(R Z5318 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2499 49),Z5675,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3373,Z6284,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4526,(R (R Z7746 u98 98) u104 104),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1799,(R Z5403 u20 20),Z1799,Z1799⟩,⟨Z2731,(R Z5763 u103 103),Z2731,Z2731⟩,⟨Z3672,(R Z6534 u98 98),Z3672,Z3672⟩⟩,⟨⟨Z1018,Z4656,Z1018,Z1018⟩,⟨Z2003,Z5502,Z2003,Z2003⟩,⟨(R u113 Z2921 113),Z5960,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3866,(R Z6668 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4295 u20 20),Z7174,(R u65 Z130 65)⟩,⟨(R Z1356 u92 92),Z5132,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5613 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),Z6156,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4442,Z7537,(R u12 Z460 12)⟩,⟨(R u93 Z1533 93),(R Z5339 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z5697,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z6379 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4550,(R (R Z7786 u64 64) u116 116),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨Z2771,(R (R Z5792 u56 56) u103 103),Z2771,Z2771⟩,⟨Z3712,(R Z6564 u98 98),Z3712,Z3712⟩⟩,⟨⟨Z1095,(R Z4694 u56 56),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z5525,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R Z6002 u44 44),Z2979,Z2979⟩,⟨Z3946,(R Z6756 u104 104),Z3946,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R (R Z6856 u44 44) u104 104),(R u65 Z28 65)⟩,⟨Z1153,(R Z5079 u20 20),Z1153,Z1153⟩,⟨Z2189,Z5553,Z2189,Z2189⟩,⟨(R u124 Z3028 124),Z6046,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z257,Z4351,(R (R Z7265 u44 44) u104 104),Z257⟩,⟨(R Z1410 u92 92),(R Z5157 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5639 u56 56),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u124 Z3301 124),(R Z6210 u116 116),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z512,Z4476,(R (R Z7605 u44 44) u104 104),Z512⟩,⟨Z1606,(R Z5361 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z5723,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R Z6426 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z927,Z4596,Z927,Z927⟩,⟨Z1930,(R Z5456 u103 103),Z1930,Z1930⟩,⟨Z2807,(R (R Z5828 u56 56) u103 103),Z2807,Z2807⟩,⟨Z3764,(R (R Z6602 u44 44) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u56 56),(R Z7001 u104 104),(R u1 Z45 1)⟩,⟨Z1200,(R Z5098 u56 56),Z1200,Z1200⟩,⟨Z2237,Z5576,Z2237,Z2237⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6082,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z291,Z4386,(R Z7353 u98 98),Z291⟩,⟨(R u93 Z1489 93),(R Z5179 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5661,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3327,Z6258,Z3327,Z3327⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4508,(R (R Z7687 u64 64) u88 88),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1733,(R Z5384 u20 20),Z1733,Z1733⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5742,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3635,(R (R Z6464 u88 88) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z968,(R Z4632 u103 103),Z968,Z968⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5483 u103 103),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2868,(R Z5859 u56 56),Z2868,Z2868⟩,⟨Z3823,(R Z6638 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4271 u20 20),(R Z7106 u64 64),(R u1 Z102 1)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R u45 Z2302 45),Z5598,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6130 u98 98),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4419,(R (R Z7502 u88 88) u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5322 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R Z5680 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z6292 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z722,Z4532,(R (R (R Z7753 u44 44) u64 64) u98 98),Z722⟩,⟨(R Z1813 u103 103),(R (R Z5408 u20 20) u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2751,Z5769,Z2751,Z2751⟩,⟨Z3682,(R (R Z6542 u44 44) u98 98),Z3682,Z3682⟩⟩,⟨⟨(R (R Z1039 u92 92) u116 116),Z4667,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z2041,Z5510,Z2041,Z2041⟩,⟨Z2942,Z5974,Z2942,Z2942⟩,⟨Z3875,Z6680,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4300 u20 20) u56 56),(R Z7180 u104 104),(R u72 Z173 72)⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z5618,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,(R Z6168 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z471 12),Z4447,(R Z7542 u104 104),(R u12 Z471 12)⟩,⟨Z1553,(R Z5343 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z5703 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z6386,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R (R Z7803 u104 104) u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,Z5434,Z1853,Z1853⟩,⟨Z2775,(R Z5798 u56 56),Z2775,Z2775⟩,⟨Z3719,(R Z6570 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z1108,Z4703,Z1108,Z1108⟩,⟨Z2144,Z5530,Z2144,Z2144⟩,⟨(R u124 Z2986 124),Z6010,(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4132,(R Z6769 u98 98),Z4132,Z4132⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4139,(R (R Z6819 u88 88) u98 98),(R u1 Z11 1)⟩,⟨Z1140,(R Z4716 u56 56),Z1140,Z1140⟩,⟨(R (R Z2158 u44 44) u46 46),Z5536,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2991,Z6020,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z186 72),Z4316,(R Z7203 u88 88),(R u72 Z186 72)⟩,⟨(R u28 Z1370 28),Z5143,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2360 109),(R Z5625 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,Z6180,Z3261,Z3261⟩⟩,⟨⟨Z491,(R Z4454 u56 56),(R Z7553 u116 116),Z491⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5348 u20 20) u56 56),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2529 49),Z5710,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,(R Z6400 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z905 u20 20),Z4565,(R (R Z7819 u44 44) u116 116),(R Z905 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5441,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2781,Z5810,Z2781,Z2781⟩,⟨Z3737,(R Z6578 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u103 103),Z6887,(R u65 Z34 65)⟩,⟨Z1164,(R Z5087 u20 20),Z1164,Z1164⟩,⟨Z2209,(R Z5559 u103 103),Z2209,Z2209⟩,⟨(R u124 Z3033 124),(R Z6056 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z275 72),Z4367,(R Z7291 u64 64),(R u72 Z275 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5165 u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z5646,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3306,Z6222,Z3306,Z3306⟩⟩,⟨⟨(R u12 Z522 12),Z4487,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u12 Z522 12)⟩,⟨Z1659,(R Z5371 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2589 49),(R (R Z5728 u56 56) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,Z6436,Z3591,Z3591⟩⟩,⟨⟨Z932,Z4604,Z932,Z932⟩,⟨Z1940,Z5463,Z1940,Z1940⟩,⟨Z2818,(R Z5837 u103 103),Z2818,Z2818⟩,⟨Z3774,(R Z6612 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R (R Z7021 u44 44) u64 64),(R u65 Z67 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5104,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2269,(R Z5583 u56 56),Z2269,Z2269⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),Z6094,(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4400,(R Z7369 u64 64),(R u15 Z315 15)⟩,⟨(R u93 Z1494 93),Z5186,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2480 80),Z5667,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3337,(R Z6268 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4515,(R Z7737 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R (R Z5392 u20 20) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z5749 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,(R Z6474 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z979,(R Z4644 u103 103),Z979,Z979⟩,⟨Z1987,(R Z5490 u56 56),Z1987,Z1987⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z5871 u56 56),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,⟨Z3847,(R (R Z6652 u44 44) u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4281 u20 20) u103 103),(R (R Z7131 u98 98) u116 116),(R u65 Z117 65)⟩,⟨Z1327,Z5122,Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z5604 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,(R Z6140 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z421 1),Z4428,(R Z7522 u98 98),(R u1 Z421 1)⟩,⟨(R u29 Z1510 29),(R Z5330 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z5686 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z6362 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4538 u56 56),(R Z7771 u104 104),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1819,(R Z5417 u20 20),Z1819,Z1819⟩,⟨(R Z2757 u56 56),Z5778,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3697,(R Z6550 u98 98),Z3697,Z3697⟩⟩,⟨⟨Z1065,(R Z4678 u56 56),Z1065,Z1065⟩,⟨(R u45 Z2084 45),(R Z5517 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R Z5984 u88 88),Z2965,Z2965⟩,⟨Z3880,Z6704,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R Z6839 u98 98),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),Z4731,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2178,Z5541,Z2178,Z2178⟩,⟨Z3015,(R Z6028 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u1 Z207 1),Z4334,(R Z7248 u98 98),(R u1 Z207 1)⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨(R u109 Z2364 109),(R Z5630 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,(R Z6194 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z504,Z4466,(R Z7576 u88 88),Z504⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5353 u20 20),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2553 113),Z5715,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z6412 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z920,(R Z4576 u56 56),Z7844,Z920⟩,⟨Z1894,(R Z5446 u103 103),Z1894,Z1894⟩,⟨Z2785,(R (R Z5819 u56 56) u103 103),Z2785,Z2785⟩,⟨Z3756,Z6586,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R Z6951 u104 104),(R u1 Z38 1)⟩,⟨Z1187,Z5091,Z1187,Z1187⟩,⟨Z2219,(R Z5565 u103 103),Z2219,Z2219⟩,⟨Z3043,Z6068,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z284 72),Z4373,Z7311,(R u72 Z284 72)⟩,⟨(R u29 Z1476 29),(R Z5170 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z5653,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3314,Z6238,Z3314,Z3314⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4496,(R (R Z7654 u88 88) u116 116),(R (R Z559 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5375 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),Z5733,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,Z6444,Z3614,Z3614⟩⟩,⟨⟨Z953,Z4616,Z953,Z953⟩,⟨(R Z1948 u46 46),(R Z5473 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2831,(R Z5848 u56 56),Z2831,Z2831⟩,⟨Z3799,(R Z6620 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4256 u20 20),Z7054,(R u1 Z89 1)⟩,⟨Z1278,Z5108,Z1278,Z1278⟩,⟨(R u124 Z2274 124),Z5589,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6108,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4405 u56 56),Z7390,(R Z323 u8 8)⟩,⟨(R u93 Z1498 93),(R Z5313 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),(R Z5672 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3353,Z6276,Z3353,Z3353⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4521 u103 103),(R (R (R Z7742 u98 98) u104 104) u116 116),(R (R Z692 u13 13) u16 16)⟩,⟨Z1787,(R Z5398 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2714 113),(R Z5757 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3656,(R Z6486 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z985,Z4652,Z985,Z985⟩,⟨Z1998,Z5498,Z1998,Z1998⟩,⟨(R u49 Z2907 49),Z5954,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3855,(R Z6660 u116 116),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4290 u20 20),(R (R Z7152 u44 44) u116 116),(R u65 Z127 65)⟩,⟨Z1353,Z5128,Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R Z5609 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6150,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),Z4436,(R Z7531 u104 104),(R u65 Z446 65)⟩,⟨(R u93 Z1530 93),(R Z5335 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z5693,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,(R Z6374 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4546,(R Z7782 u116 116),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1825,Z5422,Z1825,Z1825⟩,⟨Z2768,(R Z5785 u56 56),Z2768,Z2768⟩,⟨Z3707,(R Z6558 u98 98),Z3707,Z3707⟩⟩,⟨⟨(R u93 Z1082 93),Z4688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),Z5996,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z3885,Z6718,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R Z6848 u104 104),(R u65 Z25 65)⟩,⟨Z1149,(R Z5075 u20 20),Z1149,Z1149⟩,⟨(R Z2186 u98 98),(R Z5547 u56 56),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3021 u60 60),Z6036,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z247,Z4344,(R (R Z7256 u64 64) u98 98),Z247⟩,⟨(R Z1407 u92 92),(R Z5153 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2383 45),(R Z5634 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3297 124),(R Z6204 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4470,(R (R Z7590 u44 44) u98 98),(R Z509 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5357 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z5719,Z2575,Z2575⟩,⟨Z3540,(R Z6420 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z924,(R Z4590 u103 103),Z924,Z924⟩,⟨(R Z1920 u103 103),Z5452,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2802,(R (R Z5824 u56 56) u103 103),Z2802,Z2802⟩,⟨Z3761,(R Z6598 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R Z6992 u98 98),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),Z5095,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2225,Z5572,Z2225,Z2225⟩,⟨(R u124 Z3081 124),(R Z6076 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4379,(R Z7325 u44 44),(R u72 Z288 72)⟩,⟨(R u93 Z1486 93),(R Z5174 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5657,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3320,(R Z6248 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4500 u56 56),(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨Z1723,(R Z5380 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2617 113),Z5738,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z6458 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z960 u20 20),(R Z4627 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5479,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2837 u103 103),Z5855,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3816,(R (R Z6628 u64 64) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4266 u20 20),(R Z7087 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z5113,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 Z2282 124),(R Z5594 u56 56),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6120,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z380 72),Z4414,(R Z7495 u116 116),(R u72 Z380 72)⟩,⟨(R u29 Z1502 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R Z5676 u56 56),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3375,Z6286,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z708 80),Z4528,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u80 Z708 80)⟩,⟨Z1800,(R (R Z5404 u20 20) u56 56),Z1800,Z1800⟩,⟨Z2734,(R (R Z5764 u56 56) u103 103),Z2734,Z2734⟩,⟨Z3674,(R Z6536 u98 98),Z3674,Z3674⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z4658 u56 56),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2031,(R Z5504 u56 56),Z2031,Z2031⟩,⟨(R u113 Z2928 113),Z5962,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3868,(R (R Z6672 u64 64) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z139,(R Z4296 u20 20),Z7175,Z139⟩,⟨(R Z1357 u92 92),Z5133,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),Z5615,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z6162,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z465,Z4444,(R Z7538 u64 64),Z465⟩,⟨(R u93 Z1534 93),(R Z5340 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z5698 u56 56),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R Z6380 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4551,Z7789,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨Z2772,(R Z5794 u103 103),Z2772,Z2772⟩,⟨Z3715,(R (R Z6566 u64 64) u98 98),Z3715,Z3715⟩⟩,⟨⟨Z1099,(R Z4695 u56 56),Z1099,Z1099⟩,⟨(R u109 Z2128 109),Z5526,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2983 124),(R Z6004 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨(R Z4126 u20 20),(R Z6757 u44 44),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R (R Z6857 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z1154,(R Z5081 u20 20),Z1154,Z1154⟩,⟨Z2203,Z5554,Z2203,Z2203⟩,⟨(R u124 Z3029 124),Z6048,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z265,Z4352,(R (R Z7266 u104 104) u116 116),Z265⟩,⟨(R Z1411 u92 92),Z5159,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2393 45),Z5641,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u124 Z3302 124),(R Z6212 u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4477,(R (R Z7612 u44 44) u116 116),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5362 u20 20),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z5724,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,(R Z6428 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z928,Z4599,Z928,Z928⟩,⟨Z1931,Z5458,Z1931,Z1931⟩,⟨(R Z2808 u56 56),(R Z5830 u103 103),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3765,(R (R Z6604 u44 44) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4182,(R Z7003 u116 116),(R u65 Z62 65)⟩,⟨Z1203,Z5100,Z1203,Z1203⟩,⟨Z2238,(R Z5577 u56 56),Z2238,Z2238⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),Z6084,(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨Z293,Z4388,(R (R Z7354 u98 98) u104 104),Z293⟩,⟨(R u93 Z1490 93),Z5181,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2468 80),Z5662,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3328,Z6260,Z3328,Z3328⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4510,(R (R Z7733 u98 98) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1734,(R Z5385 u20 20),Z1734,Z1734⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5743 u56 56),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3639,(R (R Z6466 u44 44) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z969,(R (R Z4635 u56 56) u103 103),Z969,Z969⟩,⟨Z1978,(R (R Z5484 u56 56) u103 103),Z1978,Z1978⟩,⟨(R (R Z2887 u104 104) u116 116),Z5862,(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩,⟨Z3824,(R Z6640 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4276 u20 20),(R (R Z7117 u64 64) u88 88),(R u1 Z103 1)⟩,⟨(R u28 Z1310 28),Z5117,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5599,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R Z3180 u64 64),(R Z6132 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4420,(R Z7503 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1506 29),(R (R Z5323 u20 20) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z5681 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z6350,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),Z4534,(R (R (R Z7758 u64 64) u98 98) u116 116),(R u15 Z741 15)⟩,⟨(R Z1814 u103 103),(R Z5410 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,(R Z5770 u56 56),Z2753,Z2753⟩,⟨Z3684,(R (R Z6543 u44 44) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z4668,(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5512,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2946,Z5976,Z2946,Z2946⟩,⟨Z3876,(R Z6688 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4306 u20 20),(R Z7181 u44 44),(R u72 Z174 72)⟩,⟨(R u28 Z1364 28),Z5138,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2356 109),Z5619,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3245,Z6170,Z3245,Z3245⟩⟩,⟨⟨(R u12 Z472 12),Z4450,(R Z7543 u104 104),(R u12 Z472 12)⟩,⟨(R u29 Z1555 29),(R (R Z5344 u20 20) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z5704 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,Z6388,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4558 u103 103),(R (R (R Z7807 u64 64) u104 104) u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5435 u103 103),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2776,(R Z5803 u56 56),Z2776,Z2776⟩,⟨Z3722,(R Z6571 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z1111,Z4704,Z1111,Z1111⟩,⟨Z2145,Z5531,Z2145,Z2145⟩,⟨(R u124 Z2987 124),Z6012,(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4134,(R Z6771 u104 104),Z4134,Z4134⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R Z6820 u88 88),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R Z4718 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5537,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2997,Z6022,Z2997,Z2997⟩⟩,⟨⟨(R Z191 u76 76),Z4327,Z7206,(R Z191 u76 76)⟩,⟨Z1374,(R Z5144 u56 56),Z1374,Z1374⟩,⟨(R u109 Z2361 109),(R Z5626 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z6182,Z3263,Z3263⟩⟩,⟨⟨Z492,(R Z4455 u56 56),(R Z7555 u116 116),Z492⟩,⟨(R u29 Z1566 29),(R Z5350 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z5711,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,(R Z6402 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z906 u20 20),Z4568,(R (R (R Z7822 u44 44) u64 64) u116 116),(R Z906 u20 20)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5442,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2782,(R Z5812 u56 56),Z2782,Z2782⟩,⟨Z3738,(R Z6580 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4162,Z6946,Z35⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R Z2211 u44 44),(R Z5561 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3034 124),(R Z6062 u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4368,(R Z7292 u64 64),(R u72 Z276 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5166 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5648 u56 56),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u124 Z3307 124),Z6224,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4491,(R (R (R Z7645 u44 44) u88 88) u98 98),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R Z5730 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3595,Z6438,Z3595,Z3595⟩⟩,⟨⟨Z933,(R Z4608 u56 56),Z933,Z933⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨Z2820,(R Z5843 u56 56),Z2820,Z2820⟩,⟨Z3793,(R Z6614 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4188,Z7029,(R u65 Z69 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5105,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2270,Z5586,Z2270,Z2270⟩,⟨Z3105,(R Z6100 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z317 15),Z4401,(R (R Z7371 u104 104) u116 116),(R u15 Z317 15)⟩,⟨(R u93 Z1495 93),(R Z5188 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R Z5668 u56 56),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3339,(R Z6270 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4516,(R Z7739 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R (R (R Z5393 u20 20) u56 56) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2693 49),Z5752,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3649,(R Z6476 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z980,(R Z4647 u103 103),Z980,Z980⟩,⟨Z1990,Z5493,Z1990,Z1990⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),Z5875,(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,⟨Z3850,(R Z6654 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4282 u20 20) u103 103),(R Z7137 u104 104),(R u65 Z118 65)⟩,⟨Z1341,(R Z5123 u56 56),Z1341,Z1341⟩,⟨(R u109 Z2317 109),Z5606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,(R Z6142 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z434 65),Z4430,(R (R Z7523 u98 98) u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R Z5331 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z5688,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,Z6366,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4539 u56 56),(R (R Z7775 u64 64) u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1821,Z5418,Z1821,Z1821⟩,⟨Z2762,Z5781,Z2762,Z2762⟩,⟨Z3699,(R Z6552 u98 98),Z3699,Z3699⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4679 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2089 45),Z5519,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2968 u60 60),(R Z5990 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z3881,(R Z6706 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R (R Z6840 u98 98) u104 104),(R u65 Z22 65)⟩,⟨Z1146,Z4732,Z1146,Z1146⟩,⟨(R Z2183 u98 98),Z5542,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3016,Z6030,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z221 65),Z4336,(R (R Z7249 u98 98) u104 104),(R u65 Z221 65)⟩,⟨Z1400,(R Z5149 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2365 109),(R Z5631 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,(R Z6196 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R Z506 u76 76),Z4467,(R (R Z7577 u64 64) u88 88),(R Z506 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5354 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z5716,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,Z6414,Z3525,Z3525⟩⟩,⟨⟨Z921,Z4584,Z921,Z921⟩,⟨(R u109 Z1905 109),Z5448,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2786,(R Z5821 u103 103),Z2786,Z2786⟩,⟨Z3758,Z6588,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R Z6953 u116 116),(R u1 Z39 1)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨Z2222,Z5567,Z2222,Z2222⟩,⟨Z3044,(R Z6070 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z285 72),Z4374,(R Z7312 u104 104),(R u72 Z285 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5171 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5654,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3317,Z6242,Z3317,Z3317⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4497 u56 56),(R (R (R Z7660 u44 44) u88 88) u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5376 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R Z5734 u56 56),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,(R Z6448 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z957 u20 20),Z4619,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1960,Z5474,Z1960,Z1960⟩,⟨(R Z2834 u103 103),(R Z5849 u56 56),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3800,(R Z6622 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4258 u20 20),Z7059,(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 Z2276 124),(R Z5590 u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6114,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4406 u56 56),(R Z7491 u98 98),(R u72 Z329 72)⟩,⟨(R u93 Z1499 93),(R Z5314 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z5673,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,Z6278,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R Z4523 u103 103),(R (R Z7743 u98 98) u104 104),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨Z1788,(R (R Z5399 u20 20) u56 56),Z1788,Z1788⟩,⟨(R u113 Z2719 113),Z5760,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3668,(R Z6488 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z986,Z4654,Z986,Z986⟩,⟨Z1999,(R Z5499 u56 56),Z1999,Z1999⟩,⟨(R u49 Z2908 49),Z5956,(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3857,(R Z6664 u116 116),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4292 u20 20),Z7165,(R u65 Z128 65)⟩,⟨(R Z1354 u92 92),Z5129,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2321 109),Z5610,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6152,Z3209,Z3209⟩⟩,⟨⟨Z455,(R Z4438 u103 103),(R Z7532 u44 44),Z455⟩,⟨(R u93 Z1531 93),(R (R Z5336 u20 20) u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z5694 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,(R Z6376 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4547,(R Z7783 u116 116),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1828,(R Z5423 u103 103),Z1828,Z1828⟩,⟨Z2769,Z5788,Z2769,Z2769⟩,⟨Z3708,(R Z6560 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),Z5523,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),(R Z5998 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z3886,(R Z6754 u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R Z6849 u44 44),(R u65 Z26 65)⟩,⟨Z1151,(R Z5076 u20 20),Z1151,Z1151⟩,⟨(R Z2187 u98 98),(R Z5551 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3023 u60 60),Z6038,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z255,Z4347,(R Z7257 u104 104),Z255⟩,⟨(R Z1408 u92 92),Z5155,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2384 45),Z5637,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3298,(R Z6206 u44 44),Z3298,Z3298⟩⟩,⟨⟨Z510,Z4471,(R Z7597 u104 104),Z510⟩,⟨(R u93 Z1592 93),(R Z5358 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z5720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3542,(R Z6422 u44 44),Z3542,Z3542⟩⟩,⟨⟨Z925,(R Z4592 u103 103),Z925,Z925⟩,⟨Z1924,Z5453,Z1924,Z1924⟩,⟨Z2804,(R Z5826 u103 103),Z2804,Z2804⟩,⟨Z3762,(R Z6599 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4174 u56 56),(R (R Z6993 u98 98) u104 104),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),Z5096,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R Z5573 u56 56),Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R Z6078 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4380,(R Z7341 u88 88),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),Z5177,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5658,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3321,(R Z6254 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z564 u79 79),Z4505,(R Z7680 u88 88),(R Z564 u79 79)⟩,⟨Z1729,(R Z5381 u20 20),Z1729,Z1729⟩,⟨(R Z2626 u116 116),(R Z5739 u56 56),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3620,(R Z6460 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z962,(R Z4628 u103 103),Z962,Z962⟩,⟨(R Z1974 u104 104),Z5480,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2838 u103 103),Z5856,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3818,(R (R Z6632 u44 44) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4268 u20 20),(R Z7088 u44 44),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z5114,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2285 124),Z5596,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6122 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4415,Z7497,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1503 29),(R Z5320 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z5678,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,Z6288,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z710 80),Z4530,(R (R (R Z7748 u44 44) u98 98) u116 116),(R u80 Z710 80)⟩,⟨Z1811,(R Z5406 u20 20),Z1811,Z1811⟩,⟨Z2742,(R Z5766 u103 103),Z2742,Z2742⟩,⟨Z3675,(R (R Z6538 u98 98) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z4659 u56 56),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z2032,(R Z5505 u56 56),Z2032,Z2032⟩,⟨(R u113 Z2933 113),Z5966,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3873,Z6674,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4297 u20 20) u56 56),(R Z7176 u88 88),Z141⟩,⟨Z1358,(R Z5134 u56 56),Z1358,Z1358⟩,⟨(R u109 Z2325 109),Z5616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z6164,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z466,Z4445,(R (R Z7539 u44 44) u104 104),Z466⟩,⟨(R u93 Z1535 93),(R Z5341 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z5700,Z2522,Z2522⟩,⟨Z3488,Z6382,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4552,(R (R (R Z7797 u44 44) u104 104) u116 116),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z5431,Z1837,Z1837⟩,⟨Z2773,(R Z5795 u103 103),Z2773,Z2773⟩,⟨Z3716,(R (R Z6567 u64 64) u98 98),Z3716,Z3716⟩⟩,⟨⟨Z1105,(R Z4696 u56 56),Z1105,Z1105⟩,⟨Z2133,Z5527,Z2133,Z2133⟩,⟨(R u124 Z2984 124),(R Z6006 u116 116),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨(R Z4128 u20 20),(R Z6758 u116 116),(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R (R Z6863 u44 44) u116 116),(R u65 Z30 65)⟩,⟨Z1155,(R Z5082 u20 20),Z1155,Z1155⟩,⟨Z2204,(R Z5555 u56 56),Z2204,Z2204⟩,⟨(R u124 Z3030 124),Z6050,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z267,(R Z4354 u56 56),(R (R Z7271 u64 64) u104 104),Z267⟩,⟨Z1412,Z5160,Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z5642,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3303 124),Z6214,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4480,Z7625,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u80 Z1642 80),(R Z5363 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2586 49),(R Z5725 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3555,Z6430,Z3555,Z3555⟩⟩,⟨⟨Z929,Z4600,Z929,Z929⟩,⟨Z1934,Z5459,Z1934,Z1934⟩,⟨(R Z2810 u56 56),(R Z5831 u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3767,(R (R Z6606 u104 104) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4183,(R (R Z7010 u104 104) u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5101,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2239,Z5579,Z2239,Z2239⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6086,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z298,(R Z4390 u103 103),(R (R Z7356 u98 98) u116 116),Z298⟩,⟨(R u93 Z1491 93),Z5182,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2471 80),(R Z5664 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3331,(R Z6262 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4511,(R (R Z7734 u44 44) u98 98),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1735,(R (R Z5386 u20 20) u56 56),Z1735,Z1735⟩,⟨(R (R Z2652 u20 20) u60 60),Z5745,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3641,(R (R Z6468 u44 44) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z970,(R (R Z4636 u56 56) u103 103),Z970,Z970⟩,⟨Z1982,(R Z5486 u103 103),Z1982,Z1982⟩,⟨(R (R Z2888 u88 88) u116 116),(R Z5864 u56 56),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩,⟨Z3830,(R Z6644 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4277 u20 20),(R Z7128 u98 98),(R u1 Z104 1)⟩,⟨(R u28 Z1321 28),Z5118,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2313 109),(R Z5600 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6134,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z406,Z4422,(R (R Z7504 u88 88) u104 104),Z406⟩,⟨(R u29 Z1507 29),(R Z5327 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z5682 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z6352,Z3451,Z3451⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4535,(R Z7761 u98 98),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1815,(R Z5411 u20 20),Z1815,Z1815⟩,⟨Z2754,Z5772,Z2754,Z2754⟩,⟨Z3689,(R (R Z6544 u44 44) u98 98),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z4671,(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5514,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2952,Z5978,Z2952,Z2952⟩,⟨Z3877,Z6694,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4310 u20 20),(R Z7182 u116 116),(R u72 Z179 72)⟩,⟨(R u28 Z1365 28),Z5139,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2357 109),Z5620,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,Z6171,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z475 12),Z4451,(R Z7544 u104 104),(R u12 Z475 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5345 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2526 49),Z5707,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z6392,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4560 u103 103),(R Z7809 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5437,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2777,Z5805,Z2777,Z2777⟩,⟨Z3724,(R Z6572 u104 104),Z3724,Z3724⟩⟩,⟨⟨Z1114,Z4707,Z1114,Z1114⟩,⟨Z2146,Z5533,Z2146,Z2146⟩,⟨(R u124 Z2988 124),Z6014,(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4135,(R Z6773 u116 116),Z4135,Z4135⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35109 ok35109)
